module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Allen, Edward Bryden, "Exploring a
   modification of dp convergence", arXiv:2311.13450 (v4), https://arxiv.org/abs/2311.13450, DOI:
   https://doi.org/10.1016/j.na.2024.113598. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13450.Defs
public import PaperLib.Geometry.RiemannianMetric.DpAsymptoticRigidity
public import PaperLib.Geometry.Riemannian.UpperGradientEquiv

import PaperLib.Geometry.Riemannian.ManifoldMorreyCompactness
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Properties of Modified `d_p` Distance, Repaired Rigidity, and Technical Gradient Check

This module formalizes all results of Section 2.1 and Proposition 2.7 of Section 2.2 from Brian
Allen and Edward Bryden, *Exploring a modification of `d_p` convergence* (`arXiv:2311.13450v4`,
`d_pFinal_v4.tex`):

* **Lemma 2.1 (`lem:compactness_of_distance_functions`)**: pre-compactness of the family of
  modified `d_p` distance functions in `C(M × M, ℝ)` (`isCompact_closure_modifiedDpDist`) and
  its sequential uniform-convergence corollary (`exists_subseq_tendstoUniformly_modifiedDpDist`).
* **Lemma 2.2 (`PointwiseConvergence`)**: pointwise limit `d^D_{p,g,g_0}(x₁, x₂) → d_g(x₁, x₂)` as
  `p → ∞` when `d_g ≤ D₀ d_{g_0}` and `D₀ + 2 ≤ D` (`tendsto_modifiedDpDist_atTop_edist`).
* **Corollary 2.3**: uniform convergence `d^D_{p,g,g_0} → d_g` on `M × M` as `p → ∞`
  (`tendstoUniformly_modifiedDpDist_atTop_edist`).
* **Lemma 2.4**: simultaneous scaling law `d^D_{p, λ² g, λ² g_0} = λ^{(p - n) / p} d^D_{p,g,g_0}`
  (`modifiedDpDist_scaling`).
* **Lemma 2.5 (`lem:Smoothd_p`)**: uniform convergence `d^D_{p, g_i, h_i} → d^D_{p, g_∞, h_∞}`
  under `frameTopology` convergence `g_i → g_∞` and `h_i → h_∞`
  (`tendstoUniformly_modifiedDpDist_of_tendsto_frameTopology`).
* **Proposition 2.6 (repaired)**: for sufficiently large Hölder threshold `D ≥ D̄`, an isometry
  between `(M, d^D_{p,g,g_0})` and `(M, d^D_{p,h,g_0})` implies `(M, g)` and `(M, h)` are isometric
  Riemannian manifolds (`exists_threshold_nonempty_riemannianIsometry_of_modifiedDpDist_equiv`).
  (See `Counterexample.lean` for the failure at small `D > 0`.)
* **Proposition 2.7 (`prop: Technical Gradient Check`)**: equivalence between the Newton–Sobolev
  space `N^{1,p}` and the weak manifold Sobolev space `W^{1,p}` (`HasWeakMGradientLp`), together
  with identification of `‖∇ f‖ₑ` as the minimal `p`-weak upper gradient
  (`newtonSobolev_iff_weakSobolev_and_minimal_upper_gradient`).
-/

public section

namespace Papers.arxiv_2311_13450

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Manifold NNReal
  Pointwise Topology

noncomputable section

/-! ### Private Helpers -/

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k k₀ : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
private lemma edist_ne_top_of_connected [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    g.edist x y ≠ ⊤ :=
  ne_of_lt <| g.edist_lt_top_iff_mem_connectedComponent.mpr
    (by rw [PreconnectedSpace.connectedComponent_eq_univ x]; exact Set.mem_univ y)

omit [FiniteDimensional ℝ E] in
private lemma continuous_toReal_edist [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) :
    Continuous fun q : M × M ↦ (g.edist q.1 q.2).toReal :=
  continuousOn_univ.mp <| g.continuousOn_toReal_edist.mono fun q _ ↦
    g.edist_lt_top_iff_mem_connectedComponent.mpr
      (by rw [PreconnectedSpace.connectedComponent_eq_univ q.1]; trivial)

omit [FiniteDimensional ℝ E] in
private lemma toReal_edist_triangle [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (x y z : M) :
    (g.edist x z).toReal ≤ (g.edist x y).toReal + (g.edist y z).toReal := by
  have hxy := edist_ne_top_of_connected g x y
  have hyz := edist_ne_top_of_connected g y z
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩) (g.edist_triangle x y z)
  rwa [ENNReal.toReal_add hxy hyz] at h

private lemma abs_modifiedDpDist_sub_le [T3Space M] [ConnectedSpace M] [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 ≤ D) (x y x₀ y₀ : M) :
    |modifiedDpDist g g₀ p D x y - modifiedDpDist g g₀ p D x₀ y₀| ≤
      modifiedDpDist g g₀ p D x x₀ + modifiedDpDist g g₀ p D y y₀ := by
  rw [abs_sub_le_iff]; constructor
  · have h1 := modifiedDpDist_triangle g g₀ hn hp hD x x₀ y
    have h2 := modifiedDpDist_triangle g g₀ hn hp hD x₀ y₀ y
    rw [modifiedDpDist_comm g g₀ p D y₀ y] at h2; linarith
  · have h1 := modifiedDpDist_triangle g g₀ hn hp hD x₀ x y₀
    have h2 := modifiedDpDist_triangle g g₀ hn hp hD x y y₀
    rw [modifiedDpDist_comm g g₀ p D x₀ x] at h1; linarith

/-- Upgrade pointwise convergence to uniform convergence on a compact space given uniform local
equicontinuity on a tail of the filter `l`. -/
private lemma tendstoUniformly_of_pointwise_of_local_equicont
    {X P : Type*} [TopologicalSpace X] [CompactSpace X] {l : Filter P}
    {F : P → X → ℝ} {G : X → ℝ} (hG : Continuous G)
    (hpt : ∀ x : X, Tendsto (fun p ↦ F p x) l (𝓝 (G x)))
    (heq : ∀ ε > 0, ∀ x₀ : X, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∀ᶠ p in l, ∀ x ∈ U, |F p x - F p x₀| < ε) :
    TendstoUniformly F G l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hcov : ∀ x₀ : X, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      (∀ x ∈ U, |G x - G x₀| < ε / 3) ∧
      (∀ᶠ p in l, ∀ x ∈ U, |F p x - F p x₀| < ε / 3) := fun x₀ ↦ by
    obtain ⟨U₁, hU₁_open, hx₀₁, hU₁_ev⟩ := heq (ε / 3) (by positivity) x₀
    have hG_ev : ∀ᶠ x in 𝓝 x₀, |G x - G x₀| < ε / 3 := by
      have hc := Metric.tendsto_nhds.mp (hG.continuousAt (x := x₀)).tendsto (ε / 3) (by positivity)
      exact hc.mono fun x hx ↦ by simpa only [Real.dist_eq] using hx
    obtain ⟨U₂, hU₂_sub, hU₂_open, hx₀₂⟩ := mem_nhds_iff.mp hG_ev
    refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, ⟨hx₀₁, hx₀₂⟩,
      fun x hx ↦ hU₂_sub hx.2, hU₁_ev.mono fun p hp x hx ↦ hp x hx.1⟩
  choose U hU_open hU_mem hU_G hU_F using hcov
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hU_mem x⟩
  have hS_pt : ∀ᶠ p in l, ∀ x₀ ∈ S, |G x₀ - F p x₀| < ε / 3 :=
    (Filter.eventually_all_finset S).mpr fun x₀ _ ↦
      (Metric.tendsto_nhds.mp (hpt x₀) (ε / 3) (by positivity)).mono fun p hp ↦ by
        rwa [Real.dist_eq, abs_sub_comm] at hp
  have hS_eq : ∀ᶠ p in l, ∀ x₀ ∈ S, ∀ x ∈ U x₀, |F p x - F p x₀| < ε / 3 :=
    (Filter.eventually_all_finset S).mpr fun x₀ _ ↦ hU_F x₀
  filter_upwards [hS_pt, hS_eq] with p hp_pt hp_eq x
  obtain ⟨x₀, hx₀S, hxU⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
  have h1 := hU_G x₀ x hxU
  have h2 := hp_pt x₀ hx₀S
  have h3 := hp_eq x₀ hx₀S x hxU
  rw [Real.dist_eq]
  have htri : |G x - F p x| ≤ |G x - G x₀| + |G x₀ - F p x₀| + |F p x - F p x₀| := by
    calc |G x - F p x| = |(G x - G x₀) + (G x₀ - F p x₀) - (F p x - F p x₀)| := by ring_nf
      _ ≤ |(G x - G x₀) + (G x₀ - F p x₀)| + |F p x - F p x₀| := abs_sub _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  linarith

/-- Pointwise cotangent norm comparison under quadratic lower bound `a • g₁ ≤ g₂`. -/
private lemma cotangentNorm_le_of_forall_inner_le
    {g₁ g₂ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    {a : ℝ} (ha : 0 < a) (h : ∀ x v, a * g₁.inner x v v ≤ g₂.inner x v v)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    g₂.cotangentNorm x α ≤ a ^ (-(1 / 2 : ℝ)) * g₁.cotangentNorm x α := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₂.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let v : TangentSpace I x := Riemannian.Tensor.rieszDual x α
  have hnorm_v : g₂.cotangentNorm x α = ‖v‖ := g₂.cotangentNorm_eq_norm_rieszDual x α
  have hαv : α v = (g₂.cotangentNorm x α) ^ 2 := by
    rw [← g₂.cotangentInner_self_eq_sq x α, g₂.cotangentInner_eq_apply_rieszDual x α α]
  have hinner₂ : g₂.inner x v v = (g₂.cotangentNorm x α) ^ 2 := by
    rw [hnorm_v, ← real_inner_self_eq_norm_sq]; rfl
  have hinner₁ : g₁.inner x v v ≤ a⁻¹ * (g₂.cotangentNorm x α) ^ 2 :=
    (le_inv_mul_iff₀ ha).mpr (hinner₂ ▸ h x v)
  have hsq_le : Real.sqrt (g₁.inner x v v) ≤ a ^ (-(1 / 2 : ℝ)) * g₂.cotangentNorm x α := by
    calc Real.sqrt (g₁.inner x v v)
        ≤ Real.sqrt (a⁻¹ * (g₂.cotangentNorm x α) ^ 2) := Real.sqrt_le_sqrt hinner₁
      _ = Real.sqrt a⁻¹ * Real.sqrt ((g₂.cotangentNorm x α) ^ 2) :=
          Real.sqrt_mul (inv_nonneg.mpr ha.le) _
      _ = a ^ (-(1 / 2 : ℝ)) * g₂.cotangentNorm x α := by
          rw [Real.sqrt_sq (g₂.cotangentNorm_nonneg x α), Real.sqrt_eq_rpow,
            Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  have happly := g₁.cotangentNorm_apply_le x α v
  rw [hαv, abs_of_nonneg (sq_nonneg _)] at happly
  by_cases h0 : g₂.cotangentNorm x α = 0
  · rw [h0]; exact mul_nonneg (Real.rpow_nonneg ha.le _) (g₁.cotangentNorm_nonneg x α)
  · have hpos : 0 < g₂.cotangentNorm x α :=
      lt_of_le_of_ne (g₂.cotangentNorm_nonneg x α) (Ne.symm h0)
    have hmul : g₂.cotangentNorm x α * g₂.cotangentNorm x α ≤
        (a ^ (-(1 / 2 : ℝ)) * g₁.cotangentNorm x α) * g₂.cotangentNorm x α := by
      calc g₂.cotangentNorm x α * g₂.cotangentNorm x α
          = (g₂.cotangentNorm x α) ^ 2 := (sq _).symm
        _ ≤ g₁.cotangentNorm x α * (a ^ (-(1 / 2 : ℝ)) * g₂.cotangentNorm x α) :=
            happly.trans (mul_le_mul_of_nonneg_left hsq_le (g₁.cotangentNorm_nonneg x α))
        _ = (a ^ (-(1 / 2 : ℝ)) * g₁.cotangentNorm x α) * g₂.cotangentNorm x α := by ring
    exact le_of_mul_le_mul_right hmul hpos

/-- Subtracting a constant preserves `HasWeakMGradientLp` with the same weak gradient. -/
private lemma hasWeakMGradientLp_sub_const [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {p : ℝ} {u : M → ℝ} {grad : (x : M) → TangentSpace I x}
    (hW : TauCeti.Manifold.HasWeakMGradientLp I p u grad) (c : ℝ) :
    TauCeti.Manifold.HasWeakMGradientLp I p (fun x ↦ u x - c) grad := by
  obtain ⟨hu_lp, hg_lp, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (TauCeti.Manifold.hasWeakMGradientLp_iff I p u grad).mp hW
  have hmgrad_sub : ∀ j x,
      TauCeti.Manifold.mgradient I (fun z ↦ uSeq j z - c) x =
        TauCeti.Manifold.mgradient I (uSeq j) x := fun j x ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient,
      mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
    have h1 := ((huSeq j).mdifferentiable one_ne_zero x).hasMFDerivAt.sub (hasMFDerivAt_const c x)
    change mfderiv I 𝓘(ℝ) (uSeq j - fun _ ↦ c) x v = mfderiv I 𝓘(ℝ) (uSeq j) x v
    rw [h1.mfderiv]; exact sub_zero _
  rw [TauCeti.Manifold.hasWeakMGradientLp_iff]
  refine ⟨hu_lp.sub (memLp_const c), hg_lp, fun j x ↦ uSeq j x - c,
    fun j ↦ (huSeq j).sub contMDiff_const,
    fun j ↦ by simpa only [sub_sub_sub_cancel_right] using hint_u j,
    fun j ↦ by simpa only [hmgrad_sub] using hint_g j,
    by simpa only [sub_sub_sub_cancel_right] using hconv_u,
    by simpa only [hmgrad_sub] using hconv_g⟩

/-- Hölder inequality for nonnegative `L^q` functions on a finite measure space (`0 < m ≤ q`). -/
private lemma integral_rpow_le_holder_finite {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {m q : ℝ} (hm : 0 < m) (hmq : m ≤ q) {f : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_lp : MemLp f (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ f x ^ m) μ ∧
      (∫ x, f x ^ m ∂μ) ≤
        (∫ x, f x ^ q ∂μ) ^ (m / q) * (μ.real Set.univ) ^ (1 - m / q) := by
  have hq : 0 < q := hm.trans_le hmq
  have hf_m : MemLp f (ENNReal.ofReal m) μ :=
    hf_lp.mono_exponent (ENNReal.ofReal_le_ofReal hmq)
  have hint_m : Integrable (fun x ↦ f x ^ m) μ := by
    have h := hf_m.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hm.le] at h
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hf_nn x)])
  refine ⟨hint_m, ?_⟩
  rcases eq_or_lt_of_le hmq with rfl | hlt
  · simp [div_self hm.ne']
  have hconj : Real.HolderConjugate (q / m) (q / (q - m)) := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hm).mpr hlt, ?_⟩
    have hqm : q - m ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hq.ne', hm.ne', hqm]; ring
  have hint_q : Integrable (fun x ↦ f x ^ q) μ := by
    have h := hf_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq.le] at h
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hf_nn x)])
  have hmem_p : MemLp (fun x ↦ f x ^ m) (ENNReal.ofReal (q / m)) μ := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr (div_pos hq hm)).ne' ENNReal.ofReal_ne_top
      hint_m.aestronglyMeasurable, ENNReal.toReal_ofReal (div_pos hq hm).le]
    have heq : (fun x ↦ ‖f x ^ m‖ₑ ^ (q / m)) = fun x ↦ ‖f x ^ q‖ₑ := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hf_nn x) m),
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (hf_nn x) q),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf_nn x) m) (div_pos hq hm).le,
        ← Real.rpow_mul (hf_nn x), mul_div_cancel₀ _ hm.ne']
    rw [heq]
    exact hint_q.hasFiniteIntegral
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf_nn x) m)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hmem_p (memLp_const 1)
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul] at hhold
  have hrpow_f : (fun x ↦ (f x ^ m) ^ (q / m)) = fun x ↦ f x ^ q := funext fun x ↦ by
    rw [← Real.rpow_mul (hf_nn x), mul_div_cancel₀ _ hm.ne']
  rw [hrpow_f, one_div_div, one_div_div, show (q - m) / q = 1 - m / q by
    field_simp [hq.ne']] at hhold
  exact hhold

/-- Monotonicity of `HasWeakMGradientLp` in the exponent (`1 ≤ m ≤ q`) on a compact manifold,
together with the Hölder energy bound. -/
private lemma hasWeakMGradientLp_of_le [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m q : ℝ} (hm : 1 ≤ m) (hmq : m ≤ q)
    {u : M → ℝ} {grad : (x : M) → TangentSpace I x}
    (hW : TauCeti.Manifold.HasWeakMGradientLp I q u grad) :
    TauCeti.Manifold.HasWeakMGradientLp I m u grad ∧
      (∫ x, ‖grad x‖ ^ m ∂(TauCeti.riemannianVolume I M)) ≤
        (∫ x, ‖grad x‖ ^ q ∂(TauCeti.riemannianVolume I M)) ^ (m / q) *
          ((TauCeti.riemannianVolume I M).real Set.univ) ^ (1 - m / q) := by
  let dV := TauCeti.riemannianVolume I M
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hq0 : 0 < q := hm0.trans_le hmq
  obtain ⟨hu_lp, hg_lp, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (TauCeti.Manifold.hasWeakMGradientLp_iff I q u grad).mp hW
  have hmem_uSeq : ∀ j, MemLp (fun x ↦ |uSeq j x - u x|) (ENNReal.ofReal q) dV := fun j ↦
    (((huSeq j).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).sub hu_lp).norm
  have hmem_gSeq : ∀ j,
      MemLp (fun x ↦ ‖TauCeti.Manifold.mgradient I (uSeq j) x - grad x‖)
        (ENNReal.ofReal q) dV := fun j ↦ by
    have hW_seq := TauCeti.Manifold.hasWeakMGradientLp_of_contMDiff (I := I) hq0 (huSeq j)
    have h1 := ((TauCeti.Manifold.hasWeakMGradientLp_iff I q _ _).mp hW_seq).2.1
    have haesm : AEStronglyMeasurable
        (fun x ↦ ‖TauCeti.Manifold.mgradient I (uSeq j) x - grad x‖) dV :=
      ((hint_g j).aestronglyMeasurable.aemeasurable.pow_const (1 / q)).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one])
    exact memLp_iff.mpr ((eLpNorm_mono_real haesm fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]; exact norm_sub_le _ _).trans_lt
      (h1.add hg_lp).eLpNorm_lt_top)
  refine ⟨?_, (integral_rpow_le_holder_finite hm0 hmq (fun _ ↦ norm_nonneg _) hg_lp).2⟩
  rw [TauCeti.Manifold.hasWeakMGradientLp_iff]
  refine ⟨hu_lp.mono_exponent (ENNReal.ofReal_le_ofReal hmq),
    hg_lp.mono_exponent (ENNReal.ofReal_le_ofReal hmq), uSeq, huSeq,
    fun j ↦ (integral_rpow_le_holder_finite hm0 hmq (fun _ ↦ abs_nonneg _) (hmem_uSeq j)).1,
    fun j ↦ (integral_rpow_le_holder_finite hm0 hmq (fun _ ↦ norm_nonneg _) (hmem_gSeq j)).1,
    ?_, ?_⟩
  · refine squeeze_zero (fun j ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) m)
      (fun j ↦ (integral_rpow_le_holder_finite hm0 hmq (fun _ ↦ abs_nonneg _) (hmem_uSeq j)).2) ?_
    simpa [Real.zero_rpow (div_pos hm0 hq0).ne'] using
      (hconv_u.rpow_const (Or.inr (div_pos hm0 hq0).le)).mul_const
        ((dV.real Set.univ) ^ (1 - m / q))
  · refine squeeze_zero (fun j ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) m)
      (fun j ↦ (integral_rpow_le_holder_finite hm0 hmq (fun _ ↦ norm_nonneg _) (hmem_gSeq j)).2) ?_
    simpa [Real.zero_rpow (div_pos hm0 hq0).ne'] using
      (hconv_g.rpow_const (Or.inr (div_pos hm0 hq0).le)).mul_const
        ((dV.real Set.univ) ^ (1 - m / q))

private lemma integral_abs_rpow_le_const {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℝ} (hu : Continuous u) {B p : ℝ} (hp : 0 < p) (hB : ∀ x, |u x| ≤ B) :
    ∫ x, |u x| ^ p ∂μ ≤ B ^ p * μ.real Set.univ := by
  have hint : Integrable (fun x ↦ |u x| ^ p) μ :=
    (hu.abs.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ x, |u x| ^ p ∂μ ≤ ∫ _x, B ^ p ∂μ :=
        integral_mono hint (integrable_const _) fun x ↦
          Real.rpow_le_rpow (abs_nonneg _) (hB x) hp.le
    _ = B ^ p * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

end Helpers

/-! ### Lemma 2.1: Pre-compactness of Modified `d_p` Distance Functions -/

section Lemma21

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k k₀ : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [LindelofSpace M]

private lemma equicontinuous_modifiedDpDist_family [T3Space M] [ConnectedSpace M]
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 ≤ D) {ι : Type*}
    (gFam : ι → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) :
    Equicontinuous fun (i : ι) (q : M × M) ↦ modifiedDpDist (gFam i) g₀ p D q.1 q.2 := by
  set α : ℝ := (p - (Module.finrank ℝ E : ℝ)) / p
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) hp0
  have hcont_d := continuous_toReal_edist g₀
  intro q₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have h1 : Tendsto (fun q : M × M ↦ D * (g₀.edist q.1 q₀.1).toReal ^ α) (𝓝 q₀) (𝓝 0) := by
    have h := (((hcont_d.comp (continuous_fst.prodMk (continuous_const (y := q₀.1)))).rpow_const
      (p := α) (fun _ ↦ Or.inr hα_pos.le)).const_mul D).continuousAt (x := q₀) |>.tendsto
    simpa only [Function.comp_apply, g₀.edist_self, ENNReal.toReal_zero,
      Real.zero_rpow hα_pos.ne', mul_zero] using h
  have h2 : Tendsto (fun q : M × M ↦ D * (g₀.edist q.2 q₀.2).toReal ^ α) (𝓝 q₀) (𝓝 0) := by
    have h := (((hcont_d.comp (continuous_snd.prodMk (continuous_const (y := q₀.2)))).rpow_const
      (p := α) (fun _ ↦ Or.inr hα_pos.le)).const_mul D).continuousAt (x := q₀) |>.tendsto
    simpa only [Function.comp_apply, g₀.edist_self, ENNReal.toReal_zero,
      Real.zero_rpow hα_pos.ne', mul_zero] using h
  have hsum : Tendsto (fun q : M × M ↦
      D * (g₀.edist q.1 q₀.1).toReal ^ α + D * (g₀.edist q.2 q₀.2).toReal ^ α) (𝓝 q₀) (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  filter_upwards [hsum.eventually (gt_mem_nhds hε)] with q hq i
  rw [Real.dist_eq, abs_sub_comm]
  exact ((abs_modifiedDpDist_sub_le (gFam i) g₀ hn hp hD q.1 q.2 q₀.1 q₀.2).trans
    (add_le_add (modifiedDpDist_le_holder (gFam i) g₀ hn hp hD q.1 q₀.1)
      (modifiedDpDist_le_holder (gFam i) g₀ hn hp hD q.2 q₀.2))).trans_lt hq

/-- **Pre-compactness of modified `d_p` distances (`lem:compactness_of_distance_functions`)**:
on a connected `T₃` Riemannian manifold `(M, g₀)` with `0 < dim M < p` and `0 < D` (in particular
on any compact connected manifold), the family of modified `d_p` distance functions
`(x, y) ↦ d^D_{p, g, g₀}(x, y)` (as `g` ranges over `C^k` Riemannian metrics on `M`) is
pre-compact in `C(M × M, ℝ)`. -/
theorem isCompact_closure_modifiedDpDist [T3Space M] [ConnectedSpace M]
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 < D) :
    IsCompact (closure
      {f : C(M × M, ℝ) |
        ∃ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x),
          f = ⟨fun q ↦ modifiedDpDist g g₀ p D q.1 q.2,
            continuous_modifiedDpDist g g₀ hn hp hD.le⟩}) := by
  set S : Set C(M × M, ℝ) :=
    {f : C(M × M, ℝ) |
      ∃ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x),
        f = ⟨fun q ↦ modifiedDpDist g g₀ p D q.1 q.2,
          continuous_modifiedDpDist g g₀ hn hp hD.le⟩}
  refine ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded dense_univ ?_ ?_
  · have hEq := equicontinuous_modifiedDpDist_family (k := k) g₀ hn hp hD.le
      (fun f : S ↦ f.2.choose)
    have hfun : (fun f : S ↦ (f.1 : M × M → ℝ)) =
        fun (f : S) (q : M × M) ↦ modifiedDpDist f.2.choose g₀ p D q.1 q.2 := by
      funext f q; exact congrArg (fun φ : C(M × M, ℝ) ↦ φ q) f.2.choose_spec
    rwa [hfun]
  · intro q _
    set M_q : ℝ := D * (g₀.edist q.1 q.2).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p)
    refine (isCompact_Icc (a := (0 : ℝ)) (b := M_q)).totallyBounded.subset ?_
    rintro _ ⟨f, ⟨g, rfl⟩, rfl⟩
    exact ⟨modifiedDpDist_nonneg g g₀ p D q.1 q.2,
      modifiedDpDist_le_holder g g₀ hn hp hD.le q.1 q.2⟩

end Lemma21

section Lemma21Compact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k k₀ : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Sequential compactness of modified `d_p` distances**: every sequence of `C^k` Riemannian
metrics `gSeq` on `(M, g₀)` (`0 < dim M < p`, `0 < D`) admits a subsequence along which
`modifiedDpDist (gSeq (φ j)) g₀ p D` converges uniformly on `M × M` to a continuous pseudometric
satisfying the same `g₀`-Hölder bound. -/
theorem exists_subseq_tendstoUniformly_modifiedDpDist
    [CompactSpace M] [T3Space M] [ConnectedSpace M]
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 < D)
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) :
    ∃ (φ : ℕ → ℕ) (d : M × M → ℝ),
      StrictMono φ ∧ Continuous d ∧
      (∀ x y : M, 0 ≤ d (x, y)) ∧
      (∀ x : M, d (x, x) = 0) ∧
      (∀ x y : M, d (x, y) = d (y, x)) ∧
      (∀ x y z : M, d (x, z) ≤ d (x, y) + d (y, z)) ∧
      (∀ x y : M, d (x, y) ≤ D * (g₀.edist x y).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p)) ∧
      TendstoUniformly (fun j (q : M × M) ↦ modifiedDpDist (gSeq (φ j)) g₀ p D q.1 q.2)
        d atTop := by
  let fSeq : ℕ → BoundedContinuousFunction (M × M) ℝ := fun i ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun q ↦ modifiedDpDist (gSeq i) g₀ p D q.1 q.2,
        continuous_modifiedDpDist (gSeq i) g₀ hn hp hD.le⟩
  obtain ⟨C₀, _, hC₀⟩ := g₀.exists_toReal_edist_le_of_compactSpace
  set α : ℝ := (p - (Module.finrank ℝ E : ℝ)) / p
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) hp0
  have hA_comp : IsCompact (closure (Set.range fSeq)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc 0 (D * (max C₀ 0) ^ α)) isCompact_Icc
      (Set.range fSeq) ?_ ?_
    · rintro f q ⟨i, rfl⟩
      refine ⟨modifiedDpDist_nonneg (gSeq i) g₀ p D q.1 q.2,
        (modifiedDpDist_le_holder (gSeq i) g₀ hn hp hD.le q.1 q.2).trans ?_⟩
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ hα_pos.le) hD.le
      exact (hC₀ q.1 q.2 (edist_ne_top_of_connected g₀ q.1 q.2).lt_top).trans (le_max_left _ _)
    · have hEq := equicontinuous_modifiedDpDist_family g₀ hn hp hD.le
        (fun f : Set.range fSeq ↦ gSeq f.2.choose)
      have hfun : (fun (f : Set.range fSeq) (q : M × M) ↦ f.1 q) =
          fun (f : Set.range fSeq) (q : M × M) ↦
            modifiedDpDist (gSeq f.2.choose) g₀ p D q.1 q.2 := by
        funext f q; change f.1 q = (fSeq f.2.choose) q; rw [f.2.choose_spec]
      rwa [hfun]
  obtain ⟨d_b, _, φ, hφ, htend⟩ := hA_comp.isSeqCompact (fun i ↦ subset_closure ⟨i, rfl⟩)
  have hunif : TendstoUniformly
      (fun j (q : M × M) ↦ modifiedDpDist (gSeq (φ j)) g₀ p D q.1 q.2) (d_b : M × M → ℝ) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp htend
  have hpt : ∀ x y : M, Tendsto (fun j ↦ modifiedDpDist (gSeq (φ j)) g₀ p D x y)
      atTop (𝓝 (d_b (x, y))) := fun x y ↦ hunif.tendsto_at (x, y)
  refine ⟨φ, d_b, hφ, d_b.continuous,
    fun x y ↦ ge_of_tendsto' (hpt x y) fun j ↦ modifiedDpDist_nonneg (gSeq (φ j)) g₀ p D x y,
    fun x ↦ tendsto_nhds_unique (hpt x x) (by
      simpa only [modifiedDpDist_self] using tendsto_const_nhds (x := (0 : ℝ))),
    fun x y ↦ tendsto_nhds_unique (hpt x y) (by simpa only [modifiedDpDist_comm] using hpt y x),
    fun x y z ↦ le_of_tendsto_of_tendsto' (hpt x z) ((hpt x y).add (hpt y z)) fun j ↦
      modifiedDpDist_triangle (gSeq (φ j)) g₀ hn hp hD.le x y z,
    fun x y ↦ le_of_tendsto' (hpt x y) fun j ↦
      modifiedDpDist_le_holder (gSeq (φ j)) g₀ hn hp hD.le x y, hunif⟩

end Lemma21Compact

/-! ### Lemma 2.2 and Corollary 2.3: Convergence as `p → ∞` -/

section Lemma22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k k₀ : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Pointwise convergence as `p → ∞` (`PointwiseConvergence`)**: on a compact, connected,
boundaryless `T₃` smooth manifold `(M, g)` with background metric `g₀`, if `d_g ≤ D₀ d_{g₀}`
(`0 ≤ D₀`) and `D₀ + 2 ≤ D`, then `d^D_{p, g, g₀}(x₁, x₂) → d_g(x₁, x₂)` as `p → ∞` for every
`x₁, x₂ ∈ M`. -/
theorem tendsto_modifiedDpDist_atTop_edist
    [CompactSpace M] [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {D₀ D : ℝ} (hn : 0 < Module.finrank ℝ E) (hD₀ : 0 ≤ D₀)
    (hle : ∀ x y : M, (g.edist x y).toReal ≤ D₀ * (g₀.edist x y).toReal)
    (hD : D₀ + 2 ≤ D) (x₁ x₂ : M) :
    Tendsto (fun p : ℝ ↦ modifiedDpDist g g₀ p D x₁ x₂) atTop (𝓝 (g.edist x₁ x₂).toReal) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : CompactSpace (WithMetric g) := (WithMetric.homeomorph g).symm.compactSpace
  have _ : ConnectedSpace (WithMetric g) :=
    (WithMetric.homeomorph g).symm.surjective.connectedSpace
      (WithMetric.homeomorph g).symm.continuous
  have _ : RegularSpace (WithMetric g) := (WithMetric.homeomorph g).isInducing.regularSpace
  have _ : T0Space (WithMetric g) := (WithMetric.homeomorph g).isEmbedding.t0Space
  have _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  let _ : MetricSpace (WithMetric g) := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g)
  set n := Module.finrank ℝ E
  have hD_pos : 0 < D := by linarith
  let dV := TauCeti.riemannianVolume I (WithMetric g)
  have hV_pos : 0 < dV.real Set.univ := ENNReal.toReal_pos
    (isOpen_univ.measure_pos dV ⟨WithMetric.toWithMetric g x₁, trivial⟩).ne'
    (measure_ne_top dV Set.univ)
  have hV_rpow_le : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      (dV.real Set.univ) ^ t ≤ max (dV.real Set.univ) 1 := fun {t} ht0 ht1 ↦
    calc (dV.real Set.univ) ^ t ≤ (max (dV.real Set.univ) 1) ^ t :=
          Real.rpow_le_rpow hV_pos.le (le_max_left _ _) ht0
      _ ≤ (max (dV.real Set.univ) 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) ht1
      _ = max (dV.real Set.univ) 1 := Real.rpow_one _
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Upper bound: eventually `modifiedDpDist g g₀ p D x₁ x₂ < (g.edist x₁ x₂).toReal + ε`.
  have hupper : ∀ᶠ p : ℝ in atTop, modifiedDpDist g g₀ p D x₁ x₂ < (g.edist x₁ x₂).toReal + ε := by
    by_contra hnot
    have hfreq : ∃ᶠ p : ℝ in atTop, (g.edist x₁ x₂).toReal + ε ≤ modifiedDpDist g g₀ p D x₁ x₂ := by
      rw [Filter.frequently_iff]; intro U hU; by_contra hall; push Not at hall
      exact hnot (Filter.mem_of_superset hU fun p hp ↦ hall p hp)
    have hex_q : ∀ j : ℕ, ∃ q : ℝ, (n : ℝ) + 2 + (j : ℝ) ≤ q ∧
        (g.edist x₁ x₂).toReal + ε ≤ modifiedDpDist g g₀ q D x₁ x₂ := fun j ↦
      (Filter.frequently_atTop.mp hfreq) ((n : ℝ) + 2 + (j : ℝ))
    choose q hq_ge hq_dist using hex_q
    have hq_gt_n : ∀ j, (n : ℝ) < q j := fun j ↦ by linarith [hq_ge j, Nat.cast_nonneg (α := ℝ) j]
    have hq_tendsto : Tendsto q atTop atTop :=
      tendsto_atTop_mono hq_ge (tendsto_atTop_add_const_left atTop ((n : ℝ) + 2)
        tendsto_natCast_atTop_atTop)
    have hex_f : ∀ j : ℕ, ∃ (u : M → ℝ) (grad : (z : WithMetric g) → TangentSpace I z),
        Continuous u ∧ u x₁ = 0 ∧
        TauCeti.Manifold.HasWeakMGradientLp I (q j) (u ∘ WithMetric.ofWithMetric) grad ∧
        (∫ z : WithMetric g, ‖grad z‖ ^ (q j) ∂dV) ≤ 1 ∧
        holderSeminorm g₀ (q j) u ≤ ENNReal.ofReal D ∧
        (g.edist x₁ x₂).toReal + ε / 2 < |u x₁ - u x₂| := fun j ↦ by
      have hlt : (g.edist x₁ x₂).toReal + ε / 2 < modifiedDpDist g g₀ (q j) D x₁ x₂ := by
        linarith [hq_dist j]
      rw [modifiedDpDist_def] at hlt
      have hne : {r : ℝ | ∃ f : M → ℝ, IsAdmissibleModifiedDp g g₀ (q j) D f ∧
          r = |f x₁ - f x₂|}.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hlt
        linarith [ENNReal.toReal_nonneg (a := g.edist x₁ x₂)]
      obtain ⟨r, ⟨f, hf_adm, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hne hlt
      obtain ⟨hfE, hfH⟩ := (isAdmissibleModifiedDp_iff ..).mp hf_adm
      obtain ⟨hf_cont, grad, hW, hE⟩ := (hasWeakGradEnergyLe_iff ..).mp hfE
      let u : M → ℝ := fun z ↦ f z - f x₁
      refine ⟨u, grad, hf_cont.sub continuous_const, sub_self _,
        hasWeakMGradientLp_sub_const hW (f x₁), hE, ?_,
        by simpa only [u, sub_sub_sub_cancel_right] using hr_gt⟩
      rw [holderSeminorm_def] at hfH ⊢; simpa only [u, sub_sub_sub_cancel_right] using hfH
    choose uSeq gradSeq hu_cont hu_zero hu_W hu_E hu_H hu_gap using hex_f
    obtain ⟨C₀, _, hC₀⟩ := g₀.exists_toReal_edist_le_of_compactSpace
    set B : ℝ := D * max C₀ 1
    have hu_bound : ∀ j z, |uSeq j z| ≤ B := fun j z ↦ by
      have h1 := (holderSeminorm_le_ofReal_iff g₀ hn (hq_gt_n j) hD_pos.le (uSeq j)).mp
        (hu_H j) z x₁
      rw [hu_zero j, sub_zero] at h1
      have hq0 : 0 < q j := lt_of_le_of_lt (Nat.cast_nonneg n) (hq_gt_n j)
      have hd_le : (g₀.edist z x₁).toReal ≤ max C₀ 1 :=
        (hC₀ z x₁ (edist_ne_top_of_connected g₀ z x₁).lt_top).trans (le_max_left _ _)
      have hrpow_le : (g₀.edist z x₁).toReal ^ ((q j - (n : ℝ)) / q j) ≤ max C₀ 1 :=
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hd_le
          (div_pos (sub_pos.mpr (hq_gt_n j)) hq0).le).trans
          ((Real.rpow_le_rpow_of_exponent_le (le_max_right C₀ 1)
            ((div_le_one hq0).mpr (by linarith))).trans_eq (Real.rpow_one _))
      exact h1.trans (mul_le_mul_of_nonneg_left hrpow_le hD_pos.le)
    have hE_le : ∀ {m : ℝ} {j : ℕ}, 1 ≤ m → m < q j →
        TauCeti.Manifold.HasWeakMGradientLp I m (uSeq j ∘ WithMetric.ofWithMetric) (gradSeq j) ∧
        (∫ z : WithMetric g, ‖gradSeq j z‖ ^ m ∂dV) ≤ (dV.real Set.univ) ^ (1 - m / q j) := by
      intro m j hm hmq
      obtain ⟨hWm, hEm⟩ := hasWeakMGradientLp_of_le hm hmq.le (hu_W j)
      have hq0 : 0 < q j := (zero_lt_one.trans_le hm).trans hmq
      have hEr : (∫ z : WithMetric g, ‖gradSeq j z‖ ^ (q j) ∂dV) ^ (m / q j) ≤ 1 :=
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (hu_E j)
          (div_pos (zero_lt_one.trans_le hm) hq0).le).trans_eq (Real.one_rpow _)
      exact ⟨hWm, hEm.trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hEr (Real.rpow_nonneg hV_pos.le _))⟩
    set m₀ : ℝ := (n : ℝ) + 1
    have hm₀_gt_n : (n : ℝ) < m₀ := by dsimp only [m₀]; linarith
    have hm₀_gt1 : 1 < m₀ := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [m₀]; linarith
    have hm₀_lt_q : ∀ j, m₀ < q j := fun j ↦ by
      linarith [hq_ge j, Nat.cast_nonneg (α := ℝ) j]
    set Cm₀ : ℝ := max (B ^ m₀ * dV.real Set.univ) (max (dV.real Set.univ) 1)
    obtain ⟨φ, u_inf, h_inf, hφ, hu_inf_cont, hu_inf_W, hu_unif, _⟩ :=
      RiemannianManifold.exists_subseq_tendstoUniformly_of_hasWeakMGradientLp
        (I := I) (M := WithMetric g) hn hm₀_gt_n
        (fun j ↦ (hu_cont j).comp WithMetric.continuous_ofWithMetric)
        (fun j ↦ (hE_le hm₀_gt1.le (hm₀_lt_q j)).1)
        (C := Cm₀)
        (fun j ↦ (integral_abs_rpow_le_const ((hu_cont j).comp WithMetric.continuous_ofWithMetric)
          (zero_lt_one.trans hm₀_gt1) (fun z ↦ hu_bound j z.ofWithMetric)).trans (le_max_left _ _))
        (fun j ↦ ((hE_le hm₀_gt1.le (hm₀_lt_q j)).2.trans (hV_rpow_le
          (sub_nonneg.mpr ((div_le_one (lt_of_le_of_lt (Nat.cast_nonneg n) (hq_gt_n j))).mpr
            (hm₀_lt_q j).le))
          (sub_le_self 1 (div_nonneg (zero_lt_one.trans hm₀_gt1).le
            (lt_of_le_of_lt (Nat.cast_nonneg n) (hq_gt_n j)).le)))).trans (le_max_right _ _))
    -- For every `m > m₀`, `∫ ‖h_inf z‖^m ∂dV ≤ dV.real Set.univ`.
    have hh_Lm : ∀ m : ℝ, m₀ < m →
        Integrable (fun z : WithMetric g ↦ ‖h_inf z‖ ^ m) dV ∧
        (∫ z : WithMetric g, ‖h_inf z‖ ^ m ∂dV) ≤ dV.real Set.univ := by
      intro m hm_gt
      have hm_gt_n : (n : ℝ) < m := hm₀_gt_n.trans hm_gt
      have hm_ge1 : 1 ≤ m := hm₀_gt1.le.trans hm_gt.le
      have hm0 : 0 < m := zero_lt_one.trans_le hm_ge1
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
        ((hq_tendsto.comp hφ.tendsto_atTop).eventually_gt_atTop m)
      have hqShift : ∀ j, m < q (φ (j + J)) := fun j ↦ hJ (j + J) (Nat.le_add_left J j)
      set Cm : ℝ := max (B ^ m * dV.real Set.univ) (max (dV.real Set.univ) 1)
      obtain ⟨ψ, u_m, h_m, hψ, _, hu_m_W, hu_m_unif, hlsc_m⟩ :=
        RiemannianManifold.exists_subseq_tendstoUniformly_of_hasWeakMGradientLp
          (I := I) (M := WithMetric g) hn hm_gt_n
          (fun j ↦ (hu_cont (φ (j + J))).comp WithMetric.continuous_ofWithMetric)
          (fun j ↦ (hE_le hm_ge1 (hqShift j)).1)
          (C := Cm)
          (fun j ↦ (integral_abs_rpow_le_const
            ((hu_cont (φ (j + J))).comp WithMetric.continuous_ofWithMetric) hm0
            (fun z ↦ hu_bound (φ (j + J)) z.ofWithMetric)).trans (le_max_left _ _))
          (fun j ↦ ((hE_le hm_ge1 (hqShift j)).2.trans (hV_rpow_le
            (sub_nonneg.mpr ((div_le_one (hm0.trans (hqShift j))).mpr (hqShift j).le))
            (sub_le_self 1 (div_nonneg hm0.le (hm0.trans (hqShift j)).le)))).trans
            (le_max_right _ _))
      have hψ_shift : Tendsto (fun j ↦ ψ j + J) atTop atTop :=
        tendsto_atTop_mono (fun j ↦ Nat.le_add_right (ψ j) J) hψ.tendsto_atTop
      have hu_eq : u_m = u_inf := funext fun z ↦
        tendsto_nhds_unique (hu_m_unif.tendsto_at z) ((hu_unif.tendsto_at z).comp hψ_shift)
      subst hu_eq
      have hhm_m₀ := (hasWeakMGradientLp_of_le hm₀_gt1.le hm_gt.le hu_m_W).1
      have hae_eq : ∀ᵐ z ∂dV, ‖h_inf z‖ = ‖h_m z‖ := by
        have hmin1 := RiemannianManifold.isMinimalWeakUpperGradient_of_hasWeakMGradientLp_continuous
          hm₀_gt1.le hu_inf_cont hu_inf_W
        have hmin2 := RiemannianManifold.isMinimalWeakUpperGradient_of_hasWeakMGradientLp_continuous
          hm₀_gt1.le hu_inf_cont hhm_m₀
        filter_upwards [hmin1.ae_eq hmin2] with z hz
        rwa [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _)
          (norm_nonneg _)] at hz
      have hhm_le : ∫ z : WithMetric g, ‖h_m z‖ ^ m ∂dV ≤ dV.real Set.univ := by
        have hlim_exp : Tendsto (fun j ↦
            ENNReal.ofReal ((dV.real Set.univ) ^ (1 - m / q (φ (ψ j + J)))))
            atTop (𝓝 (ENNReal.ofReal (dV.real Set.univ))) := by
          have hq_sub : Tendsto (fun j ↦ q (φ (ψ j + J))) atTop atTop :=
            hq_tendsto.comp (hφ.tendsto_atTop.comp hψ_shift)
          have hexp1 : Tendsto (fun j ↦ 1 - m / q (φ (ψ j + J))) atTop (𝓝 1) := by
            simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hq_sub)
          have hrpow : Tendsto (fun j ↦ (dV.real Set.univ) ^ (1 - m / q (φ (ψ j + J))))
              atTop (𝓝 (dV.real Set.univ)) := by
            simpa only [Real.rpow_one] using tendsto_const_nhds.rpow hexp1 (Or.inl hV_pos.ne')
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrpow
        have hle_enn : ENNReal.ofReal (∫ z : WithMetric g, ‖h_m z‖ ^ m ∂dV) ≤
            ENNReal.ofReal (dV.real Set.univ) :=
          calc ENNReal.ofReal (∫ z : WithMetric g, ‖h_m z‖ ^ m ∂dV)
              ≤ liminf (fun j ↦ ENNReal.ofReal
                  (∫ z : WithMetric g, ‖gradSeq (φ (ψ j + J)) z‖ ^ m ∂dV)) atTop := hlsc_m
            _ ≤ liminf (fun j ↦ ENNReal.ofReal
                  ((dV.real Set.univ) ^ (1 - m / q (φ (ψ j + J))))) atTop :=
                liminf_le_liminf (Filter.Eventually.of_forall fun j ↦
                  ENNReal.ofReal_le_ofReal (hE_le hm_ge1 (hqShift (ψ j))).2)
                  (by isBoundedDefault) (by isBoundedDefault)
            _ = ENNReal.ofReal (dV.real Set.univ) := hlim_exp.liminf_eq
        exact (ENNReal.ofReal_le_ofReal_iff hV_pos.le).mp hle_enn
      refine ⟨(hu_m_W.integrable_norm_rpow hm0).congr
        (hae_eq.mono fun z hz ↦ by dsimp only; rw [← hz]), ?_⟩
      have hint_eq : ∫ z : WithMetric g, ‖h_inf z‖ ^ m ∂dV =
          ∫ z : WithMetric g, ‖h_m z‖ ^ m ∂dV :=
        integral_congr_ae (hae_eq.mono fun z hz ↦ by dsimp only; rw [hz])
      rw [hint_eq]
      exact hhm_le
    -- Deduce `‖h_inf z‖ ≤ 1` a.e. by Markov's inequality.
    have hh_le_one : ∀ᵐ z ∂dV, ‖h_inf z‖ ≤ 1 := by
      have haesm_norm : AEStronglyMeasurable (fun z : WithMetric g ↦ ‖h_inf z‖) dV :=
        ((TauCeti.Manifold.hasWeakMGradientLp_iff I m₀ u_inf h_inf).mp
          hu_inf_W).2.1.aestronglyMeasurable
      let gNorm : WithMetric g → ℝ := haesm_norm.mk _
      have hgNorm_ae : (fun z : WithMetric g ↦ ‖h_inf z‖) =ᵐ[dV] gNorm := haesm_norm.ae_eq_mk
      have hbad : ∀ s : ℕ, dV {z : WithMetric g | 1 + 1 / ((s : ℝ) + 1) ≤ ‖h_inf z‖} = 0 := by
        intro s; set δ : ℝ := 1 / ((s : ℝ) + 1); have hδ : 0 < δ := by positivity
        set A' : Set (WithMetric g) := {z | 1 + δ ≤ gNorm z}
        have hA'_meas : MeasurableSet A' := haesm_norm.measurable_mk measurableSet_Ici
        have hA_eq : dV {z : WithMetric g | 1 + δ ≤ ‖h_inf z‖} = dV A' :=
          measure_congr (hgNorm_ae.mono fun z hz ↦ by
            dsimp only at hz ⊢
            exact ⟨fun h ↦ by simpa only [Set.mem_ofPred_eq, A', ← hz] using h,
              fun h ↦ by simpa only [Set.mem_ofPred_eq, A', hz] using h⟩)
        by_contra hne0
        rw [hA_eq] at hne0
        have hA_pos : 0 < dV.real A' := ENNReal.toReal_pos hne0 (measure_ne_top dV A')
        have hle_m : ∀ j : ℕ, (1 + δ) ^ j * dV.real A' ≤ dV.real Set.univ := by
          intro j; set m : ℝ := m₀ + 1 + (j : ℝ)
          have hm_gt : m₀ < m := by dsimp only [m]; linarith
          obtain ⟨hint_m, hbd_m⟩ := hh_Lm m hm_gt
          have hpow_le : (1 + δ) ^ j ≤ (1 + δ) ^ m := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [m]; linarith)
          calc (1 + δ) ^ j * dV.real A' ≤ (1 + δ) ^ m * dV.real A' :=
                mul_le_mul_of_nonneg_right hpow_le hA_pos.le
            _ = ∫ _z in A', (1 + δ) ^ m ∂dV := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ z in A', ‖h_inf z‖ ^ m ∂dV :=
                setIntegral_mono_on_ae (integrableOn_const (measure_ne_top dV A'))
                  hint_m.integrableOn hA'_meas (hgNorm_ae.mono fun z hz hmem ↦ by
                    dsimp only at hz
                    exact Real.rpow_le_rpow (by linarith) (by rw [hz]; exact hmem)
                      ((zero_lt_one.trans hm₀_gt1).trans hm_gt).le)
            _ ≤ ∫ z, ‖h_inf z‖ ^ m ∂dV := setIntegral_le_integral hint_m
                (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) m)
            _ ≤ dV.real Set.univ := hbd_m
        have hgrow : Tendsto (fun j : ℕ ↦ (1 + δ) ^ j * dV.real A') atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + δ)).atTop_mul_const hA_pos
        obtain ⟨j, hj⟩ := (hgrow.eventually_gt_atTop (dV.real Set.univ)).exists
        linarith [hle_m j]
      rw [ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) (measure_iUnion_null hbad)
      rw [Set.mem_ofPred_eq, not_le] at hz
      obtain ⟨s, hs⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      exact Set.mem_iUnion.mpr ⟨s, by rw [Set.mem_ofPred_eq]; linarith⟩
    have hlip :=
      RiemannianManifold.lipschitz_of_hasWeakMGradientLp_bound (I := I) (M := WithMetric g)
        hm₀_gt1 hu_inf_cont hu_inf_W zero_le_one hh_le_one (WithMetric.toWithMetric g x₁)
        (WithMetric.toWithMetric g x₂)
    rw [one_mul, ← g.edist_eq_riemannianEDist_withMetric x₁ x₂] at hlip
    have hgap_inf : (g.edist x₁ x₂).toReal + ε / 2 ≤
        |u_inf (WithMetric.toWithMetric g x₁) - u_inf (WithMetric.toWithMetric g x₂)| :=
      ge_of_tendsto' (((hu_unif.tendsto_at (WithMetric.toWithMetric g x₁)).sub
        (hu_unif.tendsto_at (WithMetric.toWithMetric g x₂))).abs) fun j ↦ (hu_gap (φ j)).le
    linarith
  -- Step 2: Lower bound: eventually `(g.edist x₁ x₂).toReal - ε < modifiedDpDist g g₀ p D x₁ x₂`.
  have hlower : ∀ᶠ p : ℝ in atTop,
      (g.edist x₁ x₂).toReal - ε < modifiedDpDist g g₀ p D x₁ x₂ := by
    let u : M → ℝ := fun z ↦ (g.edist x₁ z).toReal
    have hu_lip : ∀ a b : M, |u a - u b| ≤ (g.edist a b).toReal := fun a b ↦ by
      rw [abs_sub_le_iff]; constructor
      · have h := toReal_edist_triangle g x₁ b a; rw [g.edist_comm b a] at h; linarith
      · exact sub_le_iff_le_add'.mpr (toReal_edist_triangle g x₁ a b)
    have hu_lip_wm : ∀ a b : WithMetric g,
        |(u ∘ WithMetric.ofWithMetric) a - (u ∘ WithMetric.ofWithMetric) b| ≤
          1 * (Manifold.riemannianEDist I a b).toReal := fun a b ↦ by
      rw [one_mul]; simp only [Function.comp_apply]
      have h := hu_lip a.ofWithMetric b.ofWithMetric
      rwa [g.edist_eq_riemannianEDist_withMetric, WithMetric.toWithMetric_ofWithMetric,
        WithMetric.toWithMetric_ofWithMetric] at h
    have hu_cont : Continuous u :=
      (continuous_toReal_edist g).comp (continuous_const.prodMk continuous_id)
    obtain ⟨Cg, _, hCg⟩ := g.exists_toReal_edist_le_of_compactSpace
    set C₁ : ℝ := max Cg 1
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right Cg 1)
    set D₁ : ℝ := max D₀ 1
    have hD₁_pos : 0 < D₁ := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
    have hD₁_lt : D₁ < D := by
      dsimp only [D₁]; rcases le_total D₀ 1 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hle₁ : ∀ a b : M, (g.edist a b).toReal ≤ D₁ * (g₀.edist a b).toReal := fun a b ↦
      (hle a b).trans (mul_le_mul_of_nonneg_right (le_max_left D₀ 1) ENNReal.toReal_nonneg)
    have hV_lim : Tendsto (fun p : ℝ ↦ (dV.real Set.univ) ^ (-(1 : ℝ) / p)) atTop (𝓝 1) := by
      simpa only [id_eq, Real.rpow_zero] using tendsto_const_nhds.rpow
        (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ))) (Or.inl hV_pos.ne')
    have hcoef_lim : Tendsto (fun p : ℝ ↦
        (dV.real Set.univ) ^ (-(1 : ℝ) / p) * C₁ ^ ((n : ℝ) / p) *
          D₁ ^ ((p - (n : ℝ)) / p)) atTop (𝓝 D₁) := by
      have h2 : Tendsto (fun p : ℝ ↦ C₁ ^ ((n : ℝ) / p)) atTop (𝓝 1) := by
        simpa only [id_eq, Real.rpow_zero] using tendsto_const_nhds.rpow
          (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ))) (Or.inl hC₁_pos.ne')
      have h3 : Tendsto (fun p : ℝ ↦ D₁ ^ ((p - (n : ℝ)) / p)) atTop (𝓝 D₁) := by
        have hexp : Tendsto (fun p : ℝ ↦ (p - (n : ℝ)) / p) atTop (𝓝 1) := by
          refine Tendsto.congr' ?_ (by
            simpa only [id_eq, sub_zero] using tendsto_const_nhds.sub
              ((tendsto_const_nhds (x := (n : ℝ))).div_atTop (tendsto_id (α := ℝ))))
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp; field_simp [hp.ne']
        simpa only [Real.rpow_one] using tendsto_const_nhds.rpow hexp (Or.inl hD₁_pos.ne')
      simpa only [one_mul] using (hV_lim.mul h2).mul h3
    have hlb_lim : Tendsto (fun p : ℝ ↦
        (dV.real Set.univ) ^ (-(1 : ℝ) / p) * (g.edist x₁ x₂).toReal)
        atTop (𝓝 (g.edist x₁ x₂).toReal) := by
      simpa only [one_mul] using hV_lim.mul_const _
    filter_upwards [eventually_gt_atTop (n : ℝ), hcoef_lim.eventually (Iio_mem_nhds hD₁_lt),
      hlb_lim.eventually (Ioi_mem_nhds (sub_lt_self (g.edist x₁ x₂).toReal hε))]
      with p hp hcoef hlb
    have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
    have hp0 : 0 < p := zero_lt_one.trans hp1
    set c : ℝ := (dV.real Set.univ) ^ (-(1 : ℝ) / p)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hV_pos _
    let fp : M → ℝ := fun z ↦ c * u z
    obtain ⟨grad, hW, hgrad_le⟩ := RiemannianManifold.hasWeakMGradientLp_of_lipschitz (I := I)
      (M := WithMetric g) hp1 zero_le_one hu_lip_wm
    have hfp_E : HasWeakGradEnergyLe g p fp := by
      rw [hasWeakGradEnergyLe_iff]
      refine ⟨continuous_const.mul hu_cont, c • grad, hW.smul c, ?_⟩
      have hfn : (fun z : WithMetric g ↦ ‖(c • grad) z‖ ^ p) =
          fun z ↦ c ^ p * ‖grad z‖ ^ p := funext fun z ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
          Real.mul_rpow hc_pos.le (norm_nonneg _)]
      rw [hfn, integral_const_mul]
      have hint_le : ∫ z : WithMetric g, ‖grad z‖ ^ p ∂dV ≤ dV.real Set.univ := by
        calc ∫ z : WithMetric g, ‖grad z‖ ^ p ∂dV ≤ ∫ _z : WithMetric g, (1 : ℝ) ∂dV :=
              integral_mono_ae (hW.integrable_norm_rpow hp0) (integrable_const 1)
                (hgrad_le.mono fun z hz ↦ by
                  simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg _) hz hp0.le)
          _ = dV.real Set.univ := by simp
      have hcp : c ^ p * dV.real Set.univ = 1 := by
        dsimp only [c]
        rw [← Real.rpow_mul hV_pos.le, neg_div, neg_mul, one_div_mul_cancel hp0.ne',
          Real.rpow_neg_one, inv_mul_cancel₀ hV_pos.ne']
      exact (mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hc_pos.le p)).trans_eq hcp
    have hfp_H : holderSeminorm g₀ p fp ≤ ENNReal.ofReal D := by
      rw [holderSeminorm_le_ofReal_iff g₀ hn hp hD_pos.le fp]
      intro a b
      have hα0 : 0 < (p - (n : ℝ)) / p := div_pos (sub_pos.mpr hp) hp0
      by_cases hd0 : (g.edist a b).toReal = 0
      · have h0 : |u a - u b| = 0 := le_antisymm (hd0 ▸ hu_lip a b) (abs_nonneg _)
        have : |fp a - fp b| = 0 := by
          dsimp only [fp]; rw [← mul_sub, abs_mul, h0, mul_zero]
        rw [this]; positivity
      · have hd_pos : 0 < (g.edist a b).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hd0)
        have hd_le_C : (g.edist a b).toReal ≤ C₁ :=
          (hCg a b (g.edist_lt_top_iff_mem_connectedComponent.mpr
            (by rw [PreconnectedSpace.connectedComponent_eq_univ a]; trivial))).trans
            (le_max_left Cg 1)
        calc |fp a - fp b|
            = c * |u a - u b| := by dsimp only [fp]; rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
          _ ≤ c * (g.edist a b).toReal := mul_le_mul_of_nonneg_left (hu_lip a b) hc_pos.le
          _ = c * ((g.edist a b).toReal ^ ((n : ℝ) / p) *
                (g.edist a b).toReal ^ ((p - (n : ℝ)) / p)) := by
              rw [← Real.rpow_add hd_pos, show (n : ℝ) / p + (p - (n : ℝ)) / p = 1 by
                field_simp [hp0.ne']; ring, Real.rpow_one]
          _ ≤ c * (C₁ ^ ((n : ℝ) / p) * (D₁ * (g₀.edist a b).toReal) ^ ((p - (n : ℝ)) / p)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul
                (Real.rpow_le_rpow hd_pos.le hd_le_C (by positivity))
                (Real.rpow_le_rpow hd_pos.le (hle₁ a b) hα0.le)
                (Real.rpow_nonneg hd_pos.le _) (Real.rpow_nonneg hC₁_pos.le _)) hc_pos.le
          _ = (c * C₁ ^ ((n : ℝ) / p) * D₁ ^ ((p - (n : ℝ)) / p)) *
                (g₀.edist a b).toReal ^ ((p - (n : ℝ)) / p) := by
              rw [Real.mul_rpow hD₁_pos.le ENNReal.toReal_nonneg]; ring
          _ ≤ D * (g₀.edist a b).toReal ^ ((p - (n : ℝ)) / p) :=
              mul_le_mul_of_nonneg_right (le_of_lt hcoef)
                (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    have hfp_val : |fp x₁ - fp x₂| = c * (g.edist x₁ x₂).toReal := by
      dsimp only [fp, u]
      rw [g.edist_self, ENNReal.toReal_zero, mul_zero, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg hc_pos.le ENNReal.toReal_nonneg)]
    have hge := abs_sub_le_modifiedDpDist g g₀ hn hp hD_pos.le
      ((isAdmissibleModifiedDp_iff ..).mpr ⟨hfp_E, hfp_H⟩) x₁ x₂
    rw [hfp_val] at hge
    exact lt_of_lt_of_le hlb hge
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp (hupper.and hlower)
  refine ⟨P, fun p hp ↦ ?_⟩
  obtain ⟨hu, hl⟩ := hP p hp
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Uniform convergence as `p → ∞`**: when `d_g ≤ D₀ d_{g₀}` (`0 ≤ D₀`) and `D₀ + 2 ≤ D`,
`d^D_{p, g, g₀}` converges uniformly to `d_g` on `M × M` as `p → ∞`. -/
theorem tendstoUniformly_modifiedDpDist_atTop_edist
    [CompactSpace M] [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {D₀ D : ℝ} (hn : 0 < Module.finrank ℝ E) (hD₀ : 0 ≤ D₀)
    (hle : ∀ x y : M, (g.edist x y).toReal ≤ D₀ * (g₀.edist x y).toReal)
    (hD : D₀ + 2 ≤ D) :
    TendstoUniformly (fun (p : ℝ) (q : M × M) ↦ modifiedDpDist g g₀ p D q.1 q.2)
      (fun q : M × M ↦ (g.edist q.1 q.2).toReal) atTop := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  set n := Module.finrank ℝ E
  set p₀ : ℝ := (n : ℝ) + 1
  have hp₀_gt_n : (n : ℝ) < p₀ := by dsimp only [p₀]; linarith
  have hp₀_pos : 0 < p₀ := lt_of_le_of_lt (Nat.cast_nonneg n) hp₀_gt_n
  set α₀ : ℝ := (p₀ - (n : ℝ)) / p₀
  have hα₀_pos : 0 < α₀ := div_pos (sub_pos.mpr hp₀_gt_n) hp₀_pos
  have hD_pos : 0 < D := by linarith
  have hcont_d₀ := continuous_toReal_edist g₀
  refine tendstoUniformly_of_pointwise_of_local_equicont (continuous_toReal_edist g)
    (fun q ↦ tendsto_modifiedDpDist_atTop_edist g g₀ hn hD₀ hle hD q.1 q.2) fun ε hε q₀ ↦ ?_
  have h1 : Tendsto (fun q : M × M ↦ (g₀.edist q.1 q₀.1).toReal) (𝓝 q₀) (𝓝 0) := by
    have hc := (hcont_d₀.comp (continuous_fst.prodMk (continuous_const (y := q₀.1)))).continuousAt
      (x := q₀) |>.tendsto
    simpa only [Function.comp_def, g₀.edist_self, ENNReal.toReal_zero] using hc
  have h2 : Tendsto (fun q : M × M ↦ (g₀.edist q.2 q₀.2).toReal) (𝓝 q₀) (𝓝 0) := by
    have hc := (hcont_d₀.comp (continuous_snd.prodMk (continuous_const (y := q₀.2)))).continuousAt
      (x := q₀) |>.tendsto
    simpa only [Function.comp_def, g₀.edist_self, ENNReal.toReal_zero] using hc
  have h3 : Tendsto (fun q : M × M ↦
      D * (g₀.edist q.1 q₀.1).toReal ^ α₀ + D * (g₀.edist q.2 q₀.2).toReal ^ α₀) (𝓝 q₀) (𝓝 0) := by
    have ha : Tendsto (fun q : M × M ↦ D * (g₀.edist q.1 q₀.1).toReal ^ α₀) (𝓝 q₀) (𝓝 0) := by
      simpa only [Real.zero_rpow hα₀_pos.ne', mul_zero] using
        (h1.rpow_const (Or.inr hα₀_pos.le)).const_mul D
    have hb : Tendsto (fun q : M × M ↦ D * (g₀.edist q.2 q₀.2).toReal ^ α₀) (𝓝 q₀) (𝓝 0) := by
      simpa only [Real.zero_rpow hα₀_pos.ne', mul_zero] using
        (h2.rpow_const (Or.inr hα₀_pos.le)).const_mul D
    simpa only [add_zero] using ha.add hb
  obtain ⟨U, hU_sub, hU_open, hq₀_U⟩ := mem_nhds_iff.mp
    ((h1.eventually (gt_mem_nhds zero_lt_one)).and
      ((h2.eventually (gt_mem_nhds zero_lt_one)).and (h3.eventually (gt_mem_nhds hε))))
  refine ⟨U, hU_open, hq₀_U, ?_⟩
  filter_upwards [eventually_ge_atTop p₀] with p hp q hq
  obtain ⟨hd1, hd2, hsum⟩ := hU_sub hq
  have hp_gt_n : (n : ℝ) < p := hp₀_gt_n.trans_le hp
  have hp_pos : 0 < p := hp₀_pos.trans_le hp
  have hα_ge : α₀ ≤ (p - (n : ℝ)) / p := by
    dsimp only [α₀]
    rw [show (p₀ - (n : ℝ)) / p₀ = 1 - (n : ℝ) / p₀ by field_simp [hp₀_pos.ne'],
      show (p - (n : ℝ)) / p = 1 - (n : ℝ) / p by field_simp [hp_pos.ne']]
    linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg n) hp₀_pos hp]
  have hb1 : modifiedDpDist g g₀ p D q.1 q₀.1 ≤ D * (g₀.edist q.1 q₀.1).toReal ^ α₀ :=
    (modifiedDpDist_le_holder g g₀ hn hp_gt_n hD_pos.le q.1 q₀.1).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' ENNReal.toReal_nonneg hd1.le hα₀_pos.le hα_ge) hD_pos.le)
  have hb2 : modifiedDpDist g g₀ p D q.2 q₀.2 ≤ D * (g₀.edist q.2 q₀.2).toReal ^ α₀ :=
    (modifiedDpDist_le_holder g g₀ hn hp_gt_n hD_pos.le q.2 q₀.2).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' ENNReal.toReal_nonneg hd2.le hα₀_pos.le hα_ge) hD_pos.le)
  exact ((abs_modifiedDpDist_sub_le g g₀ hn hp_gt_n hD_pos.le q.1 q.2 q₀.1 q₀.2).trans
    (add_le_add hb1 hb2)).trans_lt hsum

end Lemma22

/-! ### Lemma 2.4: Scaling Law -/

section Lemma23

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k k₀ : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [LindelofSpace M]

/-- **Simultaneous scaling law**: if `g_λ = λ² g` and `g_{0,λ} = λ² g₀` (`λ > 0`, `p > 0`), then
`d^D_{p, g_λ, g_{0,λ}}(x₁, x₂) = λ^{(p - n) / p} d^D_{p, g, g₀}(x₁, x₂)` for all `x₁, x₂ ∈ M`. -/
theorem modifiedDpDist_scaling
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p D lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) (x₁ x₂ : M) :
    modifiedDpDist
        (g.rescale (fun _ ↦ lam ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hlam))
        (g₀.rescale (fun _ ↦ lam ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hlam))
        p D x₁ x₂ =
      lam ^ ((p - (Module.finrank ℝ E : ℝ)) / p) * modifiedDpDist g g₀ p D x₁ x₂ :=
  modifiedDpDist_rescale_const_sq g g₀ hp hlam x₁ x₂

end Lemma23

/-! ### Lemma 2.5: Stability under Smooth (`frameTopology`) Convergence -/

section Lemma24

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I k M]
  [ContMDiffVectorBundle k E (TangentSpace I : M → Type _) I]

omit [IsManifold I k M] [ContMDiffVectorBundle k E (TangentSpace I : M → Type _) I] in
/-- Helper for energy transfer between two quadratically comparable metrics on a `C^1` function. -/
private lemma integral_cotangentNorm_le_of_inner_bounds
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g₁ g₂ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hlo : ∀ x v, a * g₁.inner x v v ≤ g₂.inner x v v)
    (hup : ∀ x v, g₂.inner x v v ≤ b * g₁.inner x v v)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    ∫ z, (g₂.cotangentNorm z (mvfderiv I f z)) ^ p ∂g₂.volume ≤
      (b ^ ((Module.finrank ℝ E : ℝ) / 2) * a ^ (-p / 2)) *
        ∫ z, (g₁.cotangentNorm z (mvfderiv I f z)) ^ p ∂g₁.volume := by
  rw [g₁.integral_volume_eq_integral_volumeRatio_smul g₂]
  have hint_l : Integrable (fun z ↦ g₁.volumeRatio g₂ z *
      (g₂.cotangentNorm z (mvfderiv I f z)) ^ p) g₁.volume :=
    ((g₁.continuous_volumeRatio g₂).mul
      ((g₂.continuous_cotangentNorm_mvfderiv hf).rpow_const fun _ ↦ Or.inr hp.le))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_r : Integrable (fun z ↦ (g₁.cotangentNorm z (mvfderiv I f z)) ^ p) g₁.volume :=
    ((g₁.continuous_cotangentNorm_mvfderiv hf).rpow_const fun _ ↦ Or.inr hp.le)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  refine integral_mono hint_l (hint_r.const_mul _) fun z ↦ ?_
  have hvr := g₁.volumeRatio_le_rpow_of_forall_inner_le hb hup z
  have hcn := cotangentNorm_le_of_forall_inner_le ha hlo z (mvfderiv I f z)
  have hpow : (g₂.cotangentNorm z (mvfderiv I f z)) ^ p ≤
      a ^ (-p / 2) * (g₁.cotangentNorm z (mvfderiv I f z)) ^ p := by
    have h1 := Real.rpow_le_rpow (g₂.cotangentNorm_nonneg z _) hcn hp.le
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (g₁.cotangentNorm_nonneg z _),
      ← Real.rpow_mul ha.le, show -(1 / 2 : ℝ) * p = -p / 2 by ring] at h1
    exact h1
  calc g₁.volumeRatio g₂ z * (g₂.cotangentNorm z (mvfderiv I f z)) ^ p
      ≤ b ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (a ^ (-p / 2) * (g₁.cotangentNorm z (mvfderiv I f z)) ^ p) :=
        mul_le_mul hvr hpow (Real.rpow_nonneg (g₂.cotangentNorm_nonneg z _) p)
          (Real.rpow_nonneg hb.le _)
    _ = _ := by ring

/-- **Stability under `frameTopology` convergence (`lem:Smoothd_p`)**: on a compact, connected,
boundaryless `T₃` manifold `M`, if `gSeq → g_∞` and `hSeq → h_∞` in `frameTopology`, then
`d^D_{p, g_i, h_i} → d^D_{p, g_∞, h_∞}` uniformly on `M × M` (`0 < dim M < p`, `0 < D`). -/
theorem tendstoUniformly_modifiedDpDist_of_tendsto_frameTopology
    [CompactSpace M] [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    {ι : Type*}
    (e : ι → Trivialization (symmetricBilinearMaps ℝ E ℝ)
      (Bundle.TotalSpace.proj (F := symmetricBilinearMaps ℝ E ℝ)
        (E := fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    (hcover : ∀ x : M, ∃ i, x ∈ U i)
    {gSeq hSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    {g_inf h_inf : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    (hg : @Tendsto _ _ gSeq atTop
      (@nhds _ (ContMDiffRiemannianMetric.frameTopology I k e U hU) g_inf))
    (hh : @Tendsto _ _ hSeq atTop
      (@nhds _ (ContMDiffRiemannianMetric.frameTopology I k e U hU) h_inf))
    {p D : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 < D) :
    TendstoUniformly
      (fun i (q : M × M) ↦ modifiedDpDist (gSeq i) (hSeq i) p D q.1 q.2)
      (fun q : M × M ↦ modifiedDpDist g_inf h_inf p D q.1 q.2) atTop := by
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  set n := Module.finrank ℝ E
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  set α : ℝ := (p - (n : ℝ)) / p
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) hp0
  -- Step 1: Pointwise convergence for every `(x, y) : M × M`.
  have hpt : ∀ q : M × M, Tendsto (fun i ↦ modifiedDpDist (gSeq i) (hSeq i) p D q.1 q.2)
      atTop (𝓝 (modifiedDpDist g_inf h_inf p D q.1 q.2)) := by
    rintro ⟨x, y⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Substep 1a: Lower bound (`liminf ≥ d^D_{p, g_∞, h_∞}(x, y)`).
    have hlow : ∀ᶠ i in atTop,
        modifiedDpDist g_inf h_inf p D x y - ε < modifiedDpDist (gSeq i) (hSeq i) p D x y := by
      have hlt : modifiedDpDist g_inf h_inf p D x y - ε / 2 <
          sSup {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
            (∫ z, (g_inf.cotangentNorm z (mvfderiv I f z)) ^ p ∂g_inf.volume) ≤ 1 ∧
            holderSeminorm h_inf p f ≤ ENNReal.ofReal D ∧ r = |f x - f y|} := by
        rw [← modifiedDpDist_eq_sSup_contMDiff_one g_inf h_inf hn hp hD x y]; linarith
      have hne : {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
          (∫ z, (g_inf.cotangentNorm z (mvfderiv I f z)) ^ p ∂g_inf.volume) ≤ 1 ∧
          holderSeminorm h_inf p f ≤ ENNReal.ofReal D ∧ r = |f x - f y|}.Nonempty := by
        refine ⟨0, fun _ ↦ 0, contMDiff_const, ?_, by simp, by simp⟩
        have hz : ∀ z : M,
            (g_inf.cotangentNorm z (mvfderiv I (fun _ : M ↦ (0 : ℝ)) z)) ^ p = 0 := fun z ↦ by
          have h0 : mvfderiv I (fun _ : M ↦ (0 : ℝ)) z = 0 := by
            ext v; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
          rw [h0, g_inf.cotangentNorm_zero, Real.zero_rpow hp0.ne']
        simp_rw [hz, integral_zero]; exact zero_le_one
      obtain ⟨r, ⟨f, hf_c1, hf_E, hf_H, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hne hlt
      let Cfun : ℝ → ℝ := fun δ ↦
        min ((1 - δ) ^ ((1 : ℝ) / 2) * (1 + δ) ^ (-(n : ℝ) / (2 * p))) ((1 - δ) ^ (α / 2))
      have hC_lim : Tendsto Cfun (𝓝 0) (𝓝 1) := by
        have h1 : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ ((1 : ℝ) / 2)) 0 :=
          (continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
        have h2 : ContinuousAt (fun δ : ℝ ↦ (1 + δ) ^ (-(n : ℝ) / (2 * p))) 0 :=
          (continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
        have h3 : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ (α / 2)) 0 :=
          (continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
        have hc : Tendsto Cfun (𝓝 0) (𝓝 (Cfun 0)) := ((h1.mul h2).min h3)
        simpa only [Cfun, sub_zero, add_zero, Real.one_rpow, mul_one, min_self] using hc
      have hprod_lim : Tendsto (fun δ ↦ Cfun δ * |f x - f y|) (𝓝 0) (𝓝 |f x - f y|) := by
        simpa only [one_mul] using hC_lim.mul_const _
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff_ball.mp
        (hprod_lim.eventually (Ioi_mem_nhds
          (show modifiedDpDist g_inf h_inf p D x y - ε < |f x - f y| by linarith)))
      set δ : ℝ := min (1 / 2) (r₀ / 2)
      have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hr₀_pos)
      have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hδ_val : modifiedDpDist g_inf h_inf p D x y - ε < Cfun δ * |f x - f y| :=
        hr₀ δ (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ0]
                  exact (min_le_right _ _).trans_lt (half_lt_self hr₀_pos))
      have hCδ_pos : 0 < Cfun δ :=
        lt_min (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_pos_of_pos (by linarith) _)) (Real.rpow_pos_of_pos (by linarith) _)
      filter_upwards
        [ContMDiffRiemannianMetric.eventually_inner_le_of_tendsto_frameTopology
          e U hU hcover hg hδ0,
         ContMDiffRiemannianMetric.eventually_edist_le_of_tendsto_frameTopology
          e U hU hcover hh hδ0 hδ1] with i hgi hhi
      let fi : M → ℝ := fun z ↦ Cfun δ * f z
      have hfi_c1 : ContMDiff I 𝓘(ℝ) 1 fi := contMDiff_const.mul hf_c1
      have hfi_E : ∫ z, ((gSeq i).cotangentNorm z (mvfderiv I fi z)) ^ p ∂(gSeq i).volume ≤ 1 := by
        have hmv : ∀ z, mvfderiv I fi z = Cfun δ • mvfderiv I f z := fun z ↦
          ((hf_c1.mdifferentiable one_ne_zero z).hasMFDerivAt.const_smul (Cfun δ)).mfderiv
        simp_rw [hmv, (gSeq i).cotangentNorm_smul, abs_of_pos hCδ_pos,
          Real.mul_rpow hCδ_pos.le ((gSeq i).cotangentNorm_nonneg _ _), integral_const_mul]
        have htr := integral_cotangentNorm_le_of_inner_bounds (by linarith) (by linarith) hp0
          (fun z v ↦ (hgi z v).1) (fun z v ↦ (hgi z v).2) hf_c1
        have hcoef_le : (Cfun δ) ^ p * ((1 + δ) ^ ((n : ℝ) / 2) * (1 - δ) ^ (-p / 2)) ≤ 1 := by
          have hC1 : (Cfun δ) ^ p ≤ (1 - δ) ^ (p / 2) * (1 + δ) ^ (-(n : ℝ) / 2) := by
            have h := Real.rpow_le_rpow hCδ_pos.le (min_le_left _ _) hp0.le
            rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _),
              ← Real.rpow_mul (by linarith : 0 ≤ 1 - δ), ← Real.rpow_mul (by linarith : 0 ≤ 1 + δ),
              show (1 : ℝ) / 2 * p = p / 2 by ring,
              show -(n : ℝ) / (2 * p) * p = -(n : ℝ) / 2 by field_simp [hp0.ne']] at h
            exact h
          calc (Cfun δ) ^ p * ((1 + δ) ^ ((n : ℝ) / 2) * (1 - δ) ^ (-p / 2))
              ≤ ((1 - δ) ^ (p / 2) * (1 + δ) ^ (-(n : ℝ) / 2)) *
                  ((1 + δ) ^ ((n : ℝ) / 2) * (1 - δ) ^ (-p / 2)) :=
                mul_le_mul_of_nonneg_right hC1 (by positivity)
            _ = ((1 - δ) ^ (p / 2) * (1 - δ) ^ (-p / 2)) *
                  ((1 + δ) ^ (-(n : ℝ) / 2) * (1 + δ) ^ ((n : ℝ) / 2)) := by ring
            _ = 1 := by
                rw [← Real.rpow_add (by linarith : 0 < 1 - δ),
                  ← Real.rpow_add (by linarith : 0 < 1 + δ),
                  show p / 2 + -p / 2 = 0 by ring, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring,
                  Real.rpow_zero, Real.rpow_zero, one_mul]
        calc (Cfun δ) ^ p * ∫ z, ((gSeq i).cotangentNorm z (mvfderiv I f z)) ^ p ∂(gSeq i).volume
            ≤ (Cfun δ) ^ p * (((1 + δ) ^ ((n : ℝ) / 2) * (1 - δ) ^ (-p / 2)) *
                ∫ z, (g_inf.cotangentNorm z (mvfderiv I f z)) ^ p ∂g_inf.volume) :=
              mul_le_mul_of_nonneg_left htr (Real.rpow_nonneg hCδ_pos.le p)
          _ = ((Cfun δ) ^ p * ((1 + δ) ^ ((n : ℝ) / 2) * (1 - δ) ^ (-p / 2))) *
                ∫ z, (g_inf.cotangentNorm z (mvfderiv I f z)) ^ p ∂g_inf.volume := by ring
          _ ≤ 1 * 1 := mul_le_mul hcoef_le hf_E
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (g_inf.cotangentNorm_nonneg _ _) p)
                zero_le_one
          _ = 1 := one_mul 1
      have hfi_H : holderSeminorm (hSeq i) p fi ≤ ENNReal.ofReal D := by
        rw [holderSeminorm_le_ofReal_iff (hSeq i) hn hp hD.le fi]
        intro a b
        have hf_ab := (holderSeminorm_le_ofReal_iff h_inf hn hp hD.le f).mp hf_H a b
        have hed : Real.sqrt (1 - δ) * (h_inf.edist a b).toReal ≤ ((hSeq i).edist a b).toReal := by
          have h1 := ENNReal.toReal_mono (edist_ne_top_of_connected (hSeq i) a b) (hhi a b).1
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h1
        have hsqrt_rpow : (Real.sqrt (1 - δ)) ^ α = (1 - δ) ^ (α / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : 0 ≤ 1 - δ)]; ring_nf
        calc |fi a - fi b|
            = Cfun δ * |f a - f b| := by rw [← mul_sub, abs_mul, abs_of_pos hCδ_pos]
          _ ≤ (1 - δ) ^ (α / 2) * (D * (h_inf.edist a b).toReal ^ α) :=
              mul_le_mul (min_le_right _ _) hf_ab (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
          _ = D * (Real.sqrt (1 - δ) * (h_inf.edist a b).toReal) ^ α := by
              rw [Real.mul_rpow (Real.sqrt_nonneg _) ENNReal.toReal_nonneg, hsqrt_rpow]; ring
          _ ≤ D * ((hSeq i).edist a b).toReal ^ α :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
                  hed hα_pos.le) hD.le
      have hval : |fi x - fi y| = Cfun δ * |f x - f y| := by
        dsimp only [fi]; rw [← mul_sub, abs_mul, abs_of_pos hCδ_pos]
      have hge := abs_sub_le_modifiedDpDist (gSeq i) (hSeq i) hn hp hD.le
        ((isAdmissibleModifiedDp_iff ..).mpr
          ⟨hasWeakGradEnergyLe_of_contMDiff_one (gSeq i) hp0 hfi_c1 hfi_E, hfi_H⟩) x y
      rw [hval] at hge; exact hδ_val.trans_le hge
    -- Substep 1b: Upper bound (`limsup ≤ d^D_{p, g_∞, h_∞}(x, y)`).
    have hup : ∀ᶠ i in atTop,
        modifiedDpDist (gSeq i) (hSeq i) p D x y < modifiedDpDist g_inf h_inf p D x y + ε := by
      by_contra hnot
      have hfreq : ∃ᶠ i in atTop,
          modifiedDpDist g_inf h_inf p D x y + ε ≤ modifiedDpDist (gSeq i) (hSeq i) p D x y := by
        rw [Filter.frequently_iff]; intro W hW; by_contra hall; push Not at hall
        exact hnot (Filter.mem_of_superset hW fun i hi ↦ hall i hi)
      have hex_idx : ∀ j : ℕ, ∃ N : ℕ, ∀ i ≥ N,
            (∀ z v, (1 - 1 / ((j : ℝ) + 2)) * g_inf.inner z v v ≤ (gSeq i).inner z v v ∧
              (gSeq i).inner z v v ≤ (1 + 1 / ((j : ℝ) + 2)) * g_inf.inner z v v) ∧
            (∀ a b, ENNReal.ofReal (Real.sqrt (1 - 1 / ((j : ℝ) + 2))) * h_inf.edist a b ≤
                (hSeq i).edist a b ∧
              (hSeq i).edist a b ≤
                ENNReal.ofReal (Real.sqrt (1 + 1 / ((j : ℝ) + 2))) * h_inf.edist a b) := fun j ↦ by
        have hδ0 : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
        have hδ1 : (1 : ℝ) / ((j : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        exact Filter.eventually_atTop.mp
          ((ContMDiffRiemannianMetric.eventually_inner_le_of_tendsto_frameTopology
            e U hU hcover hg hδ0).and
           (ContMDiffRiemannianMetric.eventually_edist_le_of_tendsto_frameTopology
            e U hU hcover hh hδ0 hδ1))
      choose Nseq hNseq using hex_idx
      choose σ hσ_ge hσ_dist using
        fun j : ℕ ↦ (Filter.frequently_atTop.mp hfreq) (max (Nseq j) j)
      have hσ_g : ∀ (j : ℕ) z v,
          (1 - 1 / ((j : ℝ) + 2)) * g_inf.inner z v v ≤ (gSeq (σ j)).inner z v v ∧
          (gSeq (σ j)).inner z v v ≤ (1 + 1 / ((j : ℝ) + 2)) * g_inf.inner z v v :=
        fun j ↦ (hNseq j (σ j) ((le_max_left _ _).trans (hσ_ge j))).1
      have hσ_h : ∀ (j : ℕ) a b,
          ENNReal.ofReal (Real.sqrt (1 - 1 / ((j : ℝ) + 2))) * h_inf.edist a b ≤
            (hSeq (σ j)).edist a b ∧
          (hSeq (σ j)).edist a b ≤
            ENNReal.ofReal (Real.sqrt (1 + 1 / ((j : ℝ) + 2))) * h_inf.edist a b :=
        fun j ↦ (hNseq j (σ j) ((le_max_left _ _).trans (hσ_ge j))).2
      have hex_u : ∀ j : ℕ, ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) 1 u ∧ u x = 0 ∧
          (∫ z, ((gSeq (σ j)).cotangentNorm z (mvfderiv I u z)) ^ p ∂(gSeq (σ j)).volume) ≤ 1 ∧
          holderSeminorm (hSeq (σ j)) p u ≤ ENNReal.ofReal D ∧
          modifiedDpDist g_inf h_inf p D x y + ε / 2 < |u x - u y| := fun j ↦ by
        have hlt : modifiedDpDist g_inf h_inf p D x y + ε / 2 <
            modifiedDpDist (gSeq (σ j)) (hSeq (σ j)) p D x y := by linarith [hσ_dist j]
        rw [modifiedDpDist_eq_sSup_contMDiff_one (gSeq (σ j)) (hSeq (σ j)) hn hp hD x y] at hlt
        have hne : {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
            (∫ z, ((gSeq (σ j)).cotangentNorm z (mvfderiv I f z)) ^ p ∂(gSeq (σ j)).volume) ≤ 1 ∧
            holderSeminorm (hSeq (σ j)) p f ≤ ENNReal.ofReal D ∧ r = |f x - f y|}.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hlt
          linarith [modifiedDpDist_nonneg g_inf h_inf p D x y]
        obtain ⟨r, ⟨f, hf_c1, hf_E, hf_H, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hne hlt
        let u : M → ℝ := fun z ↦ f z - f x
        have hmv : ∀ z, mvfderiv I u z = mvfderiv I f z := fun z ↦ by
          ext v
          rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
          have h1 := (hf_c1.mdifferentiable one_ne_zero z).hasMFDerivAt.sub
            (hasMFDerivAt_const (f x) z)
          change mfderiv I 𝓘(ℝ) (f - fun _ ↦ f x) z v = mfderiv I 𝓘(ℝ) f z v
          rw [h1.mfderiv]; exact sub_zero _
        refine ⟨u, hf_c1.sub contMDiff_const, sub_self _, by simpa only [hmv] using hf_E, ?_,
          by simpa only [u, sub_sub_sub_cancel_right] using hr_gt⟩
        rw [holderSeminorm_def] at hf_H ⊢; simpa only [u, sub_sub_sub_cancel_right] using hf_H
      choose uSeq hu_c1 hu_zero hu_E hu_H hu_gap using hex_u
      have hE_inf : ∀ j : ℕ,
          ∫ z : WithMetric g_inf,
            ‖TauCeti.Manifold.mgradient I (uSeq j ∘ WithMetric.ofWithMetric) z‖ ^ p
              ∂(TauCeti.riemannianVolume I (WithMetric g_inf)) ≤
            (1 - 1 / ((j : ℝ) + 2)) ^ (-(n : ℝ) / 2) *
              (1 + 1 / ((j : ℝ) + 2)) ^ (p / 2) := fun j ↦ by
        set δ : ℝ := 1 / ((j : ℝ) + 2)
        have hδ0 : 0 < δ := by positivity
        have hδ1 : δ < 1 := by dsimp only [δ]; rw [div_lt_one (by positivity)]; linarith
        have hint_eq : ∫ z : WithMetric g_inf,
            ‖TauCeti.Manifold.mgradient I (uSeq j ∘ WithMetric.ofWithMetric) z‖ ^ p
              ∂(TauCeti.riemannianVolume I (WithMetric g_inf)) =
            ∫ z, (g_inf.cotangentNorm z (mvfderiv I (uSeq j) z)) ^ p ∂g_inf.volume := by
          rw [g_inf.integral_volume]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [g_inf.cotangentNorm_mvfderiv_eq_norm_mgradient (uSeq j) z.ofWithMetric,
            WithMetric.toWithMetric_ofWithMetric]
        rw [hint_eq]
        have htr := integral_cotangentNorm_le_of_inner_bounds
          (inv_pos.mpr (by linarith : 0 < 1 + δ)) (inv_pos.mpr (by linarith : 0 < 1 - δ)) hp0
          (fun z v ↦ (inv_mul_le_iff₀ (by linarith)).mpr (hσ_g j z v).2)
          (fun z v ↦ (le_inv_mul_iff₀ (by linarith)).mpr (hσ_g j z v).1) (hu_c1 j)
        have hcoef_eq : (1 - δ)⁻¹ ^ ((n : ℝ) / 2) * (1 + δ)⁻¹ ^ (-p / 2) =
            (1 - δ) ^ (-(n : ℝ) / 2) * (1 + δ) ^ (p / 2) := by
          rw [Real.inv_rpow (by linarith : 0 ≤ 1 - δ), Real.inv_rpow (by linarith : 0 ≤ 1 + δ),
            ← Real.rpow_neg (by linarith : 0 ≤ 1 - δ), ← Real.rpow_neg (by linarith : 0 ≤ 1 + δ)]
          congr 1 <;> congr 1 <;> ring
        rw [hcoef_eq] at htr
        exact htr.trans ((mul_le_mul_of_nonneg_left (hu_E j) (by positivity)).trans_eq (mul_one _))
      have hH_inf : ∀ (j : ℕ) a b, |uSeq j a - uSeq j b| ≤
          D * (1 + 1 / ((j : ℝ) + 2)) ^ (α / 2) * (h_inf.edist a b).toReal ^ α := fun j a b ↦ by
        have h1 := (holderSeminorm_le_ofReal_iff (hSeq (σ j)) hn hp hD.le (uSeq j)).mp
          (hu_H j) a b
        have hed : ((hSeq (σ j)).edist a b).toReal ≤
            Real.sqrt (1 + 1 / ((j : ℝ) + 2)) * (h_inf.edist a b).toReal := by
          have h2 := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top_of_connected h_inf a b))
            (hσ_h j a b).2
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h2
        calc |uSeq j a - uSeq j b|
            ≤ D * (Real.sqrt (1 + 1 / ((j : ℝ) + 2)) * (h_inf.edist a b).toReal) ^ α :=
              h1.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow ENNReal.toReal_nonneg hed hα_pos.le) hD.le)
          _ = D * (1 + 1 / ((j : ℝ) + 2)) ^ (α / 2) * (h_inf.edist a b).toReal ^ α := by
              rw [Real.mul_rpow (Real.sqrt_nonneg _) ENNReal.toReal_nonneg, Real.sqrt_eq_rpow,
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + 1 / ((j : ℝ) + 2))]; ring_nf
      have _ : CompactSpace (WithMetric g_inf) := (WithMetric.homeomorph g_inf).symm.compactSpace
      have _ : ConnectedSpace (WithMetric g_inf) :=
        (WithMetric.homeomorph g_inf).symm.surjective.connectedSpace
          (WithMetric.homeomorph g_inf).symm.continuous
      have _ : T2Space (WithMetric g_inf) := (WithMetric.homeomorph g_inf).symm.t2Space
      let dV := TauCeti.riemannianVolume I (WithMetric g_inf)
      obtain ⟨Ch, _, hCh⟩ := h_inf.exists_toReal_edist_le_of_compactSpace
      set B : ℝ := D * (2 : ℝ) ^ (α / 2) * (max Ch 0) ^ α
      have hu_bd : ∀ j z, |uSeq j z| ≤ B := fun j z ↦ by
        have h1 := hH_inf j z x; rw [hu_zero j, sub_zero] at h1
        have h12 : 1 + 1 / ((j : ℝ) + 2) ≤ 2 := by
          have : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
        have hdz : (h_inf.edist z x).toReal ≤ max Ch 0 :=
          (hCh z x (edist_ne_top_of_connected h_inf z x).lt_top).trans (le_max_left _ _)
        exact h1.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h12 (by positivity)) hD.le)
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hdz hα_pos.le)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity))
      set C_bd : ℝ := max (B ^ p * dV.real Set.univ)
        ((1 / 2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (p / 2))
      have hCg : ∀ j, ∫ z : WithMetric g_inf,
          ‖TauCeti.Manifold.mgradient I (uSeq j ∘ WithMetric.ofWithMetric) z‖ ^ p ∂dV ≤ C_bd := by
        intro j
        have hlo : (1 / 2 : ℝ) ≤ 1 - 1 / ((j : ℝ) + 2) := by
          linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
            (by linarith : (2 : ℝ) ≤ (j : ℝ) + 2)]
        have hhi : 1 + 1 / ((j : ℝ) + 2) ≤ 2 := by
          have : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
        refine (hE_inf j).trans ((mul_le_mul
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          (Real.rpow_le_rpow (by positivity) hhi (by positivity))
          (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _)).trans
          (le_max_right _ _))
      obtain ⟨ψ, u_inf, grad_inf, hψ, hu_inf_cont, hu_inf_W, hu_unif, hlsc⟩ :=
        RiemannianManifold.exists_subseq_tendstoUniformly_of_hasWeakMGradientLp
          (I := I) (M := WithMetric g_inf) hn hp
          (fun j ↦ (hu_c1 j).continuous.comp WithMetric.continuous_ofWithMetric)
          (fun j ↦ TauCeti.Manifold.hasWeakMGradientLp_of_contMDiff (I := I) hp0
            ((hu_c1 j).comp (WithMetric.contMDiff_ofWithMetric (k := 1))))
          (fun j ↦ (integral_abs_rpow_le_const
            ((hu_c1 j).continuous.comp WithMetric.continuous_ofWithMetric) hp0
            (fun z ↦ hu_bd j z.ofWithMetric)).trans (le_max_left _ _)) hCg
      let f_inf : M → ℝ := fun z ↦ u_inf (WithMetric.toWithMetric g_inf z)
      have hf_inf_comp : f_inf ∘ WithMetric.ofWithMetric = u_inf := funext fun z ↦ by simp [f_inf]
      have hinv : Tendsto (fun j ↦ (1 : ℝ) / ((ψ j : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).atTop_add tendsto_const_nhds)
      have hf_inf_E : HasWeakGradEnergyLe g_inf p f_inf := by
        rw [hasWeakGradEnergyLe_iff]
        refine ⟨hu_inf_cont.comp WithMetric.continuous_toWithMetric, grad_inf,
          hf_inf_comp.symm ▸ hu_inf_W, ?_⟩
        have hlim_rhs : Tendsto (fun j ↦ ENNReal.ofReal
            ((1 - 1 / ((ψ j : ℝ) + 2)) ^ (-(n : ℝ) / 2) *
              (1 + 1 / ((ψ j : ℝ) + 2)) ^ (p / 2))) atTop (𝓝 (ENNReal.ofReal 1)) := by
          have h1 : Tendsto (fun j ↦ (1 - 1 / ((ψ j : ℝ) + 2)) ^ (-(n : ℝ) / 2)) atTop (𝓝 1) := by
            have ha : Tendsto (fun j ↦ 1 - (1 : ℝ) / ((ψ j : ℝ) + 2)) atTop (𝓝 1) := by
              simpa only [sub_zero] using tendsto_const_nhds.sub hinv
            simpa only [Real.one_rpow] using ha.rpow tendsto_const_nhds (Or.inl one_ne_zero)
          have h2 : Tendsto (fun j ↦ (1 + 1 / ((ψ j : ℝ) + 2)) ^ (p / 2)) atTop (𝓝 1) := by
            have ha : Tendsto (fun j ↦ 1 + (1 : ℝ) / ((ψ j : ℝ) + 2)) atTop (𝓝 1) := by
              simpa only [add_zero] using tendsto_const_nhds.add hinv
            simpa only [Real.one_rpow] using ha.rpow tendsto_const_nhds (Or.inl one_ne_zero)
          have hmul : Tendsto (fun j ↦ (1 - 1 / ((ψ j : ℝ) + 2)) ^ (-(n : ℝ) / 2) *
              (1 + 1 / ((ψ j : ℝ) + 2)) ^ (p / 2)) atTop (𝓝 1) := by
            simpa only [mul_one] using h1.mul h2
          exact (ENNReal.continuous_ofReal.continuousAt (x := 1)).tendsto.comp hmul
        have hle_enn : ENNReal.ofReal (∫ z : WithMetric g_inf, ‖grad_inf z‖ ^ p ∂dV) ≤
            ENNReal.ofReal 1 :=
          calc ENNReal.ofReal (∫ z : WithMetric g_inf, ‖grad_inf z‖ ^ p ∂dV)
              ≤ liminf (fun j ↦ ENNReal.ofReal
                  (∫ z : WithMetric g_inf,
                    ‖TauCeti.Manifold.mgradient I (uSeq (ψ j) ∘ WithMetric.ofWithMetric) z‖ ^ p
                      ∂dV)) atTop := hlsc
            _ ≤ liminf (fun j ↦ ENNReal.ofReal
                  ((1 - 1 / ((ψ j : ℝ) + 2)) ^ (-(n : ℝ) / 2) *
                    (1 + 1 / ((ψ j : ℝ) + 2)) ^ (p / 2))) atTop :=
                liminf_le_liminf (Filter.Eventually.of_forall fun j ↦
                  ENNReal.ofReal_le_ofReal (hE_inf (ψ j)))
                  (by isBoundedDefault) (by isBoundedDefault)
            _ = ENNReal.ofReal 1 := hlim_rhs.liminf_eq
        exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle_enn
      have hf_inf_H : holderSeminorm h_inf p f_inf ≤ ENNReal.ofReal D := by
        rw [holderSeminorm_le_ofReal_iff h_inf hn hp hD.le f_inf]
        intro a b
        have hlhs : Tendsto (fun j ↦ |uSeq (ψ j) a - uSeq (ψ j) b|) atTop
            (𝓝 |f_inf a - f_inf b|) :=
          ((hu_unif.tendsto_at (WithMetric.toWithMetric g_inf a)).sub
            (hu_unif.tendsto_at (WithMetric.toWithMetric g_inf b))).abs
        have hrhs : Tendsto (fun j ↦
            D * (1 + 1 / ((ψ j : ℝ) + 2)) ^ (α / 2) * (h_inf.edist a b).toReal ^ α) atTop
            (𝓝 (D * (h_inf.edist a b).toReal ^ α)) := by
          have ha : Tendsto (fun j ↦ 1 + (1 : ℝ) / ((ψ j : ℝ) + 2)) atTop (𝓝 1) := by
            simpa only [add_zero] using tendsto_const_nhds.add hinv
          have hpow : Tendsto (fun j ↦ (1 + 1 / ((ψ j : ℝ) + 2)) ^ (α / 2)) atTop (𝓝 1) := by
            simpa only [Real.one_rpow] using ha.rpow tendsto_const_nhds (Or.inl one_ne_zero)
          simpa only [mul_one] using (hpow.const_mul D).mul_const _
        exact le_of_tendsto_of_tendsto' hlhs hrhs fun j ↦ hH_inf (ψ j) a b
      have hle_dp := abs_sub_le_modifiedDpDist g_inf h_inf hn hp hD.le
        ((isAdmissibleModifiedDp_iff ..).mpr ⟨hf_inf_E, hf_inf_H⟩) x y
      have hge_gap : modifiedDpDist g_inf h_inf p D x y + ε / 2 ≤ |f_inf x - f_inf y| :=
        ge_of_tendsto' (((hu_unif.tendsto_at (WithMetric.toWithMetric g_inf x)).sub
          (hu_unif.tendsto_at (WithMetric.toWithMetric g_inf y))).abs) fun j ↦ (hu_gap (ψ j)).le
      linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlow.and hup)
    refine ⟨N, fun i hi ↦ ?_⟩
    obtain ⟨hl, hu⟩ := hN i hi
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  -- Step 2: Upgrade pointwise convergence to uniform convergence via local equicontinuity.
  have hcont_h := continuous_toReal_edist h_inf
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (ContMDiffRiemannianMetric.eventually_edist_le_of_tendsto_frameTopology
      e U hU hcover hh (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1))
  set D' : ℝ := D * (Real.sqrt (3 / 2)) ^ α
  refine tendstoUniformly_of_pointwise_of_local_equicont
    (continuous_modifiedDpDist g_inf h_inf hn hp hD.le) hpt fun ε hε q₀ ↦ ?_
  have h1 : Tendsto (fun q : M × M ↦ D' * (h_inf.edist q.1 q₀.1).toReal ^ α) (𝓝 q₀) (𝓝 0) := by
    have hc := (((hcont_h.comp (continuous_fst.prodMk (continuous_const (y := q₀.1)))).rpow_const
      (p := α) (fun _ ↦ Or.inr hα_pos.le)).const_mul D').continuousAt (x := q₀) |>.tendsto
    simpa only [Function.comp_def, h_inf.edist_self, ENNReal.toReal_zero,
      Real.zero_rpow hα_pos.ne', mul_zero] using hc
  have h2 : Tendsto (fun q : M × M ↦ D' * (h_inf.edist q.2 q₀.2).toReal ^ α) (𝓝 q₀) (𝓝 0) := by
    have hc := (((hcont_h.comp (continuous_snd.prodMk (continuous_const (y := q₀.2)))).rpow_const
      (p := α) (fun _ ↦ Or.inr hα_pos.le)).const_mul D').continuousAt (x := q₀) |>.tendsto
    simpa only [Function.comp_def, h_inf.edist_self, ENNReal.toReal_zero,
      Real.zero_rpow hα_pos.ne', mul_zero] using hc
  have hsum : Tendsto (fun q : M × M ↦
      D' * (h_inf.edist q.1 q₀.1).toReal ^ α + D' * (h_inf.edist q.2 q₀.2).toReal ^ α)
      (𝓝 q₀) (𝓝 0) := by simpa only [add_zero] using h1.add h2
  obtain ⟨W, hW_sub, hW_open, hq₀_W⟩ := mem_nhds_iff.mp (hsum.eventually (gt_mem_nhds hε))
  refine ⟨W, hW_open, hq₀_W, ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with i hi q hq
  have hholder_i : ∀ a b : M,
      modifiedDpDist (gSeq i) (hSeq i) p D a b ≤ D' * (h_inf.edist a b).toReal ^ α := fun a b ↦ by
    have hed : ((hSeq i).edist a b).toReal ≤ Real.sqrt (3 / 2) * (h_inf.edist a b).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top_of_connected h_inf a b))
        (hN₀ i hi a b).2
      rwa [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h1
    calc modifiedDpDist (gSeq i) (hSeq i) p D a b
        ≤ D * ((hSeq i).edist a b).toReal ^ α :=
          modifiedDpDist_le_holder (gSeq i) (hSeq i) hn hp hD.le a b
      _ ≤ D * (Real.sqrt (3 / 2) * (h_inf.edist a b).toReal) ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hed hα_pos.le) hD.le
      _ = D' * (h_inf.edist a b).toReal ^ α := by
          rw [Real.mul_rpow (Real.sqrt_nonneg _) ENNReal.toReal_nonneg, ← mul_assoc]
  exact ((abs_modifiedDpDist_sub_le (gSeq i) (hSeq i) hn hp hD.le q.1 q.2 q₀.1 q₀.2).trans
    (add_le_add (hholder_i q.1 q₀.1) (hholder_i q.2 q₀.2))).trans_lt (hW_sub hq)

end Lemma24

/-! ### Proposition 2.6 (Repaired): Isometry Rigidity Above the Morrey Threshold -/

section Prop21

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k₀ : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Repaired isometry rigidity above the Morrey threshold**: on a smooth, compact, connected,
boundaryless `T₃` manifold `(M, g₀)` (`0 < dim M < p`), for smooth metrics `g, h` on `M` there
exists `D̄ > 0` such that whenever `D ≥ D̄` and `e : M ≃ M` preserves `d^D_{p, ·, g₀}`,
`(M, g)` and `(M, h)` are isometric Riemannian manifolds
(`Nonempty (TauCeti.RiemannianIsometry I I (WithMetric g) (WithMetric h))`). -/
theorem exists_threshold_nonempty_riemannianIsometry_of_modifiedDpDist_equiv
    [CompactSpace M] [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    (g h : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p) :
    ∃ Dbar : ℝ, 0 < Dbar ∧ ∀ {D : ℝ}, Dbar ≤ D → ∀ (e : M ≃ M),
      (∀ x y : M, modifiedDpDist h g₀ p D (e x) (e y) = modifiedDpDist g g₀ p D x y) →
      Nonempty (TauCeti.RiemannianIsometry I I (WithMetric g) (WithMetric h)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨Dg, hDg_pos, hDg⟩ := exists_morrey_threshold_modifiedDpDist_eq_dpDist g g₀ hn hp
  obtain ⟨Dh, _, hDh⟩ := exists_morrey_threshold_modifiedDpDist_eq_dpDist h g₀ hn hp
  refine ⟨max Dg Dh, lt_of_lt_of_le hDg_pos (le_max_left _ _), fun {D} hD e he ↦ ?_⟩
  have hdp : ∀ x y : M, h.dpDist p (e x) (e y) = g.dpDist p x y := fun x y ↦ by
    rw [← hDh ((le_max_right Dg Dh).trans hD) (e x) (e y),
      ← hDg ((le_max_left Dg Dh).trans hD) x y]
    exact he x y
  obtain ⟨Ψ, _⟩ := g.nonempty_riemannianIsometry_of_dpDist_equiv h hn rfl hp e hdp; exact ⟨Ψ⟩

end Prop21

/-! ### Proposition 2.7: Technical Gradient Check (`N^{1,p} ↔ W^{1,p}` & Minimal Upper Gradient) -/

section Prop22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Technical gradient check (`prop: Technical Gradient Check`)**: on a compact, connected,
boundaryless `T₃` Riemannian manifold `(M, g)` (`1 ≤ p`), with intrinsic metric and `dV_g`:
1. Continuous `u : M → ℝ` lies in `N^{1,p}(M, d_g, dV_g)` iff it has a weak `W^{1,p}` gradient.
2. General `u : M → ℝ` has a `dV_g`-a.e. `N^{1,p}` representative iff it has a weak gradient.
3. For continuous `u` with weak `W^{1,p}` gradient `grad`, `‖grad ·‖ₑ` is minimal `p`-weak
   upper gradient of `u ∘ WithMetric.ofWithMetric`. -/
theorem newtonSobolev_iff_weakSobolev_and_minimal_upper_gradient
    [CompactSpace M] [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 1 ≤ p) :
    have _ : RegularSpace (WithMetric g) := (WithMetric.homeomorph g).isInducing.regularSpace
    have _ : T0Space (WithMetric g) := (WithMetric.homeomorph g).isEmbedding.t0Space
    have _ : PreconnectedSpace (WithMetric g) :=
      ⟨by simpa only [Set.image_univ, Homeomorph.range_coe] using
        isPreconnected_univ.image _ (WithMetric.homeomorph g).symm.continuous.continuousOn⟩
    let _ : MetricSpace (WithMetric g) := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g)
    let _ : MeasurableSpace (WithMetric g) := borel (WithMetric g)
    (∀ u : M → ℝ, Continuous u →
      (MeasureTheory.MemNewtonSobolev p (TauCeti.riemannianVolume I (WithMetric g))
          (u ∘ WithMetric.ofWithMetric) ↔
        ∃ grad : (x : WithMetric g) → TangentSpace I x,
          TauCeti.Manifold.HasWeakMGradientLp I p (u ∘ WithMetric.ofWithMetric) grad)) ∧
    (∀ u : M → ℝ,
      ((∃ u' : WithMetric g → ℝ,
          u' =ᵐ[TauCeti.riemannianVolume I (WithMetric g)] (u ∘ WithMetric.ofWithMetric) ∧
          MeasureTheory.MemNewtonSobolev p (TauCeti.riemannianVolume I (WithMetric g)) u') ↔
        ∃ grad : (x : WithMetric g) → TangentSpace I x,
          TauCeti.Manifold.HasWeakMGradientLp I p (u ∘ WithMetric.ofWithMetric) grad)) ∧
    (∀ (u : M → ℝ) (grad : (x : WithMetric g) → TangentSpace I x), Continuous u →
      TauCeti.Manifold.HasWeakMGradientLp I p (u ∘ WithMetric.ofWithMetric) grad →
      MeasureTheory.IsMinimalWeakUpperGradient p (TauCeti.riemannianVolume I (WithMetric g))
        (u ∘ WithMetric.ofWithMetric) (fun x ↦ ‖grad x‖ₑ)) := by
  have _ : CompactSpace (WithMetric g) := (WithMetric.homeomorph g).symm.compactSpace
  have _ : RegularSpace (WithMetric g) := (WithMetric.homeomorph g).isInducing.regularSpace
  have _ : T0Space (WithMetric g) := (WithMetric.homeomorph g).isEmbedding.t0Space
  have _ : PreconnectedSpace (WithMetric g) :=
    ⟨by simpa only [Set.image_univ, Homeomorph.range_coe] using
      isPreconnected_univ.image _ (WithMetric.homeomorph g).symm.continuous.continuousOn⟩
  let _ : MetricSpace (WithMetric g) := TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g)
  let _ : MeasurableSpace (WithMetric g) := borel (WithMetric g)
  have _ : BorelSpace (WithMetric g) := ⟨rfl⟩
  refine ⟨fun u hu ↦ ?_, fun u ↦ ?_, fun u grad hu hW ↦ ?_⟩
  · exact RiemannianManifold.memNewtonSobolev_iff_exists_hasWeakMGradientLp_of_continuous (I := I)
      hp (hu.comp WithMetric.continuous_ofWithMetric)
  · exact RiemannianManifold.exists_ae_eq_memNewtonSobolev_iff_exists_hasWeakMGradientLp (I := I) hp
  · exact RiemannianManifold.isMinimalWeakUpperGradient_of_hasWeakMGradientLp_continuous hp
      (hu.comp WithMetric.continuous_ofWithMetric) hW

end Prop22

end

end Papers.arxiv_2311_13450
