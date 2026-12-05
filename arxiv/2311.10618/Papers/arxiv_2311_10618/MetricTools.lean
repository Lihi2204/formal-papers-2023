module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huajian Jiang, Xiaojun Cui, "Metric
   viscosity solutions and distance-like functions on the Wasserstein space", arXiv:2311.10618,
   https://arxiv.org/abs/2311.10618, DOI: https://doi.org/10.1016/j.difgeo.2026.102387. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2311_10618.Defs

import Mathlib.Order.Zorn
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.Topology.EMetricSpace.Ascoli
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Metric Viscosity Solutions, Distance-Like Functions, and Ascoli–Arzelà Tools

Core metric-space theorems for Huajian Jiang and Xiaojun Cui (`arXiv:2311.10618`), Sections 2–4.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_10618

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section SphereTools

private lemma lip1_sub_le {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ} {s : Set Y}
    (hu : LipschitzOnWith 1 u s) {x y : Y} (hx : x ∈ s) (hy : y ∈ s) : u x - u y ≤ dist x y :=
  (abs_le.1 (by simpa [Real.dist_eq] using hu.dist_le_mul x hx y hy)).2

private lemma bddBelow_sphere_add_dist {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ}
    {s : Set Y} {y₀ : Y} {r : ℝ} (hy₀ : y₀ ∈ s) (hsub : Metric.sphere y₀ r ⊆ s)
    (hulip : LipschitzOnWith 1 u s) :
    BddBelow (Set.range fun y : Metric.sphere y₀ r ↦ u y + dist y.1 y₀) :=
  ⟨u y₀, by rintro _ ⟨y, rfl⟩; linarith [lip1_sub_le hulip hy₀ (hsub y.2), dist_comm y₀ y.1]⟩

private lemma le_iInf_sphere_of_lipschitzOnWith {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ}
    {s : Set Y} {y₀ : Y} {r : ℝ} (hy₀ : y₀ ∈ s) (hsub : Metric.sphere y₀ r ⊆ s)
    (hulip : LipschitzOnWith 1 u s) (hne : (Metric.sphere y₀ r).Nonempty) :
    u y₀ ≤ ⨅ y : Metric.sphere y₀ r, u y + dist y.1 y₀ :=
  have : Nonempty (Metric.sphere y₀ r) := hne.to_subtype
  le_ciInf fun y ↦ by linarith [lip1_sub_le hulip hy₀ (hsub y.2), dist_comm y₀ y.1]

private lemma exists_mem_sphere_lt_of_eq_iInf {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ}
    {y₀ : Y} {r η : ℝ} (hne : (Metric.sphere y₀ r).Nonempty)
    (heq : u y₀ = ⨅ y : Metric.sphere y₀ r, u y + dist y.1 y₀) (hη : 0 < η) :
    ∃ y ∈ Metric.sphere y₀ r, u y + dist y y₀ < u y₀ + η :=
  have : Nonempty (Metric.sphere y₀ r) := hne.to_subtype
  let ⟨y, hy⟩ := exists_lt_of_ciInf_lt
    (by linarith : (⨅ y : Metric.sphere y₀ r, u y + dist y.1 y₀) < u y₀ + η)
  ⟨y.1, y.2, hy⟩

/-- Along a continuous curve on `[a, b]` from `x` to `y`, every `0 ≤ r ≤ dist x y` meets
`Metric.sphere x r`. -/
theorem exists_mem_sphere_of_continuousOn {Y : Type*} [PseudoMetricSpace Y] {γ : ℝ → Y}
    {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) {x y : Y} (ha : γ a = x)
    (hb : γ b = y) {r : ℝ} (hr0 : 0 ≤ r) (hry : r ≤ dist x y) :
    ∃ t ∈ Icc a b, γ t ∈ Metric.sphere x r :=
  let ⟨t, ht, hft⟩ := intermediate_value_Icc hab
    ((continuous_const.dist continuous_id).comp_continuousOn hγ)
    (by rw [ha, hb, dist_self]; exact ⟨hr0, hry⟩ : r ∈ Icc (dist x (γ a)) (dist x (γ b)))
  ⟨t, ht, by simpa [Metric.mem_sphere, dist_comm] using hft⟩

/-- In a length space, `0 ≤ r ≤ dist y z` implies `(Metric.sphere y r).Nonempty`. -/
theorem nonempty_sphere_of_dist_le {Y : Type*} [PseudoMetricSpace Y] [TauCeti.IsLengthSpace Y]
    {y z : Y} {r : ℝ} (hr0 : 0 ≤ r) (hrz : r ≤ dist y z) : (Metric.sphere y r).Nonempty :=
  let ⟨γ, hγ, _⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt (edist_lt_top y z)
  let ⟨t, _, hm⟩ :=
    exists_mem_sphere_of_continuousOn zero_le_one hγ.continuousOn hγ.source hγ.target hr0 hrz
  ⟨γ t, hm⟩

/-- In an unbounded length space, every sphere of nonnegative radius is nonempty. -/
theorem nonempty_sphere_of_not_isBounded {Y : Type*} [PseudoMetricSpace Y]
    [TauCeti.IsLengthSpace Y] (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) (y : Y)
    {r : ℝ} (hr : 0 ≤ r) : (Metric.sphere y r).Nonempty := by
  obtain ⟨z, -, hz⟩ :=
    Set.not_subset.1 fun h ↦ hunb ((Metric.isBounded_iff_subset_closedBall y).2 ⟨r, h⟩)
  rw [Metric.mem_closedBall, not_le, dist_comm] at hz; exact nonempty_sphere_of_dist_le hr hz.le

private lemma exists_mem_sphere_add_dist_lt {Y : Type*} [PseudoMetricSpace Y]
    [TauCeti.IsLengthSpace Y] {u : Y → ℝ} {s : Set Y} {y₀ z : Y} {r ε : ℝ}
    (hulip : LipschitzOnWith 1 u s) (hzs : z ∈ s) (hr0 : 0 ≤ r) (hrz : r ≤ dist y₀ z)
    (hε : 0 < ε) (hball : Metric.ball y₀ (dist y₀ z + ε) ⊆ s) :
    ∃ x ∈ Metric.sphere y₀ r, u x + dist x y₀ < u z + dist y₀ z + ε := by
  obtain ⟨γ, hγ, hlen⟩ :=
    TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal (lt_add_of_pos_right (dist y₀ z) hε)
  obtain ⟨t, ht, ht_sph⟩ :=
    exists_mem_sphere_of_continuousOn zero_le_one hγ.continuousOn hγ.source hγ.target hr0 hrz
  have hγt : γ t ∈ s := hball (Metric.mem_ball.2 <| by
    have hed := eVariationOn.edist_le γ (left_mem_Icc.2 zero_le_one) ht; rw [hγ.source] at hed
    rw [dist_comm, ← ENNReal.ofReal_lt_ofReal_iff (by positivity), ← edist_dist]
    exact hed.trans_lt hlen)
  have h0t := eVariationOn.edist_le γ (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
  have ht1 := eVariationOn.edist_le γ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2)
  rw [hγ.source] at h0t; rw [hγ.target] at ht1
  have hadd := eVariationOn.Icc_add_Icc γ ht.1 ht.2 (mem_univ t); simp only [univ_inter] at hadd
  have hlt := ((add_le_add h0t ht1).trans_eq hadd).trans_lt hlen
  rw [edist_comm, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
  exact ⟨γ t, ht_sph, by linarith [lip1_sub_le hulip hγt hzs]⟩

end SphereTools

section AscoliArzela

/-- Ascoli–Arzelà (sequence form, `Theorem \ref{A-A}`). -/
theorem ascoli_arzela_compact_uniform_seq {Y K : Type*}
    [TopologicalSpace Y] [TopologicalSpace.SeparableSpace Y] [MetricSpace K]
    {f : ℕ → Y → K} (hf_eq : Equicontinuous f)
    (hf_cpt : ∀ y : Y, IsCompact (closure (Set.range fun n ↦ f n y))) :
    ∃ (φ : ℕ → ℕ) (g : Y → K), StrictMono φ ∧ Continuous g ∧
      ∀ C : Set Y, IsCompact C → TendstoUniformlyOn (f ∘ φ) g atTop C := by
  let ω : Y → Y → ℝ≥0∞ := fun s t ↦ ⨆ n : ℕ, edist (f n s) (f n t)
  have hω (t : Y) : Tendsto (ω t) (𝓝 t) (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · filter_upwards with _; exact le_top
    · filter_upwards [hf_eq t _ (Metric.dist_mem_uniformity (ENNReal.toReal_pos hε.ne' htop))]
        with s hs
      exact iSup_le fun n ↦ by
        rw [edist_dist, dist_comm, ← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact (hs n).le)
  obtain ⟨φ, hφ, g, hconv, hω_bd⟩ := TauCeti.tendsto_subseq_of_limsup_edist_le (T := Y) (X := K)
    (l := 𝓝) (fun _ _ _ _ hv hw ↦ le_of_eq (hv.edist hw).liminf_eq.symm) (v := f)
    (K := fun y ↦ closure (Set.range fun k ↦ f k y)) (fun n y ↦ subset_closure ⟨n, rfl⟩)
    (fun y _ hw ↦ let ⟨z, _, ψ, hψ, hz⟩ := (hf_cpt y).tendsto_subseq hw; ⟨z, ψ, hψ, hz⟩)
    (fun s t ↦ limsup_le_of_le (hf := by isBoundedDefault)
      (Eventually.of_forall fun n ↦ le_iSup (fun k ↦ edist (f k s) (f k t)) n)) hω
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun t ↦ by
    rw [ContinuousAt, EMetric.tendsto_nhds]; intro ε hε; obtain ⟨δ, hδ, hδ_lt⟩ := exists_between hε
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hω t)) δ hδ] with s hs
    rw [edist_comm]; exact ((hω_bd t s).trans hs).trans_lt hδ_lt
  have hφ_eq : Equicontinuous (f ∘ φ) := fun y U hU ↦ (hf_eq y U hU).mono fun _ hz n ↦ hz (φ n)
  exact ⟨φ, g, hφ, hcont,
    fun C hC ↦ (hφ_eq.equicontinuousOn C).tendstoUniformlyOn_of_tendsto hC fun y _ ↦ hconv y⟩

/-- Ascoli–Arzelà (family form, `Theorem \ref{A-A}`). -/
theorem ascoli_arzela_compact_uniform {Y K : Type*}
    [TopologicalSpace Y] [TopologicalSpace.SeparableSpace Y] [MetricSpace K]
    {H : Set (Y → K)} (hH_eq : H.Equicontinuous)
    (hH_cpt : ∀ y : Y, IsCompact (closure {g y | g ∈ H})) {f : ℕ → Y → K} (hf : ∀ n, f n ∈ H) :
    ∃ (φ : ℕ → ℕ) (g : Y → K), StrictMono φ ∧ Continuous g ∧
      ∀ C : Set Y, IsCompact C → TendstoUniformlyOn (f ∘ φ) g atTop C :=
  ascoli_arzela_compact_uniform_seq
    (fun y U hU ↦ (hH_eq y U hU).mono fun _ hz n ↦ hz ⟨f n, hf n⟩)
    (fun y ↦ (hH_cpt y).of_isClosed_subset isClosed_closure
      (closure_mono (by rintro _ ⟨n, rfl⟩; exact ⟨f n, hf n, rfl⟩)))

/-- Ascoli–Arzelà in a complete metric codomain via pointwise total boundedness. -/
theorem ascoli_arzela_compact_uniform_of_totallyBounded {Y K : Type*}
    [TopologicalSpace Y] [TopologicalSpace.SeparableSpace Y] [MetricSpace K] [CompleteSpace K]
    {H : Set (Y → K)} (hH_eq : H.Equicontinuous) (hH_tb : ∀ y : Y, TotallyBounded {g y | g ∈ H})
    {f : ℕ → Y → K} (hf : ∀ n, f n ∈ H) :
    ∃ (φ : ℕ → ℕ) (g : Y → K), StrictMono φ ∧ Continuous g ∧
      ∀ C : Set Y, IsCompact C → TendstoUniformlyOn (f ∘ φ) g atTop C :=
  ascoli_arzela_compact_uniform hH_eq (fun y ↦ isCompact_iff_totallyBounded_isComplete.2
    ⟨(hH_tb y).closure, isClosed_closure.isComplete⟩) hf

end AscoliArzela

section SphereMono

/-- Localized monotonicity of the sphere-infimum condition on a ball (`Lemma \ref{SSSSS}`). -/
theorem eq_iInf_sphere_mono_on {Y : Type*} [PseudoMetricSpace Y] [TauCeti.IsLengthSpace Y]
    {u : Y → ℝ} {y₀ : Y} {r r₀ R : ℝ} (hr : 0 < r) (hrr₀ : r < r₀) (hr₀R : r₀ < R)
    (hulip : LipschitzOnWith 1 u (Metric.ball y₀ R)) (hne : (Metric.sphere y₀ r₀).Nonempty)
    (heq : u y₀ = ⨅ y : Metric.sphere y₀ r₀, u y + dist y.1 y₀) :
    u y₀ = ⨅ y : Metric.sphere y₀ r, u y + dist y.1 y₀ := by
  have hy₀ : y₀ ∈ Metric.ball y₀ R := Metric.mem_ball_self (by linarith)
  have hsub : Metric.sphere y₀ r ⊆ Metric.ball y₀ R :=
    fun y hy ↦ Metric.mem_ball.2 (by rw [Metric.mem_sphere.1 hy]; linarith)
  have hne_r : (Metric.sphere y₀ r).Nonempty := nonempty_sphere_of_dist_le hr.le
    (by rw [dist_comm, Metric.mem_sphere.1 hne.some_mem]; exact hrr₀.le)
  refine le_antisymm (le_iInf_sphere_of_lipschitzOnWith hy₀ hsub hulip hne_r) ?_
  by_contra hlt; rw [not_le] at hlt
  set δ : ℝ := (⨅ y : Metric.sphere y₀ r, u y + dist y.1 y₀) - u y₀
  have hbdd := bddBelow_sphere_add_dist hy₀ hsub hulip
  have hε : 0 < min (δ / 2) ((R - r₀) / 2) :=
    lt_min (half_pos (sub_pos.2 hlt)) (half_pos (sub_pos.2 hr₀R))
  have : Nonempty (Metric.sphere y₀ r₀) := hne.to_subtype
  refine not_le_of_gt (by linarith : u y₀ < u y₀ + δ / 2) (heq ▸ le_ciInf fun y ↦ ?_)
  have hyd : dist y₀ y.1 = r₀ := by rw [dist_comm]; exact Metric.mem_sphere.1 y.2
  obtain ⟨x, hx, hlt_x⟩ := exists_mem_sphere_add_dist_lt hulip
    (Metric.mem_ball.2 (by rw [Metric.mem_sphere.1 y.2]; exact hr₀R)) hr.le
    (by rw [hyd]; exact hrr₀.le) hε
    (Metric.ball_subset_ball (by rw [hyd]; linarith [min_le_right (δ / 2) ((R - r₀) / 2)]))
  have : Nonempty (Metric.sphere y₀ r) := hne_r.to_subtype; have hci := ciInf_le hbdd ⟨x, hx⟩
  rw [dist_comm y₀ y.1] at hlt_x; linarith [min_le_left (δ / 2) ((R - r₀) / 2)]

/-- Global monotonicity of the sphere-infimum condition for 1-Lipschitz functions. -/
theorem eq_iInf_sphere_mono_univ {Y : Type*} [PseudoMetricSpace Y] [TauCeti.IsLengthSpace Y]
    {u : Y → ℝ} (hulip : LipschitzWith 1 u) {y₀ : Y} {r r₀ : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hne : (Metric.sphere y₀ r₀).Nonempty)
    (heq : u y₀ = ⨅ y : Metric.sphere y₀ r₀, u y + dist y.1 y₀) :
    u y₀ = ⨅ y : Metric.sphere y₀ r, u y + dist y.1 y₀ :=
  eq_iInf_sphere_mono_on hr hrr₀ (lt_add_one r₀) hulip.lipschitzOnWith hne heq

end SphereMono

section ZornAndDlG

private lemma deltaGe_chain_nat {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) {y : ℕ → Y} (hstep : ∀ k, deltaGe u δ (y k) (y (k + 1))) {m n : ℕ}
    (hmn : m ≤ n) : deltaGe u δ (y m) (y n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact deltaGe_refl u δ (y m) | succ k _ ih => exact deltaGe_trans hδ ih (hstep k)

private lemma cauchySeq_of_deltaGe_chain {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ} {δ : ℝ}
    (hδ : 0 < δ) {y : ℕ → Y} (hstep : ∀ k, deltaGe u δ (y k) (y (k + 1))) {c : ℝ}
    (hlim : Tendsto (u ∘ y) atTop (𝓝 c)) : CauchySeq y := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hanti : Antitone (u ∘ y) := antitone_nat_of_succ_le fun k ↦ by
    have hk := (deltaGe_def u δ (y k) (y (k + 1))).mp (hstep k); change u (y (k + 1)) ≤ u (y k)
    linarith [mul_nonneg hδ.le (dist_nonneg (x := y k) (y := y (k + 1)))]
  have hge (k : ℕ) : c ≤ u (y k) :=
    le_of_tendsto hlim (eventually_atTop.2 ⟨k, fun n (hn : k ≤ n) ↦ hanti hn⟩)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (δ * ε) (mul_pos hδ hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩; wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  have hd := (deltaGe_def u δ (y m) (y n)).mp (deltaGe_chain_nat hδ.le hstep hmn)
  have hm_lt := hN m hm
  rw [Function.comp_apply, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hge m))] at hm_lt
  exact lt_of_mul_lt_mul_left (by linarith [hge n]) hδ.le

private lemma exists_maximal_deltaGe_in_closed {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {u : Y → ℝ} {δ : ℝ} (hδ : 0 < δ) {y₀ : Y} {F : Set Y} (hy₀ : y₀ ∈ F)
    (hF : IsClosed F) (hu_cont : ContinuousOn u F) (P : Y → Prop) (hPy₀ : P y₀)
    (hP_lim : ∀ (x_lim : Y) (x : ℕ → Y), x_lim ∈ F →
      (∀ k, x k ∈ F ∧ P (x k) ∧ deltaGe u δ y₀ (x k)) → (∀ k, deltaGe u δ (x k) (x (k + 1))) →
      Tendsto (u ∘ x) atTop (𝓝 (u x_lim)) → deltaGe u δ y₀ x_lim → P x_lim)
    (hC_bdd : ∀ C : Set Y, C.Nonempty → (∀ z ∈ C, z ∈ F ∧ P z ∧ deltaGe u δ y₀ z) →
      BddBelow (u '' C)) :
    ∃ x_max ∈ F, P x_max ∧ deltaGe u δ y₀ x_max ∧
      ∀ z ∈ F, P z → deltaGe u δ x_max z → z = x_max := by
  let S := {x : Y // x ∈ F ∧ P x ∧ deltaGe u δ y₀ x}
  have : Nonempty S := ⟨⟨y₀, hy₀, hPy₀, deltaGe_refl u δ y₀⟩⟩
  have hchain : ∀ C : Set S, IsChain (fun a b : S ↦ deltaGe u δ a.1 b.1) C → C.Nonempty →
      ∃ ub : S, ∀ a ∈ C, deltaGe u δ a.1 ub.1 := fun C hC_chain hC_ne ↦ by
    let Cv : Set Y := Subtype.val '' C; have hCv_ne : Cv.Nonempty := hC_ne.image _
    have hCv_chain : IsChain (deltaGe u δ) Cv := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab; exact hC_chain ha hb fun h ↦ hab (congrArg _ h)
    have hCv_mem : ∀ z ∈ Cv, z ∈ F ∧ P z ∧ deltaGe u δ y₀ z := by rintro _ ⟨a, _, rfl⟩; exact a.2
    have hbdd := hC_bdd Cv hCv_ne hCv_mem; set α : ℝ := sInf (u '' Cv)
    choose z hzC hz_lt using fun n : ℕ ↦
      let ⟨_, ⟨z, hz, rfl⟩, hzu⟩ := exists_lt_of_csInf_lt (hCv_ne.image u)
        (lt_add_of_pos_right α (one_div_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
      (⟨z, hz, hzu⟩ : ∃ z ∈ Cv, u z < α + 1 / ((n : ℝ) + 1))
    let x : ℕ → Y := Nat.rec (z 0) fun k xk ↦
      @ite _ (deltaGe u δ xk (z (k + 1))) (Classical.propDecidable _) (z (k + 1)) xk
    have hxC (k : ℕ) : x k ∈ Cv := by
      induction k with | zero => exact hzC 0 | succ k ih => dsimp [x]; split_ifs; exacts [hzC _, ih]
    have hstep (k : ℕ) : deltaGe u δ (x k) (x (k + 1)) := by
      change deltaGe u δ (x k)
        (@ite _ (deltaGe u δ (x k) (z (k + 1))) (Classical.propDecidable _) (z (k + 1)) (x k))
      split_ifs with h; exacts [h, deltaGe_refl u δ (x k)]
    have hx_le (k : ℕ) : u (x k) ≤ u (z k) := by
      cases k with | zero => exact le_rfl | succ k =>
        change u (@ite _ (deltaGe u δ (x k) (z (k + 1))) (Classical.propDecidable _)
          (z (k + 1)) (x k)) ≤ u (z (k + 1))
        split_ifs with h; · exact le_rfl
        · rcases hCv_chain (hxC k) (hzC (k + 1)) (fun heq ↦ h (heq ▸ deltaGe_refl u δ _)) with
            h1 | h2
          · exact absurd h1 h
          · rw [deltaGe_def] at h2
            linarith [mul_nonneg hδ.le (dist_nonneg (x := z (k + 1)) (y := x k))]
    have hlim_u : Tendsto (u ∘ x) atTop (𝓝 α) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [add_zero] using
        (tendsto_const_nhds (x := α)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun k ↦ csInf_le hbdd ⟨x k, hxC k, rfl⟩) fun k ↦ (hx_le k).trans (hz_lt k).le
    obtain ⟨x_lim, hx_lim⟩ :=
      cauchySeq_tendsto_of_complete (cauchySeq_of_deltaGe_chain hδ hstep hlim_u)
    have hxF : x_lim ∈ F :=
      hF.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦ (hCv_mem _ (hxC k)).1)
    have hlim_ux : Tendsto (u ∘ x) atTop (𝓝 (u x_lim)) := (hu_cont x_lim hxF).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
        (Eventually.of_forall fun k ↦ (hCv_mem _ (hxC k)).1))
    have hu_eq : u x_lim = α := tendsto_nhds_unique hlim_ux hlim_u
    have hlb : ∀ w ∈ Cv, deltaGe u δ w x_lim := fun w hw ↦ by
      by_cases hex : ∃ k, deltaGe u δ w (x k)
      · obtain ⟨k, hk⟩ := hex; rw [deltaGe_def]
        exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := δ)).mul
          (tendsto_const_nhds.dist hx_lim)) (tendsto_const_nhds.sub hlim_ux)
          (eventually_atTop.2 ⟨k, fun n hn ↦ (deltaGe_def u δ w (x n)).mp
            (deltaGe_trans hδ.le hk (deltaGe_chain_nat hδ.le hstep hn))⟩)
      · push Not at hex
        have hle_lim : δ * dist x_lim w ≤ u x_lim - u w := le_of_tendsto_of_tendsto
          ((tendsto_const_nhds (x := δ)).mul (hx_lim.dist tendsto_const_nhds))
          (hlim_ux.sub tendsto_const_nhds) (Eventually.of_forall fun k ↦ by
            rcases hCv_chain hw (hxC k) (fun heq ↦ hex k (heq ▸ deltaGe_refl u δ w)) with h1 | h2
            · exact absurd h1 (hex k)
            · exact (deltaGe_def u δ (x k) w).mp h2)
        have hw_ge : u x_lim ≤ u w := hu_eq ▸ csInf_le hbdd ⟨w, hw, rfl⟩
        have hweq : x_lim = w := dist_eq_zero.1
          (le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hδ) dist_nonneg)
        rw [hweq]; exact deltaGe_refl u δ w
    obtain ⟨a, ha⟩ := hC_ne; have hy₀_lim := deltaGe_trans hδ.le a.2.2.2 (hlb a.1 ⟨a, ha, rfl⟩)
    exact ⟨⟨x_lim, hxF, hP_lim x_lim x hxF (fun k ↦ hCv_mem _ (hxC k)) hstep (hu_eq ▸ hlim_u)
      hy₀_lim, hy₀_lim⟩, fun b hb ↦ hlb b.1 ⟨b, hb, rfl⟩⟩
  obtain ⟨m, hm⟩ :=
    exists_maximal_of_nonempty_chains_bounded hchain (fun hab hbc ↦ deltaGe_trans hδ.le hab hbc)
  exact ⟨m.1, m.2.1, m.2.2.1, m.2.2.2, fun z hzF hPz hmz ↦
    deltaGe_antisymm hδ (hm ⟨z, hzF, hPz, deltaGe_trans hδ.le m.2.2.2 hmz⟩ hmz) hmz⟩

/-- `deltaGe` sequence starting at `y₀` whose values converge to `c < u y₀` (`Lemma \ref{aaaa}`). -/
theorem exists_chain_deltaGe_tendsto {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [TauCeti.IsLengthSpace Y] (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    {u : Y → ℝ} (hulip : LipschitzWith 1 u)
    (hsph : ∀ y : Y, ∃ r > 0, u y = ⨅ x : Metric.sphere y r, u x + dist x.1 y)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {y₀ : Y} {c : ℝ} (hc : c < u y₀) :
    ∃ y : ℕ → Y, y 0 = y₀ ∧ (∀ k, c < u (y k)) ∧
      (∀ k, deltaGe u δ (y k) (y (k + 1))) ∧ Tendsto (u ∘ y) atTop (𝓝 c) := by
  by_contra hnone
  obtain ⟨y_max, -, hy_c, _, hy_max⟩ := exists_maximal_deltaGe_in_closed hδ0 (mem_univ y₀)
    isClosed_univ hulip.continuous.continuousOn (fun x ↦ c < u x) hc
    (fun x_lim x _ hx hstep hlim _ ↦ lt_of_le_of_ne (le_of_tendsto_of_tendsto tendsto_const_nhds
      hlim (Eventually.of_forall fun k ↦ (hx k).2.1.le)) fun hce ↦ hnone
        ⟨fun k ↦ Nat.casesOn k y₀ x, rfl,
          fun k ↦ by cases k with | zero => exact hc | succ k => exact (hx k).2.1,
          fun k ↦ by cases k with | zero => exact (hx 0).2.2 | succ k => exact hstep k,
          by rw [← tendsto_add_atTop_iff_nat 1]; exact hce ▸ hlim⟩)
    (fun C _ hC ↦ ⟨c, by rintro _ ⟨z, hz, rfl⟩; exact (hC z hz).2.1.le⟩)
  obtain ⟨r₀, hr₀, heq₀⟩ := hsph y_max; set r' : ℝ := min (r₀ / 2) ((u y_max - c) / 2)
  have hr' : 0 < r' := lt_min (half_pos hr₀) (half_pos (sub_pos.2 hy_c))
  have heq' := eq_iInf_sphere_mono_univ hulip hr' ((min_le_left _ _).trans_lt (half_lt_self hr₀))
    (nonempty_sphere_of_not_isBounded hunb y_max hr₀.le) heq₀
  obtain ⟨y_star, hy_star, hlt_star⟩ := exists_mem_sphere_lt_of_eq_iInf
    (nonempty_sphere_of_not_isBounded hunb y_max hr'.le) heq' (mul_pos (sub_pos.2 hδ1) hr')
  have hd_star : dist y_max y_star = r' := by rw [dist_comm]; exact Metric.mem_sphere.1 hy_star
  have h1 := lip1_sub_le hulip.lipschitzOnWith (mem_univ y_max) (mem_univ y_star)
  have hr'c : r' < u y_max - c := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.2 hy_c))
  have heq_stars := hy_max y_star (mem_univ _) (by rw [hd_star] at h1; linarith)
    (by rw [deltaGe_def, hd_star]; rw [Metric.mem_sphere.1 hy_star] at hlt_star; linarith)
  rw [heq_stars, dist_self] at hd_star; linarith

/-- A 1-Lipschitz function with the sphere-infimum property is a `dl_G`-function
(`Lemma \ref{WWWW}`). -/
theorem isDlGFunction_of_eq_iInf_sphere {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [TauCeti.IsLengthSpace Y] (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    {u : Y → ℝ} (hulip : LipschitzWith 1 u)
    (hsph : ∀ y : Y, ∃ r > 0, u y = ⨅ x : Metric.sphere y r, u x + dist x.1 y) :
    IsDlGFunction u := by
  rw [isDlGFunction_iff]; intro y₀ c hc
  obtain ⟨_, -, -, hstep_ex, hlim_ex⟩ :=
    exists_chain_deltaGe_tendsto hunb hulip hsph (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hc
  obtain ⟨z_c, hz_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_deltaGe_chain (by norm_num : (0 : ℝ) < 1 / 2) hstep_ex hlim_ex)
  have hz_eq : u z_c = c := tendsto_nhds_unique ((hulip.continuous.tendsto z_c).comp hz_lim) hlim_ex
  have hSc_ne : {x : Y | u x ≤ c}.Nonempty := ⟨z_c, hz_eq.le⟩
  have hle_Sc : u y₀ - c ≤ Metric.infDist y₀ {x : Y | u x ≤ c} := (Metric.le_infDist hSc_ne).2
    fun z (hz : u z ≤ c) ↦ by
      linarith [lip1_sub_le hulip.lipschitzOnWith (mem_univ y₀) (mem_univ z)]
  refine ⟨hSc_ne, le_antisymm (by linarith) ?_⟩; by_contra hlt; rw [not_le] at hlt
  set D : ℝ := Metric.infDist y₀ {x : Y | u x = c}
  have hSc_le_Tc : Metric.infDist y₀ {x : Y | u x ≤ c} ≤ D :=
    Metric.infDist_le_infDist_of_subset (fun z (hz : u z = c) ↦ hz.le) ⟨z_c, hz_eq⟩
  have hD_pos : 0 < D := lt_of_lt_of_le (sub_pos.2 hc) (hle_Sc.trans hSc_le_Tc)
  set σ : ℝ := D - (u y₀ - c); have hσ_pos : 0 < σ := by linarith
  set δ : ℝ := 1 - σ / (2 * D)
  have hδ0 : 0 < δ := by
    have : σ / (2 * D) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [sub_pos.2 hc]
    linarith
  obtain ⟨y, hy0, -, hstep, hlim⟩ := exists_chain_deltaGe_tendsto hunb hulip hsph hδ0
    (by linarith [div_pos hσ_pos (mul_pos two_pos hD_pos)]) hc
  obtain ⟨y_c, hy_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_deltaGe_chain hδ0 hstep hlim)
  have hyc_eq : u y_c = c := tendsto_nhds_unique ((hulip.continuous.tendsto y_c).comp hy_lim) hlim
  have hdist_lim : δ * dist y₀ y_c ≤ u y₀ - c :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := δ)).mul (tendsto_const_nhds.dist hy_lim))
      (tendsto_const_nhds.sub hlim) (Eventually.of_forall fun k ↦
        (deltaGe_def u δ y₀ (y k)).mp (hy0 ▸ deltaGe_chain_nat hδ0.le hstep (Nat.zero_le k)))
  have hmul_D : δ * D = D - σ / 2 := by dsimp only [δ]; field_simp
  have hδD_le : δ * D ≤ δ * dist y₀ y_c :=
    mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hyc_eq) hδ0.le
  linarith

/-- Every `dl_G`-function satisfies the sphere-infimum identity for all `y₀` and `r > 0`. -/
theorem IsDlGFunction.eq_iInf_sphere {Y : Type*} [MetricSpace Y] [TauCeti.IsLengthSpace Y]
    {u : Y → ℝ} (hu : IsDlGFunction u) (y₀ : Y) {r : ℝ} (hr : 0 < r) :
    (Metric.sphere y₀ r).Nonempty ∧ u y₀ = ⨅ y : Metric.sphere y₀ r, u y + dist y.1 y₀ := by
  set c : ℝ := u y₀ - 2 * r; obtain ⟨⟨z₀, hz₀⟩, hu_eq⟩ := isDlGFunction_iff.1 hu y₀ c (by linarith)
  have hinf_eq : Metric.infDist y₀ {x | u x ≤ c} = 2 * r := by linarith
  have hne :=
    nonempty_sphere_of_dist_le hr.le (by linarith [hinf_eq ▸ Metric.infDist_le_dist_of_mem hz₀])
  refine ⟨hne, le_antisymm (le_iInf_sphere_of_lipschitzOnWith (mem_univ y₀) (subset_univ _)
    hu.lipschitzWith_one.lipschitzOnWith hne) (le_of_forall_pos_le_add fun ε hε ↦ ?_)⟩
  obtain ⟨z, hz, hdz⟩ := (Metric.infDist_lt_iff ⟨z₀, hz₀⟩).1
    (by linarith : Metric.infDist y₀ {x | u x ≤ c} < 2 * r + ε / 2)
  obtain ⟨x, hx, hlt_x⟩ := exists_mem_sphere_add_dist_lt hu.lipschitzWith_one.lipschitzOnWith
    (mem_univ z) hr.le (by linarith [hinf_eq ▸ Metric.infDist_le_dist_of_mem hz])
    (half_pos hε) (subset_univ _)
  have : Nonempty (Metric.sphere y₀ r) := hne.to_subtype; have hz_le : u z ≤ u y₀ - 2 * r := hz
  exact (ciInf_le (bddBelow_sphere_add_dist (mem_univ y₀) (subset_univ _)
    hu.lipschitzWith_one.lipschitzOnWith) ⟨x, hx⟩).trans (by linarith)

/-- A 1-Lipschitz function satisfying the sphere-infimum condition at each point satisfies it for
all `r > 0` (`Corollary \ref{SSSS}`). -/
theorem eq_iInf_sphere_forall {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [TauCeti.IsLengthSpace Y] (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    {u : Y → ℝ} (hulip : LipschitzWith 1 u)
    (hsph : ∀ y : Y, ∃ r > 0, u y = ⨅ x : Metric.sphere y r, u x + dist x.1 y)
    (y₀ : Y) {r : ℝ} (hr : 0 < r) :
    u y₀ = ⨅ y : Metric.sphere y₀ r, u y + dist y.1 y₀ :=
  ((isDlGFunction_of_eq_iInf_sphere hunb hulip hsph).eq_iInf_sphere y₀ hr).2

end ZornAndDlG

section LocalViscosity

/-- Fundamental slope-to-1-Lipschitz lemma on balls in a length space. -/
theorem lipschitzOnWith_one_ball_of_ennrealLocalSlopeOn_le {Y : Type*} [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] {u : Y → ℝ} {Ω : Set Y} {y₀ : Y} {R : ℝ}
    (hsub : Metric.ball y₀ (3 * R) ⊆ Ω) (hcont : ContinuousOn u (Metric.ball y₀ (3 * R)))
    (hslope : ∀ x ∈ Metric.ball y₀ (3 * R), ennrealLocalSlopeOn u Ω x ≤ 1) :
    LipschitzOnWith 1 u (Metric.ball y₀ R) := by
  suffices h : ∀ a ∈ Metric.ball y₀ R, ∀ b ∈ Metric.ball y₀ R, u a - u b ≤ dist a b from
    LipschitzOnWith.mk_one fun x hx y hy ↦ by
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith [h y hy x hx, dist_comm y x], h x hx y hy⟩
  intro x hx y hy; by_cases hxy : x = y; · subst hxy; simp
  refine le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_; have hxy_pos : 0 < dist x y := dist_pos.2 hxy
  set ε : ℝ := min 1 (ε₀ / (3 * dist x y))
  have hε : 0 < ε := lt_min one_pos (div_pos hε₀ (mul_pos three_pos hxy_pos))
  have hdist_2R : dist x y < 2 * R := by
    rw [Metric.mem_ball] at hx hy; rw [dist_comm y y₀] at hy; linarith [dist_triangle x y₀ y]
  set η : ℝ := min (ε * dist x y) ((2 * R - dist x y) / 2)
  have hη : 0 < η := lt_min (mul_pos hε hxy_pos) (half_pos (sub_pos.2 hdist_2R))
  obtain ⟨γ, hγ, hlen⟩ :=
    TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal (by linarith : dist x y < dist x y + η)
  have hBV : BoundedVariationOn γ (Icc 0 1) := (hlen.trans_le le_top).ne
  set L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  have hL_lt : L < dist x y + η := ENNReal.toReal_lt_of_lt_ofReal hlen
  obtain ⟨g, hg_lip, hg_fac, -⟩ := hBV.exists_arclength_factorization hγ.continuousOn zero_le_one
  have hg_img : g '' Icc 0 L = γ '' Icc 0 1 := by
    rw [← hBV.image_variationOnFromTo_Icc hγ.continuousOn zero_le_one, image_image]
    exact image_congr fun s hs ↦ hg_fac hs
  have hg_ball (t : ℝ) (ht : t ∈ Icc 0 L) : g t ∈ Metric.ball y₀ (3 * R) := by
    obtain ⟨s, hs, hgs⟩ := hg_img ▸ mem_image_of_mem g ht
    have hed := eVariationOn.edist_le γ (left_mem_Icc.2 zero_le_one) hs; rw [hγ.source] at hed
    have hd_le : dist x (γ s) ≤ L := by
      rw [← ENNReal.toReal_ofReal (dist_nonneg (x := x) (y := γ s)), ← edist_dist]
      exact ENNReal.toReal_mono hBV hed
    rw [← hgs, Metric.mem_ball]; rw [Metric.mem_ball] at hx
    linarith [dist_triangle (γ s) x y₀, dist_comm x (γ s), dist_comm x y₀,
      min_le_right (ε * dist x y) ((2 * R - dist x y) / 2)]
  have hg0 : g 0 = x := by
    simpa only [Function.comp_apply, variationOnFromTo.self, hγ.source] using
      hg_fac (left_mem_Icc.2 zero_le_one)
  have hgL : g L = y := by
    simpa only [Function.comp_apply, variationOnFromTo.eq_of_le _ _ zero_le_one,
      inter_self, hγ.target] using hg_fac (right_mem_Icc.2 zero_le_one)
  let f : ℝ → ℝ := u ∘ g; let S : Set ℝ := {t ∈ Icc 0 L | f 0 - f t ≤ (1 + ε) * t}
  have h0S : 0 ∈ S := ⟨left_mem_Icc.2 ENNReal.toReal_nonneg, by simp⟩
  have hS_bdd : BddAbove S := ⟨L, fun _ ht ↦ ht.1.2⟩; set t₀ : ℝ := sSup S
  have ht₀_Icc : t₀ ∈ Icc 0 L := ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2⟩
  have ht₀_S : t₀ ∈ S := ⟨ht₀_Icc, by
    by_contra hnot; rw [not_le] at hnot
    have hcd : ContinuousOn (fun t ↦ f 0 - f t - (1 + ε) * t) (Icc 0 L) :=
      (continuousOn_const.sub (hcont.comp hg_lip.continuousOn hg_ball)).sub
        (continuousOn_const.mul continuousOn_id)
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.1 (hcd t₀ ht₀_Icc)
      ((f 0 - f t₀ - (1 + ε) * t₀) / 2) (half_pos (sub_pos.2 hnot))
    obtain ⟨s, hsS, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self t₀ hδ₁)
    have hd := hb₁ hsS.1
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [le_csSup hS_bdd hsS]⟩)
    rw [Real.dist_eq, abs_lt] at hd; linarith [hsS.2]⟩
  have ht₀_eq : t₀ = L := le_antisymm ht₀_Icc.2 <| by
    by_contra hlt; rw [not_le] at hlt
    have hsl : ennrealLocalSlopeOn u Ω (g t₀) < ENNReal.ofReal (1 + ε) :=
      (hslope (g t₀) (hg_ball t₀ ht₀_Icc)).trans_lt (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    obtain ⟨δ₂, hδ₂, hb₂⟩ := ((Metric.nhds_basis_ball (x := g t₀)).inf_principal
      (Ω \ {g t₀})).eventually_iff.1
      (eventually_lt_of_limsup_lt (ennrealLocalSlopeOn_def u Ω (g t₀) ▸ hsl))
    set t₁ : ℝ := min L (t₀ + δ₂ / 2); have ht₀₁ : t₀ < t₁ := lt_min hlt (by linarith)
    have ht₁ : t₁ ∈ Icc 0 L := ⟨ht₀_Icc.1.trans ht₀₁.le, min_le_left _ _⟩
    have hd_lip : dist (g t₀) (g t₁) ≤ t₁ - t₀ := by
      have hd := hg_lip.dist_le_mul t₀ ht₀_Icc t₁ ht₁
      rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht₀₁.le),
        neg_sub] at hd
    have hstep_u : f t₀ - f t₁ ≤ (1 + ε) * (t₁ - t₀) := by
      by_cases heq : g t₁ = g t₀
      · simp only [f, Function.comp_apply, heq, sub_self]
        exact mul_nonneg (by linarith) (sub_nonneg.2 ht₀₁.le)
      · have hq := hb₂ ⟨Metric.mem_ball.2 (by
          rw [dist_comm]; exact hd_lip.trans_lt (by linarith [min_le_right L (t₀ + δ₂ / 2)])),
          hsub (hg_ball t₁ ht₁), heq⟩
        have hdp : 0 < dist (g t₀) (g t₁) := dist_pos.2 (Ne.symm heq)
        rw [edist_dist, ← ENNReal.ofReal_div_of_pos hdp,
          ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hq
        exact ((div_le_iff₀ hdp).1 hq.le).trans (mul_le_mul_of_nonneg_left hd_lip (by linarith))
    exact (le_csSup hS_bdd ⟨ht₁, by linarith [ht₀_S.2]⟩).not_gt ht₀₁
  have huxy : u x - u y ≤ (1 + ε) * L := by
    have h0L := ht₀_S.2; rw [ht₀_eq] at h0L; simpa only [f, Function.comp_apply, hg0, hgL] using h0L
  have h3ε : 3 * ε * dist x y ≤ ε₀ := calc
    3 * ε * dist x y = ε * (3 * dist x y) := by ring
    _ ≤ (ε₀ / (3 * dist x y)) * (3 * dist x y) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = ε₀ := div_mul_cancel₀ _ (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _; have hη_le : η ≤ ε * dist x y := min_le_left _ _
  have hquad : (2 * ε + ε * ε) * dist x y ≤ 3 * ε * dist x y :=
    mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg
  nlinarith

/-- On an open set in a length space, continuous functions with local slope `≤ 1` are locally
1-Lipschitz. -/
theorem locallyLipschitzWithOneOn_of_ennrealLocalSlopeOn_le {Y : Type*} [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] {u : Y → ℝ} {Ω : Set Y} (hΩ : IsOpen Ω)
    (hcont : ContinuousOn u Ω) (hslope : ∀ x ∈ Ω, ennrealLocalSlopeOn u Ω x ≤ 1) :
    LocallyLipschitzWithOneOn u Ω := ⟨hcont, fun y hy ↦ by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hΩ y hy
  have h3 : Metric.ball y (3 * (r / 3)) ⊆ Ω := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using hsub
  exact ⟨r / 3, by positivity, (Metric.ball_subset_ball (by linarith)).trans hsub,
    lipschitzOnWith_one_ball_of_ennrealLocalSlopeOn_le h3 (hcont.mono h3)
      fun x hx ↦ hslope x (h3 hx)⟩⟩

/-- On a length space, continuous functions with global local slope `≤ 1` are 1-Lipschitz. -/
theorem lipschitzWith_one_of_ennrealLocalSlopeOn_univ_le {Y : Type*} [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] {u : Y → ℝ} (hcont : Continuous u)
    (hslope : ∀ x : Y, ennrealLocalSlopeOn u Set.univ x ≤ 1) :
    LipschitzWith 1 u := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [NNReal.coe_one, one_mul]
  have hlip := lipschitzOnWith_one_ball_of_ennrealLocalSlopeOn_le
    (subset_univ (Metric.ball x (3 * (dist x y + 1)))) hcont.continuousOn fun z _ ↦ hslope z
  simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul x
    (Metric.mem_ball_self (by positivity : 0 < dist x y + 1)) y
    (Metric.mem_ball.2 (by rw [dist_comm]; linarith))

/-- Localized characterization of metric viscosity solutions (`Lemma \ref{local}`). -/
theorem isMetricViscositySolutionOn_iff_locally_1lip_and_sphere {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ} {Ω : Set Y} (hΩ : IsOpen Ω) :
    IsMetricViscositySolutionOn u Ω ↔
      LocallyLipschitzWithOneOn u Ω ∧
        ∀ y ∈ Ω, ∃ R > 0, Metric.ball y R ⊆ Ω ∧
          ∀ r ∈ Ioo 0 R, (Metric.sphere y r).Nonempty ∧
            u y = ⨅ x : Metric.sphere y r, u x + dist x.1 y := by
  constructor
  · intro hu
    have hulip := locallyLipschitzWithOneOn_of_ennrealLocalSlopeOn_le hΩ hu.continuousOn
      fun x hx ↦ (hu.2 x hx).le
    refine ⟨hulip, fun y hy ↦ ?_⟩
    have hne_bot : (𝓝[Ω \ {y}] y).NeBot := neBot_iff.2 fun hbot ↦ by
      have h1 := hu.2 y hy; rw [ennrealLocalSlopeOn_def, hbot, limsup_bot] at h1
      exact zero_ne_one h1
    obtain ⟨R₁, hR₁, hR₁_sub, hR₁_lip⟩ := hulip.2 y hy
    obtain ⟨z, ⟨-, hzy⟩, _⟩ := hne_bot.nonempty_of_mem
      (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds y (half_pos hR₁)))
    set R : ℝ := min (R₁ / 2) (dist y z)
    refine ⟨R, lt_min (half_pos hR₁) (dist_pos.2 (Ne.symm hzy)),
      (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))).trans hR₁_sub,
      fun r ⟨hr0, hrR⟩ ↦ ?_⟩
    have hne_r := nonempty_sphere_of_dist_le hr0.le (hrR.le.trans (min_le_right _ _))
    have hcl_sub : Metric.closedBall y r ⊆ Metric.ball y R₁ := fun w hw ↦
      Metric.mem_ball.2 (by linarith [Metric.mem_closedBall.1 hw, hrR.trans_le (min_le_left _ _)])
    have hlip_cl : LipschitzOnWith 1 u (Metric.closedBall y r) := hR₁_lip.mono hcl_sub
    refine ⟨hne_r, le_antisymm (le_iInf_sphere_of_lipschitzOnWith
      (Metric.mem_closedBall_self hr0.le) Metric.sphere_subset_closedBall hlip_cl hne_r) ?_⟩
    by_contra hlt; rw [not_le] at hlt
    set σ : ℝ := (⨅ x : Metric.sphere y r, u x + dist x.1 y) - u y; have hσ : 0 < σ := sub_pos.2 hlt
    have hbdd_r := bddBelow_sphere_add_dist (Metric.mem_closedBall_self hr0.le)
      Metric.sphere_subset_closedBall hlip_cl
    set δ : ℝ := 1 - min (σ / (2 * r)) (1 / 2)
    have hδ0 : 0 < δ := by linarith [min_le_right (σ / (2 * r)) (1 / 2)]
    have hδ1 : δ < 1 := by
      linarith [lt_min (div_pos hσ (mul_pos two_pos hr0)) (by norm_num : (0 : ℝ) < 1 / 2)]
    have hδ_gap : (1 - δ) * r < σ := by
      have : 1 - δ ≤ σ / (2 * r) := by dsimp only [δ]; linarith [min_le_left (σ / (2 * r)) (1 / 2)]
      exact ((mul_le_mul_of_nonneg_right this hr0.le).trans_eq (by field_simp)).trans_lt
        (half_lt_self hσ)
    obtain ⟨x_star, hx_cl, -, hyx, hmax⟩ := exists_maximal_deltaGe_in_closed hδ0
      (Metric.mem_closedBall_self hr0.le) Metric.isClosed_closedBall hlip_cl.continuousOn
      (fun _ ↦ True) trivial (fun _ _ _ _ _ _ _ ↦ trivial) fun C _ hC ↦ ⟨u y - r, by
        rintro _ ⟨w, hw, rfl⟩
        have hd := lip1_sub_le hlip_cl (Metric.mem_closedBall_self hr0.le) (hC w hw).1
        have hwr : dist w y ≤ r := Metric.mem_closedBall.1 (hC w hw).1; rw [dist_comm] at hwr
        linarith⟩
    have hx_lt_r : dist x_star y < r :=
      lt_of_le_of_ne (Metric.mem_closedBall.1 hx_cl) fun heq_r ↦ by
        have : Nonempty (Metric.sphere y r) := hne_r.to_subtype
        have hlow := ciInf_le hbdd_r ⟨x_star, Metric.mem_sphere.2 heq_r⟩
        have hge := (deltaGe_def u δ y x_star).mp hyx; rw [dist_comm, heq_r] at hge; linarith
    have hδ_lt_one : ENNReal.ofReal δ < ennrealLocalSlopeOn u Ω x_star := by
      rw [hu.2 x_star (hR₁_sub (hcl_sub hx_cl)), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hδ1
    obtain ⟨w, hw_lt, hw_ball⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault)
      (ennrealLocalSlopeOn_def u Ω x_star ▸ hδ_lt_one)).and_eventually
      (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hx_lt_r)))).exists
    have hwx : w ≠ x_star := fun heq ↦ by subst heq; simp at hw_lt
    have hw_pos : 0 < dist x_star w := dist_pos.2 (Ne.symm hwx)
    have hu_pos : 0 < u x_star - u w := lt_of_not_ge fun hle ↦ by
      rw [ENNReal.ofReal_eq_zero.2 hle, ENNReal.zero_div] at hw_lt; exact not_lt_of_ge bot_le hw_lt
    rw [edist_dist, ← ENNReal.ofReal_div_of_pos hw_pos,
      ENNReal.ofReal_lt_ofReal_iff (div_pos hu_pos hw_pos)] at hw_lt
    exact hwx (hmax w (Metric.ball_subset_closedBall hw_ball) trivial
      (by rw [deltaGe_def]; exact ((lt_div_iff₀ hw_pos).1 hw_lt).le))
  · rintro ⟨hulip, hsph⟩; refine ⟨hulip.locallyLipschitzOn, fun y hy ↦ le_antisymm ?_ ?_⟩
    · obtain ⟨r, hr, _, hlip⟩ := hulip.2 y hy
      exact ennrealLocalSlopeOn_le_of_lipschitzOnWith hlip
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds y hr)) (Metric.mem_ball_self hr)
    · by_contra hlt; rw [not_le] at hlt
      have hhalf : ENNReal.ofReal (1 / 2) < 1 := by
        rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
      obtain ⟨c, hac, hc1⟩ := exists_between (max_lt hlt hhalf); set δ : ℝ := c.toReal
      have hc_eq : ENNReal.ofReal δ = c := ENNReal.ofReal_toReal (hc1.trans ENNReal.one_lt_top).ne
      have hδ0 : 0 < δ := by
        have hlt_c : ENNReal.ofReal (1 / 2) < ENNReal.ofReal δ :=
          hc_eq ▸ (le_max_right _ _).trans_lt hac
        linarith [(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).1 hlt_c]
      have hδ1 : δ < 1 :=
        (ENNReal.ofReal_lt_ofReal_iff one_pos).1 (by rw [hc_eq, ENNReal.ofReal_one]; exact hc1)
      obtain ⟨ρ, hρ, hb⟩ :=
        ((Metric.nhds_basis_ball (x := y)).inf_principal (Ω \ {y})).eventually_iff.1
          (eventually_lt_of_limsup_lt
            (ennrealLocalSlopeOn_def u Ω y ▸ ((le_max_left _ _).trans_lt (hc_eq ▸ hac))))
      obtain ⟨R, hR, hR_sub, hR_sph⟩ := hsph y hy; obtain ⟨R₀, hR₀, _, _⟩ := hulip.2 y hy
      set r : ℝ := min (R / 2) (min (ρ / 2) (R₀ / 2))
      have hr : 0 < r := lt_min (half_pos hR) (lt_min (half_pos hρ) (half_pos hR₀))
      obtain ⟨hne_r, heq_r⟩ := hR_sph r ⟨hr, (min_le_left _ _).trans_lt (half_lt_self hR)⟩
      obtain ⟨x, hx, hlt_x⟩ :=
        exists_mem_sphere_lt_of_eq_iInf hne_r heq_r (mul_pos (sub_pos.2 hδ1) hr)
      have hxr : dist x y = r := Metric.mem_sphere.1 hx
      have hxy : x ≠ y := fun h ↦ hr.ne (by simpa [h] using hxr)
      have hq := hb ⟨Metric.mem_ball.2 (hxr.symm ▸
        ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ)),
        hR_sub (Metric.mem_ball.2 (hxr.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hR))), hxy⟩
      have hd_pos : 0 < dist y x := dist_pos.2 (Ne.symm hxy)
      rw [edist_dist, ← ENNReal.ofReal_div_of_pos hd_pos, ENNReal.ofReal_lt_ofReal_iff hδ0,
        div_lt_iff₀ hd_pos, dist_comm, hxr] at hq
      rw [hxr] at hlt_x; linarith

/-- Global characterization of metric viscosity solutions on a complete length space with explicit
sphere nonemptiness (`Lemma \ref{local}`). -/
theorem isMetricViscositySolution_iff_lipschitzWith_and_sphere_nonempty {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ} :
    IsMetricViscositySolution u ↔
      LipschitzWith 1 u ∧ ∀ y : Y, ∃ r > 0, (Metric.sphere y r).Nonempty ∧
        u y = ⨅ x : Metric.sphere y r, u x + dist x.1 y := by
  rw [isMetricViscositySolution_def,
    isMetricViscositySolutionOn_iff_locally_1lip_and_sphere isOpen_univ]
  refine ⟨fun ⟨hulip, hsph⟩ ↦ ⟨lipschitzWith_one_of_ennrealLocalSlopeOn_univ_le
    (continuousOn_univ.1 hulip.1) fun x ↦ ?_, fun y ↦ ?_⟩, fun ⟨hulip, hsph⟩ ↦
    ⟨locallyLipschitzWithOneOn_of_lipschitzOnWith isOpen_univ hulip.lipschitzOnWith, fun y _ ↦ ?_⟩⟩
  · obtain ⟨r, hr, _, hlip⟩ := hulip.2 x (mem_univ x)
    exact ennrealLocalSlopeOn_le_of_lipschitzOnWith hlip
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr)) (Metric.mem_ball_self hr)
  · obtain ⟨R, hR, -, hR_sph⟩ := hsph y (mem_univ y)
    exact ⟨R / 2, half_pos hR, hR_sph (R / 2) ⟨half_pos hR, half_lt_self hR⟩⟩
  · obtain ⟨r₀, hr₀, hne₀, heq₀⟩ := hsph y
    exact ⟨r₀, hr₀, subset_univ _, fun r ⟨hr0, hrr₀⟩ ↦ ⟨nonempty_sphere_of_dist_le hr0.le
      (by rw [dist_comm, Metric.mem_sphere.1 hne₀.some_mem]; exact hrr₀.le),
      eq_iInf_sphere_mono_univ hulip hr0 hrr₀ hne₀ heq₀⟩⟩

/-- Global characterization of metric viscosity solutions on a complete unbounded length space
(`Lemma \ref{local}`). -/
theorem isMetricViscositySolution_iff_lipschitzWith_and_sphere {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsLengthSpace Y]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) {u : Y → ℝ} :
    IsMetricViscositySolution u ↔
      LipschitzWith 1 u ∧ ∀ y : Y, ∃ r > 0, u y = ⨅ x : Metric.sphere y r, u x + dist x.1 y := by
  rw [isMetricViscositySolution_iff_lipschitzWith_and_sphere_nonempty]
  exact and_congr_right fun _ ↦ forall_congr' fun y ↦ exists_congr fun r ↦
    ⟨fun ⟨hr, _, heq⟩ ↦ ⟨hr, heq⟩,
      fun ⟨hr, heq⟩ ↦ ⟨hr, nonempty_sphere_of_not_isBounded hunb y hr.le, heq⟩⟩

end LocalViscosity

section ViscosityEquivAndDlC

/-- Functions with all-radii sphere-infimum identity (and nonempty spheres) are 1-Lipschitz. -/
theorem lipschitzWith_one_of_eq_iInf_sphere {Y : Type*} [MetricSpace Y] {u : Y → ℝ}
    (hne : ∀ y : Y, ∀ r : ℝ, 0 < r → (Metric.sphere y r).Nonempty)
    (hsph : ∀ y : Y, ∀ r : ℝ, 0 < r → u y = ⨅ x : Metric.sphere y r, u x + dist x.1 y) :
    LipschitzWith 1 u := by
  by_cases hzero : ∀ b : Y, u b = 0
  · exact LipschitzWith.of_dist_le_mul fun x y ↦ by simp [hzero x, hzero y]
  push Not at hzero; obtain ⟨b, hb⟩ := hzero
  have hbdd (y : Y) (r : ℝ) :
      BddBelow (Set.range fun x : Metric.sphere y r ↦ u x + dist x.1 y) := ⟨u b - dist y b, by
    rintro _ ⟨x, rfl⟩; dsimp only
    rcases eq_or_ne x.1 b with hxb | hxb
    · rw [hxb, dist_comm b y]; linarith [dist_nonneg (x := y) (y := b)]
    · have hR : 0 < dist x.1 b := dist_pos.2 hxb
      have : Nonempty (Metric.sphere b (dist x.1 b)) := (hne b (dist x.1 b) hR).to_subtype
      have hle_b := ciInf_le (by_contra fun hnot ↦
        hb ((hsph b (dist x.1 b) hR).trans (Real.sInf_of_not_bddBelow hnot)))
        ⟨x.1, Metric.mem_sphere.2 rfl⟩
      dsimp only at hle_b; rw [← hsph b (dist x.1 b) hR] at hle_b; linarith [dist_triangle x.1 y b]⟩
  have hsub (p q : Y) : u q - u p ≤ dist p q := by
    rcases eq_or_ne p q with rfl | hpq; · simp
    · have hr : 0 < dist p q := dist_pos.2 hpq
      have : Nonempty (Metric.sphere q (dist p q)) := (hne q (dist p q) hr).to_subtype
      have hle := ciInf_le (hbdd q (dist p q)) ⟨p, Metric.mem_sphere.2 rfl⟩
      dsimp only at hle; rw [← hsph q (dist p q) hr] at hle; linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  exact ⟨by linarith [hsub x y], by linarith [hsub y x, dist_comm y x]⟩

/-- Equivalence of viscosity solutions, `dl_G`-functions, and sphere-infimum (`Theorem \ref{VS}`).
-/
theorem isMetricViscositySolution_tfae {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [TauCeti.IsLengthSpace Y] (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) (u : Y → ℝ) :
    List.TFAE [
      IsMetricViscositySolution u,
      IsDlGFunction u,
      ∀ y : Y, ∀ r : ℝ, 0 < r → u y = ⨅ x : Metric.sphere y r, u x + dist x.1 y
    ] := by
  have h12 : IsMetricViscositySolution u ↔ IsDlGFunction u := ⟨fun hu ↦
    let ⟨hlip, hsph⟩ := (isMetricViscositySolution_iff_lipschitzWith_and_sphere hunb).1 hu
    isDlGFunction_of_eq_iInf_sphere hunb hlip hsph, fun hu ↦
    (isMetricViscositySolution_iff_lipschitzWith_and_sphere hunb).2
      ⟨hu.lipschitzWith_one, fun y ↦ ⟨1, one_pos, (IsDlGFunction.eq_iInf_sphere hu y one_pos).2⟩⟩⟩
  have h13 : IsMetricViscositySolution u ↔
      ∀ y : Y, ∀ r : ℝ, 0 < r → u y = ⨅ x : Metric.sphere y r, u x + dist x.1 y :=
    ⟨fun hu y r hr ↦ (IsDlGFunction.eq_iInf_sphere (h12.1 hu) y hr).2, fun hsph ↦
      (isMetricViscositySolution_iff_lipschitzWith_and_sphere hunb).2
        ⟨lipschitzWith_one_of_eq_iInf_sphere
          (fun y _ hr ↦ nonempty_sphere_of_not_isBounded hunb y hr.le) hsph,
          fun y ↦ ⟨1, one_pos, hsph y 1 one_pos⟩⟩⟩
  refine List.tfae_of_forall (b := IsMetricViscositySolution u) fun a ha ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl; exacts [Iff.rfl, h12.symm, h13.symm]

/-- Metric viscosity solutions coincide with `dl_G`-functions (`Theorem \ref{VS}`). -/
theorem isMetricViscositySolution_iff_isDlGFunction {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [TauCeti.IsLengthSpace Y] (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) (u : Y → ℝ) :
    IsMetricViscositySolution u ↔ IsDlGFunction u := (isMetricViscositySolution_tfae hunb u).out 1 2

/-- Metric viscosity solutions coincide with the all-radii sphere-infimum identity
(`Theorem \ref{VS}`). -/
theorem isMetricViscositySolution_iff_forall_eq_iInf_sphere {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [TauCeti.IsLengthSpace Y]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) (u : Y → ℝ) :
    IsMetricViscositySolution u ↔
      ∀ y : Y, ∀ r : ℝ, 0 < r → u y = ⨅ x : Metric.sphere y r, u x + dist x.1 y :=
  (isMetricViscositySolution_tfae hunb u).out 1 3

/-- Every `dl_G`-function on an unbounded metric space is a `dl_C`-function
(`Corollary \ref{DLG}`). -/
theorem isDlCFunction_of_isDlGFunction {Y : Type*} [MetricSpace Y]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) {u : Y → ℝ} (hu : IsDlGFunction u) :
    IsDlCFunction u := by
  have hY : Nonempty Y := by_contra fun hempty ↦ by
    rw [not_nonempty_iff] at hempty
    exact hunb (Set.univ_eq_empty_iff.mpr hempty ▸ Bornology.isBounded_empty)
  rw [isDlCFunction_def]; let H : ℕ → Set Y := fun n ↦ {x : Y | u x ≤ -(n : ℝ)}
  have hne (n : ℕ) : (H n).Nonempty := by
    obtain ⟨z, hz⟩ := (isDlGFunction_iff.1 hu hY.some (min (-(n : ℝ)) (u hY.some - 1))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))).1
    exact ⟨z, show u z ≤ -(n : ℝ) from le_trans hz (min_le_left _ _)⟩
  refine ⟨H, fun n ↦ (n : ℝ), ⟨hne, fun n ↦ isClosed_Iic.preimage hu.lipschitzWith_one.continuous,
    fun y₀ ↦ tendsto_atTop_mono (fun n ↦ (Metric.le_infDist (hne n)).2
      fun z (hz : u z ≤ -(n : ℝ)) ↦
        by linarith [lip1_sub_le hu.lipschitzWith_one.lipschitzOnWith (mem_univ y₀) (mem_univ z)])
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)⟩, fun y ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (-u y)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
  linarith [(isDlGFunction_iff.1 hu y (-(n : ℝ)) (by linarith)).2]

/-- Every metric viscosity solution on a complete unbounded length space is a `dl_C`-function
(`Corollary \ref{DLG}`). -/
theorem IsMetricViscositySolution.isDlCFunction {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [TauCeti.IsLengthSpace Y] (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) {u : Y → ℝ}
    (hu : IsMetricViscositySolution u) : IsDlCFunction u :=
  isDlCFunction_of_isDlGFunction hunb ((isMetricViscositySolution_iff_isDlGFunction hunb u).1 hu)

end ViscosityEquivAndDlC

section EpsNegativeGradient

private lemma exists_epsNegGrad_unitStep {Y : Type*} [MetricSpace Y] [TauCeti.IsLengthSpace Y]
    {u : Y → ℝ} (hulip : LipschitzWith 1 u)
    (hsph : ∀ y : Y, (Metric.sphere y 1).Nonempty ∧ u y = ⨅ x : Metric.sphere y 1, u x + dist x.1 y)
    (n : ℕ) (y : Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : Y × (ℝ → Y) × ℝ≥0, dist y d.1 = 1 ∧ 1 - δ / 4 ≤ u y - u d.1 ∧ 1 ≤ (d.2.2 : ℝ) ∧
      d.2.1 (n : ℝ) = y ∧ d.2.1 ((n : ℝ) + 1) = d.1 ∧
      HasConstantSpeedOnWith d.2.1 (Icc (n : ℝ) ((n : ℝ) + 1)) d.2.2 ∧
      ∀ t₁ ∈ Icc (n : ℝ) ((n : ℝ) + 1), ∀ t₂ ∈ Icc (n : ℝ) ((n : ℝ) + 1), t₁ ≤ t₂ →
        dist (d.2.1 t₁) (d.2.1 t₂) - δ ≤ u (d.2.1 t₁) - u (d.2.1 t₂) := by
  obtain ⟨y', hy'_sph, hy'_lt⟩ :=
    exists_mem_sphere_lt_of_eq_iInf (hsph y).1 (hsph y).2 (by positivity : 0 < δ / 8)
  have hd_yy' : dist y y' = 1 := by rw [dist_comm]; exact Metric.mem_sphere.1 hy'_sph
  have hu_yy' : 1 - δ / 8 ≤ u y - u y' := by rw [Metric.mem_sphere.1 hy'_sph] at hy'_lt; linarith
  obtain ⟨γ₀, hγ₀, hlen₀⟩ :=
    TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal (by linarith : dist y y' < 1 + δ / 8)
  have hBV : BoundedVariationOn γ₀ (Icc 0 1) := (hlen₀.trans_le le_top).ne
  set L : ℝ := (eVariationOn γ₀ (Icc 0 1)).toReal
  have hL1 : 1 ≤ L := by
    have hed : (1 : ℝ≥0∞) ≤ eVariationOn γ₀ (Icc 0 1) := by
      simpa only [edist_dist, hd_yy', ENNReal.ofReal_one] using hγ₀.edist_le
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hBV hed
  have hL_lt : L < 1 + δ / 8 := ENNReal.toReal_lt_of_lt_ofReal hlen₀
  let φ : ℝ → Y := naturalParameterization γ₀ (Icc 0 1) 0
  have hφ0 : φ 0 = y := (hBV.locallyBoundedVariationOn.naturalParameterization_zero
    (left_mem_Icc.2 zero_le_one)).trans hγ₀.source
  have hφL : φ L = y' :=
    (hBV.naturalParameterization_toReal_eVariationOn zero_le_one).trans hγ₀.target
  have hφ_sp : HasUnitSpeedOn φ (Icc 0 L) :=
    hBV.hasUnitSpeedOn_naturalParameterization hγ₀.continuousOn zero_le_one
  have hφ_dist (s₁ : ℝ) (hs₁ : s₁ ∈ Icc 0 L) (s₂ : ℝ) (hs₂ : s₂ ∈ Icc 0 L) (hs₁₂ : s₁ ≤ s₂) :
      dist (φ s₁) (φ s₂) ≤ s₂ - s₁ := by
    have hd := hφ_sp.lipschitzOnWith.dist_le_mul s₁ hs₁ s₂ hs₂
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs₁₂), neg_sub] at hd
  let g₀ : ℝ → Y := fun t ↦ φ (L * (t - (n : ℝ))); let l₀ : ℝ≥0 := ⟨L, by linarith⟩
  have hmaps : ∀ t ∈ Icc (n : ℝ) ((n : ℝ) + 1), L * (t - (n : ℝ)) ∈ Icc 0 L := fun t ht ↦
    ⟨mul_nonneg (by linarith) (sub_nonneg.2 ht.1),
      mul_le_of_le_one_right (by linarith) (by linarith [ht.2])⟩
  have hg_sp : HasConstantSpeedOnWith g₀ (Icc (n : ℝ) ((n : ℝ) + 1)) l₀ := by
    rw [hasConstantSpeedOnWith_iff_ordered]; intro x hx y₁ hy₁ hxy
    rw [inter_eq_right.2 (Icc_subset_Icc hx.1 hy₁.2)]
    let ψ : ℝ → ℝ := fun t ↦ L * (t - (n : ℝ))
    have hψ_mono : MonotoneOn ψ (Icc x y₁) := fun _ _ _ _ hu₁₂ ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_right hu₁₂ (n : ℝ)) (by linarith)
    have hψ_img : ψ '' Icc x y₁ = Icc (ψ x) (ψ y₁) := by
      simpa using (continuous_const.mul
        (continuous_id.sub continuous_const)).continuousOn.image_Icc_of_monotoneOn hxy hψ_mono
    rw [show g₀ = φ ∘ ψ from rfl, eVariationOn.comp_eq_of_monotoneOn φ ψ hψ_mono, hψ_img,
      ← inter_eq_right.2 (Icc_subset_Icc (hmaps x hx).1 (hmaps y₁ hy₁).2),
      (hasConstantSpeedOnWith_iff_ordered.1 hφ_sp) (hmaps x hx) (hmaps y₁ hy₁)
        (hψ_mono (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy)]
    simp only [NNReal.coe_one, one_mul]; congr 1
    change L * (y₁ - (n : ℝ)) - L * (x - (n : ℝ)) = L * (y₁ - x); ring
  refine ⟨(y', g₀, l₀), hd_yy', by linarith, hL1, by simp [g₀, hφ0], by simp [g₀, hφL],
    hg_sp, fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_⟩
  have hs₁ := hmaps t₁ ht₁; have hs₂ := hmaps t₂ ht₂
  have hd0 : dist y (g₀ t₁) ≤ L * (t₁ - (n : ℝ)) := by
    simpa only [hφ0, sub_zero] using hφ_dist 0 (left_mem_Icc.2 (by linarith)) _ hs₁ hs₁.1
  have hdL : dist (g₀ t₂) y' ≤ L - L * (t₂ - (n : ℝ)) := by
    simpa only [hφL] using hφ_dist _ hs₂ L (right_mem_Icc.2 (by linarith)) hs₂.2
  have hu0 := lip1_sub_le hulip.lipschitzOnWith (mem_univ y) (mem_univ (g₀ t₁))
  have huL := lip1_sub_le hulip.lipschitzOnWith (mem_univ (g₀ t₂)) (mem_univ y')
  have hdg := hφ_dist _ hs₁ _ hs₂
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht₁₂ (n : ℝ)) (by linarith : 0 ≤ L))
  linarith

/-- Existence of a global regular `ε`-negative gradient curve (`Theorem \ref{CC}`). -/
theorem exists_regular_epsNegativeGradientCurve {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [TauCeti.IsLengthSpace Y] (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    {u : Y → ℝ} (hu : IsMetricViscositySolution u) (y₀ : Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → Y, γ 0 = y₀ ∧ IsRegularCurveOn γ (Ici 0) ∧
      (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, t₁ ≤ t₂ → dist (γ t₂) (γ t₁) - ε ≤ u (γ t₁) - u (γ t₂)) ∧
      Tendsto (fun t ↦ dist y₀ (γ t)) atTop atTop := by
  have hulip := ((isMetricViscositySolution_iff_lipschitzWith_and_sphere hunb).1 hu).1
  have hsph := (isMetricViscositySolution_iff_forall_eq_iInf_sphere hunb u).1 hu
  have hsph1 (y : Y) : (Metric.sphere y 1).Nonempty ∧
      u y = ⨅ x : Metric.sphere y 1, u x + dist x.1 y :=
    ⟨nonempty_sphere_of_not_isBounded hunb y zero_le_one, hsph y 1 one_pos⟩
  set ε' : ℝ := min ε 1; have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'_le : ε' ≤ ε := min_le_left _ _; have hε'1 : ε' ≤ 1 := min_le_right _ _
  let δ : ℕ → ℝ := fun n ↦ ε' / 2 ^ (n + 1); have hδ_pos (n : ℕ) : 0 < δ n := by positivity
  let pick (n : ℕ) (y : Y) :=
    Classical.choose (exists_epsNegGrad_unitStep hulip hsph1 n y (hδ_pos n))
  let pt : ℕ → Y := Nat.rec y₀ fun n yn ↦ (pick n yn).1
  let g (n : ℕ) : ℝ → Y := (pick n (pt n)).2.1; let l (n : ℕ) : ℝ≥0 := (pick n (pt n)).2.2
  have hstep (n : ℕ) :=
    Classical.choose_spec (exists_epsNegGrad_unitStep hulip hsph1 n (pt n) (hδ_pos n))
  change ∀ n : ℕ, dist (pt n) (pt (n + 1)) = 1 ∧ 1 - δ n / 4 ≤ u (pt n) - u (pt (n + 1)) ∧
    1 ≤ (l n : ℝ) ∧ g n (n : ℝ) = pt n ∧ g n ((n : ℝ) + 1) = pt (n + 1) ∧
    HasConstantSpeedOnWith (g n) (Icc (n : ℝ) ((n : ℝ) + 1)) (l n) ∧
    ∀ t₁ ∈ Icc (n : ℝ) ((n : ℝ) + 1), ∀ t₂ ∈ Icc (n : ℝ) ((n : ℝ) + 1), t₁ ≤ t₂ →
      dist (g n t₁) (g n t₂) - δ n ≤ u (g n t₁) - u (g n t₂) at hstep
  let γ : ℝ → Y := fun t ↦ if 0 ≤ t then g ⌊t⌋₊ t else y₀
  have hγ_eq (n : ℕ) : EqOn γ (g n) (Icc (n : ℝ) ((n : ℝ) + 1)) := fun t ht ↦ by
    have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht.1
    change (if 0 ≤ t then g ⌊t⌋₊ t else y₀) = g n t; rw [ite_eq_left_of_eq_true _ _ (eq_true ht0)]
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · rw [(Nat.floor_eq_iff ht0).2 ⟨ht.1, hlt⟩]
    · have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Nat.floor_natCast, (hstep (n + 1)).2.2.2.1, ← hcast, (hstep n).2.2.2.2.1]
  have hcont_N (N : ℕ) : ContinuousOn γ (Icc 0 (N : ℝ)) := by
    induction N with
    | zero => simp [continuousOn_singleton]
    | succ N ih =>
      rw [show Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) = Icc 0 (N : ℝ) ∪ Icc (N : ℝ) ((N : ℝ) + 1) by
        push_cast; exact (Icc_union_Icc_eq_Icc (Nat.cast_nonneg N) (by linarith)).symm]
      exact ih.union_of_isClosed ((hstep N).2.2.2.2.2.1.lipschitzOnWith.continuousOn.congr
        (hγ_eq N)) isClosed_Icc isClosed_Icc
  have hBV_N (N : ℕ) : BoundedVariationOn γ (Icc 0 (N : ℝ)) := by
    induction N with
    | zero => simp [BoundedVariationOn, subsingleton_singleton]
    | succ N ih =>
      have hadd := eVariationOn.Icc_add_Icc γ (Nat.cast_nonneg N)
        (by linarith : (N : ℝ) ≤ (N : ℝ) + 1) (mem_univ (N : ℝ)); simp only [univ_inter] at hadd
      rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring, BoundedVariationOn, ← hadd]
      have hsp := (hstep N).2.2.2.2.2.1
      rw [← uIcc_of_le (by linarith : (N : ℝ) ≤ (N : ℝ) + 1)] at hsp
      exact ENNReal.add_ne_top.2 ⟨ih, (by
        change eVariationOn γ (Icc (N : ℝ) ((N : ℝ) + 1)) ≠ ⊤
        rw [eVariationOn.eq_of_eqOn (hγ_eq N),
          ← uIcc_of_le (by linarith : (N : ℝ) ≤ (N : ℝ) + 1), hsp.eVariationOn_uIcc]
        exact ENNReal.ofReal_ne_top)⟩
  refine ⟨γ, by simpa [γ, show pt 0 = y₀ from rfl] using (hstep 0).2.2.2.1, ?_, ?_, ?_⟩
  · rw [isRegularCurveOn_def]
    refine ⟨ordConnected_Ici, ⟨0, mem_Ici.2 le_rfl, 1, mem_Ici.2 zero_le_one, zero_ne_one⟩,
      fun t ht ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · have hmem : Ici (0 : ℝ) ∩ Iio ((⌊t⌋₊ + 1 : ℕ) : ℝ) ∈ 𝓝[Ici 0] t :=
        inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds (by push_cast; exact Nat.lt_floor_add_one t))
      exact (((hcont_N (⌊t⌋₊ + 1)).mono fun s (hs : s ∈ Ici 0 ∩ Iio _) ↦
        ⟨hs.1, hs.2.le⟩).continuousWithinAt
        ⟨ht, by push_cast; exact Nat.lt_floor_add_one t⟩).mono_of_mem_nhdsWithin hmem
    · rcases le_or_gt a b with hle | hlt
      · refine (hBV_N (⌊b⌋₊ + 1)).mono fun s hs ↦ ⟨hab hs, hs.2.trans ?_⟩
        push_cast; exact (Nat.lt_floor_add_one b).le
      · simp [BoundedVariationOn, Icc_eq_empty_of_lt hlt]
    · have hae_n (n : ℕ) : ∀ᵐ t ∂volume, t ∈ Ioo (n : ℝ) ((n : ℝ) + 1) →
          TauCeti.metricDerivative γ t ≠ 0 := by
        have hle_n : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hsp : HasConstantSpeedOnWith (g n) (uIcc (n : ℝ) ((n : ℝ) + 1)) (l n) := by
          rw [uIcc_of_le hle_n]; exact (hstep n).2.2.2.2.2.1
        filter_upwards [(ae_restrict_iff' (by rw [uIcc_of_le hle_n]; exact measurableSet_Icc)).1
          hsp.ae_metricDerivative_eq] with t ht ht_oo
        have heq_md : TauCeti.metricDerivative γ t = TauCeti.metricDerivative (g n) t := by
          rw [TauCeti.metricDerivative_def, TauCeti.metricDerivative_def]; refine limsup_congr ?_
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht_oo)] with s hs
          rw [hγ_eq n (Ioo_subset_Icc_self hs), hγ_eq n (Ioo_subset_Icc_self ht_oo)]
        rw [heq_md, ht (by rw [uIcc_of_le hle_n]; exact Ioo_subset_Icc_self ht_oo)]
        exact (zero_lt_one.trans_le (by exact_mod_cast (hstep n).2.2.1 : (1 : ℝ≥0∞) ≤ l n)).ne'
      rw [ae_restrict_iff' measurableSet_Ici]
      filter_upwards [ae_all_iff.2 hae_n,
        compl_mem_ae_iff.2 ((Set.countable_range (Nat.cast : ℕ → ℝ)).measure_zero volume)]
        with t ht_all ht_ncast ht0
      rcases lt_or_eq_of_le (Nat.floor_le ht0) with hlt | heq
      · exact ht_all ⌊t⌋₊ ⟨hlt, Nat.lt_floor_add_one t⟩
      · exact absurd ⟨⌊t⌋₊, heq⟩ ht_ncast
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hgeom (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ N := by
      induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have hδ_sum (m n : ℕ) : ∑ k ∈ Finset.Icc m n, δ k ≤ ε := by
      have h1 : ∑ k ∈ Finset.Icc m n, δ k ≤ ∑ k ∈ Finset.range (n + 1), δ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.2 (Nat.lt_succ_of_le
          (Finset.mem_Icc.1 hk).2)) fun k _ _ ↦ (hδ_pos k).le
      have h2 : ∑ k ∈ Finset.range (n + 1), δ k =
          ε' * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (k + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [δ, div_eq_mul_inv]
      rw [h2, hgeom] at h1; have hnonneg : 0 ≤ ε' * (1 / 2 : ℝ) ^ (n + 1) := by positivity
      have h1' : ∑ k ∈ Finset.Icc m n, δ k ≤ ε' - ε' * (1 / 2 : ℝ) ^ (n + 1) := by linarith
      linarith
    set n₁ : ℕ := ⌊t₁⌋₊; set n₂ : ℕ := ⌊t₂⌋₊
    have ht₁_Icc : t₁ ∈ Icc (n₁ : ℝ) ((n₁ : ℝ) + 1) :=
      ⟨Nat.floor_le ht₁, (Nat.lt_floor_add_one t₁).le⟩
    have ht₂_Icc : t₂ ∈ Icc (n₂ : ℝ) ((n₂ : ℝ) + 1) :=
      ⟨Nat.floor_le ht₂, (Nat.lt_floor_add_one t₂).le⟩
    rcases eq_or_lt_of_le (Nat.floor_mono ht₁₂) with heq_n | hlt_n
    · have ht₂' : t₂ ∈ Icc (n₁ : ℝ) ((n₁ : ℝ) + 1) := by simpa only [n₁, n₂, heq_n] using ht₂_Icc
      have hng := (hstep n₁).2.2.2.2.2.2 t₁ ht₁_Icc t₂ ht₂' ht₁₂
      rw [← hγ_eq n₁ ht₁_Icc, ← hγ_eq n₁ ht₂', dist_comm] at hng
      linarith [show δ n₁ ≤ ε by simpa using hδ_sum n₁ n₁]
    · have h1 : dist (γ t₁) (pt (n₁ + 1)) - δ n₁ ≤ u (γ t₁) - u (pt (n₁ + 1)) := by
        have h :=
          (hstep n₁).2.2.2.2.2.2 t₁ ht₁_Icc ((n₁ : ℝ) + 1) (right_mem_Icc.2 (by linarith)) ht₁_Icc.2
        rwa [← hγ_eq n₁ ht₁_Icc, (hstep n₁).2.2.2.2.1] at h
      have h2 : dist (pt n₂) (γ t₂) - δ n₂ ≤ u (pt n₂) - u (γ t₂) := by
        have h :=
          (hstep n₂).2.2.2.2.2.2 (n₂ : ℝ) (left_mem_Icc.2 (by linarith)) t₂ ht₂_Icc ht₂_Icc.1
        rwa [(hstep n₂).2.2.2.1, ← hγ_eq n₂ ht₂_Icc] at h
      have hmid_u (m : ℕ) (hm : n₁ + 1 ≤ m) :
          ∑ k ∈ Finset.Ico (n₁ + 1) m, (u (pt k) - u (pt (k + 1))) =
            u (pt (n₁ + 1)) - u (pt m) := by
        induction m, hm using Nat.le_induction with
        | base => simp | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
      have hmid_le : ∑ k ∈ Finset.Ico (n₁ + 1) n₂, (dist (pt k) (pt (k + 1)) - δ k) ≤
          u (pt (n₁ + 1)) - u (pt n₂) := by
        rw [← hmid_u n₂ (Nat.succ_le_of_lt hlt_n)]
        exact Finset.sum_le_sum fun k _ ↦ by linarith [(hstep k).1, (hstep k).2.1, hδ_pos k]
      have htri_mid (m : ℕ) (hm : n₁ + 1 ≤ m) :
          dist (pt (n₁ + 1)) (pt m) ≤ ∑ k ∈ Finset.Ico (n₁ + 1) m, dist (pt k) (pt (k + 1)) := by
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk]
          exact (dist_triangle _ (pt k) _).trans (add_le_add_left ih _)
      have htri : dist (γ t₂) (γ t₁) ≤ dist (γ t₁) (pt (n₁ + 1)) +
          (∑ k ∈ Finset.Ico (n₁ + 1) n₂, dist (pt k) (pt (k + 1))) + dist (pt n₂) (γ t₂) := by
        rw [dist_comm]
        linarith [dist_triangle4 (γ t₁) (pt (n₁ + 1)) (pt n₂) (γ t₂),
          htri_mid n₂ (Nat.succ_le_of_lt hlt_n)]
      have hsum_δ_eq :
          δ n₁ + (∑ k ∈ Finset.Ico (n₁ + 1) n₂, δ k) + δ n₂ = ∑ k ∈ Finset.Icc n₁ n₂, δ k := by
        have hIcc : Finset.Icc n₁ n₂ = insert n₁ (insert n₂ (Finset.Ico (n₁ + 1) n₂)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]; ring
      have hsum_split : ∑ k ∈ Finset.Ico (n₁ + 1) n₂, (dist (pt k) (pt (k + 1)) - δ k) =
          (∑ k ∈ Finset.Ico (n₁ + 1) n₂, dist (pt k) (pt (k + 1))) -
          ∑ k ∈ Finset.Ico (n₁ + 1) n₂, δ k := Finset.sum_sub_distrib _ _
      linarith [hδ_sum n₁ n₂]
  · have hpt_drop (n : ℕ) : u (pt n) ≤ u y₀ - (3 / 4 : ℝ) * (n : ℝ) := by
      induction n with
      | zero => simp [pt]
      | succ n ih =>
        have : δ n ≤ 1 := (div_le_one (by positivity)).2 (hε'1.trans (one_le_pow₀ (by norm_num)))
        have := (hstep n).2.1; push_cast; linarith
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_id.const_mul_atTop
      (by norm_num : (0 : ℝ) < 3 / 4)).atTop_add (tendsto_const_nhds (x := (-7 / 4 : ℝ))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    set n : ℕ := ⌊t⌋₊
    have ht_Icc : t ∈ Icc (n : ℝ) ((n : ℝ) + 1) := ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
    have hng := (hstep n).2.2.2.2.2.2 (n : ℝ)
      (left_mem_Icc.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])) t ht_Icc ht_Icc.1
    rw [(hstep n).2.2.2.1, ← hγ_eq n ht_Icc] at hng
    have hδ_le1 : δ n ≤ 1 := (div_le_one (by positivity)).2 (hε'1.trans (one_le_pow₀ (by norm_num)))
    have hd_lip := lip1_sub_le hulip.lipschitzOnWith (mem_univ y₀) (mem_univ (γ t))
    have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hdrop := hpt_drop n; have hd_nn : 0 ≤ dist (pt n) (γ t) := dist_nonneg
    change (3 / 4 : ℝ) * id t + (-7 / 4 : ℝ) ≤ dist y₀ (γ t); dsimp only [id]; linarith

end EpsNegativeGradient

section StrongViscosity

private lemma exists_unitSpeed_segment_of_negativeGradientCurveOn {Y : Type*} [MetricSpace Y]
    {u : Y → ℝ} {y : Y} {r : ℝ} (hr : 0 < r) {γ : ℝ → Y} (hγ0 : γ 0 = y)
    (hγ : IsNegativeGradientCurveOn u γ (Icc 0 r)) :
    ∃ (L : ℝ) (g : ℝ → Y), 0 < L ∧ g 0 = y ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (g s) (g t) = |s - t|) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t → u (g s) - u (g t) = t - s) := by
  obtain ⟨hreg, hneg⟩ := (isNegativeGradientCurveOn_def u γ (Icc 0 r)).mp hγ
  obtain ⟨_, _, hcont, hrect, hae⟩ := (isRegularCurveOn_def γ (Icc 0 r)).mp hreg
  have hBV : BoundedVariationOn γ (Icc 0 r) := hrect 0 r Subset.rfl
  have hvar_eq : ∀ a ∈ Icc 0 r, ∀ b ∈ Icc 0 r, a ≤ b →
      eVariationOn γ (Icc a b) = edist (γ a) (γ b) := fun a ha b hb hab ↦ by
    refine le_antisymm ?_ (eVariationOn.edist_le γ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab))
    rw [eVariationOn]; refine iSup_le fun ⟨n, v, hv_mono, hv_mem⟩ ↦ ?_
    cases n with
    | zero => simp
    | succ m =>
      have hvin (i) : v i ∈ Icc 0 r := Icc_subset_Icc ha.1 hb.2 (hv_mem i)
      have hterm : ∀ i ∈ Finset.range (m + 1),
          edist (γ (v (i + 1))) (γ (v i)) = ENNReal.ofReal (u (γ (v i)) - u (γ (v (i + 1)))) :=
        fun i _ ↦ by
          rw [edist_dist, hneg (v i) (hvin i) (v (i + 1)) (hvin (i + 1)) (hv_mono (Nat.le_succ i))]
      have hnn : ∀ i ∈ Finset.range (m + 1), 0 ≤ u (γ (v i)) - u (γ (v (i + 1))) := fun i _ ↦ by
        rw [hneg (v i) (hvin i) (v (i + 1)) (hvin (i + 1)) (hv_mono (Nat.le_succ i))]
        exact dist_nonneg
      have hsum : ∑ i ∈ Finset.range (m + 1), edist (γ (v (i + 1))) (γ (v i)) =
          ENNReal.ofReal (u (γ (v 0)) - u (γ (v (m + 1)))) := by
        rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hnn,
          Finset.sum_range_sub' (fun i ↦ u (γ (v i))) (m + 1)]
      have h0 : u (γ (v 0)) ≤ u (γ a) := by
        linarith [hneg a ha (v 0) (hvin 0) (hv_mem 0).1, dist_nonneg (x := γ (v 0)) (y := γ a)]
      have h1 : u (γ b) ≤ u (γ (v (m + 1))) := by
        linarith [hneg (v (m + 1)) (hvin (m + 1)) b hb (hv_mem (m + 1)).2,
          dist_nonneg (x := γ b) (y := γ (v (m + 1)))]
      rw [hsum, edist_dist, dist_comm]
      exact ENNReal.ofReal_le_ofReal (by linarith [hneg a ha b hb hab])
  set L : ℝ := (eVariationOn γ (Icc 0 r)).toReal
  have hL_pos : 0 < L := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
    have hvar0 : eVariationOn γ (Icc 0 r) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 h0.symm).resolve_right hBV
    have hconst : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 r, γ s = γ t := fun s hs t ht ↦
      edist_eq_zero.1 (nonpos_iff_eq_zero.1 (hvar0 ▸ eVariationOn.edist_le γ hs ht))
    have hnull : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc 0 r)), t ∉ Ioo 0 r := by
      filter_upwards [hae] with t ht hm
      refine ht (TauCeti.metricDerivative_eq_of_tendsto (Tendsto.congr' ?_ tendsto_const_nhds))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hm)] with s _ hs
      rw [hconst s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self hm),
        edist_self, ENNReal.zero_div]
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hnull
    have hvol0 : MeasureTheory.volume (Ioo 0 r) = 0 :=
      measure_mono_null (fun t ht ↦ by simpa [ht.1.le, ht.2.le] using ht) hnull
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hvol0; linarith
  let g : ℝ → Y := naturalParameterization γ (Icc 0 r) 0
  let s : ℝ → ℝ := variationOnFromTo γ (Icc 0 r) 0
  have hs_img := hBV.image_variationOnFromTo_Icc hcont hr.le
  have hs_mono := variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn (left_mem_Icc.2 hr.le)
  have hord : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
      u (g a) - u (g b) = b - a ∧ dist (g a) (g b) = b - a := fun a ha b hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt; · simp
    · obtain ⟨t₁, ht₁, hst₁⟩ : a ∈ s '' Icc 0 r := hs_img.symm ▸ ha
      obtain ⟨t₂, ht₂, hst₂⟩ : b ∈ s '' Icc 0 r := hs_img.symm ▸ hb
      have ht₁₂ : t₁ < t₂ := lt_of_not_ge fun hle ↦ (hs_mono ht₂ ht₁ hle).not_gt (by linarith)
      have hg₁ : g a = γ t₁ := by
        have h := hBV.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
          (left_mem_Icc.2 hr.le) ht₁
        change naturalParameterization γ (Icc 0 r) 0 (s t₁) = γ t₁ at h; rw [hst₁] at h; exact h
      have hg₂ : g b = γ t₂ := by
        have h := hBV.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
          (left_mem_Icc.2 hr.le) ht₂
        change naturalParameterization γ (Icc 0 r) 0 (s t₂) = γ t₂ at h; rw [hst₂] at h; exact h
      have hba : b - a = dist (γ t₁) (γ t₂) := by
        rw [← hst₂, ← hst₁, variationOnFromTo.sub_right hBV.locallyBoundedVariationOn
          (left_mem_Icc.2 hr.le) ht₂ ht₁, variationOnFromTo.eq_of_le γ (Icc 0 r) ht₁₂.le,
          inter_eq_right.2 (Icc_subset_Icc ht₁.1 ht₂.2), hvar_eq t₁ ht₁ t₂ ht₂ ht₁₂.le,
          edist_dist, ENNReal.toReal_ofReal dist_nonneg]
      rw [hg₁, hg₂, hba, dist_comm]; exact ⟨hneg t₁ ht₁ t₂ ht₂ ht₁₂.le, rfl⟩
  refine ⟨L, g, hL_pos,
    (hBV.locallyBoundedVariationOn.naturalParameterization_zero (left_mem_Icc.2 hr.le)).trans hγ0,
    fun a ha b hb ↦ ?_, fun a ha b hb hab ↦ (hord a ha b hb hab).1⟩
  rcases le_total a b with hab | hba
  · rw [(hord a ha b hb hab).2, abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
  · rw [dist_comm, (hord b hb a ha hba).2, abs_of_nonneg (sub_nonneg.2 hba)]

/-- For a 1-Lipschitz function, strong viscosity is equivalent to local negative gradient curves. -/
theorem isStrongMetricViscositySolution_iff_exists_negativeGradientCurveOn {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ}
    (hulip : LipschitzWith 1 u) :
    IsStrongMetricViscositySolution u ↔
      ∀ y : Y, ∃ r > 0, ∃ γ : ℝ → Y, γ 0 = y ∧ IsNegativeGradientCurveOn u γ (Icc 0 r) := by
  rw [isStrongMetricViscositySolution_def, isStrongMetricViscositySolutionOn_def]
  refine ⟨fun ⟨_, h⟩ y ↦ (by
      obtain ⟨r, hr, γ, h0, -, hγ⟩ := h y (mem_univ y); exact ⟨r, hr, γ, h0, hγ⟩),
    fun h ↦ ⟨isMetricViscositySolution_iff_lipschitzWith_and_sphere_nonempty.2 ⟨hulip, fun y ↦ ?_⟩,
      fun y _ ↦ by obtain ⟨r, hr, γ, h0, hγ⟩ := h y; exact ⟨r, hr, γ, h0, mapsTo_univ _ _, hγ⟩⟩⟩
  obtain ⟨r, hr, γ, hγ0, hγ⟩ := h y
  obtain ⟨L, g, hL, hg0, hg_dist, hg_u⟩ :=
    exists_unitSpeed_segment_of_negativeGradientCurveOn hr hγ0 hγ
  have hL_sph : g L ∈ Metric.sphere y L := by
    rw [Metric.mem_sphere, ← hg0, hg_dist L (right_mem_Icc.2 hL.le) 0 (left_mem_Icc.2 hL.le),
      sub_zero, abs_of_pos hL]
  have hne : (Metric.sphere y L).Nonempty := ⟨g L, hL_sph⟩
  have : Nonempty (Metric.sphere y L) := hne.to_subtype
  have hle := ciInf_le
    (bddBelow_sphere_add_dist (mem_univ y) (subset_univ _) hulip.lipschitzOnWith) ⟨g L, hL_sph⟩
  have huL := hg_u 0 (left_mem_Icc.2 hL.le) L (right_mem_Icc.2 hL.le) hL.le
  rw [hg0, sub_zero] at huL; have hdy : dist (g L) y = L := Metric.mem_sphere.1 hL_sph
  exact ⟨L, hL, hne, le_antisymm (le_iInf_sphere_of_lipschitzOnWith (mem_univ y) (subset_univ _)
    hulip.lipschitzOnWith hne) (by linarith)⟩

private def IsPartialNegRay {Y : Type*} [PseudoMetricSpace Y] (u : Y → ℝ) (y₀ : Y) (T : ℝ)
    (γ : ℝ → Y) : Prop :=
  0 ≤ T ∧ γ 0 = y₀ ∧ (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (γ s) (γ t) = |s - t|) ∧
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → u (γ s) - u (γ t) = t - s

private lemma isPartialNegRay_zero {Y : Type*} [PseudoMetricSpace Y] (u : Y → ℝ) (y₀ : Y) :
    IsPartialNegRay u y₀ 0 (fun _ ↦ y₀) :=
  ⟨le_rfl, rfl, fun s hs t ht ↦ by simp [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1],
    fun s hs t ht _ ↦ by simp [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]⟩

private lemma chain_partialNegRay_agree {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ} {y₀ : Y}
    {C : Set {p : ℝ × (ℝ → Y) // IsPartialNegRay u y₀ p.1 p.2}}
    (hC : IsChain (fun a b ↦ a.1.1 ≤ b.1.1 ∧ EqOn a.1.2 b.1.2 (Icc 0 a.1.1)) C)
    {p q} (hp : p ∈ C) (hq : q ∈ C) (hpq : p.1.1 ≤ q.1.1) : EqOn p.1.2 q.1.2 (Icc 0 p.1.1) := by
  by_cases hne : p = q; · subst hne; exact eqOn_refl _ _
  rcases hC hp hq hne with h1 | h2; exacts [h1.2, (le_antisymm hpq h2.1) ▸ h2.2.symm]

private lemma exists_ub_partialNegRay {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {u : Y → ℝ} (hulip : LipschitzWith 1 u) {y₀ : Y}
    {C : Set {p : ℝ × (ℝ → Y) // IsPartialNegRay u y₀ p.1 p.2}}
    (hC : IsChain (fun a b ↦ a.1.1 ≤ b.1.1 ∧ EqOn a.1.2 b.1.2 (Icc 0 a.1.1)) C)
    (hC_ne : C.Nonempty) (hS_bdd : BddAbove ((fun p ↦ p.1.1) '' C)) :
    ∃ ub : {p : ℝ × (ℝ → Y) // IsPartialNegRay u y₀ p.1 p.2},
      ∀ a ∈ C, a.1.1 ≤ ub.1.1 ∧ EqOn a.1.2 ub.1.2 (Icc 0 a.1.1) := by
  let S := (fun p : {p : ℝ × (ℝ → Y) // IsPartialNegRay u y₀ p.1 p.2} ↦ p.1.1) '' C
  have hS_ne : S.Nonempty := hC_ne.image _; set T : ℝ := sSup S; obtain ⟨p₀, hp₀⟩ := hC_ne
  rcases eq_or_lt_of_le (p₀.2.1.trans (le_csSup hS_bdd ⟨p₀, hp₀, rfl⟩) : 0 ≤ T) with hTe | hTp
  · refine ⟨⟨(0, fun _ ↦ y₀), isPartialNegRay_zero u y₀⟩, fun p hp ↦ ?_⟩
    have hp0 : p.1.1 = 0 := le_antisymm (hTe ▸ le_csSup hS_bdd ⟨p, hp, rfl⟩) p.2.1
    exact ⟨hp0.le, fun t ht ↦ by
      have ht0 : t = 0 := le_antisymm (hp0 ▸ ht.2) ht.1; subst ht0; exact p.2.2.1⟩
  · have hex_lt : ∀ t < T, ∃ p ∈ C, t < p.1.1 := fun t ht ↦
      let ⟨_, ⟨p, hp, rfl⟩, htp⟩ := exists_lt_of_lt_csSup hS_ne ht; ⟨p, hp, htp⟩
    let γ_lt : ℝ → Y := fun t ↦ @dite _ (t < T) (Classical.propDecidable _)
      (fun ht ↦ (Classical.choose (hex_lt t ht)).1.2 t) (fun _ ↦ y₀)
    have hγ_lt_eq : ∀ q ∈ C, ∀ t ∈ Icc 0 q.1.1, t < T → γ_lt t = q.1.2 t := fun q hq t ht hlt ↦ by
      change (@dite _ (t < T) (Classical.propDecidable _)
        (fun ht ↦ (Classical.choose (hex_lt t ht)).1.2 t) (fun _ ↦ y₀)) = q.1.2 t
      rw [dite_eq_left_of_eq_true (eq_true hlt)]; set p := Classical.choose (hex_lt t hlt)
      rcases le_total p.1.1 q.1.1 with hpq | hqp
      · exact chain_partialNegRay_agree hC (Classical.choose_spec (hex_lt t hlt)).1 hq hpq
          ⟨ht.1, (Classical.choose_spec (hex_lt t hlt)).2.le⟩
      · exact (chain_partialNegRay_agree hC hq (Classical.choose_spec (hex_lt t hlt)).1 hqp ht).symm
    have hq_ex : ∀ n : ℕ, ∃ q ∈ C, T - 1 / ((n : ℝ) + 1) < q.1.1 := fun n ↦
      hex_lt _ (by linarith [one_div_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)])
    choose q hqC hq_gt using hq_ex
    have hlow : Tendsto (fun n : ℕ ↦ T - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 T) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := T)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hq_lim : Tendsto (fun n ↦ (q n).1.1) atTop (𝓝 T) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n ↦ (hq_gt n).le) fun n ↦ le_csSup hS_bdd ⟨q n, hqC n, rfl⟩
    have hq_cauchy : CauchySeq (fun n ↦ (q n).1.2 (q n).1.1) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hq_lim.cauchySeq ε hε; refine ⟨M, fun m hm n hn ↦ ?_⟩
      rcases le_total (q m).1.1 (q n).1.1 with hle | hle
      · rw [chain_partialNegRay_agree hC (hqC m) (hqC n) hle (right_mem_Icc.2 (q m).2.1),
          (q n).2.2.2.1 _ (Icc_subset_Icc_right hle (right_mem_Icc.2 (q m).2.1)) _
            (right_mem_Icc.2 (q n).2.1), ← Real.dist_eq]; exact hM m hm n hn
      · rw [chain_partialNegRay_agree hC (hqC n) (hqC m) hle (right_mem_Icc.2 (q n).2.1),
          (q m).2.2.2.1 _ (right_mem_Icc.2 (q m).2.1) _
            (Icc_subset_Icc_right hle (right_mem_Icc.2 (q n).2.1)), ← Real.dist_eq]
        exact hM m hm n hn
    obtain ⟨y_end, hy_end⟩ := cauchySeq_tendsto_of_complete hq_cauchy
    let γ_sup : ℝ → Y := fun t ↦ @ite _ (t < T) (Classical.propDecidable _) (γ_lt t) y_end
    have hγ_sup_eq : ∀ p ∈ C, EqOn p.1.2 γ_sup (Icc 0 p.1.1) := fun p hp t ht ↦ by
      have hp_leT : p.1.1 ≤ T := le_csSup hS_bdd ⟨p, hp, rfl⟩
      rcases lt_or_eq_of_le (ht.2.trans hp_leT) with hlt | heq
      · change p.1.2 t = @ite _ (t < T) (Classical.propDecidable _) (γ_lt t) y_end
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; exact (hγ_lt_eq p hp t ht hlt).symm
      · have hpT : p.1.1 = T := le_antisymm hp_leT (heq.symm ▸ ht.2)
        change p.1.2 t = @ite _ (t < T) (Classical.propDecidable _) (γ_lt t) y_end
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 heq.ge))]
        have hp_lip : LipschitzOnWith 1 p.1.2 (Icc 0 p.1.1) := LipschitzOnWith.of_dist_le_mul
          fun a ha b hb ↦ by rw [p.2.2.2.1 a ha b hb, NNReal.coe_one, one_mul, Real.dist_eq]
        have hq_in (n : ℕ) : (q n).1.1 ∈ Icc 0 p.1.1 :=
          ⟨(q n).2.1, hpT.symm ▸ le_csSup hS_bdd ⟨q n, hqC n, rfl⟩⟩
        have hlim_p : Tendsto (fun n ↦ p.1.2 (q n).1.1) atTop (𝓝 (p.1.2 t)) :=
          (hp_lip.continuousOn t ht).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (heq ▸ hq_lim)
              (Eventually.of_forall hq_in))
        have hcongr : (fun n ↦ (q n).1.2 (q n).1.1) = (fun n ↦ p.1.2 (q n).1.1) := funext
          fun n ↦ chain_partialNegRay_agree hC (hqC n) hp (hq_in n).2 (right_mem_Icc.2 (q n).2.1)
        exact tendsto_nhds_unique hlim_p (hcongr ▸ hy_end)
    have h_seq_lim : ∀ s ∈ Icc 0 T, Tendsto (fun n ↦ (q n).1.2 (min s (q n).1.1)) atTop
        (𝓝 (γ_sup s)) := fun s hs ↦ by
      rcases lt_or_eq_of_le hs.2 with hsT | rfl
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_order.1 hq_lim).1 s hsT] with n hn
        rw [min_eq_left hn.le, hγ_sup_eq (q n) (hqC n) ⟨hs.1, hn.le⟩]
      · have heq_fn : (fun n ↦ (q n).1.2 (min T (q n).1.1)) = (fun n ↦ (q n).1.2 (q n).1.1) :=
          funext fun n ↦ by rw [min_eq_right (le_csSup hS_bdd ⟨q n, hqC n, rfl⟩)]
        have hγT : γ_sup T = y_end := by
          change @ite _ (T < T) (Classical.propDecidable _) (γ_lt T) y_end = y_end
          exact ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl T))
        rwa [heq_fn, hγT]
    refine ⟨⟨(T, γ_sup), hTp.le, ?_, fun s hs t ht ↦ ?_, fun s hs t ht hst ↦ ?_⟩,
      fun p hp ↦ ⟨le_csSup hS_bdd ⟨p, hp, rfl⟩, hγ_sup_eq p hp⟩⟩
    · change γ_sup 0 = y₀; rw [← hγ_sup_eq p₀ hp₀ (left_mem_Icc.2 p₀.2.1), p₀.2.2.1]
    · have hdist_n : (fun n ↦ dist ((q n).1.2 (min s (q n).1.1))
          ((q n).1.2 (min t (q n).1.1))) = (fun n ↦ |min s (q n).1.1 - min t (q n).1.1|) :=
        funext fun n ↦ (q n).2.2.2.1 _ ⟨le_min hs.1 (q n).2.1, min_le_right _ _⟩
          _ ⟨le_min ht.1 (q n).2.1, min_le_right _ _⟩
      have hlim2 : Tendsto (fun n ↦ |min s (q n).1.1 - min t (q n).1.1|) atTop (𝓝 |s - t|) :=
        (continuous_abs.tendsto (s - t)).comp <| by
          have hm := ((tendsto_const_nhds (x := s)).min hq_lim).sub
            ((tendsto_const_nhds (x := t)).min hq_lim)
          rwa [min_eq_left hs.2, min_eq_left ht.2] at hm
      exact tendsto_nhds_unique (hdist_n ▸ (h_seq_lim s hs).dist (h_seq_lim t ht)) hlim2
    · have hu_n : (fun n ↦ u ((q n).1.2 (min s (q n).1.1)) -
          u ((q n).1.2 (min t (q n).1.1))) = (fun n ↦ min t (q n).1.1 - min s (q n).1.1) :=
        funext fun n ↦ (q n).2.2.2.2 _ ⟨le_min hs.1 (q n).2.1, min_le_right _ _⟩
          _ ⟨le_min ht.1 (q n).2.1, min_le_right _ _⟩ (min_le_min_right _ hst)
      have hlim1 := ((hulip.continuous.tendsto _).comp (h_seq_lim s hs)).sub
        ((hulip.continuous.tendsto _).comp (h_seq_lim t ht))
      have hlim2 := ((tendsto_const_nhds (x := t)).min hq_lim).sub
        ((tendsto_const_nhds (x := s)).min hq_lim)
      rw [min_eq_left ht.2, min_eq_left hs.2] at hlim2
      exact tendsto_nhds_unique (hu_n ▸ hlim1) hlim2

private lemma exists_ray_of_unbounded_partialNegRay {Y : Type*} [PseudoMetricSpace Y]
    {u : Y → ℝ} {y₀ : Y} {C : Set {p : ℝ × (ℝ → Y) // IsPartialNegRay u y₀ p.1 p.2}}
    (hC : IsChain (fun a b ↦ a.1.1 ≤ b.1.1 ∧ EqOn a.1.2 b.1.2 (Icc 0 a.1.1)) C)
    (hUnb : ¬ BddAbove ((fun p ↦ p.1.1) '' C)) :
    ∃ γ : ℝ → Y, γ 0 = y₀ ∧ IsUnitSpeedNegativeGradientRay u γ := by
  rw [not_bddAbove_iff] at hUnb
  have hex : ∀ n : ℕ, ∃ p ∈ C, (n : ℝ) < p.1.1 := fun n ↦
    let ⟨_, ⟨p, hp, rfl⟩, hnp⟩ := hUnb (n : ℝ); ⟨p, hp, hnp⟩
  choose p hpC hp_gt using hex
  let γ_ray : ℝ → Y := fun t ↦ (p (⌊t⌋₊ + 1)).1.2 t
  have hray_eq : ∀ q ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ q.1.1 → γ_ray t = q.1.2 t := fun q hq t ht0 htq ↦ by
    have ht_lt : t < (p (⌊t⌋₊ + 1)).1.1 := by
      have hp1 := hp_gt (⌊t⌋₊ + 1); push_cast at hp1; linarith [Nat.lt_floor_add_one t]
    rcases le_total (p (⌊t⌋₊ + 1)).1.1 q.1.1 with hpq | hqp
    · exact chain_partialNegRay_agree hC (hpC _) hq hpq ⟨ht0, ht_lt.le⟩
    · exact (chain_partialNegRay_agree hC hq (hpC _) hqp ⟨ht0, htq⟩).symm
  have hpair : ∀ s ≥ 0, ∀ t ≥ 0, ∃ N : ℕ, s ≤ (p N).1.1 ∧ t ≤ (p N).1.1 ∧
      γ_ray s = (p N).1.2 s ∧ γ_ray t = (p N).1.2 t := fun s hs t ht ↦ by
    set N : ℕ := max (⌊s⌋₊ + 1) (⌊t⌋₊ + 1)
    have h1 : ((⌊s⌋₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    have h2 : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (le_max_right _ _)
    push_cast at h1 h2
    have hsN : s ≤ (p N).1.1 := by linarith [Nat.lt_floor_add_one s, hp_gt N]
    have htN : t ≤ (p N).1.1 := by linarith [Nat.lt_floor_add_one t, hp_gt N]
    exact ⟨N, hsN, htN, hray_eq (p N) (hpC N) s hs hsN, hray_eq (p N) (hpC N) t ht htN⟩
  refine ⟨γ_ray, by simpa [γ_ray] using (p 1).2.2.1, ?_, fun s hs t ht hst ↦ ?_⟩
  · rw [isUnitSpeedRay_def, isRay_iff_pos_dist]
    have h01 : dist (γ_ray 0) (γ_ray 1) = 1 := by
      obtain ⟨N, hsN, htN, h1, h2⟩ := hpair 0 le_rfl 1 zero_le_one
      rw [h1, h2, (p N).2.2.2.1 0 ⟨le_rfl, hsN⟩ 1 ⟨zero_le_one, htN⟩]; norm_num
    refine ⟨⟨by linarith, fun s hs t ht ↦ ?_⟩, h01⟩
    obtain ⟨N, hsN, htN, h1, h2⟩ := hpair s hs t ht
    rw [h01, mul_one, h1, h2]; exact (p N).2.2.2.1 s ⟨hs, hsN⟩ t ⟨ht, htN⟩
  · obtain ⟨N, hsN, htN, h1, h2⟩ := hpair s hs t ht
    rw [h1, h2, (p N).2.2.2.2 s ⟨hs, hsN⟩ t ⟨ht, htN⟩ hst,
      (p N).2.2.2.1 t ⟨ht, htN⟩ s ⟨hs, hsN⟩, abs_of_nonneg (sub_nonneg.2 hst)]

private lemma extend_partialNegRay {Y : Type*} [PseudoMetricSpace Y] {u : Y → ℝ}
    (hulip : LipschitzWith 1 u) {y₀ : Y} {T : ℝ} {γ : ℝ → Y} (hp : IsPartialNegRay u y₀ T γ)
    {L : ℝ} (hL : 0 < L) {g : ℝ → Y} (hg0 : g 0 = γ T)
    (hg_dist : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (g s) (g t) = |s - t|)
    (hg_u : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t → u (g s) - u (g t) = t - s) :
    let γ_ext : ℝ → Y := fun t ↦ @ite _ (t ≤ T) (Classical.propDecidable _) (γ t) (g (t - T))
    IsPartialNegRay u y₀ (T + L) γ_ext ∧ EqOn γ γ_ext (Icc 0 T) := by
  intro γ_ext
  have hγ_le (t : ℝ) (ht : t ≤ T) : γ_ext t = γ t := ite_eq_left_of_eq_true _ _ (eq_true ht)
  have hγ_gt (t : ℝ) (ht : T < t) : γ_ext t = g (t - T) :=
    ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 ht))
  have hu_ext : ∀ s ∈ Icc 0 (T + L), ∀ t ∈ Icc 0 (T + L), s ≤ t →
      u (γ_ext s) - u (γ_ext t) = t - s := fun s hs t ht hst ↦ by
    rcases le_or_gt t T with htm | hmt
    · rw [hγ_le s (hst.trans htm), hγ_le t htm]
      exact hp.2.2.2 s ⟨hs.1, hst.trans htm⟩ t ⟨ht.1, htm⟩ hst
    · rcases le_or_gt s T with hsm | hms
      · rw [hγ_le s hsm, hγ_gt t hmt]
        have h1 := hp.2.2.2 s ⟨hs.1, hsm⟩ T (right_mem_Icc.2 hp.1) hsm
        have h2 :=
          hg_u 0 (left_mem_Icc.2 hL.le) (t - T) ⟨by linarith, by linarith [ht.2]⟩ (by linarith)
        rw [hg0, sub_zero] at h2; linarith
      · rw [hγ_gt s hms, hγ_gt t hmt]
        have := hg_u (s - T) ⟨by linarith, by linarith [hs.2]⟩ (t - T)
          ⟨by linarith, by linarith [ht.2]⟩ (sub_le_sub_right hst T); linarith
  refine ⟨⟨by linarith [hp.1], by rw [hγ_le 0 hp.1, hp.2.1], fun s hs t ht ↦ ?_, hu_ext⟩,
    fun t ht ↦ (hγ_le t ht.2).symm⟩
  · wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    rcases le_or_gt t T with htm | hmt
    · rw [hγ_le s (hst.trans htm), hγ_le t htm]
      exact hp.2.2.1 s ⟨hs.1, hst.trans htm⟩ t ⟨ht.1, htm⟩
    · rcases le_or_gt s T with hsm | hms
      · have hd_ge : t - s ≤ dist (γ_ext s) (γ_ext t) := by
          linarith [lip1_sub_le hulip.lipschitzOnWith (mem_univ (γ_ext s)) (mem_univ (γ_ext t)),
            hu_ext s hs t ht hst]
        have h1 : dist (γ_ext s) (γ T) = T - s := by
          rw [hγ_le s hsm, hp.2.2.1 s ⟨hs.1, hsm⟩ T (right_mem_Icc.2 hp.1),
            abs_of_nonpos (sub_nonpos.2 hsm), neg_sub]
        have h2 : dist (γ T) (γ_ext t) = t - T := by
          rw [hγ_gt t hmt, ← hg0, hg_dist 0 (left_mem_Icc.2 hL.le) (t - T)
            ⟨by linarith, by linarith [ht.2]⟩, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
        have hd_le : dist (γ_ext s) (γ_ext t) ≤ t - s := by
          linarith [dist_triangle (γ_ext s) (γ T) (γ_ext t)]
        rw [le_antisymm hd_le hd_ge, abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
      · rw [hγ_gt s hms, hγ_gt t hmt, hg_dist (s - T) ⟨by linarith, by linarith [hs.2]⟩
          (t - T) ⟨by linarith, by linarith [ht.2]⟩, sub_sub_sub_cancel_right]

/-- For a 1-Lipschitz function on a complete length space, strong viscosity is equivalent to
admitting a unit-speed negative gradient ray from every point (Section 4, L753). -/
theorem isStrongMetricViscositySolution_iff_exists_unitSpeedNegativeGradientRay {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ}
    (hulip : LipschitzWith 1 u) :
    IsStrongMetricViscositySolution u ↔
      ∀ y : Y, ∃ γ : ℝ → Y, γ 0 = y ∧ IsUnitSpeedNegativeGradientRay u γ := by
  rw [isStrongMetricViscositySolution_iff_exists_negativeGradientCurveOn hulip]
  refine ⟨fun hloc y₀ ↦ ?_, fun hray y₀ ↦ ?_⟩
  · let P := {p : ℝ × (ℝ → Y) // IsPartialNegRay u y₀ p.1 p.2}
    let rel : P → P → Prop := fun a b ↦ a.1.1 ≤ b.1.1 ∧ EqOn a.1.2 b.1.2 (Icc 0 a.1.1)
    by_cases hUnb : ∃ C : Set P, IsChain rel C ∧ C.Nonempty ∧ ¬ BddAbove ((fun p : P ↦ p.1.1) '' C)
    · obtain ⟨C, hC, -, hU⟩ := hUnb; exact exists_ray_of_unbounded_partialNegRay hC hU
    push Not at hUnb; have : Nonempty P := ⟨⟨(0, fun _ ↦ y₀), isPartialNegRay_zero u y₀⟩⟩
    obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded
      (fun C hC hC_ne ↦ exists_ub_partialNegRay hulip hC hC_ne (hUnb C hC hC_ne))
      fun hab hbc ↦ ⟨hab.1.trans hbc.1,
        fun t ht ↦ (hab.2 ht).trans (hbc.2 (Icc_subset_Icc_right hab.1 ht))⟩
    obtain ⟨r, hr, γ₁, hγ₁0, hγ₁⟩ := hloc (m.1.2 m.1.1)
    obtain ⟨L, g, hL, hg0, hg_dist, hg_u⟩ :=
      exists_unitSpeed_segment_of_negativeGradientCurveOn hr hγ₁0 hγ₁
    obtain ⟨h_ext, heq_ext⟩ := extend_partialNegRay hulip m.2 hL hg0 hg_dist hg_u
    exact False.elim (by linarith [(hm ⟨(m.1.1 + L, _), h_ext⟩ ⟨by linarith, heq_ext⟩).1])
  · obtain ⟨γ, hγ0, hγ⟩ := hray y₀; refine ⟨1, one_pos, γ, hγ0, ?_⟩
    rw [isNegativeGradientCurveOn_def, isRegularCurveOn_def]
    obtain ⟨⟨⟨hreg, -⟩, -⟩, hneg⟩ := (isUnitSpeedNegativeGradientRay_def u γ).mp hγ
    obtain ⟨_, _, hcont, hrect, hae⟩ := (isRegularCurveOn_def γ (Ici 0)).mp hreg
    refine ⟨⟨ordConnected_Icc,
      ⟨0, left_mem_Icc.2 zero_le_one, 1, right_mem_Icc.2 zero_le_one, zero_ne_one⟩,
      hcont.mono Icc_subset_Ici_self, fun a b hab ↦ hrect a b (hab.trans Icc_subset_Ici_self),
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hae⟩,
      fun t₁ ht₁ t₂ ht₂ hle ↦ hneg t₁ ht₁.1 t₂ ht₂.1 hle⟩

/-- Any strong metric viscosity solution admits a unit-speed negative gradient ray from every
point (Section 4, L753). -/
theorem IsStrongMetricViscositySolution.exists_unitSpeedNegativeGradientRay {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ}
    (hu : IsStrongMetricViscositySolution u) (y : Y) :
    ∃ γ : ℝ → Y, γ 0 = y ∧ IsUnitSpeedNegativeGradientRay u γ :=
  (isStrongMetricViscositySolution_iff_exists_unitSpeedNegativeGradientRay
    (isMetricViscositySolution_iff_lipschitzWith_and_sphere_nonempty.1 hu.1).1).1 hu y

/-- For a 1-Lipschitz function, strong viscosity is equivalent to negative gradient rays. -/
theorem isStrongMetricViscositySolution_iff_exists_negativeGradientRay {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] [TauCeti.IsLengthSpace Y] {u : Y → ℝ}
    (hulip : LipschitzWith 1 u) :
    IsStrongMetricViscositySolution u ↔
      ∀ y : Y, ∃ γ : ℝ → Y, γ 0 = y ∧ IsNegativeGradientRay u γ := by
  rw [isStrongMetricViscositySolution_iff_exists_unitSpeedNegativeGradientRay hulip]
  refine forall_congr' fun y ↦ ⟨fun ⟨γ, h0, hγ⟩ ↦ ⟨γ, h0, hγ.isNegativeGradientRay⟩,
    fun ⟨γ, h0, hγ⟩ ↦ ?_⟩
  let c : ℝ := dist (γ 0) (γ 1); have hc : 0 < c := (isRay_iff_pos_dist.1 hγ.1).1
  let γ₁ : ℝ → Y := fun t ↦ γ (t / c)
  have hiso : IsUnitSpeedRay γ₁ := isUnitSpeedRay_iff_isIsometricRay.2 <| by
    rw [Metric.isIsometricRay_iff]; intro s hs t ht
    have hst :=
      (isRay_iff_pos_dist.1 hγ.1).2 (s / c) (div_nonneg hs hc.le) (t / c) (div_nonneg ht hc.le)
    change dist (γ (s / c)) (γ (t / c)) = |s - t|
    rw [hst, ← sub_div, abs_div, abs_of_pos hc, div_mul_cancel₀ _ hc.ne']
  exact ⟨γ₁, by simp [γ₁, h0], (isUnitSpeedNegativeGradientRay_def u γ₁).mpr
    ⟨hiso, fun t₁ ht₁ t₂ ht₂ hle ↦ hγ.2 (t₁ / c) (div_nonneg ht₁ hc.le) (t₂ / c)
      (div_nonneg ht₂ hc.le) (div_le_div_of_nonneg_right hle hc.le)⟩⟩

/-- If `d(·, y₀)` is a strong metric viscosity solution on `{y₀}ᶜ` in a complete metric space,
then every point admits a geodesic segment to `y₀` (`Remark L198–200`). -/
theorem exists_isGeodesicSegment_of_isStrongMetricViscositySolutionOn_dist_compl
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] {y₀ : Y}
    (hstrong : IsStrongMetricViscositySolutionOn (fun x ↦ dist x y₀) ({y₀}ᶜ)) (x₀ : Y) :
    ∃ γ : ℝ → Y, TauCeti.IsGeodesicSegment γ x₀ y₀ := by
  by_cases hx₀ : x₀ = y₀
  · subst hx₀; exact ⟨fun _ ↦ x₀, TauCeti.isGeodesicSegment_const x₀⟩
  let u : Y → ℝ := fun x ↦ dist x y₀
  have hulip : LipschitzWith 1 u := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [u, Real.dist_eq] using abs_dist_sub_le a b y₀
  let P := {p : ℝ × (ℝ → Y) // IsPartialNegRay u x₀ p.1 p.2}
  let rel : P → P → Prop := fun a b ↦ a.1.1 ≤ b.1.1 ∧ EqOn a.1.2 b.1.2 (Icc 0 a.1.1)
  have hT_le (p : P) : p.1.1 ≤ dist x₀ y₀ := by
    have h := p.2.2.2.2 0 (left_mem_Icc.2 p.2.1) p.1.1 (right_mem_Icc.2 p.2.1) p.2.1
    rw [p.2.2.1, sub_zero] at h
    linarith [dist_nonneg (x := p.1.2 p.1.1) (y := y₀)]
  have : Nonempty P := ⟨⟨(0, fun _ ↦ x₀), isPartialNegRay_zero u x₀⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded
    (fun C hC hC_ne ↦ exists_ub_partialNegRay hulip hC hC_ne
      ⟨dist x₀ y₀, by rintro _ ⟨p, _, rfl⟩; exact hT_le p⟩)
    fun hab hbc ↦ ⟨hab.1.trans hbc.1,
      fun t ht ↦ (hab.2 ht).trans (hbc.2 (Icc_subset_Icc_right hab.1 ht))⟩
  rcases eq_or_lt_of_le (hT_le m) with hTeq | hTlt
  · have hmT : m.1.2 m.1.1 = y₀ := by
      have h := m.2.2.2.2 0 (left_mem_Icc.2 m.2.1) m.1.1 (right_mem_Icc.2 m.2.1) m.2.1
      rw [m.2.2.1, sub_zero, hTeq] at h
      rw [hTeq]; exact dist_eq_zero.1 (by dsimp [u] at h; linarith)
    refine ⟨fun s ↦ m.1.2 (s * dist x₀ y₀),
      ⟨by simp [m.2.2.1], by simpa [hTeq] using hmT, fun s hs t ht ↦ ?_⟩⟩
    have hpos : 0 ≤ dist x₀ y₀ := dist_nonneg
    have hmul {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r * dist x₀ y₀ ∈ Icc 0 m.1.1 :=
      ⟨mul_nonneg hr.1 hpos, by rw [hTeq]; exact mul_le_of_le_one_left hpos hr.2⟩
    rw [m.2.2.2.1 _ (hmul hs) _ (hmul ht), ← sub_mul, abs_mul, abs_of_nonneg hpos]
  · have hmem_compl : m.1.2 m.1.1 ∈ ({y₀}ᶜ : Set Y) := by
      have h := m.2.2.2.2 0 (left_mem_Icc.2 m.2.1) m.1.1 (right_mem_Icc.2 m.2.1) m.2.1
      rw [m.2.2.1, sub_zero] at h
      intro heq
      have hdz : dist (m.1.2 m.1.1) y₀ = 0 := by rw [heq, dist_self]
      dsimp [u] at h; linarith
    obtain ⟨r, hr, γ₁, hγ₁0, -, hγ₁⟩ := hstrong.2 (m.1.2 m.1.1) hmem_compl
    obtain ⟨L, g, hL, hg0, hg_dist, hg_u⟩ :=
      exists_unitSpeed_segment_of_negativeGradientCurveOn hr hγ₁0 hγ₁
    obtain ⟨h_ext, heq_ext⟩ := extend_partialNegRay hulip m.2 hL hg0 hg_dist hg_u
    exact False.elim (by linarith [(hm ⟨(m.1.1 + L, _), h_ext⟩ ⟨by linarith, heq_ext⟩).1])

end StrongViscosity

end Papers.arxiv_2311_10618
