module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07039.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.MetricSpace.Cover
import TauCeti.Probability.Independence.InfinitePi

/-!
# Asymptotic Consistency for Lipschitz Interpolation and LACKI

Probabilistic uniform consistency of Lipschitz interpolation predictors (standard, feasible systems
set, and asymmetric-noise variants) and the data-driven LACKI Lipschitz constant estimator and
adaptive predictor on totally bounded input spaces.

## Main declarations

- `Papers.arxiv_2310_07039.tendsto_card_ball_of_isUniformlyDense`: local sample-count growth
  in every ball centered in `𝓧` from uniform density when `𝓧` has no isolated points.
- `Papers.arxiv_2310_07039.general_consistency`,
  `Papers.arxiv_2310_07039.general_consistency_of_isUniformlyDense`,
  `Papers.arxiv_2310_07039.general_consistency_of_isBounded`: uniform consistency in
  probability of `lipschitzInterp`.
- `Papers.arxiv_2310_07039.altLipschitzCeiling_consistency`,
  `Papers.arxiv_2310_07039.altLipschitzFloor_consistency`,
  `Papers.arxiv_2310_07039.asymLipschitzCeiling_consistency`,
  `Papers.arxiv_2310_07039.asymLipschitzFloor_consistency`: consistency of the feasible systems
  set and asymmetric-noise bounds.
- `Papers.arxiv_2310_07039.lacki_lipConst_consistency`,
  `Papers.arxiv_2310_07039.lacki_lipConst_consistency_of_isUniformlyDense`: consistency in
  probability of the LACKI Lipschitz constant estimator `lackiLipConst`.
- `Papers.arxiv_2310_07039.lacki_consistency`,
  `Papers.arxiv_2310_07039.lacki_consistency_of_isUniformlyDense`: uniform consistency in
  probability of the LACKI predictor.
- `Papers.arxiv_2310_07039.consistency_unitInterval_nonvacuity`: concrete intended-domain
  witness on `[0, 1]` with dyadic grid sampling and uniform noise on `[-1, 1]`.

## Source correspondence

- Theorem 3.2 (`autosam.tex:252-257`): `general_consistency`,
  `general_consistency_of_isUniformlyDense`, `general_consistency_of_isBounded`.
- Remark 2.2 (`autosam.tex:206-212`): `altLipschitzCeiling_consistency`,
  `altLipschitzFloor_consistency`, `asymLipschitzCeiling_consistency`,
  `asymLipschitzFloor_consistency`.
- Lemma 5.2 (`autosam.tex:580-583`): `lacki_lipConst_consistency`,
  `lacki_lipConst_consistency_of_isUniformlyDense`.
- Theorem 5.3 (`autosam.tex:654-657`): `lacki_consistency`,
  `lacki_consistency_of_isUniformlyDense`.

## Formalization Notes

When `𝓧` has an isolated point, `IsUniformlyDense` alone does not guarantee that open balls around
the isolated point accumulate infinitely many samples, so Theorem 3.2 and
Theorem 5.3 require either local sample-count growth inside
every open ball centered in `𝓧` or the absence of isolated points in `𝓧` (see
`Papers/arxiv_2310_07039/Errata.lean` and `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Local Sample Growth from Uniform Density Without Isolated Points -/

section UniformDensityGrowth

private lemma exists_finset_card_eq_of_infinite {α : Type*} {S : Set α} (hS : S.Infinite)
    (M : ℕ) : ∃ F : Finset α, (↑F : Set α) ⊆ S ∧ F.card = M := by
  classical
  induction M with
  | zero => exact ⟨∅, by simp⟩
  | succ M ih =>
    obtain ⟨F, hFS, hFM⟩ := ih
    have hdiff : (S \ (↑F : Set α)).Infinite := hS.sdiff F.finite_toSet
    obtain ⟨a, haS, haF⟩ := hdiff.nonempty
    refine ⟨insert a F, ?_, ?_⟩
    · intro x hx
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact haS
      · exact hFS hx
    · rw [Finset.card_insert_of_notMem haF, hFM]

private lemma ncard_inter_ball_eq {X ι : Type*} [PseudoMetricSpace X] (I : Finset ι)
    (s : ι → X) (x : X) (r : ℝ) [DecidablePred fun i ↦ s i ∈ Metric.ball x r] :
    ((↑I : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard =
      (I.filter fun i ↦ s i ∈ Metric.ball x r).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- When a subset `𝓧` of a metric space has no isolated points and `(fun n ↦ s '' ↑(I n))` is
uniformly dense in `𝓧`, every open ball centered at a point of `𝓧` accumulates arbitrarily many
sample indices from `I n` as `n → ∞`. -/
theorem tendsto_card_ball_of_isUniformlyDense {X ι : Type*} [MetricSpace X]
    {I : ℕ → Finset ι} {s : ι → X} {𝓧 : Set X}
    (hdense : IsUniformlyDense (fun n ↦ s '' ↑(I n)) 𝓧)
    (hnoiso : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r → (𝓧 ∩ Metric.ball x r).Infinite) :
    ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop := by
  classical
  rw [isUniformlyDense_iff] at hdense
  obtain ⟨rate, hrate⟩ := hdense
  intro x hx r hr
  simp_rw [ncard_inter_ball_eq]
  rw [tendsto_atTop_atTop]
  intro M
  by_cases hM : M = 0
  · subst hM
    exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  obtain ⟨F, hFsub, hFcard⟩ :=
    exists_finset_card_eq_of_infinite (hnoiso x hx (r / 2) (half_pos hr)) M
  let P_off : Finset (X × X) := (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2
  let δ : ℝ :=
    if hP : P_off.Nonempty then
      min (r / 2) ((P_off.inf' hP fun p ↦ dist p.1 p.2) / 2)
    else r / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hP
    · refine lt_min (half_pos hr) (half_pos ?_)
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact dist_pos.mpr (Finset.mem_filter.mp hp).2
    · exact half_pos hr
  have hδ_le_r2 : δ ≤ r / 2 := by
    dsimp [δ]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrate.2.2.1 (δ / 2) (half_pos hδ_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hchoose : ∀ y ∈ F, ∃ i ∈ I n, dist y (s i) < δ := by
    intro y hy
    obtain ⟨g, hg_mem, hg_dist⟩ := hrate.exists_dist_lt n (hFsub hy).1 (half_pos hδ_pos)
    obtain ⟨i, hiI, rfl⟩ := hg_mem
    have hrn_lt : rate n < δ / 2 := by
      have hd := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hrate.2.1 n)] at hd
    exact ⟨i, hiI, hg_dist.trans (by linarith)⟩
  choose g hgI hgdist using hchoose
  let J : Finset ι := F.attach.image fun y ↦ g y.1 y.2
  have hJ_sub : J ⊆ (I n).filter fun i ↦ s i ∈ Metric.ball x r := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨⟨y, hyF⟩, -, rfl⟩ := hi
    refine Finset.mem_filter.mpr ⟨hgI y hyF, ?_⟩
    have hyball : y ∈ Metric.ball x (r / 2) := (hFsub hyF).2
    have htri : dist (s (g y hyF)) x ≤ dist (s (g y hyF)) y + dist y x := dist_triangle _ _ _
    rw [dist_comm (s (g y hyF)) y] at htri
    rw [Metric.mem_ball]
    have hyx : dist y x < r / 2 := hyball
    have hdy : dist y (s (g y hyF)) < δ := hgdist y hyF
    linarith
  have hinj : Function.Injective (fun y : F ↦ g y.1 y.2) := by
    intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hEq
    by_contra hne
    have hyne : y₁ ≠ y₂ := fun h ↦ hne (Subtype.ext h)
    have hmem : (y₁, y₂) ∈ P_off :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₁, hy₂⟩, hyne⟩
    have hP : P_off.Nonempty := ⟨(y₁, y₂), hmem⟩
    have hδ_le_pair : δ ≤ dist y₁ y₂ / 2 := by
      dsimp [δ]
      split_ifs
      exact (min_le_right _ _).trans
        (div_le_div_of_nonneg_right (Finset.inf'_le (fun p ↦ dist p.1 p.2) hmem) (by norm_num))
    have hd1 : dist y₁ (s (g y₁ hy₁)) < δ := hgdist y₁ hy₁
    have hd2 : dist y₂ (s (g y₂ hy₂)) < δ := hgdist y₂ hy₂
    have hEq' : g y₁ hy₁ = g y₂ hy₂ := hEq
    have htri : dist y₁ y₂ ≤ dist y₁ (s (g y₁ hy₁)) + dist (s (g y₂ hy₂)) y₂ := by
      calc
        dist y₁ y₂ ≤ dist y₁ (s (g y₁ hy₁)) + dist (s (g y₁ hy₁)) y₂ := dist_triangle _ _ _
        _ = dist y₁ (s (g y₁ hy₁)) + dist (s (g y₂ hy₂)) y₂ := by rw [hEq']
    rw [dist_comm (s (g y₂ hy₂)) y₂] at htri
    linarith
  have hcard : F.card = J.card := by
    rw [← F.card_attach]
    exact (Finset.card_image_of_injective F.attach hinj).symm
  rw [← hFcard, hcard]
  exact Finset.card_le_card hJ_sub

end UniformDensityGrowth

/-! ### Auxiliary Probability Bounds and Boundedness Helpers -/

section Helpers

private lemma prob_forall_mem_eq_pow {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ι → Ω → ℝ} (hindep : iIndepFun e P)
    (hidist : ∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P) (k₀ : ι)
    (J : Finset ι) (T : Set ℝ) (hT : MeasurableSet T) :
    P.real {ω | ∀ i ∈ J, e i ω ∈ T} = (P.real {ω | e k₀ ω ∈ T}) ^ J.card := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hset : {ω | ∀ i ∈ J, e i ω ∈ T} = ⋂ i ∈ J, e i ⁻¹' T := by
    ext ω
    simp
  have hmeas_comap : ∀ i ∈ J, MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (e i)]
      (e i ⁻¹' T) := fun i _ ↦ ⟨T, hT, rfl⟩
  have hmeas_prod := hindep.meas_biInter (S := J) (s := fun i ↦ e i ⁻¹' T) hmeas_comap
  have hident : ∀ i, P (e i ⁻¹' T) = P (e k₀ ⁻¹' T) := fun i ↦
    (hidist i k₀).measure_mem_eq hT
  rw [Measure.real, hset, hmeas_prod, ENNReal.toReal_prod]
  simp_rw [hident]
  rw [Finset.prod_const]
  rfl

private lemma prob_all_le_eq_pow {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ι → Ω → ℝ} (hindep : iIndepFun e P)
    (hidist : ∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P) (k₀ : ι)
    (J : Finset ι) (c : ℝ) :
    P.real {ω | ∀ i ∈ J, e i ω ≤ c} = (1 - P.real {ω | c < e k₀ ω}) ^ J.card := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcompl : P.real {ω | e k₀ ω ∈ Set.Iic c} = 1 - P.real {ω | c < e k₀ ω} := by
    have hdisj : Disjoint {ω | e k₀ ω ∈ Set.Iic c} {ω | c < e k₀ ω} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt_of_ge h1 h2
    have hunion : {ω | e k₀ ω ∈ Set.Iic c} ∪ {ω | c < e k₀ ω} = Set.univ := by
      ext ω
      simp [le_or_gt]
    have hm2 : NullMeasurableSet {ω | c < e k₀ ω} P :=
      (hidist k₀ k₀).aemeasurable_fst.nullMeasurable measurableSet_Ioi
    have hsum : P.real {ω | e k₀ ω ∈ Set.Iic c} + P.real {ω | c < e k₀ ω} = 1 := by
      rw [← measureReal_union₀ hm2 hdisj.aedisjoint (measure_ne_top P _) (measure_ne_top P _),
        hunion, probReal_univ]
    linarith
  have heq : {ω | ∀ i ∈ J, e i ω ≤ c} = {ω | ∀ i ∈ J, e i ω ∈ Set.Iic c} := rfl
  rw [heq, prob_forall_mem_eq_pow hindep hidist k₀ J (Set.Iic c) measurableSet_Iic, hcompl]

private lemma prob_all_ge_eq_pow {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ι → Ω → ℝ} (hindep : iIndepFun e P)
    (hidist : ∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P) (k₀ : ι)
    (J : Finset ι) (c : ℝ) :
    P.real {ω | ∀ i ∈ J, c ≤ e i ω} = (1 - P.real {ω | e k₀ ω < c}) ^ J.card := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcompl : P.real {ω | e k₀ ω ∈ Set.Ici c} = 1 - P.real {ω | e k₀ ω < c} := by
    have hdisj : Disjoint {ω | e k₀ ω ∈ Set.Ici c} {ω | e k₀ ω < c} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt_of_ge h1 h2
    have hunion : {ω | e k₀ ω ∈ Set.Ici c} ∪ {ω | e k₀ ω < c} = Set.univ := by
      ext ω
      simp [le_or_gt]
    have hm2 : NullMeasurableSet {ω | e k₀ ω < c} P :=
      (hidist k₀ k₀).aemeasurable_fst.nullMeasurable measurableSet_Iio
    have hsum : P.real {ω | e k₀ ω ∈ Set.Ici c} + P.real {ω | e k₀ ω < c} = 1 := by
      rw [← measureReal_union₀ hm2 hdisj.aedisjoint (measure_ne_top P _) (measure_ne_top P _),
        hunion, probReal_univ]
    linarith
  have heq : {ω | ∀ i ∈ J, c ≤ e i ω} = {ω | ∀ i ∈ J, e i ω ∈ Set.Ici c} := rfl
  rw [heq, prob_forall_mem_eq_pow hindep hidist k₀ J (Set.Ici c) measurableSet_Ici, hcompl]

private lemma ae_noise_mem_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ι → Ω → ℝ} {e₁ e₂ : ℝ} (hae : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc e₁ e₂) (I : Finset ι) :
    ∀ᵐ ω ∂P, ∀ i ∈ I, e i ω ∈ Set.Icc e₁ e₂ :=
  (Filter.eventually_all_finset I).mpr fun i _ ↦ hae i

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω}
    (hC : ∀ᵐ ω ∂P, ω ∈ C) (hsub : ∀ ω, ω ∈ A → ω ∈ C → ω ∈ B) :
    P.real A ≤ P.real B := by
  have hA : A ⊆ B ∪ Cᶜ := fun ω hωA ↦ by
    by_cases hωC : ω ∈ C
    · exact Or.inl (hsub ω hωA hωC)
    · exact Or.inr hωC
  have hnull : P Cᶜ = 0 := ae_iff.mp hC
  calc
    P.real A ≤ P.real (B ∪ Cᶜ) := measureReal_mono hA (measure_ne_top P _)
    _ ≤ P.real B + P.real Cᶜ := measureReal_union_le B Cᶜ
    _ = P.real B := by simp [Measure.real, hnull]

private lemma bddAbove_abs_sub_on {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ} {𝓧 : Set X}
    {Lf Lg : ℝ≥0} (hf : LipschitzOnWith Lf f 𝓧) (hg : LipschitzOnWith Lg g 𝓧)
    (htb : TotallyBounded 𝓧) :
    BddAbove ((fun x ↦ |g x - f x|) '' 𝓧) := by
  by_cases h𝓧 : 𝓧.Nonempty
  · obtain ⟨x₀, hx₀⟩ := h𝓧
    obtain ⟨D, hD⟩ := htb.isBounded.subset_closedBall x₀
    refine ⟨|g x₀ - f x₀| + ((Lf : ℝ) + Lg) * D, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hdist : dist x x₀ ≤ D := Metric.mem_closedBall.mp (hD hx)
    have hf1 : |f x - f x₀| ≤ (Lf : ℝ) * dist x x₀ := by
      simpa only [Real.dist_eq] using hf.dist_le_mul x hx x₀ hx₀
    have hg1 : |g x - g x₀| ≤ (Lg : ℝ) * dist x x₀ := by
      simpa only [Real.dist_eq] using hg.dist_le_mul x hx x₀ hx₀
    have htri : |g x - f x| ≤ |g x - g x₀| + |g x₀ - f x₀| + |f x₀ - f x| := by
      have heq : g x - f x = (g x - g x₀) + (g x₀ - f x₀) + (f x₀ - f x) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_sub_comm (f x₀) (f x)] at htri
    nlinarith [dist_nonneg (x := x) (y := x₀), Lf.coe_nonneg, Lg.coe_nonneg]
  · rw [Set.not_nonempty_iff_eq_empty.mp h𝓧, Set.image_empty]
    exact bddAbove_empty

private lemma exists_diam_bound_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {𝓧 : Set X} (htb : TotallyBounded 𝓧) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, dist x y ≤ D := by
  by_cases h𝓧 : 𝓧.Nonempty
  · obtain ⟨x₀, hx₀⟩ := h𝓧
    obtain ⟨R, hR⟩ := htb.isBounded.subset_closedBall x₀
    have hR₀ : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR hx₀))
    refine ⟨2 * R, by linarith, fun x hx y hy ↦ ?_⟩
    have hx' : dist x x₀ ≤ R := Metric.mem_closedBall.mp (hR hx)
    have hy' : dist y x₀ ≤ R := Metric.mem_closedBall.mp (hR hy)
    have htri := dist_triangle x x₀ y
    rw [dist_comm x₀ y] at htri
    linarith
  · refine ⟨0, le_rfl, fun x hx ↦ False.elim (h𝓧 ⟨x, hx⟩)⟩

private lemma tendsto_one_sub_pow_of_pos_of_tendsto {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {c : ℕ → ℕ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun n ↦ (1 - p) ^ c n) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp hc

private lemma finset_card_ball_eventually_nonempty {X ι : Type*} [PseudoMetricSpace X]
    {I : ℕ → Finset ι} {s : ι → X} {x : X} {r : ℝ}
    [DecidablePred fun i ↦ s i ∈ Metric.ball x r]
    (hball : Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop) :
    ∀ᶠ n in atTop, ((I n).filter fun i ↦ s i ∈ Metric.ball x r).Nonempty := by
  rw [eventually_atTop]
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hball 1
  refine ⟨N, fun n hn ↦ Finset.card_pos.mp ?_⟩
  rw [← ncard_inter_ball_eq]
  exact Nat.succ_le_iff.mp (hN n hn)

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun n ↦ ∑ b ∈ insert a s, f b n) = fun n ↦ f a n + ∑ b ∈ s, f b n := by
      ext n
      exact Finset.sum_insert ha
    rw [heq]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_measureReal_sSup_empty {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (g : ℕ → Ω → X → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦ g n ω x) '' (∅ : Set X))}) atTop (𝓝 0) := by
  have h0 : ∀ n, {ω | ε < sSup ((fun x ↦ g n ω x) '' (∅ : Set X))} = ∅ := fun n ↦ by
    ext ω
    simp [hε.le]
  simp_rw [h0, measureReal_empty]
  exact tendsto_const_nhds

private lemma exists_local_cover {X : Type*} [PseudoMetricSpace X]
    {𝓧 : Set X} (htb : TotallyBounded 𝓧) {Lstar L c : ℝ}
    (hLstar : 0 ≤ Lstar) (hL : Lstar ≤ L) (hc : 0 < c) :
    ∃ (R₀ : ℝ) (C_fin : Finset X), 0 < R₀ ∧ (↑C_fin : Set X) ⊆ 𝓧 ∧
      (∀ x ∈ 𝓧, ∃ b ∈ C_fin, dist x b ≤ R₀) ∧
      (∀ {x b y : X}, dist x b ≤ R₀ → dist y b < 2 * R₀ → (Lstar + L) * dist x y < c) := by
  classical
  set R₀ : ℝ := c / (3 * (Lstar + L + 1))
  have hdenom_pos : 0 < Lstar + L + 1 := by linarith
  have hR₀_pos : 0 < R₀ := by positivity
  let R : ℝ≥0 := ⟨R₀, hR₀_pos.le⟩
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    have : R₀ = 0 := congrArg NNReal.toReal h0
    linarith
  obtain ⟨C, hC_sub, hC_fin, hC_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hR_ne htb
  refine ⟨R₀, hC_fin.toFinset, hR₀_pos, fun b hb ↦ hC_sub (hC_fin.mem_toFinset.mp hb),
    fun x hx ↦ ?_, fun {x b y} hxb hyb ↦ ?_⟩
  · have hcov_mem : x ∈ ⋃ b ∈ C, Metric.closedBall b R₀ :=
      Metric.isCover_iff_subset_iUnion_closedBall.mp hC_cov hx
    simp only [Set.mem_iUnion, exists_prop] at hcov_mem
    obtain ⟨b, hbC, hxb⟩ := hcov_mem
    exact ⟨b, hC_fin.mem_toFinset.mpr hbC, Metric.mem_closedBall.mp hxb⟩
  · have htri : dist x y ≤ dist x b + dist b y := dist_triangle x b y
    rw [dist_comm b y] at htri
    have hlt3 : dist x y < 3 * R₀ := by linarith
    have hsum_nn : 0 ≤ Lstar + L := by linarith
    calc
      (Lstar + L) * dist x y ≤ (Lstar + L) * (3 * R₀) :=
        mul_le_mul_of_nonneg_left hlt3.le hsum_nn
      _ < (Lstar + L + 1) * (3 * R₀) := by nlinarith [hR₀_pos]
      _ = c := by
            dsimp [R₀]
            field_simp [hdenom_pos.ne']

private lemma eventually_forall_ball_nonempty {X ι : Type*} [PseudoMetricSpace X]
    {I : ℕ → Finset ι} {s : ι → X} {𝓧 : Set X} {C_fin : Finset X} {r : ℝ}
    (hC_sub : (↑C_fin : Set X) ⊆ 𝓧) (hr : 0 < r)
    (hball : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop)
    [∀ b, DecidablePred fun i ↦ s i ∈ Metric.ball b r] :
    ∀ᶠ n in atTop, ∀ b ∈ C_fin, ((I n).filter fun i ↦ s i ∈ Metric.ball b r).Nonempty :=
  (Filter.eventually_all_finset C_fin).mpr fun b hb ↦
    finset_card_ball_eventually_nonempty (hball b (hC_sub hb) r hr)

private lemma tendsto_finset_sum_ball_pow_zero {X ι : Type*} [PseudoMetricSpace X]
    {I : ℕ → Finset ι} {s : ι → X} {𝓧 : Set X} {C_fin : Finset X} {R : ℝ} {p : ℝ}
    (hC_sub : (↑C_fin : Set X) ⊆ 𝓧) (hR : 0 < R) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hball : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop)
    [∀ b, DecidablePred fun i ↦ s i ∈ Metric.ball b R] :
    Tendsto (fun n ↦ ∑ b ∈ C_fin,
      (1 - p) ^ ((I n).filter fun i ↦ s i ∈ Metric.ball b R).card) atTop (𝓝 0) := by
  refine tendsto_finset_sum_zero C_fin _ fun b hb ↦ ?_
  have hcb : Tendsto
      (fun n ↦ ((I n).filter fun i ↦ s i ∈ Metric.ball b R).card) atTop atTop := by
    simpa only [← ncard_inter_ball_eq] using hball b (hC_sub hb) R hR
  exact tendsto_one_sub_pow_of_pos_of_tendsto hp₀ hp₁ hcb

private lemma measureReal_sSup_abs_sub_le_sum_badBall {X Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓧 : Set X} (h𝓧 : 𝓧.Nonempty) {f : X → ℝ} (pred : Ω → X → ℝ)
    {C_fin : Finset X} {R₀ ε c : ℝ} (hc : c < ε)
    (hC_cov : ∀ x ∈ 𝓧, ∃ b ∈ C_fin, dist x b ≤ R₀)
    {goodNoise : Set Ω} (hgood_ae : ∀ᵐ ω ∂P, ω ∈ goodNoise)
    (badBall : X → Set Ω)
    (hloc : ∀ ω, ω ∈ goodNoise → (∀ b ∈ C_fin, ω ∉ badBall b) →
      ∀ x ∈ 𝓧, ∀ b ∈ C_fin, dist x b ≤ R₀ → |pred ω x - f x| ≤ c) :
    P.real {ω | ε < sSup ((fun x ↦ |pred ω x - f x|) '' 𝓧)} ≤
      ∑ b ∈ C_fin, P.real (badBall b) := by
  have hsub : ∀ ω, ω ∈ {ω | ε < sSup ((fun x ↦ |pred ω x - f x|) '' 𝓧)} →
      ω ∈ goodNoise → ω ∈ ⋃ b ∈ C_fin, badBall b := by
    intro ω hω hgn
    by_contra hnbad
    simp only [Set.mem_iUnion, not_exists] at hnbad
    have hsup_le : sSup ((fun x ↦ |pred ω x - f x|) '' 𝓧) ≤ c := by
      refine csSup_le (h𝓧.image _) ?_
      rintro _ ⟨x, hx𝓧, rfl⟩
      obtain ⟨b, hbC', hxb⟩ := hC_cov x hx𝓧
      exact hloc ω hgn hnbad x hx𝓧 b hbC' hxb
    exact (not_lt.mpr (hsup_le.trans hc.le)) hω
  exact (measureReal_mono_ae hgood_ae hsub).trans (measureReal_biUnion_finset_le C_fin badBall)

end Helpers

/-! ### Uniform Consistency of Lipschitz Interpolation and Feasible Systems Set Bounds -/

section GeneralConsistency

/-- Uniform consistency in probability of the standard Lipschitz interpolation predictor under
general bounded tight-support i.i.d. noise and local sample accumulation on a totally bounded
input space. -/
theorem general_consistency {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι]
    {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {L ebar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (htb : TotallyBounded 𝓧)
    (hf : LipschitzOnWith L₀ f 𝓧) (hL : bestLipschitzOn f 𝓧 ≤ L)
    (hnoise : IsGeneralNoise e P ebar)
    (hI : ∀ n, (I n).Nonempty) (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hball : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
      |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L x - f x|) '' 𝓧)})
      atTop (𝓝 0) := by
  classical
  have : IsProbabilityMeasure P := hnoise.isProbabilityMeasure
  rw [isGeneralNoise_iff] at hnoise
  rcases hnoise with ⟨_, hindep, hidist, hae, epsbar, hepsbar, htail⟩
  have hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ bestLipschitzOn f 𝓧 * dist x y :=
    fun _ hx _ hy ↦ abs_sub_le_bestLipschitzOn_mul hf hx hy
  intro ε hε
  by_cases h𝓧 : 𝓧.Nonempty
  · obtain ⟨R₀, C_fin, hR₀_pos, hC_sub, hC_cov, hdist_bnd⟩ :=
      exists_local_cover htb (bestLipschitzOn_nonneg f 𝓧) hL (half_pos hε)
    set δ : ℝ := min (ε / 2) (epsbar / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hepsbar)
    have hδ_lt_epsbar : δ < epsbar := (min_le_right _ _).trans_lt (half_lt_self hepsbar)
    have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
    let k₀ : ι := Classical.arbitrary ι
    have hp_hi_pos : 0 < P.real {ω | ebar - δ < e k₀ ω} :=
      (htail k₀ δ ⟨hδ_pos, hδ_lt_epsbar⟩).1
    have hp_lo_pos : 0 < P.real {ω | e k₀ ω < -ebar + δ} :=
      (htail k₀ δ ⟨hδ_pos, hδ_lt_epsbar⟩).2
    let upperBound : ℕ → ℝ := fun n ↦ ∑ b ∈ C_fin,
      ((1 - P.real {ω | ebar - δ < e k₀ ω}) ^
          ((I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀)).card +
        (1 - P.real {ω | e k₀ ω < -ebar + δ}) ^
          ((I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀)).card)
    have hub_lim : Tendsto upperBound atTop (𝓝 0) := by
      have h1 := tendsto_finset_sum_ball_pow_zero hC_sub (by positivity : 0 < 2 * R₀)
        hp_hi_pos measureReal_le_one hball
      have h2 := tendsto_finset_sum_ball_pow_zero hC_sub (by positivity : 0 < 2 * R₀)
        hp_lo_pos measureReal_le_one hball
      simpa [upperBound, Finset.sum_add_distrib] using h1.add h2
    have hcov_ne := eventually_forall_ball_nonempty hC_sub (by positivity : 0 < 2 * R₀) hball
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hub_lim
    refine hcov_ne.mono fun n hn_cov ↦ ?_
    let goodNoise : Set Ω := {ω | ∀ i ∈ I n, e i ω ∈ Set.Icc (-ebar) ebar}
    have hgood_ae : ∀ᵐ ω ∂P, ω ∈ goodNoise := ae_noise_mem_finset hae (I n)
    let badBall : X → Set Ω := fun b ↦
      {ω | ∀ i ∈ (I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀), e i ω ≤ ebar - δ} ∪
      {ω | ∀ i ∈ (I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀), -ebar + δ ≤ e i ω}
    have hprob_le : P.real {ω | ε < sSup ((fun x ↦
        |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L x - f x|) '' 𝓧)} ≤
        ∑ b ∈ C_fin, P.real (badBall b) := by
      refine measureReal_sSup_abs_sub_le_sum_badBall h𝓧
        (fun ω x ↦ lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L x)
        (half_lt_self hε) hC_cov hgood_ae badBall fun ω hgn hnbad x hx𝓧 b hbC' hxb ↦ ?_
      have hJb := hn_cov b hbC'
      set Jb : Finset ι := (I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀)
      have hbound := abs_lipschitzInterp_sub_le hJb (Finset.filter_subset _ _)
        (fun i ↦ e i ω) hLip hL (hs n) hx𝓧
      have hnb := hnbad b hbC'
      simp only [badBall, Set.mem_union, not_or, Set.mem_ofPred_eq, not_forall, not_le] at hnb
      obtain ⟨⟨i_hi, hi_hi, he_hi⟩, ⟨i_lo, hi_lo, he_lo⟩⟩ := hnb
      have hI_sup : (I n).sup' (hI n) (fun i ↦ e i ω) ≤ ebar :=
        Finset.sup'_le (hI n) _ fun i hi ↦ (hgn i hi).2
      have hI_inf : -ebar ≤ (I n).inf' (hI n) (fun i ↦ e i ω) :=
        Finset.le_inf' (hI n) _ fun i hi ↦ (hgn i hi).1
      have hJ_inf : Jb.inf' hJb (fun i ↦ e i ω + (bestLipschitzOn f 𝓧 + L) * dist x (s i)) <
          -ebar + ε := by
        refine (Finset.inf'_le (fun i ↦ e i ω + (bestLipschitzOn f 𝓧 + L) * dist x (s i))
          hi_lo).trans_lt ?_
        have hd := hdist_bnd hxb (Finset.mem_filter.mp hi_lo).2
        linarith
      have hJ_sup : ebar - ε <
          Jb.sup' hJb (fun i ↦ e i ω - (bestLipschitzOn f 𝓧 + L) * dist x (s i)) := by
        refine lt_of_lt_of_le ?_
          (Finset.le_sup' (fun i ↦ e i ω - (bestLipschitzOn f 𝓧 + L) * dist x (s i)) hi_hi)
        have hd := hdist_bnd hxb (Finset.mem_filter.mp hi_hi).2
        linarith
      have hmax_lt : max ((I n).sup' (hI n) (fun i ↦ e i ω) +
          Jb.inf' hJb (fun i ↦ e i ω + (bestLipschitzOn f 𝓧 + L) * dist x (s i)))
          (-((I n).inf' (hI n) (fun i ↦ e i ω)) -
            Jb.sup' hJb (fun i ↦ e i ω - (bestLipschitzOn f 𝓧 + L) * dist x (s i))) < ε :=
        max_lt (by linarith) (by linarith)
      exact hbound.trans (by linarith)
    refine hprob_le.trans ?_
    refine Finset.sum_le_sum fun b _ ↦ ?_
    refine (measureReal_union_le _ _).trans_eq ?_
    rw [prob_all_le_eq_pow hindep hidist k₀ _ (ebar - δ),
      prob_all_ge_eq_pow hindep hidist k₀ _ (-ebar + δ)]
  · rw [Set.not_nonempty_iff_eq_empty.mp h𝓧]
    exact tendsto_measureReal_sSup_empty
      (fun n ω x ↦ |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L x - f x|) hε

/-- Uniform consistency in probability of `lipschitzInterp` under `IsUniformlyDense` when `𝓧` is
totally bounded and has no isolated points. -/
theorem general_consistency_of_isUniformlyDense {X ι : Type*} [MetricSpace X] [Nonempty ι]
    {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {L ebar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (htb : TotallyBounded 𝓧)
    (hnoiso : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r → (𝓧 ∩ Metric.ball x r).Infinite)
    (hf : LipschitzOnWith L₀ f 𝓧) (hL : bestLipschitzOn f 𝓧 ≤ L)
    (hnoise : IsGeneralNoise e P ebar)
    (hI : ∀ n, (I n).Nonempty) (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hdense : IsUniformlyDense (fun n ↦ s '' ↑(I n)) 𝓧) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
      |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L x - f x|) '' 𝓧)})
      atTop (𝓝 0) :=
  general_consistency htb hf hL hnoise hI hs (tendsto_card_ball_of_isUniformlyDense hdense hnoiso)

/-- Finite-dimensional specialization of `general_consistency_of_isUniformlyDense` on a bounded
subset `𝓧` without isolated points in any `ProperSpace X` (such as `ℝ^d`). -/
theorem general_consistency_of_isBounded {X ι : Type*} [MetricSpace X] [ProperSpace X]
    [Nonempty ι] {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {L ebar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (hbdd : Bornology.IsBounded 𝓧)
    (hnoiso : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r → (𝓧 ∩ Metric.ball x r).Infinite)
    (hf : LipschitzOnWith L₀ f 𝓧) (hL : bestLipschitzOn f 𝓧 ≤ L)
    (hnoise : IsGeneralNoise e P ebar)
    (hI : ∀ n, (I n).Nonempty) (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hdense : IsUniformlyDense (fun n ↦ s '' ↑(I n)) 𝓧) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
      |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L x - f x|) '' 𝓧)})
      atTop (𝓝 0) := by
  have htb : TotallyBounded 𝓧 := by
    by_cases h𝓧 : 𝓧.Nonempty
    · obtain ⟨x₀, _⟩ := h𝓧
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
      exact (isCompact_closedBall x₀ R).totallyBounded.subset hR
    · rw [Set.not_nonempty_iff_eq_empty.mp h𝓧]
      exact totallyBounded_empty
  exact general_consistency_of_isUniformlyDense htb hnoiso hf hL hnoise hI hs hdense

/-- Uniform consistency in probability for the asymmetric-noise upper envelope
`asymLipschitzCeiling` when noises are i.i.d. a.s. in `[e₁, e₂]` with tight lower endpoint `e₁`. -/
theorem asymLipschitzCeiling_consistency {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι]
    {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {L e₁ e₂ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (htb : TotallyBounded 𝓧)
    (hf : LipschitzOnWith L₀ f 𝓧) (hL : bestLipschitzOn f 𝓧 ≤ L)
    (hindep : iIndepFun e P) (hidist : ∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P)
    (hae : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc e₁ e₂)
    (heps : ∃ epsbar > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, 0 < P.real {ω | e k ω < e₁ + ε})
    (hI : ∀ n, (I n).Nonempty) (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hball : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
      |asymLipschitzCeiling (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L e₁ x - f x|) '' 𝓧)})
      atTop (𝓝 0) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨epsbar, hepsbar, htail_lo⟩ := heps
  have hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ bestLipschitzOn f 𝓧 * dist x y :=
    fun _ hx _ hy ↦ abs_sub_le_bestLipschitzOn_mul hf hx hy
  intro ε hε
  by_cases h𝓧 : 𝓧.Nonempty
  · obtain ⟨R₀, C_fin, hR₀_pos, hC_sub, hC_cov, hdist_bnd⟩ :=
      exists_local_cover htb (bestLipschitzOn_nonneg f 𝓧) hL (by positivity : 0 < ε / 4)
    set δ : ℝ := min (ε / 4) (epsbar / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hepsbar)
    have hδ_lt : δ < epsbar := (min_le_right _ _).trans_lt (half_lt_self hepsbar)
    have hδ_le : δ ≤ ε / 4 := min_le_left _ _
    let k₀ : ι := Classical.arbitrary ι
    have hp_pos : 0 < P.real {ω | e k₀ ω < e₁ + δ} := htail_lo k₀ δ ⟨hδ_pos, hδ_lt⟩
    let upperBound : ℕ → ℝ := fun n ↦ ∑ b ∈ C_fin,
      (1 - P.real {ω | e k₀ ω < e₁ + δ}) ^
        ((I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀)).card
    have hub_lim : Tendsto upperBound atTop (𝓝 0) :=
      tendsto_finset_sum_ball_pow_zero hC_sub (by positivity : 0 < 2 * R₀)
        hp_pos measureReal_le_one hball
    have hcov_ne := eventually_forall_ball_nonempty hC_sub (by positivity : 0 < 2 * R₀) hball
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hub_lim
    refine hcov_ne.mono fun n hn_cov ↦ ?_
    let goodNoise : Set Ω := {ω | ∀ i ∈ I n, e i ω ∈ Set.Icc e₁ e₂}
    have hgood_ae : ∀ᵐ ω ∂P, ω ∈ goodNoise := ae_noise_mem_finset hae (I n)
    let badBall : X → Set Ω := fun b ↦
      {ω | ∀ i ∈ (I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀), e₁ + δ ≤ e i ω}
    have hprob_le : P.real {ω | ε < sSup ((fun x ↦
        |asymLipschitzCeiling (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L e₁ x - f x|) '' 𝓧)} ≤
        ∑ b ∈ C_fin, P.real (badBall b) := by
      refine measureReal_sSup_abs_sub_le_sum_badBall h𝓧
        (fun ω x ↦ asymLipschitzCeiling (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L e₁ x)
        (half_lt_self hε) hC_cov hgood_ae badBall fun ω hgn hnbad x hx𝓧 b hbC' hxb ↦ ?_
      have hJb := hn_cov b hbC'
      set Jb : Finset ι := (I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀)
      have hbound := abs_asymLipschitzCeiling_sub_le hJb (Finset.filter_subset _ _)
        (e := fun i ↦ e i ω) hLip hL (fun i hi ↦ hgn i hi) (hs n) hx𝓧
      have hnb := hnbad b hbC'
      simp only [badBall, Set.mem_ofPred_eq, not_forall, not_le] at hnb
      obtain ⟨i_lo, hi_lo, he_lo⟩ := hnb
      have hd := hdist_bnd hxb (Finset.mem_filter.mp hi_lo).2
      have hJ_inf : Jb.inf' hJb
          (fun i ↦ e i ω + (bestLipschitzOn f 𝓧 + L) * dist x (s i)) < e₁ + ε / 2 := by
        refine (Finset.inf'_le (fun i ↦ e i ω + (bestLipschitzOn f 𝓧 + L) * dist x (s i))
          hi_lo).trans_lt ?_
        linarith
      exact hbound.trans (by linarith)
    refine hprob_le.trans_eq ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact prob_all_ge_eq_pow hindep hidist k₀ _ (e₁ + δ)
  · rw [Set.not_nonempty_iff_eq_empty.mp h𝓧]
    exact tendsto_measureReal_sSup_empty
      (fun n ω x ↦
        |asymLipschitzCeiling (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L e₁ x - f x|) hε

/-- Uniform consistency in probability for the asymmetric-noise lower envelope
`asymLipschitzFloor` when noises are i.i.d. a.s. in `[e₁, e₂]` with tight upper endpoint `e₂`. -/
theorem asymLipschitzFloor_consistency {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι]
    {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {L e₁ e₂ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (htb : TotallyBounded 𝓧)
    (hf : LipschitzOnWith L₀ f 𝓧) (hL : bestLipschitzOn f 𝓧 ≤ L)
    (hindep : iIndepFun e P) (hidist : ∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P)
    (hae : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc e₁ e₂)
    (heps : ∃ epsbar > 0, ∀ k, ∀ ε ∈ Set.Ioo 0 epsbar, 0 < P.real {ω | e₂ - ε < e k ω})
    (hI : ∀ n, (I n).Nonempty) (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hball : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
      |asymLipschitzFloor (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L e₂ x - f x|) '' 𝓧)})
      atTop (𝓝 0) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨epsbar, hepsbar, htail_hi⟩ := heps
  have hLip : ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, |f x - f y| ≤ bestLipschitzOn f 𝓧 * dist x y :=
    fun _ hx _ hy ↦ abs_sub_le_bestLipschitzOn_mul hf hx hy
  intro ε hε
  by_cases h𝓧 : 𝓧.Nonempty
  · obtain ⟨R₀, C_fin, hR₀_pos, hC_sub, hC_cov, hdist_bnd⟩ :=
      exists_local_cover htb (bestLipschitzOn_nonneg f 𝓧) hL (by positivity : 0 < ε / 4)
    set δ : ℝ := min (ε / 4) (epsbar / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hepsbar)
    have hδ_lt : δ < epsbar := (min_le_right _ _).trans_lt (half_lt_self hepsbar)
    have hδ_le : δ ≤ ε / 4 := min_le_left _ _
    let k₀ : ι := Classical.arbitrary ι
    have hp_pos : 0 < P.real {ω | e₂ - δ < e k₀ ω} := htail_hi k₀ δ ⟨hδ_pos, hδ_lt⟩
    let upperBound : ℕ → ℝ := fun n ↦ ∑ b ∈ C_fin,
      (1 - P.real {ω | e₂ - δ < e k₀ ω}) ^
        ((I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀)).card
    have hub_lim : Tendsto upperBound atTop (𝓝 0) :=
      tendsto_finset_sum_ball_pow_zero hC_sub (by positivity : 0 < 2 * R₀)
        hp_pos measureReal_le_one hball
    have hcov_ne := eventually_forall_ball_nonempty hC_sub (by positivity : 0 < 2 * R₀) hball
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hub_lim
    refine hcov_ne.mono fun n hn_cov ↦ ?_
    let goodNoise : Set Ω := {ω | ∀ i ∈ I n, e i ω ∈ Set.Icc e₁ e₂}
    have hgood_ae : ∀ᵐ ω ∂P, ω ∈ goodNoise := ae_noise_mem_finset hae (I n)
    let badBall : X → Set Ω := fun b ↦
      {ω | ∀ i ∈ (I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀), e i ω ≤ e₂ - δ}
    have hprob_le : P.real {ω | ε < sSup ((fun x ↦
        |asymLipschitzFloor (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L e₂ x - f x|) '' 𝓧)} ≤
        ∑ b ∈ C_fin, P.real (badBall b) := by
      refine measureReal_sSup_abs_sub_le_sum_badBall h𝓧
        (fun ω x ↦ asymLipschitzFloor (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L e₂ x)
        (half_lt_self hε) hC_cov hgood_ae badBall fun ω hgn hnbad x hx𝓧 b hbC' hxb ↦ ?_
      have hJb := hn_cov b hbC'
      set Jb : Finset ι := (I n).filter fun i ↦ s i ∈ Metric.ball b (2 * R₀)
      have hbound := abs_asymLipschitzFloor_sub_le hJb (Finset.filter_subset _ _)
        (e := fun i ↦ e i ω) hLip hL (fun i hi ↦ hgn i hi) (hs n) hx𝓧
      have hnb := hnbad b hbC'
      simp only [badBall, Set.mem_ofPred_eq, not_forall, not_le] at hnb
      obtain ⟨i_hi, hi_hi, he_hi⟩ := hnb
      have hd := hdist_bnd hxb (Finset.mem_filter.mp hi_hi).2
      have hJ_sup : e₂ - ε / 2 <
          Jb.sup' hJb (fun i ↦ e i ω - (bestLipschitzOn f 𝓧 + L) * dist x (s i)) := by
        refine lt_of_lt_of_le ?_
          (Finset.le_sup' (fun i ↦ e i ω - (bestLipschitzOn f 𝓧 + L) * dist x (s i)) hi_hi)
        linarith
      exact hbound.trans (by linarith)
    refine hprob_le.trans_eq ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact prob_all_le_eq_pow hindep hidist k₀ _ (e₂ - δ)
  · rw [Set.not_nonempty_iff_eq_empty.mp h𝓧]
    exact tendsto_measureReal_sSup_empty
      (fun n ω x ↦
        |asymLipschitzFloor (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L e₂ x - f x|) hε

/-- Uniform consistency in probability of the feasible systems set upper envelope
`altLipschitzCeiling` under `IsGeneralNoise`. -/
theorem altLipschitzCeiling_consistency {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι]
    {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {L ebar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (htb : TotallyBounded 𝓧)
    (hf : LipschitzOnWith L₀ f 𝓧) (hL : bestLipschitzOn f 𝓧 ≤ L)
    (hnoise : IsGeneralNoise e P ebar)
    (hI : ∀ n, (I n).Nonempty) (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hball : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
      |altLipschitzCeiling (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L ebar x - f x|) '' 𝓧)})
      atTop (𝓝 0) := by
  have heq : ∀ n ω x,
      altLipschitzCeiling (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L ebar x =
        asymLipschitzCeiling (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L (-ebar) x := by
    intro n ω x
    simp [altLipschitzCeiling_eq, asymLipschitzCeiling_eq, sub_neg_eq_add]
  simp_rw [heq]
  rw [isGeneralNoise_iff] at hnoise
  obtain ⟨_, hindep, hidist, hae, epsbar, hepsbar, htail⟩ := hnoise
  exact asymLipschitzCeiling_consistency htb hf hL hindep hidist hae
    ⟨epsbar, hepsbar, fun k ε hε ↦ (htail k ε hε).2⟩ hI hs hball

/-- Uniform consistency in probability of the feasible systems set lower envelope
`altLipschitzFloor` under `IsGeneralNoise`. -/
theorem altLipschitzFloor_consistency {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι]
    {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {L ebar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (htb : TotallyBounded 𝓧)
    (hf : LipschitzOnWith L₀ f 𝓧) (hL : bestLipschitzOn f 𝓧 ≤ L)
    (hnoise : IsGeneralNoise e P ebar)
    (hI : ∀ n, (I n).Nonempty) (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hball : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
      |altLipschitzFloor (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L ebar x - f x|) '' 𝓧)})
      atTop (𝓝 0) := by
  have heq : ∀ n ω x,
      altLipschitzFloor (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L ebar x =
        asymLipschitzFloor (I n) (hI n) s (fun i ↦ f (s i) + e i ω) L ebar x := by
    intro n ω x
    simp [altLipschitzFloor_eq, asymLipschitzFloor_eq]
  simp_rw [heq]
  rw [isGeneralNoise_iff] at hnoise
  obtain ⟨_, hindep, hidist, hae, epsbar, hepsbar, htail⟩ := hnoise
  exact asymLipschitzFloor_consistency htb hf hL hindep hidist hae
    ⟨epsbar, hepsbar, fun k ε hε ↦ (htail k ε hε).1⟩ hI hs hball

end GeneralConsistency

/-! ### LACKI Lipschitz Constant and Adaptive Predictor Consistency -/

section LackiConsistency

/-- Consistency in probability of the data-driven LACKI Lipschitz constant estimator
`lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar)` toward `bestLipschitzOn f 𝓧`. -/
theorem lacki_lipConst_consistency {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι]
    {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {ebar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (hf : LipschitzOnWith L₀ f 𝓧)
    (hnoise : IsGeneralNoise e P ebar)
    (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hball : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω |
      ε < |lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar) -
        bestLipschitzOn f 𝓧|}) atTop (𝓝 0) := by
  classical
  have : IsProbabilityMeasure P := hnoise.isProbabilityMeasure
  rw [isGeneralNoise_iff] at hnoise
  rcases hnoise with ⟨hebar, hindep, hidist, hae, epsbar, hepsbar, htail⟩
  set Lstar : ℝ := bestLipschitzOn f 𝓧
  have hLstar_nn : 0 ≤ Lstar := bestLipschitzOn_nonneg f 𝓧
  intro ε hε
  rcases eq_or_lt_of_le hLstar_nn with hL0 | hLpos
  · have hzero : ∀ n, P.real {ω |
        ε < |lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar) - Lstar|} = 0 := by
      intro n
      let goodNoise : Set Ω := {ω | ∀ i ∈ I n, e i ω ∈ Set.Icc (-ebar) ebar}
      have hae_I : ∀ᵐ ω ∂P, ω ∈ goodNoise := ae_noise_mem_finset hae (I n)
      refine le_antisymm ?_ measureReal_nonneg
      refine (measureReal_mono_ae (B := ∅) hae_I fun ω hω hgn ↦ ?_).trans_eq (by simp)
      have hle := lackiLipConst_le_bestLipschitzOn (I n) hf
        (fun i hi ↦ abs_le.mpr (hgn i hi)) (hs n)
      have hnn := lackiLipConst_nonneg (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar)
      have heq : lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar) = 0 :=
        le_antisymm (hle.trans_eq hL0.symm) hnn
      change ε < |lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar) - Lstar| at hω
      rw [heq, ← hL0, sub_self, abs_zero] at hω
      exact absurd hω (not_lt.mpr hε.le)
    simp_rw [hzero]
    exact tendsto_const_nhds
  · have hpair : ∃ x ∈ 𝓧, ∃ y ∈ 𝓧, 0 < dist x y := by
      by_contra hno
      push Not at hno
      have h0 : Lstar ≤ 0 := bestLipschitzOn_le le_rfl fun x hx y hy ↦ by
        have hd : dist x y = 0 := le_antisymm (hno x hx y hy) dist_nonneg
        have hfx : |f x - f y| ≤ (L₀ : ℝ) * dist x y := by
          simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy
        rw [hd, mul_zero] at hfx ⊢
        exact hfx
      linarith
    have hsup_eq := bestLipschitzOn_eq_sSup hf hpair
    set ε' : ℝ := min (ε / 2) (Lstar / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hLpos)
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    have hε'_L : ε' ≤ Lstar / 2 := min_le_right _ _
    let S : Set ℝ := {q : ℝ | ∃ x ∈ 𝓧, ∃ y ∈ 𝓧, 0 < dist x y ∧ q = |f x - f y| / dist x y}
    obtain ⟨x₀, hx₀, y₀, hy₀, hd₀⟩ := hpair
    have hS_ne : S.Nonempty := ⟨|f x₀ - f y₀| / dist x₀ y₀, x₀, hx₀, y₀, hy₀, hd₀, rfl⟩
    have hlt_sup : Lstar - ε' < sSup S := by
      rw [← hsup_eq]
      linarith
    obtain ⟨q, hqS, hq_gt⟩ := (lt_csSup_iff (by
      refine ⟨(L₀ : ℝ), ?_⟩
      rintro _ ⟨x, hx, y, hy, hd, rfl⟩
      refine (div_le_iff₀ hd).mpr ?_
      simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy) hS_ne).mp hlt_sup
    obtain ⟨a, ha𝓧, b, hb𝓧, hab_pos, rfl⟩ := hqS
    have hswap : ∃ x₁ ∈ 𝓧, ∃ x₂ ∈ 𝓧, 0 < dist x₁ x₂ ∧
        (Lstar - ε') * dist x₁ x₂ < f x₁ - f x₂ := by
      rcases le_or_gt (f b) (f a) with hba | hab
      · refine ⟨a, ha𝓧, b, hb𝓧, hab_pos, ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hq_gt
        exact (lt_div_iff₀ hab_pos).mp hq_gt
      · refine ⟨b, hb𝓧, a, ha𝓧, by rwa [dist_comm], ?_⟩
        rw [abs_of_neg (sub_neg.mpr hab), neg_sub] at hq_gt
        rw [dist_comm a b] at hq_gt
        exact (lt_div_iff₀ (by rwa [dist_comm])).mp hq_gt
    obtain ⟨x₁, hx₁, x₂, hx₂, hD_pos, hgap_gt⟩ := hswap
    set D : ℝ := dist x₁ x₂
    have hgap_pos : 0 < (f x₁ - f x₂) - (Lstar - ε') * D := sub_pos.mpr hgap_gt
    have hdenom_pos : 0 < (L₀ : ℝ) + Lstar + 1 := by linarith [L₀.coe_nonneg]
    set δ : ℝ := min (D / 4) (((f x₁ - f x₂) - (Lstar - ε') * D) / (4 * ((L₀ : ℝ) + Lstar + 1)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hgap_pos (by positivity))
    have hδ_le_D4 : δ ≤ D / 4 := min_le_left _ _
    set η : ℝ := min (min (epsbar / 2) (ebar / 2)) (ε * D / 16)
    have hη_pos : 0 < η := lt_min (lt_min (half_pos hepsbar) (half_pos hebar)) (by positivity)
    have hη_lt_epsbar : η < epsbar :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hepsbar)
    have hη_lt_ebar : η < ebar :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hebar)
    have hη_le_eps : η ≤ ε * D / 16 := min_le_right _ _
    let k₀ : ι := Classical.arbitrary ι
    have hp_hi_pos : 0 < P.real {ω | ebar - η < e k₀ ω} :=
      (htail k₀ η ⟨hη_pos, hη_lt_epsbar⟩).1
    have hp_lo_pos : 0 < P.real {ω | e k₀ ω < -ebar + η} :=
      (htail k₀ η ⟨hη_pos, hη_lt_epsbar⟩).2
    let upperBound : ℕ → ℝ := fun n ↦
      (1 - P.real {ω | ebar - η < e k₀ ω}) ^
          ((I n).filter fun i ↦ s i ∈ Metric.ball x₁ δ).card +
        (1 - P.real {ω | e k₀ ω < -ebar + η}) ^
          ((I n).filter fun i ↦ s i ∈ Metric.ball x₂ δ).card
    have hub_lim : Tendsto upperBound atTop (𝓝 0) := by
      have hcb1 : Tendsto (fun n ↦ ((I n).filter fun i ↦ s i ∈ Metric.ball x₁ δ).card)
          atTop atTop := by
        simpa only [← ncard_inter_ball_eq] using hball x₁ hx₁ δ hδ_pos
      have hcb2 : Tendsto (fun n ↦ ((I n).filter fun i ↦ s i ∈ Metric.ball x₂ δ).card)
          atTop atTop := by
        simpa only [← ncard_inter_ball_eq] using hball x₂ hx₂ δ hδ_pos
      have h1 := tendsto_one_sub_pow_of_pos_of_tendsto hp_hi_pos measureReal_le_one hcb1
      have h2 := tendsto_one_sub_pow_of_pos_of_tendsto hp_lo_pos measureReal_le_one hcb2
      simpa [upperBound] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_) hub_lim
    let goodNoise : Set Ω := {ω | ∀ i ∈ I n, e i ω ∈ Set.Icc (-ebar) ebar}
    have hgood_ae : ∀ᵐ ω ∂P, ω ∈ goodNoise := ae_noise_mem_finset hae (I n)
    let J₁ : Finset ι := (I n).filter fun i ↦ s i ∈ Metric.ball x₁ δ
    let J₂ : Finset ι := (I n).filter fun i ↦ s i ∈ Metric.ball x₂ δ
    let bad : Set Ω :=
      {ω | ∀ i ∈ J₁, e i ω ≤ ebar - η} ∪ {ω | ∀ j ∈ J₂, -ebar + η ≤ e j ω}
    have hsub : ∀ ω,
        ω ∈ {ω | ε < |lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar) - Lstar|} →
        ω ∈ goodNoise → ω ∈ bad := by
      intro ω hω hgn
      by_contra hnbad
      simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_forall, not_le] at hnbad
      obtain ⟨⟨i, hiJ₁, hei⟩, ⟨j, hjJ₂, hej⟩⟩ := hnbad
      have hiI : i ∈ I n := (Finset.mem_filter.mp hiJ₁).1
      have hjI : j ∈ I n := (Finset.mem_filter.mp hjJ₂).1
      have hsi : dist (s i) x₁ < δ := (Finset.mem_filter.mp hiJ₁).2
      have hsj : dist (s j) x₂ < δ := (Finset.mem_filter.mp hjJ₂).2
      have hd_lo : D / 2 < dist (s i) (s j) := by
        have htri1 := dist_triangle x₁ (s i) x₂
        have htri2 := dist_triangle (s i) (s j) x₂
        have hD_def : dist x₁ x₂ = D := rfl
        rw [hD_def, dist_comm x₁ (s i)] at htri1
        linarith
      have hd_hi : dist (s i) (s j) < D + 2 * δ := by
        have htri1 := dist_triangle (s i) x₁ (s j)
        have htri2 := dist_triangle x₁ x₂ (s j)
        have hD_def : dist x₁ x₂ = D := rfl
        rw [hD_def, dist_comm x₂ (s j)] at htri2
        linarith
      have hd_pos : 0 < dist (s i) (s j) := by linarith
      have hf1 : |f (s i) - f x₁| ≤ (L₀ : ℝ) * δ := by
        have h := hf.dist_le_mul (s i) (hs n i hiI) x₁ hx₁
        rw [Real.dist_eq] at h
        exact h.trans (mul_le_mul_of_nonneg_left hsi.le L₀.coe_nonneg)
      have hf2 : |f (s j) - f x₂| ≤ (L₀ : ℝ) * δ := by
        have h := hf.dist_le_mul (s j) (hs n j hjI) x₂ hx₂
        rw [Real.dist_eq] at h
        exact h.trans (mul_le_mul_of_nonneg_left hsj.le L₀.coe_nonneg)
      have hmul_le : δ * (4 * ((L₀ : ℝ) + Lstar + 1)) ≤ (f x₁ - f x₂) - (Lstar - ε') * D :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hslack : 2 * ((L₀ : ℝ) + Lstar + 1) * δ < (f x₁ - f x₂) - (Lstar - ε') * D := by
        have h1 : 0 < ((L₀ : ℝ) + Lstar + 1) * δ := mul_pos hdenom_pos hδ_pos
        linarith
      have htwo : (2 * (L₀ : ℝ) + 2 * Lstar) * δ ≤ 2 * ((L₀ : ℝ) + Lstar + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      have hfi : f x₁ - (L₀ : ℝ) * δ ≤ f (s i) := by linarith [(abs_le.mp hf1).1]
      have hfj : f (s j) ≤ f x₂ + (L₀ : ℝ) * δ := by linarith [(abs_le.mp hf2).2]
      have hprod_le : (Lstar - ε / 2) * dist (s i) (s j) ≤ (Lstar - ε') * (D + 2 * δ) := by
        rcases le_or_gt (Lstar - ε / 2) 0 with hneg | hpos
        · have h1 : (Lstar - ε / 2) * dist (s i) (s j) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hneg hd_pos.le
          have h2 : 0 ≤ (Lstar - ε') * (D + 2 * δ) :=
            mul_nonneg (by linarith) (by linarith)
          exact h1.trans h2
        · have h1 : (Lstar - ε / 2) * dist (s i) (s j) ≤ (Lstar - ε') * dist (s i) (s j) :=
            mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
          have h2 : (Lstar - ε') * dist (s i) (s j) ≤ (Lstar - ε') * (D + 2 * δ) :=
            mul_le_mul_of_nonneg_left hd_hi.le (by linarith)
          exact h1.trans h2
      have hf_diff : (Lstar - ε / 2) * dist (s i) (s j) < f (s i) - f (s j) := by
        have hlin : (Lstar - ε') * (D + 2 * δ) + 2 * (L₀ : ℝ) * δ =
            (Lstar - ε') * D + (2 * (L₀ : ℝ) + 2 * (Lstar - ε')) * δ := by ring
        have hlin2 : (2 * (L₀ : ℝ) + 2 * (Lstar - ε')) * δ ≤ (2 * (L₀ : ℝ) + 2 * Lstar) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
        linarith
      have hf_pos : 0 < f (s i) - f (s j) := by
        have h1 : 0 < (Lstar - ε') * D := mul_pos (by linarith) hD_pos
        have h2 : 2 * (L₀ : ℝ) * δ ≤ 2 * ((L₀ : ℝ) + Lstar + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
        linarith
      have he_pos : 2 * ebar - 2 * η < e i ω - e j ω := by linarith
      have he_pos' : 0 < e i ω - e j ω := by linarith
      have habs_eq : |(f (s i) + e i ω) - (f (s j) + e j ω)| =
          (f (s i) - f (s j)) + (e i ω - e j ω) := by
        rw [show (f (s i) + e i ω) - (f (s j) + e j ω) =
            (f (s i) - f (s j)) + (e i ω - e j ω) by ring]
        exact abs_of_pos (add_pos hf_pos he_pos')
      have hquot : Lstar - ε <
          (|(f (s i) + e i ω) - (f (s j) + e j ω)| - 2 * ebar) / dist (s i) (s j) := by
        rw [habs_eq, lt_div_iff₀ hd_pos]
        have he_sub : -(2 * η) < (e i ω - e j ω) - 2 * ebar := by linarith
        have hη_bound : 2 * η < (ε / 2) * dist (s i) (s j) := by
          have h1 : 2 * η ≤ ε * (D / 8) := by linarith
          have h2 : ε * (D / 8) < ε * (dist (s i) (s j) / 4) :=
            mul_lt_mul_of_pos_left (by linarith) hε
          have h3 : (ε / 2) * dist (s i) (s j) = 2 * (ε * (dist (s i) (s j) / 4)) := by ring
          have h4 : 0 < ε * (dist (s i) (s j) / 4) := mul_pos hε (by linarith)
          linarith
        linarith
      have hlo : Lstar - ε < lackiLipConst (I n) s (fun k ↦ f (s k) + e k ω) (2 * ebar) :=
        hquot.trans_le
          (sub_div_le_lackiLipConst (y := fun k ↦ f (s k) + e k ω) (lam := 2 * ebar) hiI hjI hd_pos)
      have hhi : lackiLipConst (I n) s (fun k ↦ f (s k) + e k ω) (2 * ebar) ≤ Lstar :=
        lackiLipConst_le_bestLipschitzOn (I n) hf (fun k hk ↦ abs_le.mpr (hgn k hk)) (hs n)
      have habs_lt : |lackiLipConst (I n) s (fun k ↦ f (s k) + e k ω) (2 * ebar) - Lstar| < ε :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      exact (not_lt.mpr habs_lt.le) hω
    refine (measureReal_mono_ae hgood_ae hsub).trans ?_
    refine (measureReal_union_le _ _).trans_eq ?_
    rw [prob_all_le_eq_pow hindep hidist k₀ J₁ (ebar - η),
      prob_all_ge_eq_pow hindep hidist k₀ J₂ (-ebar + η)]

/-- Consistency in probability of `lackiLipConst` under `IsUniformlyDense` when `𝓧` has no
isolated points. -/
theorem lacki_lipConst_consistency_of_isUniformlyDense {X ι : Type*} [MetricSpace X]
    [Nonempty ι] {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {ebar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (hnoiso : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r → (𝓧 ∩ Metric.ball x r).Infinite)
    (hf : LipschitzOnWith L₀ f 𝓧) (hnoise : IsGeneralNoise e P ebar)
    (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hdense : IsUniformlyDense (fun n ↦ s '' ↑(I n)) 𝓧) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω |
      ε < |lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar) -
        bestLipschitzOn f 𝓧|}) atTop (𝓝 0) :=
  lacki_lipConst_consistency hf hnoise hs (tendsto_card_ball_of_isUniformlyDense hdense hnoiso)

/-- Uniform consistency in probability of the adaptive LACKI Lipschitz interpolation predictor
using `L_n = lackiLipConst (I n) s y (2 * ebar)`. -/
theorem lacki_consistency {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι]
    {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {ebar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (htb : TotallyBounded 𝓧)
    (hf : LipschitzOnWith L₀ f 𝓧)
    (hnoise : IsGeneralNoise e P ebar)
    (hI : ∀ n, (I n).Nonempty) (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hball : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ ((↑(I n) : Set ι) ∩ s ⁻¹' Metric.ball x r).ncard) atTop atTop) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
      |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω)
        (lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar)) x - f x|) '' 𝓧)})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hnoise.isProbabilityMeasure
  set Lstar : ℝ := bestLipschitzOn f 𝓧
  have hLstar_nn : 0 ≤ Lstar := bestLipschitzOn_nonneg f 𝓧
  obtain ⟨D, hD_nn, hD⟩ := exists_diam_bound_of_totallyBounded htb
  intro ε hε
  by_cases h𝓧 : 𝓧.Nonempty
  · have h_gen :=
      general_consistency htb hf (le_refl Lstar) hnoise hI hs hball (ε / 2) (half_pos hε)
    have h_lacki := lacki_lipConst_consistency hf hnoise hs hball
      (ε / (2 * (D + 1))) (by positivity)
    have hsum_lim : Tendsto (fun n ↦
        P.real {ω | ε / (2 * (D + 1)) <
          |lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar) - Lstar|} +
        P.real {ω | ε / 2 < sSup ((fun x ↦
          |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) Lstar x - f x|) '' 𝓧)})
        atTop (𝓝 (0 + 0)) := h_lacki.add h_gen
    rw [add_zero] at hsum_lim
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_lim
    have hsub : {ω | ε < sSup ((fun x ↦
        |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω)
          (lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar)) x - f x|) '' 𝓧)} ⊆
        {ω | ε / (2 * (D + 1)) <
          |lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar) - Lstar|} ∪
        {ω | ε / 2 < sSup ((fun x ↦
          |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) Lstar x - f x|) '' 𝓧)} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      obtain ⟨hL_le, hf_le⟩ := hnot
      have hsup_le : sSup ((fun x ↦
          |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω)
            (lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar)) x - f x|) '' 𝓧) ≤
          ε := by
        refine csSup_le (h𝓧.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        set Ln : ℝ := lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar)
        have hparam := abs_lipschitzInterp_param_sub_le (I n) (hI n)
          (fun i ↦ f (s i) + e i ω) Ln Lstar (hs n) hD hx
        have htri : |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) Ln x - f x| ≤
            |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) Ln x -
              lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) Lstar x| +
            |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) Lstar x - f x| :=
          abs_sub_le _ _ _
        have hbdd := bddAbove_abs_sub_on (hf := lipschitzOnWith_bestLipschitzOn hf)
          (hg := (lipschitzInterp_lipschitzWith (I n) (hI n) s (fun i ↦ f (s i) + e i ω)
            hLstar_nn).lipschitzOnWith) htb
        have hterm2 : |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) Lstar x - f x| ≤
            ε / 2 :=
          (le_csSup hbdd ⟨x, hx, rfl⟩).trans hf_le
        have hterm1 : |Ln - Lstar| * D ≤ ε / 2 := by
          calc
            |Ln - Lstar| * D ≤ |Ln - Lstar| * (D + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ ≤ (ε / (2 * (D + 1))) * (D + 1) :=
              mul_le_mul_of_nonneg_right hL_le (by linarith)
            _ = ε / 2 := by
              have hD1 : D + 1 ≠ 0 := by linarith
              field_simp [hD1]
        linarith
      exact (not_lt.mpr hsup_le) hω
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  · have h𝓧_eq : 𝓧 = ∅ := Set.not_nonempty_iff_eq_empty.mp h𝓧
    subst h𝓧_eq
    have h0 : ∀ n, {ω : Ω | ε < sSup ((fun x ↦
        |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω)
          (lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar)) x - f x|) '' ∅)} =
        ∅ := fun n ↦ by
      ext ω
      simp [hε.le]
    simp_rw [h0, measureReal_empty]
    exact tendsto_const_nhds

/-- Uniform consistency in probability of the adaptive LACKI predictor under `IsUniformlyDense`
when `𝓧` is totally bounded and has no isolated points. -/
theorem lacki_consistency_of_isUniformlyDense {X ι : Type*} [MetricSpace X] [Nonempty ι]
    {𝓧 : Set X} {f : X → ℝ} {L₀ : ℝ≥0} {ebar : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : ι → Ω → ℝ}
    {I : ℕ → Finset ι} {s : ι → X}
    (htb : TotallyBounded 𝓧)
    (hnoiso : ∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r → (𝓧 ∩ Metric.ball x r).Infinite)
    (hf : LipschitzOnWith L₀ f 𝓧) (hnoise : IsGeneralNoise e P ebar)
    (hI : ∀ n, (I n).Nonempty) (hs : ∀ n, ∀ i ∈ I n, s i ∈ 𝓧)
    (hdense : IsUniformlyDense (fun n ↦ s '' ↑(I n)) 𝓧) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
      |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω)
        (lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) (2 * ebar)) x - f x|) '' 𝓧)})
      atTop (𝓝 0) :=
  lacki_consistency htb hf hnoise hI hs (tendsto_card_ball_of_isUniformlyDense hdense hnoiso)

end LackiConsistency

/-! ### Intended-Domain Non-Vacuity Witness on `[0, 1]` -/

section NonVacuity

private noncomputable def dyadicGridPoint : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let m := Nat.log 2 (k + 1)
    let r := (k + 1) - 2 ^ m
    (2 * (r : ℝ) + 1) / (2 ^ (m + 1) : ℝ)

private lemma dyadicGridPoint_succ (k : ℕ) :
    dyadicGridPoint (k + 1) =
      (2 * (((k + 1) - 2 ^ Nat.log 2 (k + 1) : ℕ) : ℝ) + 1) /
        (2 ^ (Nat.log 2 (k + 1) + 1) : ℝ) := rfl

private lemma dyadicGridPoint_mem_Icc (k : ℕ) : dyadicGridPoint k ∈ Set.Icc (0 : ℝ) 1 := by
  cases k with
  | zero => simp [dyadicGridPoint]
  | succ k =>
    rw [dyadicGridPoint_succ]
    set m := Nat.log 2 (k + 1)
    set r := (k + 1) - 2 ^ m
    have hpow_le : 2 ^ m ≤ k + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
    have hlt : k + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (k + 1)
    have hr_lt : r < 2 ^ m := by
      dsimp [r]
      rw [pow_succ'] at hlt
      omega
    have hden_pos : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    constructor
    · positivity
    · rw [div_le_one hden_pos]
      have hr_le : 2 * r + 1 ≤ 2 ^ (m + 1) := by
        rw [pow_succ']
        omega
      exact_mod_cast hr_le

private lemma dyadicGridPoint_uniformlyDense :
    IsUniformlyDense (fun n ↦ dyadicGridPoint '' ↑(Finset.range (2 ^ (n + 1))))
      (Set.Icc (0 : ℝ) 1) := by
  rw [isUniformlyDense_iff]; simp_rw [isUniformlyDenseAtRate_iff]
  refine ⟨fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1),
    fun n ↦ ⟨dyadicGridPoint 0, ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (pow_pos (by decide) (n + 1))), rfl⟩⟩,
    fun n ↦ by positivity, ?_, fun n x hx ↦ ?_⟩
  · have h0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact h0.comp (tendsto_add_atTop_nat 1)
  · set N : ℕ := 2 ^ n
    have hN_pos : 0 < N := pow_pos (by decide) n
    set j : ℕ := min (Nat.floor (x * N)) (N - 1)
    have hj_lt : j < 2 ^ n := by
      dsimp [j]
      omega
    set k : ℕ := 2 ^ n + j
    have hk_lt : k < 2 ^ (n + 1) := by
      dsimp [k]
      rw [pow_succ']
      omega
    have hk_ne : k ≠ 0 := by omega
    have hlog : Nat.log 2 k = n := by
      refine le_antisymm ?_ (Nat.le_log_of_pow_le (by decide) (by omega))
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hk_ne (by simpa [pow_succ'] using hk_lt))
    have hpt : dyadicGridPoint k = (2 * (j : ℝ) + 1) / (2 ^ (n + 1) : ℝ) := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      have hk'_eq : k' + 1 = k := hk'.symm
      rw [hk', dyadicGridPoint_succ, hk'_eq, hlog]
      simp [k]
    have hdist_le : dist (dyadicGridPoint k) x ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
      rw [hpt, Real.dist_eq, abs_le]
      have hN_real : (N : ℝ) = (2 : ℝ) ^ n := by simp [N]
      have hpow1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ']
      have hden : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hxN0 : 0 ≤ x * N := mul_nonneg hx.1 (Nat.cast_nonneg N)
      have hxN1 : x * N ≤ N := by
        simpa using mul_le_of_le_one_left (Nat.cast_nonneg N) hx.2
      have hfloor_le : (j : ℝ) ≤ x * N := by
        refine (Nat.cast_le.mpr (min_le_left _ _)).trans ?_
        exact Nat.floor_le hxN0
      have hx_le_succ : x * N ≤ (j : ℝ) + 1 := by
        by_cases hfl : Nat.floor (x * N) ≤ N - 1
        · have hj_eq : j = Nat.floor (x * N) := min_eq_left hfl
          rw [hj_eq]
          exact (Nat.lt_floor_add_one (x * N)).le
        · have hj_eq : j = N - 1 := min_eq_right (le_of_not_ge hfl)
          rw [hj_eq, Nat.cast_sub hN_pos, Nat.cast_one]
          linarith
      rw [inv_pow, ← one_div]
      constructor <;> {
        rw [← sub_nonneg]
        field_simp [hden.ne']
        rw [hpow1, hN_real] at *
        nlinarith [show (0 : ℝ) < 2 ^ n from by positivity]
      }
    have hmem : dist (dyadicGridPoint k) x ∈
        (fun s ↦ dist s x) '' (dyadicGridPoint '' ↑(Finset.range (2 ^ (n + 1)))) :=
      ⟨dyadicGridPoint k, ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt), rfl⟩, rfl⟩
    refine (csInf_le ⟨0, fun _ h ↦ by rcases h with ⟨_, _, rfl⟩; exact dist_nonneg⟩ hmem).trans
      hdist_le

private noncomputable def unitUniformMeasure : Measure ℝ :=
  volume.withDensity ((Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))

private lemma isProbabilityMeasure_unitUniformMeasure :
    IsProbabilityMeasure unitUniformMeasure := by
  constructor
  dsimp only [unitUniformMeasure]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  have hmul : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ((1 : ℝ) - (-1 : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact hmul

private noncomputable def unitIntervalNoiseMeasure : Measure (ℕ → ℝ) :=
  let _ : IsProbabilityMeasure unitUniformMeasure := isProbabilityMeasure_unitUniformMeasure
  Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure

/-- Intended-domain non-vacuity check: on `𝓧 = [0, 1] ⊂ ℝ` with `f x = x` (`L* = 1`),
`L = 1`, dyadic grid sampling `s`, and i.i.d. uniform noise on `[-1, 1]`, all hypotheses of
`general_consistency_of_isUniformlyDense`, `lacki_lipConst_consistency_of_isUniformlyDense`, and
`lacki_consistency_of_isUniformlyDense` are jointly satisfied and yield all three consistency
conclusions. -/
theorem consistency_unitInterval_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : ℕ → Ω → ℝ)
      (s : ℕ → ℝ) (I : ℕ → Finset ℕ) (hI : ∀ n, (I n).Nonempty),
      let 𝓧 := Set.Icc (0 : ℝ) 1
      let f : ℝ → ℝ := id
      IsGeneralNoise e P 1 ∧
      (∀ n, ∀ i ∈ I n, s i ∈ 𝓧) ∧
      IsUniformlyDense (fun n ↦ s '' ↑(I n)) 𝓧 ∧
      (∀ x ∈ 𝓧, ∀ r : ℝ, 0 < r → (𝓧 ∩ Metric.ball x r).Infinite) ∧
      bestLipschitzOn f 𝓧 = 1 ∧
      (∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
        |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω)
          1 x - f x|) '' 𝓧)}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P.real {ω |
        ε < |lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) 2 - 1|})
        atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < sSup ((fun x ↦
        |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω)
          (lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) 2)
          x - f x|) '' 𝓧)}) atTop (𝓝 0)) := by
  have : IsProbabilityMeasure unitUniformMeasure := isProbabilityMeasure_unitUniformMeasure
  let P : Measure (ℕ → ℝ) := unitIntervalNoiseMeasure
  let e : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hindep : iIndepFun e P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ unitUniformMeasure)
  have hmap : ∀ k, Measure.map (e k) P = unitUniformMeasure := fun k ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ unitUniformMeasure) k
  have hbnd : IsBoundaryNoise e P 1 1 := by
    refine isBoundaryNoise_of_uniform one_pos hindep (fun k ↦ measurable_pi_apply k) ?_
    intro k
    rw [hmap k]
    simp [unitUniformMeasure]
  have hnoise : IsGeneralNoise e P 1 := hbnd.isGeneralNoise
  let I : ℕ → Finset ℕ := fun n ↦ Finset.range (2 ^ (n + 1))
  have hI : ∀ n, (I n).Nonempty := fun n ↦
    ⟨0, Finset.mem_range.mpr (pow_pos (by decide) (n + 1))⟩
  have hs : ∀ n, ∀ i ∈ I n, dyadicGridPoint i ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ i _ ↦ dyadicGridPoint_mem_Icc i
  have hnoiso : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      (Set.Icc (0 : ℝ) 1 ∩ Metric.ball x r).Infinite := by
    intro x hx r hr
    by_cases hxr : x + min (r / 2) (1 / 2) ≤ 1
    · have hlt : x < x + min (r / 2) (1 / 2) :=
        lt_add_of_pos_right x (lt_min (half_pos hr) (by norm_num))
      refine (Set.Ioo_infinite hlt).mono fun y hy ↦
        ⟨⟨by linarith [hx.1, hy.1], by linarith [hy.2]⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      have hmin : min (r / 2) (1 / 2) ≤ r / 2 := min_le_left _ _
      linarith [hy.2]
    · have hgt : 0 ≤ x - min (r / 2) (1 / 2) := by
        have : min (r / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
        linarith
      have hlt : x - min (r / 2) (1 / 2) < x :=
        sub_lt_self x (lt_min (half_pos hr) (by norm_num))
      refine (Set.Ioo_infinite hlt).mono fun y hy ↦
        ⟨⟨by linarith [hy.1], by linarith [hx.2, hy.2]⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2), neg_sub]
      have hmin : min (r / 2) (1 / 2) ≤ r / 2 := min_le_left _ _
      linarith [hy.1]
  have hf_lip : LipschitzOnWith (1 : ℝ≥0) (id : ℝ → ℝ) (Set.Icc 0 1) :=
    LipschitzWith.id.lipschitzOnWith
  have hLstar : bestLipschitzOn (id : ℝ → ℝ) (Set.Icc 0 1) = 1 := by
    refine le_antisymm ?_ ?_
    · exact bestLipschitzOn_le zero_le_one fun x _ y _ ↦ by simp [Real.dist_eq]
    · have h1 := abs_sub_le_bestLipschitzOn_mul hf_lip (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
        (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
      simpa using h1
  have hcons := general_consistency_of_isUniformlyDense isCompact_Icc.totallyBounded hnoiso hf_lip
    (by rw [hLstar]) hnoise hI hs dyadicGridPoint_uniformlyDense
  have hlacki_const := lacki_lipConst_consistency_of_isUniformlyDense hnoiso hf_lip hnoise hs
    dyadicGridPoint_uniformlyDense
  have hlacki := lacki_consistency_of_isUniformlyDense isCompact_Icc.totallyBounded hnoiso hf_lip
    hnoise hI hs dyadicGridPoint_uniformlyDense
  rw [hLstar] at hlacki_const
  rw [show (2 : ℝ) * 1 = 2 by norm_num] at hlacki_const hlacki
  refine ⟨ℕ → ℝ, inferInstance, P, e, dyadicGridPoint, I, hI, ?_⟩
  refine ⟨hnoise, hs, dyadicGridPoint_uniformlyDense, hnoiso, hLstar, hcons, hlacki_const, hlacki⟩

end NonVacuity

end Papers.arxiv_2310_07039
