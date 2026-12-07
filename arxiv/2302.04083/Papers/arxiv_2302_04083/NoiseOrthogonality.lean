module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v2), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2302_04083.SampleMoments

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Past-Sample Factorization and Martingale Noise Orthogonality

Causal past-sample factorization of `DFedSAM-MGS` local iterates together with conditional
variance and `L²` martingale orthogonality bounds for mini-batch stochastic gradient noise in
`arXiv:2302.04083v2` (*Improving the Model Consistency of Decentralized Federated Learning*).

## Main declarations

* `Papers.arxiv_2302_04083.pastIdx`,
  `Papers.arxiv_2302_04083.exists_past_factorization_localSAMIter`: finite index set of causal
  past samples and measurable factorization of `localSAMIter`.
* `Papers.arxiv_2302_04083.integral_norm_noise_sq_le`: conditional single-step variance bound
  `E ‖∇ F_i(y^{t,k}(i); ξ_{t,k,i}) - ∇ f_i(y^{t,k}(i))‖^2 ≤ σ_l^2`.
* `Papers.arxiv_2302_04083.integral_inner_noise_eq_zero`: `L²` martingale orthogonality of
  causal random vectors against mini-batch gradient noise.
* `Papers.arxiv_2302_04083.integral_norm_sum_noise_sq_le`,
  `Papers.arxiv_2302_04083.integral_norm_double_sum_noise_sq_le`: `k σ_l^2` and `m K σ_l^2`
  variance bounds for inner-loop and cross-client sums of stochastic gradient noise.

## Source correspondence

From `main.tex` (`arXiv:2302.04083v2`):

* Unbiased mini-batch gradient expectation and variance steps in Lemma `\label{y_x_delta}`
  (`main.tex:826-833`) and Theorem `\label{th:conve_DFedSAM}` (`main.tex:1036-1052`,
  `main.tex:1168-1184`): `integral_norm_noise_sq_le`, `integral_inner_noise_eq_zero`,
  `integral_norm_sum_noise_sq_le`, `integral_norm_double_sum_noise_sq_le`.

## Formalization notes

None in this module; see `Papers/arxiv_2302_04083/README.md` (`## Formalization Notes`) for
statement discrepancies in the convergence analysis.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace BigOperators

section PastFactorization

variable {m d : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]

/-- Any probability space is nonempty. -/
theorem nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have h0 : μ Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set α)]
  have h1 : μ Set.univ = 1 := measure_univ
  exact zero_ne_one (h0.symm.trans h1)

/-- Finite index set of past mini-batch samples strictly preceding inner step `(t, k)`. -/
def pastIdx (m K t k : ℕ) : Finset (ℕ × ℕ × Fin m) :=
  (Finset.range t ×ˢ (Finset.range K ×ˢ (Finset.univ : Finset (Fin m)))) ∪
    ({t} ×ˢ (Finset.range k ×ˢ (Finset.univ : Finset (Fin m))))

/-- Defining equation for `pastIdx`. -/
theorem pastIdx_def (m K t k : ℕ) :
    pastIdx m K t k =
      (Finset.range t ×ˢ (Finset.range K ×ˢ (Finset.univ : Finset (Fin m)))) ∪
        ({t} ×ˢ (Finset.range k ×ˢ (Finset.univ : Finset (Fin m)))) := by rfl

/-- Every inner local SAM iterate `y^{t,k}(i)` factors measurably through mini-batch samples in
`pastIdx m K t k`. -/
theorem exists_past_factorization_localSAMIter
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (W : Matrix (Fin m) (Fin m) ℝ) (η ρ : ℝ) (K Q : ℕ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → ℕ → Fin m → Ω → Ξ)
    (t k : ℕ) (i : Fin m) [Nonempty Ξ] :
    ∃ φ : (pastIdx m K t k → Ξ) → EuclideanSpace ℝ (Fin d),
      Measurable φ ∧
      ∀ ω, localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
        (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k =
        φ (fun p ↦ ξ p.1.1 p.1.2.1 p.1.2.2 ω) := by
  classical
  let z₀ : Ξ := Classical.arbitrary Ξ
  let Dom := pastIdx m K t k → Ξ
  let extS : Dom → ℕ → ℕ → Fin m → Ξ :=
    fun f r τ j ↦ if h : (r, τ, j) ∈ pastIdx m K t k then f ⟨(r, τ, j), h⟩ else z₀
  have hext_meas : ∀ r τ j, Measurable (fun f : Dom ↦ extS f r τ j) := by
    intro r τ j
    by_cases h : (r, τ, j) ∈ pastIdx m K t k
    · have heq : (fun f : Dom ↦ extS f r τ j) = fun f ↦ f ⟨(r, τ, j), h⟩ :=
        funext fun f ↦ by simp [extS, h]
      rw [heq]
      exact measurable_pi_apply (⟨(r, τ, j), h⟩ : pastIdx m K t k)
    · have heq : (fun f : Dom ↦ extS f r τ j) = fun _ ↦ z₀ :=
        funext fun f ↦ by simp [extS, h]
      rw [heq]
      exact measurable_const
  have hloc_m : ∀ (r : ℕ) (X : Dom → Fin m → EuclideanSpace ℝ (Fin d)),
      (∀ l, Measurable (fun f ↦ X f l)) → ∀ l s,
      Measurable (fun f ↦ localSAMIter F η ρ (extS f) (X f) r l s) := by
    intro r X hXm l s
    induction s with
    | zero => simpa [localSAMIter_zero] using hXm l
    | succ s ih =>
      have hp :=
        (measurable_uncurry_perturbedSampleGrad hs hv ρ l).comp (ih.prodMk (hext_meas r s l))
      have heq : (fun f : Dom ↦ localSAMIter F η ρ (extS f) (X f) r l (s + 1)) =
          fun f ↦ localSAMIter F η ρ (extS f) (X f) r l s -
            η • perturbedSampleGrad F ρ l
              (localSAMIter F η ρ (extS f) (X f) r l s) (extS f r s l) :=
        funext fun f ↦ by rw [localSAMIter_succ, localSAMStep_def]
      rw [heq]
      exact ih.sub ((measurable_const : Measurable (fun _ : Dom ↦ η)).smul hp)
  have htraj_m : ∀ r l, Measurable (fun f : Dom ↦ dfedSAMMGSTraj W F η ρ K Q (extS f) x₀ r l) := by
    intro r
    induction r with
    | zero =>
      intro l
      simp [dfedSAMMGSTraj_zero]
    | succ r ih =>
      intro l
      have hfn : (fun f : Dom ↦ dfedSAMMGSTraj W F η ρ K Q (extS f) x₀ (r + 1) l) =
          fun f ↦ ∑ j : Fin m, (W ^ Q) l j •
            localSAMIter F η ρ (extS f) (dfedSAMMGSTraj W F η ρ K Q (extS f) x₀ r) r j K :=
        funext fun f ↦ by
          simp [dfedSAMMGSTraj_succ, multiGossipIter_eq_pow_sum, localSAMOut_apply]
      rw [hfn]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_const : Measurable (fun _ : Dom ↦ (W ^ Q) l j)).smul (hloc_m r _ ih j K)
  refine ⟨fun f ↦ localSAMIter F η ρ (extS f) (dfedSAMMGSTraj W F η ρ K Q (extS f) x₀ t) t i k,
    hloc_m t _ (htraj_m t) i k, fun ω ↦ ?_⟩
  have hXeq : dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω =
      dfedSAMMGSTraj W F η ρ K Q (extS (fun p ↦ ξ p.1.1 p.1.2.1 p.1.2.2 ω)) x₀ t := by
    rw [dfedSAMMGSRun_apply]
    refine dfedSAMMGSTraj_congr W F η ρ K Q x₀ fun r hr τ hτ j ↦ ?_
    have hm' : (r, τ, j) ∈ pastIdx m K t k := by simp [pastIdx, hr, hτ]
    simp [extS, hm']
  rw [hXeq]
  refine localSAMIter_congr F η ρ _ t i fun τ hτ ↦ ?_
  have hm' : (t, τ, i) ∈ pastIdx m K t k := by simp [pastIdx, hτ]
  simp [extS, hm']

end PastFactorization

section OrthogonalityBounds

variable {m d : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]

private theorem indepFun_past_sample {μ : Measure Ω}
    {𝒟 : Fin m → Measure Ξ} {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) {S : Set (ℕ × ℕ × Fin m)}
    {t k : ℕ} {i : Fin m} (hnot : (t, k, i) ∉ S) :
    IndepFun (fun ω (p : S) ↦ ξ p.1.1 p.1.2.1 p.1.2.2 ω) (ξ t k i) μ := by
  have hξ' := isIIDSampleSchedule_iff.mp hξ
  have hdisj : Disjoint S {(t, k, i)} := Set.disjoint_singleton_right.mpr hnot
  have hind := hξ'.2.2.indepFun_set S {(t, k, i)} hdisj fun p ↦ hξ'.1 p.1 p.2.1 p.2.2
  have hmeas_eval : Measurable (fun g : ({(t, k, i)} : Set (ℕ × ℕ × Fin m)) → Ξ ↦
      g ⟨(t, k, i), Set.mem_singleton _⟩) :=
    measurable_pi_apply (⟨(t, k, i), Set.mem_singleton _⟩ : ({(t, k, i)} : Set (ℕ × ℕ × Fin m)))
  exact hind.comp measurable_id hmeas_eval

/-- Conditional variance bound `E ‖∇ F_i(y^{t,k}(i); ξ_{t,k,i}) - ∇ f_i(y^{t,k}(i))‖^2 ≤ σ_l^2`. -/
theorem integral_norm_noise_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (t k : ℕ) (i : Fin m) :
    ∫ ω, ‖sampleGrad F i
        (localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k)
        (ξ t k i ω) -
      gradient (localObj 𝒟 F i)
        (localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k)‖
        ^ 2 ∂μ ≤ σ_l ^ 2 := by
  have hv' := hasBoundedVariance_iff.mp hv
  have hξ' := isIIDSampleSchedule_iff.mp hξ
  have : Nonempty Ξ := nonempty_of_isProbabilityMeasure (𝒟 i)
  obtain ⟨φ, hφm, hφeq⟩ := exists_past_factorization_localSAMIter hs hv W η ρ K Q x₀ ξ t k i
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k
  have hYm := measurable_localSAMIter hs hv hξ W η ρ K Q x₀ t i k
  have hYL2 := memLp_localSAMIter hs hv hξ W η ρ K Q x₀ t i k
  have hindY : IndepFun Y (ξ t k i) μ := by
    have hnot : (t, k, i) ∉ (pastIdx m K t k : Set (ℕ × ℕ × Fin m)) := by simp [pastIdx]
    have hYeq : Y = φ ∘ fun ω (p : (pastIdx m K t k : Set (ℕ × ℕ × Fin m))) ↦
        ξ p.1.1 p.1.2.1 p.1.2.2 ω := funext fun ω ↦ hφeq ω
    rw [hYeq]
    exact (indepFun_past_sample hξ hnot).comp hφm measurable_id
  let ψ : EuclideanSpace ℝ (Fin d) × Ξ → ℝ :=
    fun p ↦ ‖sampleGrad F i p.1 p.2 - gradient (localObj 𝒟 F i) p.1‖ ^ 2
  have hsm := isLipschitzSmooth_localObj_of_sample hs hv
  have hsm' := isLipschitzSmooth_iff.mp hsm
  have hψm : Measurable ψ :=
    (((measurable_uncurry_sampleGrad hs hv i).sub
      ((hsm.hasLipschitzGrad i).continuous_grad.measurable.comp measurable_fst)).norm).pow_const 2
  have hint_P : Integrable (fun ω ↦ ψ (Y ω, ξ t k i ω)) μ :=
    ((memLp_sampleGrad_comp hs hv hξ hYm hYL2 t k i).sub
      (memLp_lipschitz_comp hYL2 hsm'.1 (hsm'.2.2 i))).integrable_norm_pow (by decide)
  have hmap_prod : μ.map (fun ω ↦ (Y ω, ξ t k i ω)) = (μ.map Y).prod (𝒟 i) := by
    rw [hindY.map_prod_eq_prod_map_map hYm.aemeasurable (hξ'.1 t k i).aemeasurable, hξ'.2.1 t k i]
  have hint_prod : Integrable ψ ((μ.map Y).prod (𝒟 i)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hψm.aestronglyMeasurable
      (hYm.prodMk (hξ'.1 t k i)).aemeasurable).mpr hint_P
  have heq : ∫ ω, ψ (Y ω, ξ t k i ω) ∂μ = ∫ y, ∫ z, ψ (y, z) ∂(𝒟 i) ∂(μ.map Y) := by
    have h1 := (integral_map (μ := μ) (hYm.prodMk (hξ'.1 t k i)).aemeasurable
      hψm.aestronglyMeasurable).symm
    rw [hmap_prod] at h1
    rw [h1, integral_prod ψ hint_prod]
  change ∫ ω, ψ (Y ω, ξ t k i ω) ∂μ ≤ σ_l ^ 2
  rw [heq]
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).mpr inferInstance
  calc ∫ y, ∫ z, ψ (y, z) ∂(𝒟 i) ∂(μ.map Y)
      ≤ ∫ _y, σ_l ^ 2 ∂(μ.map Y) :=
        integral_mono hint_prod.integral_prod_left (integrable_const _)
          fun y ↦ (hv'.2.2.2.2.2.2.1 i y).2
    _ = σ_l ^ 2 := by simp

/-- Martingale orthogonality: any square-integrable random vector `U` factoring measurably through
samples indexed by `{p | p.1 < t ∨ (p.1 = t ∧ p.2.1 < k) ∨ (p.1 = t ∧ p.2.1 = k ∧ p.2.2 ≠ i)}`
is orthogonal in `L²(μ)` to the mini-batch gradient noise at `(t, k, i)`. -/
theorem integral_inner_noise_eq_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (t k : ℕ) (i : Fin m)
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hUL2 : MemLp U 2 μ)
    (hUfac : ∃ (φ : ({p : ℕ × ℕ × Fin m | p.1 < t ∨ (p.1 = t ∧ p.2.1 < k) ∨
        (p.1 = t ∧ p.2.1 = k ∧ p.2.2 ≠ i)} → Ξ) → EuclideanSpace ℝ (Fin d)),
      Measurable φ ∧ ∀ ω, U ω = φ (fun p ↦ ξ p.1.1 p.1.2.1 p.1.2.2 ω)) :
    ∫ ω, ⟪U ω,
      sampleGrad F i
        (localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k)
        (ξ t k i ω) -
      gradient (localObj 𝒟 F i)
        (localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k)⟫
      ∂μ = 0 := by
  have hv' := hasBoundedVariance_iff.mp hv
  have hξ' := isIIDSampleSchedule_iff.mp hξ
  have : Nonempty Ξ := nonempty_of_isProbabilityMeasure (𝒟 i)
  obtain ⟨φU, hφUm, hφUeq⟩ := hUfac
  obtain ⟨φY, hφYm, hφYeq⟩ := exists_past_factorization_localSAMIter hs hv W η ρ K Q x₀ ξ t k i
  let S : Set (ℕ × ℕ × Fin m) :=
    {p | p.1 < t ∨ (p.1 = t ∧ p.2.1 < k) ∨ (p.1 = t ∧ p.2.1 = k ∧ p.2.2 ≠ i)}
  have hsub : ∀ p : pastIdx m K t k, p.1 ∈ S := by
    intro ⟨⟨r, τ, j⟩, hp⟩
    simp only [pastIdx, Finset.mem_union, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton, Finset.mem_univ, and_true] at hp
    rcases hp with ⟨hr, _⟩ | ⟨rfl, hτ⟩
    · exact Or.inl hr
    · exact Or.inr (Or.inl ⟨rfl, hτ⟩)
  let proj : (S → Ξ) → (pastIdx m K t k → Ξ) := fun g p ↦ g ⟨p.1, hsub p⟩
  have hproj_m : Measurable proj :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (⟨p.1, hsub p⟩ : S)
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k
  have hind_pair : IndepFun (fun ω ↦ (U ω, Y ω)) (ξ t k i) μ := by
    have hSnot : (t, k, i) ∉ S := by simp [S]
    have hpair_eq : (fun ω ↦ (U ω, Y ω)) =
        (fun g : S → Ξ ↦ (φU g, φY (proj g))) ∘ fun ω (p : S) ↦ ξ p.1.1 p.1.2.1 p.1.2.2 ω :=
      funext fun ω ↦ Prod.ext (hφUeq ω) (hφYeq ω)
    rw [hpair_eq]
    exact (indepFun_past_sample hξ hSnot).comp (hφUm.prodMk (hφYm.comp hproj_m)) measurable_id
  have hUm : Measurable U := by
    have : U = φU ∘ fun ω (p : S) ↦ ξ p.1.1 p.1.2.1 p.1.2.2 ω := funext fun ω ↦ hφUeq ω
    rw [this]
    exact hφUm.comp (Measurable.of_eval fun p ↦ hξ'.1 p.1.1 p.1.2.1 p.1.2.2)
  have hYm := measurable_localSAMIter hs hv hξ W η ρ K Q x₀ t i k
  have hYL2 := memLp_localSAMIter hs hv hξ W η ρ K Q x₀ t i k
  have hsm := isLipschitzSmooth_localObj_of_sample hs hv
  have hsm' := isLipschitzSmooth_iff.mp hsm
  let ψ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ → ℝ :=
    fun q ↦ ⟪q.1.1, sampleGrad F i q.1.2 q.2 - gradient (localObj 𝒟 F i) q.1.2⟫
  have hψm : Measurable ψ := by
    have hm1 : Measurable
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ ↦ q.1.1) :=
      measurable_fst.comp measurable_fst
    have hm2 : Measurable
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ξ ↦
          sampleGrad F i q.1.2 q.2 - gradient (localObj 𝒟 F i) q.1.2) :=
      ((measurable_uncurry_sampleGrad hs hv i).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub
        ((hsm.hasLipschitzGrad i).continuous_grad.measurable.comp
          (measurable_snd.comp measurable_fst))
    exact continuous_inner.measurable.comp (hm1.prodMk hm2)
  have hint_P : Integrable (fun ω ↦ ψ ((U ω, Y ω), ξ t k i ω)) μ :=
    hUL2.integrable_inner ((memLp_sampleGrad_comp hs hv hξ hYm hYL2 t k i).sub
      (memLp_lipschitz_comp hYL2 hsm'.1 (hsm'.2.2 i)))
  have hmap_prod : μ.map (fun ω ↦ ((U ω, Y ω), ξ t k i ω)) =
      (μ.map (fun ω ↦ (U ω, Y ω))).prod (𝒟 i) := by
    rw [hind_pair.map_prod_eq_prod_map_map (hUm.prodMk hYm).aemeasurable
      (hξ'.1 t k i).aemeasurable, hξ'.2.1 t k i]
  have hint_prod : Integrable ψ ((μ.map (fun ω ↦ (U ω, Y ω))).prod (𝒟 i)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hψm.aestronglyMeasurable
      ((hUm.prodMk hYm).prodMk (hξ'.1 t k i)).aemeasurable).mpr hint_P
  change ∫ ω, ψ ((U ω, Y ω), ξ t k i ω) ∂μ = 0
  have h1 := (integral_map (μ := μ) ((hUm.prodMk hYm).prodMk (hξ'.1 t k i)).aemeasurable
    hψm.aestronglyMeasurable).symm
  rw [hmap_prod] at h1
  rw [h1, integral_prod ψ hint_prod]
  have hinner_zero : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ∫ z, ψ (p, z) ∂(𝒟 i) = 0 := by
    intro ⟨u, y⟩
    have hsg := hv'.2.2.2.2.2.1 i y
    have hdiff_int :
        Integrable (fun z ↦ sampleGrad F i y z - gradient (localObj 𝒟 F i) y) (𝒟 i) :=
      hsg.1.sub (integrable_const _)
    change ∫ z, ⟪u, sampleGrad F i y z - gradient (localObj 𝒟 F i) y⟫ ∂(𝒟 i) = 0
    rw [integral_inner (𝕜 := ℝ) hdiff_int, integral_sub hsg.1 (integrable_const _), hsg.2]
    simp
  simp [hinner_zero]

omit [MeasurableSpace Ω] in
private theorem exists_past_factorization_noise_term
    {𝒟 : Fin m → Measure Ξ} [∀ j, IsProbabilityMeasure (𝒟 j)]
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (W : Matrix (Fin m) (Fin m) ℝ) (η ρ : ℝ) (K Q : ℕ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → ℕ → Fin m → Ω → Ξ)
    (t k τ : ℕ) (i j : Fin m) (hτj : τ < k ∨ (τ = k ∧ j ≠ i)) [Nonempty Ξ] :
    ∃ (φ : ({p : ℕ × ℕ × Fin m | p.1 < t ∨ (p.1 = t ∧ p.2.1 < k) ∨
        (p.1 = t ∧ p.2.1 = k ∧ p.2.2 ≠ i)} → Ξ) → EuclideanSpace ℝ (Fin d)),
      Measurable φ ∧ ∀ ω,
        (sampleGrad F j
          (localSAMIter F η ρ (fun r s l ↦ ξ r s l ω)
            (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t j τ) (ξ t τ j ω) -
          gradient (localObj 𝒟 F j)
            (localSAMIter F η ρ (fun r s l ↦ ξ r s l ω)
              (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t j τ)) =
        φ (fun p ↦ ξ p.1.1 p.1.2.1 p.1.2.2 ω) := by
  let S : Set (ℕ × ℕ × Fin m) :=
    {p | p.1 < t ∨ (p.1 = t ∧ p.2.1 < k) ∨ (p.1 = t ∧ p.2.1 = k ∧ p.2.2 ≠ i)}
  obtain ⟨φY, hφYm, hφYeq⟩ := exists_past_factorization_localSAMIter hs hv W η ρ K Q x₀ ξ t τ j
  have hsub : ∀ p : pastIdx m K t τ, p.1 ∈ S := by
    intro ⟨⟨r, u, l⟩, hp⟩
    simp only [pastIdx, Finset.mem_union, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton, Finset.mem_univ, and_true] at hp
    rcases hp with ⟨hr, _⟩ | ⟨rfl, hu⟩
    · exact Or.inl hr
    · rcases hτj with hτlt | ⟨rfl, _⟩
      · exact Or.inr (Or.inl ⟨rfl, hu.trans hτlt⟩)
      · exact Or.inr (Or.inl ⟨rfl, hu⟩)
  let proj : (S → Ξ) → (pastIdx m K t τ → Ξ) := fun g p ↦ g ⟨p.1, hsub p⟩
  have hproj_m : Measurable proj :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (⟨p.1, hsub p⟩ : S)
  have hmem : (t, τ, j) ∈ S := by
    rcases hτj with hτlt | ⟨rfl, hji⟩
    · exact Or.inr (Or.inl ⟨rfl, hτlt⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, hji⟩)
  have hgrad_cont :=
    ((isLipschitzSmooth_localObj_of_sample hs hv).hasLipschitzGrad j).continuous_grad
  refine ⟨fun g ↦ sampleGrad F j (φY (proj g)) (g ⟨(t, τ, j), hmem⟩) -
      gradient (localObj 𝒟 F j) (φY (proj g)), ?_, fun ω ↦ by
        simp only [proj]; rw [← hφYeq ω]⟩
  exact ((measurable_uncurry_sampleGrad hs hv j).comp
    ((hφYm.comp hproj_m).prodMk (measurable_pi_apply (⟨(t, τ, j), hmem⟩ : S)))).sub
    (hgrad_cont.measurable.comp (hφYm.comp hproj_m))

/-- Single-client sum of mini-batch gradient noise satisfies
`E ‖∑_{τ < k} noise_{t,τ,i}‖^2 ≤ k σ_l^2`. -/
theorem integral_norm_sum_noise_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (t k : ℕ) (i : Fin m) :
    ∫ ω, ‖∑ τ ∈ Finset.range k,
      (sampleGrad F i
        (localSAMIter F η ρ (fun r s j ↦ ξ r s j ω)
          (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i τ) (ξ t τ i ω) -
        gradient (localObj 𝒟 F i)
          (localSAMIter F η ρ (fun r s j ↦ ξ r s j ω)
            (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i τ))‖ ^ 2 ∂μ ≤ (k : ℝ) * σ_l ^ 2 := by
  have : Nonempty Ξ := nonempty_of_isProbabilityMeasure (𝒟 i)
  have hsm' := isLipschitzSmooth_iff.mp (isLipschitzSmooth_localObj_of_sample hs hv)
  let e : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun τ ω ↦
    sampleGrad F i
      (localSAMIter F η ρ (fun r s j ↦ ξ r s j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i τ)
      (ξ t τ i ω) -
    gradient (localObj 𝒟 F i)
      (localSAMIter F η ρ (fun r s j ↦ ξ r s j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i τ)
  have heL2 : ∀ τ, MemLp (e τ) 2 μ := fun τ ↦
    (memLp_sampleGrad_comp hs hv hξ
      (measurable_localSAMIter hs hv hξ W η ρ K Q x₀ t i τ)
      (memLp_localSAMIter hs hv hξ W η ρ K Q x₀ t i τ) t τ i).sub
      (memLp_lipschitz_comp (memLp_localSAMIter hs hv hξ W η ρ K Q x₀ t i τ)
        hsm'.1 (hsm'.2.2 i))
  change ∫ ω, ‖∑ τ ∈ Finset.range k, e τ ω‖ ^ 2 ∂μ ≤ (k : ℝ) * σ_l ^ 2
  induction k with
  | zero => simp
  | succ k ih =>
    let S : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ τ ∈ Finset.range k, e τ ω
    have hSL2 : MemLp S 2 μ := memLp_finsetSum (Finset.range k) fun τ _ ↦ heL2 τ
    have hstep : ∀ ω, ‖∑ τ ∈ Finset.range (k + 1), e τ ω‖ ^ 2 =
        ‖S ω‖ ^ 2 + 2 * ⟪S ω, e k ω⟫ + ‖e k ω‖ ^ 2 := fun ω ↦ by
      rw [Finset.sum_range_succ, norm_add_sq_real]
    simp_rw [hstep]
    have h1 : Integrable (fun ω ↦ ‖S ω‖ ^ 2) μ := hSL2.integrable_norm_pow (by decide)
    have h2 : Integrable (fun ω ↦ 2 * ⟪S ω, e k ω⟫) μ :=
      (hSL2.integrable_inner (𝕜 := ℝ) (heL2 k)).const_mul 2
    have h12 : Integrable (fun ω ↦ ‖S ω‖ ^ 2 + 2 * ⟪S ω, e k ω⟫) μ := h1.add h2
    have h3 : Integrable (fun ω ↦ ‖e k ω‖ ^ 2) μ := (heL2 k).integrable_norm_pow (by decide)
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul]
    have hfacS : ∃ φ : ({p : ℕ × ℕ × Fin m | p.1 < t ∨ (p.1 = t ∧ p.2.1 < k) ∨
          (p.1 = t ∧ p.2.1 = k ∧ p.2.2 ≠ i)} → Ξ) → EuclideanSpace ℝ (Fin d),
        Measurable φ ∧ ∀ ω, S ω = φ (fun p ↦ ξ p.1.1 p.1.2.1 p.1.2.2 ω) := by
      classical
      have hterm := fun τ (hτ : τ ∈ Finset.range k) ↦
        exists_past_factorization_noise_term hs hv W η ρ K Q x₀ ξ t k τ i i
          (Or.inl (Finset.mem_range.mp hτ))
      choose φ_f hφm hφe using hterm
      refine ⟨fun g ↦ ∑ τ ∈ (Finset.range k).attach, φ_f τ.1 τ.2 g,
        Finset.measurable_sum _ fun τ _ ↦ hφm τ.1 τ.2, fun ω ↦ ?_⟩
      rw [show S ω = ∑ τ ∈ Finset.range k, e τ ω from rfl, ← Finset.sum_attach (Finset.range k)]
      exact Finset.sum_congr rfl fun τ _ ↦ hφe τ.1 τ.2 ω
    have horth := integral_inner_noise_eq_zero hs hv hξ W η ρ K Q x₀ t k i hSL2 hfacS
    have hvar := integral_norm_noise_sq_le hs hv hξ W η ρ K Q x₀ t k i
    rw [horth, mul_zero, add_zero, Nat.cast_succ, add_mul, one_mul]
    linarith

/-- Cross-client and multi-step sum of mini-batch gradient noise satisfies
`E ‖∑_i ∑_{τ < K} noise_{t,τ,i}‖^2 ≤ m K σ_l^2`. -/
theorem integral_norm_double_sum_noise_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω, ‖∑ i : Fin m, ∑ τ ∈ Finset.range K,
      (sampleGrad F i
        (localSAMIter F η ρ (fun r s j ↦ ξ r s j ω)
          (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i τ) (ξ t τ i ω) -
        gradient (localObj 𝒟 F i)
          (localSAMIter F η ρ (fun r s j ↦ ξ r s j ω)
            (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i τ))‖ ^ 2 ∂μ ≤
      (m : ℝ) * (K : ℝ) * σ_l ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : Nonempty Ξ := nonempty_of_isProbabilityMeasure (𝒟 ⟨0, hm⟩)
  have hsm' := isLipschitzSmooth_iff.mp (isLipschitzSmooth_localObj_of_sample hs hv)
  let e : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun τ i ω ↦
    sampleGrad F i
      (localSAMIter F η ρ (fun r s j ↦ ξ r s j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i τ)
      (ξ t τ i ω) -
    gradient (localObj 𝒟 F i)
      (localSAMIter F η ρ (fun r s j ↦ ξ r s j ω) (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i τ)
  have heL2 : ∀ τ i, MemLp (e τ i) 2 μ := fun τ i ↦
    (memLp_sampleGrad_comp hs hv hξ
      (measurable_localSAMIter hs hv hξ W η ρ K Q x₀ t i τ)
      (memLp_localSAMIter hs hv hξ W η ρ K Q x₀ t i τ) t τ i).sub
      (memLp_lipschitz_comp (memLp_localSAMIter hs hv hξ W η ρ K Q x₀ t i τ)
        hsm'.1 (hsm'.2.2 i))
  change ∫ ω, ‖∑ i : Fin m, ∑ τ ∈ Finset.range K, e τ i ω‖ ^ 2 ∂μ ≤ (m : ℝ) * (K : ℝ) * σ_l ^ 2
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))) (t := Finset.range K)]
  have hmain : ∀ k : ℕ, ∫ ω, ‖∑ τ ∈ Finset.range k, ∑ i : Fin m, e τ i ω‖ ^ 2 ∂μ ≤
      (k : ℝ) * (m : ℝ) * σ_l ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hclient : ∀ s : Finset (Fin m),
          ∫ ω, ‖(∑ τ ∈ Finset.range k, ∑ j : Fin m, e τ j ω) + ∑ j ∈ s, e k j ω‖ ^ 2 ∂μ ≤
            (∫ ω, ‖∑ τ ∈ Finset.range k, ∑ j : Fin m, e τ j ω‖ ^ 2 ∂μ) +
              (s.card : ℝ) * σ_l ^ 2 := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simp
        | @insert i s hi ihs =>
          let U : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
            (∑ τ ∈ Finset.range k, ∑ j : Fin m, e τ j ω) + ∑ j ∈ s, e k j ω
          have hUL2 : MemLp U 2 μ :=
            (memLp_finsetSum (Finset.range k) fun τ _ ↦
              memLp_finsetSum Finset.univ fun j _ ↦ heL2 τ j).add
              (memLp_finsetSum s fun j _ ↦ heL2 k j)
          have hstep : ∀ ω,
              ‖(∑ τ ∈ Finset.range k, ∑ j : Fin m, e τ j ω) +
                ∑ j ∈ insert i s, e k j ω‖ ^ 2 =
                ‖U ω‖ ^ 2 + 2 * ⟪U ω, e k i ω⟫ + ‖e k i ω‖ ^ 2 := fun ω ↦ by
            rw [Finset.sum_insert hi]
            have : (∑ τ ∈ Finset.range k, ∑ j : Fin m, e τ j ω) +
                (e k i ω + ∑ j ∈ s, e k j ω) = U ω + e k i ω := by
              simp only [U]; abel
            rw [this, norm_add_sq_real]
          simp_rw [hstep]
          have h1 : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hUL2.integrable_norm_pow (by decide)
          have h2 : Integrable (fun ω ↦ 2 * ⟪U ω, e k i ω⟫) μ :=
            (hUL2.integrable_inner (𝕜 := ℝ) (heL2 k i)).const_mul 2
          have h12 : Integrable (fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, e k i ω⟫) μ := h1.add h2
          have h3 : Integrable (fun ω ↦ ‖e k i ω‖ ^ 2) μ :=
            (heL2 k i).integrable_norm_pow (by decide)
          rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul]
          have hfacU : ∃ φ : ({p : ℕ × ℕ × Fin m | p.1 < t ∨ (p.1 = t ∧ p.2.1 < k) ∨
                (p.1 = t ∧ p.2.1 = k ∧ p.2.2 ≠ i)} → Ξ) → EuclideanSpace ℝ (Fin d),
              Measurable φ ∧ ∀ ω, U ω = φ (fun p ↦ ξ p.1.1 p.1.2.1 p.1.2.2 ω) := by
            have h1f := fun τ (hτ : τ ∈ Finset.range k) (j : Fin m) ↦
              exists_past_factorization_noise_term hs hv W η ρ K Q x₀ ξ t k τ i j
                (Or.inl (Finset.mem_range.mp hτ))
            have h2f := fun j (hj : j ∈ s) ↦
              exists_past_factorization_noise_term hs hv W η ρ K Q x₀ ξ t k k i j
                (Or.inr ⟨rfl, fun heq ↦ hi (heq ▸ hj)⟩)
            choose φ1 hφ1m hφ1e using h1f
            choose φ2 hφ2m hφ2e using h2f
            refine ⟨fun g ↦ (∑ τ ∈ (Finset.range k).attach, ∑ j : Fin m, φ1 τ.1 τ.2 j g) +
                ∑ j ∈ s.attach, φ2 j.1 j.2 g, ?_, fun ω ↦ ?_⟩
            · exact (Finset.measurable_sum _ fun τ _ ↦
                Finset.measurable_sum _ fun j _ ↦ hφ1m τ.1 τ.2 j).add
                (Finset.measurable_sum _ fun j _ ↦ hφ2m j.1 j.2)
            · simp only [U]
              congr 1
              · rw [← Finset.sum_attach (Finset.range k)]
                exact Finset.sum_congr rfl fun τ _ ↦
                  Finset.sum_congr rfl fun j _ ↦ hφ1e τ.1 τ.2 j ω
              · rw [← Finset.sum_attach s]
                exact Finset.sum_congr rfl fun j _ ↦ hφ2e j.1 j.2 ω
          have horth := integral_inner_noise_eq_zero hs hv hξ W η ρ K Q x₀ t k i hUL2 hfacU
          have hvar := integral_norm_noise_sq_le hs hv hξ W η ρ K Q x₀ t k i
          rw [horth, mul_zero, add_zero, Finset.card_insert_of_notMem hi, Nat.cast_add,
            Nat.cast_one, add_mul, one_mul]
          linarith
      have hc := hclient Finset.univ
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      simp_rw [Finset.sum_range_succ _ k]
      rw [Nat.cast_succ, add_mul, one_mul, add_mul]
      linarith
  simpa [mul_comm] using hmain K

end OrthogonalityBounds

end Papers.arxiv_2302_04083
