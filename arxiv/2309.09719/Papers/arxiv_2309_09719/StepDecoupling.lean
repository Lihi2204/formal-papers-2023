module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Shixiang Chen, Jingwei
   Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "FedLALR: Client-Specific Adaptive Learning Rates
   Achieve Linear Speedup for Non-IID Data", arXiv:2309.09719 (v1),
   https://arxiv.org/abs/2309.09719. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09719.ClientDrift
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# FedLALR Canonical Sample Space, Step Decoupling, and Iterate Boundedness

Formalizes the canonical infinite-product sample space (`Measure.infinitePi`), Fubini conditional
step decoupling across communication rounds and local updates, client-independence variance
identities on finite product measures, causal sample-index sets and trajectory measurability
factorizations, unbiased gradient `L^∞` bounds, and deterministic Euclidean distance bounds on
server, client, averaged, and extrapolated iterates of Hao Sun, Li Shen, Shixiang Chen, Jingwei
Sun, Jing Li, Guangzhong Sun, and Dacheng Tao, *"FedLALR: Client-Specific Adaptive Learning Rates
Achieve Linear Speedup for Non-IID Data"* (`arXiv:2309.09719v1`), under standard Lean axioms.

## Main declarations

- **Canonical product sample space**:
  `infinitePi_stream_measurable`, `infinitePi_stream_iIndepFun`, `infinitePi_stream_map`.
- **Fubini step decoupling & product-measure variance identity**:
  `map_batch_eq_pi`, `FactorsThroughSamples`, `integral_step_decouple`,
  `integral_step_decouple_of_range_bound`, `integral_pi_eval`, `integral_pi_norm_sq_sum_eq`,
  `pastSampleSet`, `mem_pastSampleSet`, `not_mem_pastSampleSet_pred`, `pastSampleSet_mono_k`,
  `pastSampleSet_subset_succ_zero`.
- **Trajectory measurability factorizations**:
  `factorsThroughSamples_roundState_and_localTrace`, `factorsThroughSamples_roundState_x`,
  `factorsThroughSamples_roundState_m`, `factorsThroughSamples_roundState_vHat`,
  `factorsThroughSamples_localTrace_x`, `factorsThroughSamples_localX`,
  `factorsThroughSamples_barLocalX`, `factorsThroughSamples_localM`,
  `factorsThroughSamples_localV`, `factorsThroughSamples_localVHat`,
  `factorsThroughSamples_localEta`, `factorsThroughSamples_flatX_of_pos`,
  `factorsThroughSamples_flatXBar_of_pos`, `factorsThroughSamples_flatZ_of_pos`,
  `factorsThroughSamples_flatM_pred`, `factorsThroughSamples_flatVHat_pred`,
  `factorsThroughSamples_flatVHatBar_pred`, `factorsThroughSamples_flatTheta_pred`,
  `factorsThroughSamples_flatThetaBar_pred`, `flatG_realizedGrad_eq`.
- **Gradient `L^∞` bounds & deterministic iterate/variation bounds**:
  `norm_ofLp_grad_le`, `norm_ofLp_globalGrad_le`, `norm_roundState_x_sub_x0_le`,
  `norm_flatX_sub_x0_le`, `norm_flatXBar_sub_x0_le`, `norm_flatZ_sub_x0_le`,
  `sum_norm_sq_avg_hadamard_flatG_flatTheta_sub_le`.

## Source correspondence

- `4-Analysis.tex:5-16`: `norm_ofLp_grad_le`, `norm_ofLp_globalGrad_le`.
- `6-Appendix.tex:214-219, 411-425, 539-551`:
  `integral_step_decouple`, `integral_step_decouple_of_range_bound`, `integral_pi_norm_sq_sum_eq`,
  `factorsThroughSamples_roundState_and_localTrace`.
-/

public section

namespace Papers.arxiv_2309_09719

open MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### 1. Canonical Product Sample Space (`Measure.infinitePi`) -/

section CanonicalProductSpace
variable {N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Coordinate evaluation `(t, k, i)` on the product sample space `(ℕ × ℕ × Fin N) → Ξ` is
Borel measurable. -/
theorem infinitePi_stream_measurable (t k : ℕ) (i : Fin N) :
    Measurable (fun ω : (ℕ × ℕ × Fin N) → Ξ ↦ ω (t, k, i)) :=
  measurable_pi_apply (t, k, i)

/-- Sample coordinates `(t, k, i)` on `(ℕ × ℕ × Fin N) → Ξ` are mutually independent under
`Measure.infinitePi (fun p : ℕ × ℕ × Fin N ↦ D p.2.2)`. -/
theorem infinitePi_stream_iIndepFun (D : Fin N → Measure Ξ) [∀ i, IsProbabilityMeasure (D i)] :
    ProbabilityTheory.iIndepFun
      (fun (p : ℕ × ℕ × Fin N) (ω : (ℕ × ℕ × Fin N) → Ξ) ↦ ω p)
      (Measure.infinitePi (fun p : ℕ × ℕ × Fin N ↦ D p.2.2)) :=
  ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : Ξ) ↦ x) fun _ ↦ measurable_id

/-- Each sample coordinate `(t, k, i)` under `Measure.infinitePi (fun p : ℕ × ℕ × Fin N ↦ D p.2.2)`
has marginal distribution `D i`. -/
theorem infinitePi_stream_map (D : Fin N → Measure Ξ) [∀ i, IsProbabilityMeasure (D i)]
    (t k : ℕ) (i : Fin N) :
    (Measure.infinitePi (fun p : ℕ × ℕ × Fin N ↦ D p.2.2)).map
      (fun ω ↦ ω (t, k, i)) = D i :=
  Measure.infinitePi_map_eval (fun p : ℕ × ℕ × Fin N ↦ D p.2.2) (t, k, i)

end CanonicalProductSpace

/-! ### 2. Fubini Step Decoupling, Product Marginals, and Trajectory Measurability -/

section StepDecoupling

/-- Joint law of the client sample batch `ω ↦ (fun i ↦ ξ ω t k i)` at round `t` and local
step `k` equals the finite product measure `Measure.pi D`. -/
theorem map_batch_eq_pi {N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {D : Fin N → Measure Ξ}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    (t k : ℕ) :
    P.map (fun ω (i : Fin N) ↦ ξ ω t k i) = Measure.pi D := by
  have hinj : Function.Injective (fun i : Fin N ↦ (t, k, i)) :=
    fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2
  have hsub : ProbabilityTheory.iIndepFun (fun (i : Fin N) (ω : Ω) ↦ ξ ω t k i) P :=
    hξ_indep.precomp hinj
  rw [hsub.map_fun_eq_pi_map fun i ↦ (hξ_meas t k i).aemeasurable]
  simp_rw [hξ_ident t k]

/-- Predicate asserting that `H : Ω → α` depends measurably only on the sample coordinates
indexed by `S : Finset (ℕ × ℕ × Fin N)`. -/
def FactorsThroughSamples {N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (S : Finset (ℕ × ℕ × Fin N))
    {α : Type*} [MeasurableSpace α] (H : Ω → α) : Prop :=
  ∃ φ : (S → Ξ) → α, Measurable φ ∧
    ∀ ω, H ω = φ (fun p ↦ ξ ω p.1.1 p.1.2.1 p.1.2.2)

/-- Definitional unfolding of `FactorsThroughSamples`. -/
theorem factorsThroughSamples_def {N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (S : Finset (ℕ × ℕ × Fin N))
    {α : Type*} [MeasurableSpace α] (H : Ω → α) :
    FactorsThroughSamples ξ S H =
      (∃ φ : (S → Ξ) → α, Measurable φ ∧
        ∀ ω, H ω = φ (fun p ↦ ξ ω p.1.1 p.1.2.1 p.1.2.2)) := by rfl

/-- Characterization of `FactorsThroughSamples`. -/
@[simp, grind =] theorem factorsThroughSamples_iff {N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (S : Finset (ℕ × ℕ × Fin N))
    {α : Type*} [MeasurableSpace α] (H : Ω → α) :
    FactorsThroughSamples ξ S H ↔
      ∃ φ : (S → Ξ) → α, Measurable φ ∧
        ∀ ω, H ω = φ (fun p ↦ ξ ω p.1.1 p.1.2.1 p.1.2.2) := by rfl

/-- Any function factoring measurably through `ξ` on `S` is measurable. -/
theorem FactorsThroughSamples.measurable {N : ℕ} {Ω Ξ α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace α]
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ} (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    {S : Finset (ℕ × ℕ × Fin N)} {H : Ω → α} (hH : FactorsThroughSamples ξ S H) :
    Measurable H := by
  obtain ⟨φ, hφ, hEq⟩ := hH
  have hpi : Measurable (fun (ω : Ω) (p : S) ↦ ξ ω p.1.1 p.1.2.1 p.1.2.2) :=
    measurable_pi_iff.mpr fun p ↦ hξ_meas p.1.1 p.1.2.1 p.1.2.2
  have hfun : H = φ ∘ fun (ω : Ω) (p : S) ↦ ξ ω p.1.1 p.1.2.1 p.1.2.2 := funext hEq
  rw [hfun]; exact hφ.comp hpi

/-- Constant maps factor through any sample index set `S`. -/
theorem FactorsThroughSamples.const {N : ℕ} {Ω Ξ α : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace α]
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (S : Finset (ℕ × ℕ × Fin N)) (c : α) :
    FactorsThroughSamples ξ S (fun _ : Ω ↦ c) :=
  ⟨fun _ ↦ c, measurable_const, fun _ ↦ rfl⟩

/-- Evaluating `ξ ω t k i` factors through `S` whenever `(t, k, i) ∈ S`. -/
theorem FactorsThroughSamples.sample {N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) {S : Finset (ℕ × ℕ × Fin N)}
    {t k : ℕ} {i : Fin N} (hmem : (t, k, i) ∈ S) :
    FactorsThroughSamples ξ S (fun ω ↦ ξ ω t k i) :=
  ⟨fun s ↦ s ⟨(t, k, i), hmem⟩, measurable_pi_apply _, fun _ ↦ rfl⟩

/-- Monotonicity of `FactorsThroughSamples` in the sample index set `S ⊆ S'`. -/
theorem FactorsThroughSamples.mono {N : ℕ} {Ω Ξ α : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace α]
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {S S' : Finset (ℕ × ℕ × Fin N)} (hsub : S ⊆ S')
    {H : Ω → α} (hH : FactorsThroughSamples ξ S H) :
    FactorsThroughSamples ξ S' H := by
  obtain ⟨φ, hφ, hEq⟩ := hH
  refine ⟨fun s' ↦ φ (fun p ↦ s' ⟨p.1, hsub p.2⟩), ?_, fun ω ↦ hEq ω⟩
  exact hφ.comp (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _)

/-- Post-composition of `FactorsThroughSamples` with a measurable function `ψ`. -/
theorem FactorsThroughSamples.comp {N : ℕ} {Ω Ξ α β : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace α] [MeasurableSpace β]
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {S : Finset (ℕ × ℕ × Fin N)}
    {H : Ω → α} (hH : FactorsThroughSamples ξ S H)
    {ψ : α → β} (hψ : Measurable ψ) :
    FactorsThroughSamples ξ S (fun ω ↦ ψ (H ω)) := by
  obtain ⟨φ, hφ, hEq⟩ := hH
  exact ⟨ψ ∘ φ, hψ.comp hφ, fun ω ↦ by simp [hEq ω]⟩

/-- Pairing two maps that factor through `S` produces a product map factoring through `S`. -/
theorem FactorsThroughSamples.prodMk {N : ℕ} {Ω Ξ α β : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace α] [MeasurableSpace β]
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {S : Finset (ℕ × ℕ × Fin N)}
    {H₁ : Ω → α} (h₁ : FactorsThroughSamples ξ S H₁)
    {H₂ : Ω → β} (h₂ : FactorsThroughSamples ξ S H₂) :
    FactorsThroughSamples ξ S (fun ω ↦ (H₁ ω, H₂ ω)) := by
  obtain ⟨φ₁, hφ₁, hEq₁⟩ := h₁
  obtain ⟨φ₂, hφ₂, hEq₂⟩ := h₂
  exact ⟨fun s ↦ (φ₁ s, φ₂ s), hφ₁.prodMk hφ₂, fun ω ↦ Prod.ext (hEq₁ ω) (hEq₂ ω)⟩

/-- Combining a family of maps factoring through `S` into a dependent product map. -/
theorem FactorsThroughSamples.pi {N : ℕ} {Ω Ξ ι : Type*}
    [MeasurableSpace Ξ] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {S : Finset (ℕ × ℕ × Fin N)}
    {H : ∀ i, Ω → α i} (hH : ∀ i, FactorsThroughSamples ξ S (H i)) :
    FactorsThroughSamples ξ S (fun ω i ↦ H i ω) := by
  classical
  choose φ hφ hEq using hH
  exact ⟨fun s i ↦ φ i s, measurable_pi_iff.mpr fun i ↦ hφ i, fun ω ↦ funext fun i ↦ hEq i ω⟩

/-- Fubini step-decoupling theorem: if `H` factors measurably through samples in `S`, none of
`(t, k, i)` lies in `S`, and `Ψ` is jointly measurable and uniformly bounded, then
`Ψ (H ω) (fun i ↦ ξ ω t k i)` is integrable and its expectation decouples as an iterated
integral against `Measure.pi D`. -/
theorem integral_step_decouple {N : ℕ} {Ω Ξ α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    {S : Finset (ℕ × ℕ × Fin N)} {H : Ω → α} (hH : FactorsThroughSamples ξ S H)
    {t k : ℕ} (hnotMem : ∀ i : Fin N, (t, k, i) ∉ S)
    {Ψ : α → (Fin N → Ξ) → ℝ} (hΨ_meas : Measurable (Function.uncurry Ψ))
    {B : ℝ} (hΨ_bound : ∀ a s, |Ψ a s| ≤ B) :
    Integrable (fun ω ↦ Ψ (H ω) (fun i ↦ ξ ω t k i)) P ∧
      (∀ a, Integrable (fun s ↦ Ψ a s) (Measure.pi D)) ∧
      (∫ ω, Ψ (H ω) (fun i ↦ ξ ω t k i) ∂P) =
        ∫ ω, (∫ s, Ψ (H ω) s ∂Measure.pi D) ∂P := by
  have hH_meas : Measurable H := hH.measurable hξ_meas
  have hB_meas : Measurable (fun ω (i : Fin N) ↦ ξ ω t k i) :=
    measurable_pi_iff.mpr fun i ↦ hξ_meas t k i
  have hint_P : Integrable (fun ω ↦ Ψ (H ω) (fun i ↦ ξ ω t k i)) P :=
    Integrable.of_bound
      ((hΨ_meas.comp (hH_meas.prodMk hB_meas)).aestronglyMeasurable)
      B (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using hΨ_bound (H ω) (fun i ↦ ξ ω t k i))
  have hint_pi : ∀ a, Integrable (fun s ↦ Ψ a s) (Measure.pi D) := fun a ↦
    Integrable.of_bound
      ((hΨ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      B (Filter.Eventually.of_forall fun s ↦ by
        simpa only [Real.norm_eq_abs] using hΨ_bound a s)
  refine ⟨hint_P, hint_pi, ?_⟩
  obtain ⟨φ, hφ_meas, hH_eq⟩ := hH
  let T : Finset (ℕ × ℕ × Fin N) := Finset.univ.image (fun i : Fin N ↦ (t, k, i))
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun p hpS hpT ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpT
    exact hnotMem i hpS
  have hind_fin := hξ_indep.indepFun_finset S T hST fun p ↦ hξ_meas p.1 p.2.1 p.2.2
  let ψ : (T → Ξ) → (Fin N → Ξ) := fun u i ↦
    u ⟨(t, k, i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hInd : ProbabilityTheory.IndepFun H (fun ω (i : Fin N) ↦ ξ ω t k i) P := by
    have hcomp := hind_fin.comp hφ_meas hψ_meas
    have h1 : φ ∘ (fun ω (p : S) ↦ ξ ω p.1.1 p.1.2.1 p.1.2.2) = H :=
      funext fun ω ↦ (hH_eq ω).symm
    have h2 : ψ ∘ (fun ω (p : T) ↦ ξ ω p.1.1 p.1.2.1 p.1.2.2) =
        fun ω (i : Fin N) ↦ ξ ω t k i := rfl
    rwa [h1, h2] at hcomp
  have hmap_prod : P.map (fun ω ↦ (H ω, fun i : Fin N ↦ ξ ω t k i)) =
      (P.map H).prod (Measure.pi D) := by
    rw [hInd.map_prod_eq_prod_map_map hH_meas.aemeasurable hB_meas.aemeasurable,
      map_batch_eq_pi hξ_meas hξ_indep hξ_ident t k]
  have hint_prod : Integrable (Function.uncurry Ψ) ((P.map H).prod (Measure.pi D)) :=
    Integrable.of_bound hΨ_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun q ↦ by
        simpa only [Real.norm_eq_abs, Function.uncurry] using hΨ_bound q.1 q.2)
  have hF : Measurable (fun a ↦ ∫ s, Ψ a s ∂Measure.pi D) :=
    hΨ_meas.stronglyMeasurable.integral_prod_right.measurable
  have hlhs : (∫ ω, Ψ (H ω) (fun i ↦ ξ ω t k i) ∂P) =
      ∫ q, Function.uncurry Ψ q ∂((P.map H).prod (Measure.pi D)) := by
    rw [← hmap_prod,
      integral_map (hH_meas.prodMk hB_meas).aemeasurable hΨ_meas.aestronglyMeasurable]
    rfl
  have hrhs : (∫ ω, (∫ s, Ψ (H ω) s ∂Measure.pi D) ∂P) =
      ∫ a, (∫ s, Ψ a s ∂Measure.pi D) ∂(P.map H) :=
    (integral_map hH_meas.aemeasurable hF.aestronglyMeasurable).symm
  rw [hlhs, hrhs, integral_prod _ hint_prod]
  rfl

/-- Range-bounded variant of `integral_step_decouple` obtained by clamping `Ψ` outside `[-B, B]`. -/
theorem integral_step_decouple_of_range_bound {N : ℕ} {Ω Ξ α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    {S : Finset (ℕ × ℕ × Fin N)} {H : Ω → α} (hH : FactorsThroughSamples ξ S H)
    {t k : ℕ} (hnotMem : ∀ i : Fin N, (t, k, i) ∉ S)
    {Ψ : α → (Fin N → Ξ) → ℝ} (hΨ_meas : Measurable (Function.uncurry Ψ))
    {B : ℝ} (hB : 0 ≤ B) (hΨ_bound : ∀ ω s, |Ψ (H ω) s| ≤ B) :
    Integrable (fun ω ↦ Ψ (H ω) (fun i ↦ ξ ω t k i)) P ∧
      (∀ ω, Integrable (fun s ↦ Ψ (H ω) s) (Measure.pi D)) ∧
      (∫ ω, Ψ (H ω) (fun i ↦ ξ ω t k i) ∂P) =
        ∫ ω, (∫ s, Ψ (H ω) s ∂Measure.pi D) ∂P := by
  let Ψ' : α → (Fin N → Ξ) → ℝ := fun a s ↦ max (-B) (min B (Ψ a s))
  have hΨ'_meas : Measurable (Function.uncurry Ψ') :=
    measurable_const.max (measurable_const.min hΨ_meas)
  have hΨ'_bound : ∀ a s, |Ψ' a s| ≤ B := fun a s ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hΨ'_eq : ∀ ω s, Ψ' (H ω) s = Ψ (H ω) s := fun ω s ↦ by
    have hb := abs_le.mp (hΨ_bound ω s)
    dsimp only [Ψ']
    rw [min_eq_right hb.2, max_eq_right hb.1]
  obtain ⟨hint_P', hint_pi', heq'⟩ := integral_step_decouple
    hξ_meas hξ_indep hξ_ident hH hnotMem hΨ'_meas hΨ'_bound
  refine ⟨hint_P'.congr (Filter.Eventually.of_forall fun ω ↦ hΨ'_eq ω _), fun ω ↦ ?_, ?_⟩
  · exact (hint_pi' (H ω)).congr (Filter.Eventually.of_forall fun s ↦ hΨ'_eq ω s)
  · simp_rw [← hΨ'_eq]; exact heq'

/-- Marginal expectation of a measurable coordinate function under `Measure.pi D`. -/
theorem integral_pi_eval {N : ℕ} {Ξ E : Type*}
    [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (D : Fin N → Measure Ξ) [∀ i, IsProbabilityMeasure (D i)]
    (i : Fin N) {g : Ξ → E} (hg : Measurable g) :
    (∫ s : Fin N → Ξ, g (s i) ∂Measure.pi D) = ∫ ξ_i, g ξ_i ∂(D i) :=
  (integral_map (measurePreserving_eval D i).measurable.aemeasurable
    hg.aestronglyMeasurable).symm.trans (by rw [(measurePreserving_eval D i).map_eq])

/-- Client-independence variance identity on `Measure.pi D`: the expected squared norm of a sum
of zero-mean independent client vectors equals the sum of their individual expected squared
norms. -/
theorem integral_pi_norm_sq_sum_eq {d N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (D : Fin N → Measure Ξ) [∀ i, IsProbabilityMeasure (D i)]
    (z : Fin N → Ξ → EuclideanSpace ℝ (Fin d))
    (hz_meas : ∀ i, Measurable (z i))
    {B : ℝ} (hz_bound : ∀ i ξ_i, ‖z i ξ_i‖ ≤ B)
    (hz_zero : ∀ i, (∫ ξ_i, z i ξ_i ∂(D i)) = 0) :
    (∫ s : Fin N → Ξ, ‖∑ i : Fin N, z i (s i)‖ ^ 2 ∂Measure.pi D) =
      ∑ i : Fin N, ∫ ξ_i, ‖z i ξ_i‖ ^ 2 ∂(D i) := by
  have hz_pi_meas : ∀ i : Fin N, Measurable (fun s : Fin N → Ξ ↦ z i (s i)) :=
    fun i ↦ (hz_meas i).comp (measurable_pi_apply i)
  have hinner_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.1, p.2⟫) := continuous_inner
  have hint_inner : ∀ a ∈ (Finset.univ : Finset (Fin N)),
      ∀ b ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun s : Fin N → Ξ ↦ ⟪z a (s a), z b (s b)⟫) (Measure.pi D) := fun a _ b _ ↦ by
    have hm : Measurable (fun s : Fin N → Ξ ↦ ⟪z a (s a), z b (s b)⟫) :=
      hinner_cont.measurable.comp ((hz_pi_meas a).prodMk (hz_pi_meas b))
    refine Integrable.of_bound hm.aestronglyMeasurable
      (B * B) (Filter.Eventually.of_forall fun s ↦ ?_)
    exact (abs_real_inner_le_norm (z a (s a)) (z b (s b))).trans
      (mul_le_mul (hz_bound a (s a)) (hz_bound b (s b)) (norm_nonneg _)
        ((norm_nonneg _).trans (hz_bound a (s a))))
  have horth : ∀ a ∈ (Finset.univ : Finset (Fin N)),
      ∀ b ∈ (Finset.univ : Finset (Fin N)), a ≠ b →
      (∫ s : Fin N → Ξ, ⟪z a (s a), z b (s b)⟫ ∂Measure.pi D) = 0 := fun a _ b _ hab ↦ by
    have hmp := TauCeti.measurePreserving_eval_pair D hab
    have hpair_meas : Measurable (fun p : Ξ × Ξ ↦ ⟪z a p.1, z b p.2⟫) :=
      hinner_cont.measurable.comp
        (((hz_meas a).comp measurable_fst).prodMk ((hz_meas b).comp measurable_snd))
    have hint_prod : Integrable (fun p : Ξ × Ξ ↦ ⟪z a p.1, z b p.2⟫) ((D a).prod (D b)) := by
      refine Integrable.of_bound hpair_meas.aestronglyMeasurable
        (B * B) (Filter.Eventually.of_forall fun p ↦ ?_)
      exact (abs_real_inner_le_norm (z a p.1) (z b p.2)).trans
        (mul_le_mul (hz_bound a p.1) (hz_bound b p.2) (norm_nonneg _)
          ((norm_nonneg _).trans (hz_bound a p.1)))
    have h1 : (∫ s : Fin N → Ξ, ⟪z a (s a), z b (s b)⟫ ∂Measure.pi D) =
        ∫ p : Ξ × Ξ, ⟪z a p.1, z b p.2⟫ ∂((D a).prod (D b)) :=
      (integral_map hmp.measurable.aemeasurable hpair_meas.aestronglyMeasurable).symm.trans
        (by rw [hmp.map_eq])
    rw [h1, integral_prod (fun p : Ξ × Ξ ↦ ⟪z a p.1, z b p.2⟫) hint_prod]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hint_b : Integrable (z b) (D b) :=
      Integrable.of_bound (hz_meas b).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun y ↦ hz_bound b y)
    have hcomm : (∫ y, ⟪z a x, z b y⟫ ∂(D b)) = ⟪z a x, ∫ y, z b y ∂(D b)⟫ := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ (z a x) : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integral_comp_comm hint_b
    dsimp only; rw [hcomm, hz_zero b, inner_zero_right]; rfl
  rw [integral_norm_sum_sq_eq (Measure.pi D) Finset.univ
    (fun i (s : Fin N → Ξ) ↦ z i (s i)) hint_inner horth]
  exact Finset.sum_congr rfl fun i _ ↦ integral_pi_eval D i ((hz_meas i).norm.pow_const 2)

/-- Finite set of `(round, localStep, client)` sample indices realized up to `(t, k)`: all
`(τ, κ, i)` with `τ < t` and `1 ≤ κ ≤ K τ`, together with `(t, κ, i)` for `1 ≤ κ ≤ k`. -/
def pastSampleSet {N : ℕ} (K : ℕ → ℕ) (t k : ℕ) : Finset (ℕ × ℕ × Fin N) :=
  ((Finset.range t).biUnion fun τ ↦
    (Finset.Icc 1 (K τ)).biUnion fun κ ↦
      Finset.univ.image fun i : Fin N ↦ (τ, κ, i)) ∪
  ((Finset.Icc 1 k).biUnion fun κ ↦
    Finset.univ.image fun i : Fin N ↦ (t, κ, i))

/-- Definitional unfolding of `pastSampleSet`. -/
theorem pastSampleSet_def {N : ℕ} (K : ℕ → ℕ) (t k : ℕ) :
    pastSampleSet (N := N) K t k =
      ((Finset.range t).biUnion fun τ ↦
        (Finset.Icc 1 (K τ)).biUnion fun κ ↦
          Finset.univ.image fun i : Fin N ↦ (τ, κ, i)) ∪
      ((Finset.Icc 1 k).biUnion fun κ ↦
        Finset.univ.image fun i : Fin N ↦ (t, κ, i)) := by rfl

/-- Membership characterization for `pastSampleSet`. -/
theorem mem_pastSampleSet {N : ℕ} (K : ℕ → ℕ) (t k : ℕ) (p : ℕ × ℕ × Fin N) :
    p ∈ pastSampleSet K t k ↔
      (p.1 < t ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ K p.1) ∨ (p.1 = t ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ k) := by
  rcases p with ⟨τ, κ, i⟩
  simp only [pastSampleSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro (⟨τ', hτ', κ', ⟨h1, h2⟩, i', rfl, rfl, rfl⟩ | ⟨κ', ⟨h1, h2⟩, i', rfl, rfl, rfl⟩)
    · exact Or.inl ⟨hτ', h1, h2⟩
    · exact Or.inr ⟨rfl, h1, h2⟩
  · rintro (⟨hτ, h1, h2⟩ | ⟨rfl, h1, h2⟩)
    · exact Or.inl ⟨τ, hτ, κ, ⟨h1, h2⟩, i, rfl, rfl, rfl⟩
    · exact Or.inr ⟨κ, ⟨h1, h2⟩, i, rfl, rfl, rfl⟩

/-- The current sample `(t, k, i)` for `1 ≤ k` does not lie in `pastSampleSet K t (k - 1)`. -/
theorem not_mem_pastSampleSet_pred {N : ℕ} (K : ℕ → ℕ) (t : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin N) : (t, k, i) ∉ pastSampleSet K t (k - 1) := by
  rw [mem_pastSampleSet]; dsimp only; omega

/-- Monotonicity of `pastSampleSet K t` in the local step index `k`. -/
theorem pastSampleSet_mono_k {N : ℕ} (K : ℕ → ℕ) (t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    pastSampleSet (N := N) K t k₁ ⊆ pastSampleSet (N := N) K t k₂ := by
  intro p hp; rw [mem_pastSampleSet] at hp ⊢
  rcases hp with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3.trans hk⟩

/-- Any sample index in `pastSampleSet K t k` with `k ≤ K t` belongs to
`pastSampleSet K (t + 1) 0`. -/
theorem pastSampleSet_subset_succ_zero {N : ℕ} (K : ℕ → ℕ) (t k : ℕ) (hk : k ≤ K t) :
    pastSampleSet (N := N) K t k ⊆ pastSampleSet (N := N) K (t + 1) 0 := by
  intro p hp; rw [mem_pastSampleSet] at hp ⊢
  rcases hp with ⟨h1, h2, h3⟩ | ⟨rfl, h2, h3⟩
  · exact Or.inl ⟨by omega, h2, h3⟩
  · exact Or.inl ⟨by omega, h2, h3.trans hk⟩

end StepDecoupling

section TrajectoryFactors
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
  {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}

private abbrev LocTuple (d : ℕ) :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private abbrev SrvTuple (d : ℕ) :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private noncomputable def stepTupleMap (α β₁ β₂ : ℝ)
    (q : LocTuple d × EuclideanSpace ℝ (Fin d)) : LocTuple d :=
  let st := localStep α β₁ β₂ ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2⟩ q.2
  (st.x, st.m, st.v, st.vHat)

private theorem measurable_stepTupleMap (α β₁ β₂ : ℝ) :
    Measurable (stepTupleMap (d := d) α β₁ β₂) := by
  have hx : Measurable (fun q : LocTuple d × EuclideanSpace ℝ (Fin d) ↦ q.1.1) :=
    measurable_fst.comp measurable_fst
  have hm : Measurable (fun q : LocTuple d × EuclideanSpace ℝ (Fin d) ↦ q.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hv : Measurable (fun q : LocTuple d × EuclideanSpace ℝ (Fin d) ↦ q.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hvHat : Measurable (fun q : LocTuple d × EuclideanSpace ℝ (Fin d) ↦ q.1.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact (measurable_localStep_x α β₁ β₂ hx hm hv hvHat measurable_snd).prodMk
    ((measurable_localStep_m α β₁ β₂ hm measurable_snd).prodMk
      ((measurable_localStep_v α β₁ β₂ hv measurable_snd).prodMk
        (measurable_localStep_vHat α β₁ β₂ hv hvHat measurable_snd)))

private def initLocalTupleMap (mom : MomentumStrategy) (q : SrvTuple d) : LocTuple d :=
  let st := initLocalState mom ⟨q.1, q.2.1, q.2.2⟩
  (st.x, st.m, st.v, st.vHat)

private theorem measurable_initLocalTupleMap (mom : MomentumStrategy) :
    Measurable (initLocalTupleMap (d := d) mom) := by
  cases mom with
  | syncAverage =>
    exact measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  | restartZero =>
    exact measurable_fst.prodMk
      (measurable_const.prodMk
        ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))

private noncomputable def serverSyncTupleMap (mom : MomentumStrategy) (sync : SecondMomentSync)
    (q : SrvTuple d × (Fin N → LocTuple d)) : SrvTuple d :=
  let srv := serverUpdate mom sync ⟨q.1.1, q.1.2.1, q.1.2.2⟩
    fun i ↦ ⟨(q.2 i).1, (q.2 i).2.1, (q.2 i).2.2.1, (q.2 i).2.2.2⟩
  (srv.x, srv.m, srv.vHat)

private theorem measurable_serverSyncTupleMap (mom : MomentumStrategy)
    (sync : SecondMomentSync) :
    Measurable (serverSyncTupleMap (d := d) (N := N) mom sync) := by
  have hx : Measurable (fun q : SrvTuple d × (Fin N → LocTuple d) ↦
      (1 / (N : ℝ)) • ∑ i : Fin N, (q.2 i).1) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)).const_smul (1 / (N : ℝ))
  have hm : Measurable (fun q : SrvTuple d × (Fin N → LocTuple d) ↦
      (serverSyncTupleMap mom sync q).2.1) := by
    cases mom with
    | syncAverage =>
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_fst.comp measurable_snd).comp
          ((measurable_pi_apply i).comp measurable_snd)).const_smul (1 / (N : ℝ))
    | restartZero => exact measurable_const
  have hv : Measurable (fun q : SrvTuple d × (Fin N → LocTuple d) ↦
      (serverSyncTupleMap mom sync q).2.2) := by
    cases sync with
    | average =>
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
          ((measurable_pi_apply i).comp measurable_snd)).const_smul (1 / (N : ℝ))
    | maximize =>
      exact measurable_clientVecMax
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
        fun i ↦ (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
          ((measurable_pi_apply i).comp measurable_snd)
  exact hx.prodMk (hm.prodMk hv)

private theorem factorsThroughSamples_localTrace_all
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t : ℕ)
    (hsrv : FactorsThroughSamples ξ (pastSampleSet K t 0)
      (fun ω ↦
        let srv := roundState mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t
        (srv.x, srv.m, srv.vHat))) (k : ℕ) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K t k)
      (fun ω ↦
        let tr := localTrace mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k i
        (tr.x, tr.m, tr.v, tr.vHat)) := by
  induction k with
  | zero => exact hsrv.comp (measurable_initLocalTupleMap mom)
  | succ k ih =>
    have hprev := ih.mono (pastSampleSet_mono_k K t (Nat.le_succ k))
    have hsamp : FactorsThroughSamples ξ (pastSampleSet K t (k + 1)) (fun ω ↦ ξ ω t (k + 1) i) :=
      FactorsThroughSamples.sample ξ
        ((mem_pastSampleSet K t (k + 1) (t, k + 1, i)).mpr (Or.inr ⟨rfl, Nat.succ_pos k, le_rfl⟩))
    have hgrad : FactorsThroughSamples ξ (pastSampleSet K t (k + 1))
        (fun ω ↦ realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω) t (k + 1) i) := by
      obtain ⟨φ, hφ, hEq⟩ := ((hprev.comp measurable_fst).prodMk hsamp).comp (hg_meas i)
      refine ⟨φ, hφ, fun ω ↦ ?_⟩
      dsimp only
      rw [realizedGrad_eq_gradSample_localX, localX_def, Nat.add_sub_cancel]
      exact hEq ω
    exact (hprev.prodMk hgrad).comp (measurable_stepTupleMap α β₁ β₂)

/-- Joint measurability-factoring of server states `(roundState ... t)` through
`pastSampleSet K t 0` and local client traces `(localTrace ... t k i)` through
`pastSampleSet K t k` along `realizedGrad ... (ξ ω)`. -/
theorem factorsThroughSamples_roundState_and_localTrace
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) :
    ∀ t : ℕ,
      FactorsThroughSamples ξ (pastSampleSet K t 0)
        (fun ω ↦
          let srv := roundState mom sync x0 α β₁ β₂ ε K
            (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t
          (srv.x, srv.m, srv.vHat)) ∧
      ∀ (k : ℕ) (i : Fin N),
        FactorsThroughSamples ξ (pastSampleSet K t k)
          (fun ω ↦
            let tr := localTrace mom sync x0 α β₁ β₂ ε K
              (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k i
            (tr.x, tr.m, tr.v, tr.vHat)) := by
  intro t
  induction t with
  | zero =>
    have hsrv : FactorsThroughSamples ξ (pastSampleSet K 0 0)
        (fun _ ↦ ((initServerState x0 ε).x, (initServerState x0 ε).m,
          (initServerState x0 ε).vHat)) := FactorsThroughSamples.const ξ _ _
    exact ⟨hsrv, factorsThroughSamples_localTrace_all hg_meas ξ 0 hsrv⟩
  | succ t ih =>
    obtain ⟨ih_srv, ih_tr⟩ := ih
    have hs1 := ih_srv.mono (pastSampleSet_subset_succ_zero K t 0 (Nat.zero_le (K t)))
    have hs2 := FactorsThroughSamples.pi fun i ↦
      (ih_tr (K t) i).mono (pastSampleSet_subset_succ_zero K t (K t) le_rfl)
    have hsrv := (hs1.prodMk hs2).comp (measurable_serverSyncTupleMap mom sync)
    exact ⟨hsrv, factorsThroughSamples_localTrace_all hg_meas ξ (t + 1) hsrv⟩

/-- `(roundState ... t).x` factors measurably through `pastSampleSet K t 0`. -/
theorem factorsThroughSamples_roundState_x
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t : ℕ) :
    FactorsThroughSamples ξ (pastSampleSet K t 0)
      (fun ω ↦ (roundState mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t).x) :=
  (factorsThroughSamples_roundState_and_localTrace hg_meas ξ t).1.comp measurable_fst

/-- `(roundState ... t).m` factors measurably through `pastSampleSet K t 0`. -/
theorem factorsThroughSamples_roundState_m
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t : ℕ) :
    FactorsThroughSamples ξ (pastSampleSet K t 0)
      (fun ω ↦ (roundState mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t).m) :=
  (factorsThroughSamples_roundState_and_localTrace hg_meas ξ t).1.comp
    (measurable_fst.comp measurable_snd)

/-- `(roundState ... t).vHat` factors measurably through `pastSampleSet K t 0`. -/
theorem factorsThroughSamples_roundState_vHat
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t : ℕ) :
    FactorsThroughSamples ξ (pastSampleSet K t 0)
      (fun ω ↦ (roundState mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t).vHat) :=
  (factorsThroughSamples_roundState_and_localTrace hg_meas ξ t).1.comp
    (measurable_snd.comp measurable_snd)

/-- `(localTrace ... t k i).x` factors measurably through `pastSampleSet K t k`. -/
theorem factorsThroughSamples_localTrace_x
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t k : ℕ) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K t k)
      (fun ω ↦ (localTrace mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k i).x) :=
  ((factorsThroughSamples_roundState_and_localTrace hg_meas ξ t).2 k i).comp measurable_fst

/-- `localX ... t k i` factors measurably through `pastSampleSet K t (k - 1)`. -/
theorem factorsThroughSamples_localX
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t k : ℕ) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K t (k - 1))
      (fun ω ↦ localX mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k i) :=
  factorsThroughSamples_localTrace_x hg_meas ξ t (k - 1) i

/-- `barLocalX ... t k` factors measurably through `pastSampleSet K t (k - 1)`. -/
theorem factorsThroughSamples_barLocalX
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t k : ℕ) :
    FactorsThroughSamples ξ (pastSampleSet K t (k - 1))
      (fun ω ↦ barLocalX mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k) :=
  (FactorsThroughSamples.pi (factorsThroughSamples_localX hg_meas ξ t k)).comp
    ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_smul (1 / (N : ℝ)))

/-- `localM ... t k i` factors measurably through `pastSampleSet K t k`. -/
theorem factorsThroughSamples_localM
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t k : ℕ) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K t k)
      (fun ω ↦ localM mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k i) :=
  ((factorsThroughSamples_roundState_and_localTrace hg_meas ξ t).2 k i).comp
    (measurable_fst.comp measurable_snd)

/-- `localV ... t k i` factors measurably through `pastSampleSet K t k`. -/
theorem factorsThroughSamples_localV
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t k : ℕ) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K t k)
      (fun ω ↦ localV mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k i) :=
  ((factorsThroughSamples_roundState_and_localTrace hg_meas ξ t).2 k i).comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))

/-- `localVHat ... t k i` factors measurably through `pastSampleSet K t k`. -/
theorem factorsThroughSamples_localVHat
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t k : ℕ) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K t k)
      (fun ω ↦ localVHat mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k i) :=
  ((factorsThroughSamples_roundState_and_localTrace hg_meas ξ t).2 k i).comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- `localEta ... t k i` factors measurably through `pastSampleSet K t k`. -/
theorem factorsThroughSamples_localEta
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t k : ℕ) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K t k)
      (fun ω ↦ localEta mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k i) :=
  (factorsThroughSamples_localVHat hg_meas ξ t k i).comp measurable_vecInvSqrt

private theorem pastSampleSet_pred_step_subset (hK : ∀ τ, 0 < K τ) {r : ℕ} (hr : 1 < r) :
    pastSampleSet (N := N) K (adapRound K (r - 1)) (adapLocalStep K (r - 1)) ⊆
      pastSampleSet (N := N) K (adapRound K r) (adapLocalStep K r - 1) := by
  have hdec : cumSteps K (adapRound K r) + adapLocalStep K r = r :=
    cumSteps_adapRound_add_adapLocalStep (by omega)
  have hk1 : 1 ≤ adapLocalStep K r := adapLocalStep_pos K r
  have hk2 : adapLocalStep K r ≤ K (adapRound K r) := adapLocalStep_le hK r
  rcases eq_or_lt_of_le hk1 with hke | hkg
  · rcases ht0 : adapRound K r with _ | τ
    · rw [ht0, cumSteps_zero] at hdec; omega
    · rw [ht0, cumSteps_succ] at hdec; have hr_eq : r - 1 = cumSteps K τ + K τ := by omega
      rw [hr_eq, adapRound_cumSteps_add hK τ (hK τ) le_rfl,
        adapLocalStep_cumSteps_add hK τ (hK τ) le_rfl, ← hke, Nat.sub_self]
      exact pastSampleSet_subset_succ_zero K τ (K τ) le_rfl
  · have hr_eq : r - 1 = cumSteps K (adapRound K r) + (adapLocalStep K r - 1) := by omega
    rw [hr_eq, adapRound_cumSteps_add hK _ (by omega) (by omega),
      adapLocalStep_cumSteps_add hK _ (by omega) (by omega)]

/-- For `1 ≤ r`, `flatX ... r i` factors measurably through
`pastSampleSet K (adapRound K r) (adapLocalStep K r - 1)`. -/
theorem factorsThroughSamples_flatX_of_pos
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) {r : ℕ} (hr : 1 ≤ r) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K (adapRound K r) (adapLocalStep K r - 1))
      (fun ω ↦ flatX mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i) := by
  have hr0 : r ≠ 0 := by omega
  have h_eq : (fun ω ↦ flatX mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i) =
      fun ω ↦ localX mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
        (adapRound K r) (adapLocalStep K r) i :=
    funext fun ω ↦ by rw [flatX_def, ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim)]
  rw [h_eq]; exact factorsThroughSamples_localX hg_meas ξ (adapRound K r) (adapLocalStep K r) i

/-- For `1 ≤ r`, `flatXBar ... r` factors measurably through
`pastSampleSet K (adapRound K r) (adapLocalStep K r - 1)`. -/
theorem factorsThroughSamples_flatXBar_of_pos
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) {r : ℕ} (hr : 1 ≤ r) :
    FactorsThroughSamples ξ (pastSampleSet K (adapRound K r) (adapLocalStep K r - 1))
      (fun ω ↦ flatXBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r) :=
  (FactorsThroughSamples.pi (factorsThroughSamples_flatX_of_pos hg_meas ξ hr)).comp
    ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_smul (1 / (N : ℝ)))

/-- For `1 ≤ r`, `flatZ ... r` factors measurably through
`pastSampleSet K (adapRound K r) (adapLocalStep K r - 1)` when every `K τ` is positive. -/
theorem factorsThroughSamples_flatZ_of_pos
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (hK : ∀ τ, 0 < K τ) {r : ℕ} (hr : 1 ≤ r) :
    FactorsThroughSamples ξ (pastSampleSet K (adapRound K r) (adapLocalStep K r - 1))
      (fun ω ↦ flatZ mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r) := by
  have hx := factorsThroughSamples_flatXBar_of_pos (mom := mom) (sync := sync) (x0 := x0)
    (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hg_meas ξ hr
  have hx_prev : FactorsThroughSamples ξ (pastSampleSet K (adapRound K r) (adapLocalStep K r - 1))
      (fun ω ↦ flatXBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)) := by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · exact FactorsThroughSamples.const ξ _ (flatXBar mom sync x0 α β₁ β₂ ε K (fun _ _ _ ↦ 0) 0)
    · have hr' : 1 ≤ r - 1 := by omega
      have hx' := factorsThroughSamples_flatXBar_of_pos (mom := mom) (sync := sync) (x0 := x0)
        (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) hg_meas ξ hr'
      exact (hx'.mono (pastSampleSet_mono_k K _ (Nat.sub_le _ 1))).mono
        (pastSampleSet_pred_step_subset hK hr2)
  exact (hx.prodMk hx_prev).comp
    (measurable_fst.add ((measurable_fst.sub measurable_snd).const_smul (β₁ / (1 - β₁))))

/-- For `1 ≤ r`, `flatM ... (r - 1) i` factors measurably through
`pastSampleSet K (adapRound K r) (adapLocalStep K r - 1)`. -/
theorem factorsThroughSamples_flatM_pred
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (hK : ∀ τ, 0 < K τ) {r : ℕ} (hr : 1 ≤ r) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K (adapRound K r) (adapLocalStep K r - 1))
      (fun ω ↦ flatM mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact FactorsThroughSamples.const ξ _ 0
  · have hr0 : r - 1 ≠ 0 := by omega
    have h_eq : (fun ω ↦ flatM mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i) =
        fun ω ↦ localM mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
          (adapRound K (r - 1)) (adapLocalStep K (r - 1)) i :=
      funext fun ω ↦ by rw [flatM_def, ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim)]
    rw [h_eq]; exact (factorsThroughSamples_localM hg_meas ξ (adapRound K (r - 1))
      (adapLocalStep K (r - 1)) i).mono (pastSampleSet_pred_step_subset hK hr2)

/-- For `1 ≤ r`, `flatVHat ... (r - 1) i` factors measurably through
`pastSampleSet K (adapRound K r) (adapLocalStep K r - 1)`. -/
theorem factorsThroughSamples_flatVHat_pred
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (hK : ∀ τ, 0 < K τ) {r : ℕ} (hr : 1 ≤ r) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K (adapRound K r) (adapLocalStep K r - 1))
      (fun ω ↦ flatVHat mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact FactorsThroughSamples.const ξ _ (constVec d (ε ^ 2))
  · have hr0 : r - 1 ≠ 0 := by omega
    have h_eq : (fun ω ↦ flatVHat mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i) =
        fun ω ↦ localVHat mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω))
          (adapRound K (r - 1)) (adapLocalStep K (r - 1)) i :=
      funext fun ω ↦ by rw [flatVHat_def, ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim)]
    rw [h_eq]; exact (factorsThroughSamples_localVHat hg_meas ξ (adapRound K (r - 1))
      (adapLocalStep K (r - 1)) i).mono (pastSampleSet_pred_step_subset hK hr2)

/-- For `1 ≤ r`, `flatVHatBar ... (r - 1)` factors measurably through
`pastSampleSet K (adapRound K r) (adapLocalStep K r - 1)`. -/
theorem factorsThroughSamples_flatVHatBar_pred
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (hK : ∀ τ, 0 < K τ) {r : ℕ} (hr : 1 ≤ r) :
    FactorsThroughSamples ξ (pastSampleSet K (adapRound K r) (adapLocalStep K r - 1))
      (fun ω ↦ flatVHatBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)) :=
  (FactorsThroughSamples.pi (factorsThroughSamples_flatVHat_pred hg_meas ξ hK hr)).comp
    ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_smul (1 / (N : ℝ)))

/-- For `1 ≤ r`, `flatTheta ... (r - 1) i` factors measurably through
`pastSampleSet K (adapRound K r) (adapLocalStep K r - 1)`. -/
theorem factorsThroughSamples_flatTheta_pred
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (hK : ∀ τ, 0 < K τ) {r : ℕ} (hr : 1 ≤ r) (i : Fin N) :
    FactorsThroughSamples ξ (pastSampleSet K (adapRound K r) (adapLocalStep K r - 1))
      (fun ω ↦ flatTheta mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1) i) :=
  (factorsThroughSamples_flatVHat_pred hg_meas ξ hK hr i).comp measurable_vecInvSqrt

/-- For `1 ≤ r`, `flatThetaBar ... (r - 1)` factors measurably through
`pastSampleSet K (adapRound K r) (adapLocalStep K r - 1)`. -/
theorem factorsThroughSamples_flatThetaBar_pred
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (hK : ∀ τ, 0 < K τ) {r : ℕ} (hr : 1 ≤ r) :
    FactorsThroughSamples ξ (pastSampleSet K (adapRound K r) (adapLocalStep K r - 1))
      (fun ω ↦ flatThetaBar mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) (r - 1)) :=
  (factorsThroughSamples_flatVHatBar_pred hg_meas ξ hK hr).comp measurable_vecInvSqrt

omit [MeasurableSpace Ξ] in
/-- For `1 ≤ r`, the flattened gradient `flatG` along `realizedGrad` evaluates `gradSample i`
at `flatX ... r i` and the current batch sample `ξ ω (adapRound K r) (adapLocalStep K r) i`. -/
theorem flatG_realizedGrad_eq (ξ : Ω → ℕ → ℕ → Fin N → Ξ) {r : ℕ} (hr : 1 ≤ r) (i : Fin N)
    (ω : Ω) :
    flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i =
      gradSample i
        (flatX mom sync x0 α β₁ β₂ ε K
          (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (ξ ω (adapRound K r) (adapLocalStep K r) i) := by
  have hr0 : r ≠ 0 := by omega
  rw [flatG_def, ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim),
    flatX_def, ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim),
    realizedGrad_eq_gradSample_localX]

end TrajectoryFactors

/-! ### 3. Gradient `L^∞` Bounds and Deterministic Iterate Distance Bounds -/

section GradientAndIterateBounds
variable {d N : ℕ}

/-- Unbiasedness and uniform `L^∞` bound `G_inf` imply `‖(∇ (f i) x).ofLp‖ ≤ G_inf`. -/
theorem norm_ofLp_grad_le {Ξ : Type*} [MeasurableSpace Ξ]
    {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {G_inf : ℝ} (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(∇ (f i) x).ofLp‖ ≤ G_inf :=
  norm_ofLp_gradient_le_of_unbiased hG ((hg_meas i).comp (measurable_const.prodMk measurable_id))
    (hbound i x) (hunbiased i x)

/-- Unbiasedness and uniform `L^∞` bound `G_inf` imply `‖(∇ (globalObj f) x).ofLp‖ ≤ G_inf`. -/
theorem norm_ofLp_globalGrad_le {Ξ : Type*} [MeasurableSpace Ξ] (hN : 0 < N)
    {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {L G_inf : ℝ} (hG : 0 ≤ G_inf)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖(∇ (globalObj f) x).ofLp‖ ≤ G_inf :=
  norm_ofLp_globalObj_gradient_le hN hG
    (fun i ↦ (hasLipschitzGrad_gradient_iff.mp (hsmooth i)).2.1)
    (norm_ofLp_grad_le hG hg_meas hunbiased hbound) x

private theorem norm_local_step_le {mom : MomentumStrategy} {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
    (hN : 0 < N) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf)
    (τ κ : ℕ) (i : Fin N) :
    ‖α • hadamard (localM mom sync x0 α β₁ β₂ ε K g τ κ i)
      (localEta mom sync x0 α β₁ β₂ ε K g τ κ i)‖ ≤
      |α| * Real.sqrt d * G_inf / ε := by
  rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖hadamard (localM mom sync x0 α β₁ β₂ ε K g τ κ i)
      (localEta mom sync x0 α β₁ β₂ ε K g τ κ i)‖ ^ 2 ≤ (Real.sqrt d * G_inf / ε) ^ 2 := by
    refine (norm_hadamard_sq_le_of_abs_le _ _ (B := 1 / ε) (by positivity) fun j ↦ ?_).trans ?_
    · have h := localEta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (K := K) (g := g) hN hε τ κ i j
      rw [abs_of_nonneg h.1]; exact h.2
    · have hm := norm_sq_localM_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
        (ε := ε) (K := K) hN hβ₁0 hβ₁1 hG hg τ κ i
      calc (1 / ε) ^ 2 * ‖localM mom sync x0 α β₁ β₂ ε K g τ κ i‖ ^ 2
          ≤ (1 / ε) ^ 2 * ((d : ℝ) * G_inf ^ 2) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
        _ = (Real.sqrt d * G_inf / ε) ^ 2 := by
          rw [one_div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  have hnorm : ‖hadamard (localM mom sync x0 α β₁ β₂ ε K g τ κ i)
      (localEta mom sync x0 α β₁ β₂ ε K g τ κ i)‖ ≤ Real.sqrt d * G_inf / ε := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (show 0 ≤ Real.sqrt d * G_inf / ε by positivity)]
    exact Real.sqrt_le_sqrt hsq
  exact (mul_le_mul_of_nonneg_left hnorm (abs_nonneg α)).trans_eq (by ring)

/-- Uniform Euclidean distance bound
`‖(roundState ... t).x - x0‖ ≤ cumSteps K t * |α| * √d * G_inf / ε`. -/
theorem norm_roundState_x_sub_x0_le {mom : MomentumStrategy} {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf) (t : ℕ) :
    ‖(roundState mom sync x0 α β₁ β₂ ε K g t).x - x0‖ ≤
      (cumSteps K t : ℝ) * |α| * Real.sqrt d * G_inf / ε := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set R : ℝ := |α| * Real.sqrt d * G_inf / ε
  suffices h : ‖(roundState mom sync x0 α β₁ β₂ ε K g t).x - x0‖ ≤ (cumSteps K t : ℝ) * R from
    h.trans_eq (by simp only [R]; ring)
  induction t with
  | zero => simp
  | succ t ih =>
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (roundState mom sync x0 α β₁ β₂ ε K g (t + 1)).x
      (roundState mom sync x0 α β₁ β₂ ε K g t).x x0
    have hdiff_eq : (roundState mom sync x0 α β₁ β₂ ε K g (t + 1)).x -
        (roundState mom sync x0 α β₁ β₂ ε K g t).x =
        (1 / (N : ℝ)) • ∑ i : Fin N,
          (localX mom sync x0 α β₁ β₂ ε K g t (K t + 1) i -
            (roundState mom sync x0 α β₁ β₂ ε K g t).x) := by
      rw [roundState_succ, serverUpdate_x]
      ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, localX_def, Nat.add_sub_cancel, localTrace_def]
      field_simp [hNpos.ne']
    have hcl : ∀ i : Fin N,
        ‖localX mom sync x0 α β₁ β₂ ε K g t (K t + 1) i -
          (roundState mom sync x0 α β₁ β₂ ε K g t).x‖ ≤ (K t : ℝ) * R := fun i ↦ by
      rw [localX_eq_roundState_x_sub_sum t (by have := hK t; omega) i,
        sub_sub_cancel_left, norm_neg, Nat.add_sub_cancel]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun κ _ ↦
        norm_local_step_le hN hβ₁0 hβ₁1 hε hG hg t κ i).trans_eq (by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]))
    have hinc : ‖(roundState mom sync x0 α β₁ β₂ ε K g (t + 1)).x -
        (roundState mom sync x0 α β₁ β₂ ε K g t).x‖ ≤ (K t : ℝ) * R := by
      rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
        hcl i).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]))) (by positivity)).trans_eq (by field_simp [hNpos.ne'])
    calc ‖(roundState mom sync x0 α β₁ β₂ ε K g (t + 1)).x - x0‖
        ≤ (K t : ℝ) * R + (cumSteps K t : ℝ) * R := by linarith
      _ = (cumSteps K (t + 1) : ℝ) * R := by rw [cumSteps_succ, Nat.cast_add]; ring

/-- Uniform Euclidean distance bound `‖flatX ... r i - x0‖ ≤ r * |α| * √d * G_inf / ε`. -/
theorem norm_flatX_sub_x0_le {mom : MomentumStrategy} {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf)
    (r : ℕ) (i : Fin N) :
    ‖flatX mom sync x0 α β₁ β₂ ε K g r i - x0‖ ≤
      (r : ℝ) * |α| * Real.sqrt d * G_inf / ε := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp
  · set t := adapRound K r; set k := adapLocalStep K r; set R : ℝ := |α| * Real.sqrt d * G_inf / ε
    have hdec : cumSteps K t + k = r := cumSteps_adapRound_add_adapLocalStep hr1
    have hk1 : 1 ≤ k := adapLocalStep_pos K r; have hk2 : k ≤ K t := adapLocalStep_le hK r
    rw [← hdec, flatX_cumSteps_add hK t hk1 hk2 i]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (localX mom sync x0 α β₁ β₂ ε K g t k i) (roundState mom sync x0 α β₁ β₂ ε K g t).x x0
    have hloc : ‖localX mom sync x0 α β₁ β₂ ε K g t k i -
        (roundState mom sync x0 α β₁ β₂ ε K g t).x‖ ≤ (k : ℝ) * R := by
      rw [localX_eq_roundState_x_sub_sum t hk1 i, sub_sub_cancel_left, norm_neg]
      exact (norm_sum_le _ _).trans (((Finset.sum_le_sum fun κ _ ↦
        norm_local_step_le hN hβ₁0 hβ₁1 hε hG hg t κ i).trans_eq
        (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)))
    have hrnd : ‖(roundState mom sync x0 α β₁ β₂ ε K g t).x - x0‖ ≤ (cumSteps K t : ℝ) * R :=
      (norm_roundState_x_sub_x0_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (g := g)
        hN hK hβ₁0 hβ₁1 hε hG hg t).trans_eq (by simp only [R]; ring)
    calc ‖localX mom sync x0 α β₁ β₂ ε K g t k i - x0‖
        ≤ (k : ℝ) * R + (cumSteps K t : ℝ) * R := by linarith
      _ = ((cumSteps K t + k : ℕ) : ℝ) * |α| * Real.sqrt d * G_inf / ε := by
          simp only [R, Nat.cast_add]; ring

/-- Uniform Euclidean distance bound on `flatXBar ... r - x0`. -/
theorem norm_flatXBar_sub_x0_le {mom : MomentumStrategy} {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf) (r : ℕ) :
    ‖flatXBar mom sync x0 α β₁ β₂ ε K g r - x0‖ ≤
      (r : ℝ) * |α| * Real.sqrt d * G_inf / ε := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff : flatXBar mom sync x0 α β₁ β₂ ε K g r - x0 =
      (1 / (N : ℝ)) • ∑ i : Fin N, (flatX mom sync x0 α β₁ β₂ ε K g r i - x0) := by
    ext j; simp only [flatXBar_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
    norm_flatX_sub_x0_le hN hK hβ₁0 hβ₁1 hε hG hg r i).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))
    (by positivity)).trans_eq (by field_simp [hNpos.ne'])

/-- Uniform Euclidean distance bound on `flatZ ... r - x0`. -/
theorem norm_flatZ_sub_x0_le {mom : MomentumStrategy} {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hε : 0 < ε) (hG : 0 ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf) (r : ℕ) :
    ‖flatZ mom sync x0 α β₁ β₂ ε K g r - x0‖ ≤
      ((r : ℝ) + β₁ / (1 - β₁)) * |α| * Real.sqrt d * G_inf / ε := by
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (flatZ mom sync x0 α β₁ β₂ ε K g r) (flatXBar mom sync x0 α β₁ β₂ ε K g r) x0
  have hz_sq := norm_sq_flatZ_sub_flatXBar_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
    (β₂ := β₂) (ε := ε) (K := K) (g := g) hN hK hβ₁0 hβ₁1 hε hG hg r
  have hz_nn : 0 ≤ (β₁ / (1 - β₁)) * |α| * Real.sqrt d * G_inf / ε := by
    have : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁1.le; positivity
  have hz : ‖flatZ mom sync x0 α β₁ β₂ ε K g r - flatXBar mom sync x0 α β₁ β₂ ε K g r‖ ≤
      (β₁ / (1 - β₁)) * |α| * Real.sqrt d * G_inf / ε := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hz_nn]
    exact Real.sqrt_le_sqrt (hz_sq.trans_eq (by
      have h1β : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ₁1.ne'; field_simp [h1β, hε.ne']
      rw [sq_abs, Real.sq_sqrt (Nat.cast_nonneg d)]; ring))
  have hx := norm_flatXBar_sub_x0_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
    (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (g := g) hN hK hβ₁0 hβ₁1 hε hG hg r
  calc ‖flatZ mom sync x0 α β₁ β₂ ε K g r - x0‖
      ≤ (β₁ / (1 - β₁)) * |α| * Real.sqrt d * G_inf / ε +
          (r : ℝ) * |α| * Real.sqrt d * G_inf / ε := by linarith
    _ = ((r : ℝ) + β₁ / (1 - β₁)) * |α| * Real.sqrt d * G_inf / ε := by ring

end GradientAndIterateBounds

/-! ### 4. Deterministic Step-Size-Increment Gradient Variation Bound -/

section DeterministicGradThetaDiff
variable {d N : ℕ} {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}

private theorem sum_round_quad_le_two (hN : 0 < N) {Δ : ℕ → ℝ} {M : ℝ} (hΔ : ∀ t, 0 ≤ Δ t)
    (m : ℕ) (hsum : ∑ t ∈ Finset.range (m + 1), Δ t ≤ M) :
    let aN : ℝ := 2 * ((N : ℝ) - 1) / (N : ℝ)
    (∑ τ ∈ Finset.range m, (aN ^ 2 * (Δ τ) ^ 2 + 2 * aN * Δ τ * Δ (τ + 1) + (Δ (τ + 1)) ^ 2)) +
      (Δ 0) ^ 2 ≤ 2 * (N : ℝ) * M ^ 2 := by
  intro aN; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  have haN : 0 ≤ aN := by positivity
  have hQP : ∀ n : ℕ, (∑ t ∈ Finset.range (n + 1), (Δ t) ^ 2) +
      2 * ∑ τ ∈ Finset.range n, Δ τ * Δ (τ + 1) ≤ (∑ t ∈ Finset.range (n + 1), Δ t) ^ 2 := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ (f := fun t ↦ (Δ t) ^ 2),
        Finset.sum_range_succ (f := fun τ ↦ Δ τ * Δ (τ + 1)), Finset.sum_range_succ (f := Δ)]
      have hl : Δ k ≤ ∑ t ∈ Finset.range (k + 1), Δ t :=
        Finset.single_le_sum (fun t _ ↦ hΔ t) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      nlinarith [ih, hΔ (k + 1)]
  have hsp : (∑ τ ∈ Finset.range m, (aN ^ 2 * (Δ τ) ^ 2 + 2 * aN * Δ τ * Δ (τ + 1) +
        (Δ (τ + 1)) ^ 2)) + (Δ 0) ^ 2 ≤ (1 + aN ^ 2) * (∑ t ∈ Finset.range (m + 1), (Δ t) ^ 2) +
        aN * (2 * ∑ τ ∈ Finset.range m, Δ τ * Δ (τ + 1)) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ τ ∈ Finset.range m, (Δ τ) ^ 2 ≤ ∑ t ∈ Finset.range (m + 1), (Δ t) ^ 2 := by
      rw [Finset.sum_range_succ]; linarith [sq_nonneg (Δ m)]
    have h2 := (Finset.sum_range_succ' (fun t ↦ (Δ t) ^ 2) m).symm
    have h3 : ∑ τ ∈ Finset.range m, 2 * aN * Δ τ * Δ (τ + 1) =
        aN * (2 * ∑ τ ∈ Finset.range m, Δ τ * Δ (τ + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    nlinarith [sq_nonneg aN, h1, h2, h3]
  have hp1 : 1 + aN ^ 2 ≤ 2 * (N : ℝ) := by
    rw [← sub_nonneg, show 2 * (N : ℝ) - (1 + aN ^ 2) =
      (((N : ℝ) - 1) * (2 * ((N : ℝ) - 3 / 4) ^ 2 + 31 / 8) + 1) / (N : ℝ) ^ 2 by
      dsimp only [aN]; field_simp [hNpos.ne']; ring]; positivity
  have hp2 : aN ≤ 2 * (N : ℝ) := by nlinarith [sq_nonneg (aN - 1), hp1]
  have hQ : 0 ≤ ∑ t ∈ Finset.range (m + 1), (Δ t) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP : 0 ≤ 2 * ∑ τ ∈ Finset.range m, Δ τ * Δ (τ + 1) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ ↦ mul_nonneg (hΔ τ) (hΔ (τ + 1)))
  have hsq : (∑ t ∈ Finset.range (m + 1), Δ t) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun t _ ↦ hΔ t) hsum 2
  have hc2 : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (hQP m) hc2, mul_le_mul_of_nonneg_left hsq hc2,
    mul_le_mul_of_nonneg_right hp1 hQ, mul_le_mul_of_nonneg_right hp2 hP]

private theorem sum_Icc_one_eq_add_two' {m : ℕ} (hm : 1 ≤ m) (h : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 m, h k = h 1 + ∑ k ∈ Finset.Icc 2 m, h k := by
  rw [show Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) by ext k; simp [Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp [Finset.mem_Icc])]

private theorem sum_Icc_two_sub_eq' {u : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 2 m, (u k - u (k - 1)) = u m - u 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [show Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) by
      ext k; simp [Finset.mem_Icc]; omega, Finset.sum_insert (by simp [Finset.mem_Icc]), ih,
      Nat.add_sub_cancel]; ring

/-- Sharpened deterministic cumulative squared-norm bound on the step-size-increment stochastic
gradient average `(1 / N) • ∑ i, hadamard (flatG K g r i) (flatTheta r i - flatTheta (r - 1) i)`. -/
theorem sum_norm_sq_avg_hadamard_flatG_flatTheta_sub_le
    (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf) (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T),
      ‖(1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K g r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K g r i -
            flatTheta mom sync x0 α β₁ β₂ ε K g (r - 1) i)‖ ^ 2 ≤
      (G_inf ^ 2 / (2 * ε ^ 6)) * (N : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  let W : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦ (1 / (N : ℝ)) • ∑ i : Fin N,
    hadamard (flatG K g r i)
      (flatTheta mom sync x0 α β₁ β₂ ε K g r i - flatTheta mom sync x0 α β₁ β₂ ε K g (r - 1) i)
  change ∑ r ∈ Finset.Icc 1 (cumSteps K T), ‖W r‖ ^ 2 ≤ _
  simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ ↦ (G_inf ^ 2 / (4 * ε ^ 6)) *
    (2 * (N : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2)) fun j _ ↦ ?_).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  let V := fun r i ↦ flatVHat mom sync x0 α β₁ β₂ ε K g r i j
  let Vb := fun r ↦ flatVHatBar mom sync x0 α β₁ β₂ ε K g r j
  let b := fun t ↦ Vb (cumSteps K t); let Δ := fun t ↦ b (t + 1) - b t
  let aN : ℝ := 2 * ((N : ℝ) - 1) / (N : ℝ); have haN : 0 ≤ aN := by positivity
  have hΔ : ∀ t : ℕ, 0 ≤ Δ t := fun t ↦ sub_nonneg.mpr
    (flatVHatBar_mono hN hK (cumSteps_mono K (Nat.le_succ t)) j)
  have hsumΔ : ∑ t ∈ Finset.range T, Δ t ≤ G_inf ^ 2 - ε ^ 2 := by
    rw [Finset.sum_range_sub b T,
      show b 0 = ε ^ 2 by simp [b, Vb, cumSteps_zero, flatVHatBar_zero hN]]
    linarith [(flatVHatBar_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α)
      (β₁ := β₁) (K := K) hN hβ₂0 hβ₂1 hε hεG hg (cumSteps K T) j).2]
  have hW_abs : ∀ r : ℕ, |W r j| ≤
      (G_inf / (2 * ε ^ 3)) * ((1 / (N : ℝ)) * ∑ i : Fin N, |V r i - V (r - 1) i|) := fun r ↦ by
    simp only [W, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, hadamard_apply, PiLp.sub_apply,
      abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun i ↦ (G_inf / (2 * ε ^ 3)) * |V r i - V (r - 1) i|)
        fun i _ ↦ ?_)) (by positivity)).trans_eq (by rw [← Finset.mul_sum]; ring)
    rw [abs_mul]
    have hg_bd : |flatG K g r i j| ≤ G_inf :=
      (abs_apply_le_norm_ofLp _ j).trans (norm_ofLp_flatG_le hG hg r i)
    have hlip : |flatTheta mom sync x0 α β₁ β₂ ε K g r i j -
        flatTheta mom sync x0 α β₁ β₂ ε K g (r - 1) i j| ≤
        (1 / (2 * ε ^ 3)) * |V r i - V (r - 1) i| := by
      rw [abs_sub_comm (V r i)]
      exact abs_inv_sqrt_sub_le hε (eps_sq_le_flatVHat hN r i j)
        (eps_sq_le_flatVHat hN (r - 1) i j)
    exact (mul_le_mul hg_bd hlip (abs_nonneg _) hG).trans_eq (by ring)
  have hinner : ∀ t : ℕ, ∑ k ∈ Finset.Icc 2 (K t), (W (cumSteps K t + k) j) ^ 2 ≤
      (G_inf ^ 2 / (4 * ε ^ 6)) * (b (t + 1) - Vb (cumSteps K t + 1)) ^ 2 := fun t ↦ by
    have hstep : ∀ k ∈ Finset.Icc 2 (K t),
        (W (cumSteps K t + k) j) ^ 2 ≤
        (G_inf ^ 2 / (4 * ε ^ 6)) * (Vb (cumSteps K t + k) - Vb (cumSteps K t + k - 1)) ^ 2 := by
      intro k hk; rw [Finset.mem_Icc] at hk
      have hmono : ∀ i : Fin N, 0 ≤ V (cumSteps K t + k) i - V (cumSteps K t + k - 1) i :=
        fun i ↦ by
          dsimp only [V]; rw [show cumSteps K t + k - 1 = cumSteps K t + (k - 1) by omega,
            flatVHat_cumSteps_add hK t (by omega) hk.2 i,
            flatVHat_cumSteps_add hK t (by omega) (by omega) i]
          exact sub_nonneg.mpr (localVHat_mono_k t (by omega) i j)
      have heq : (1 / (N : ℝ)) *
          ∑ i : Fin N, |V (cumSteps K t + k) i - V (cumSteps K t + k - 1) i| =
          Vb (cumSteps K t + k) - Vb (cumSteps K t + k - 1) := by
        simp_rw [fun i ↦ abs_of_nonneg (hmono i), Finset.sum_sub_distrib, mul_sub]
        simp only [V, Vb, flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
      have hw := (hW_abs (cumSteps K t + k)).trans_eq (by rw [heq])
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hw 2; rw [sq_abs] at hsq
      exact hsq.trans_eq (by ring)
    refine ((Finset.sum_le_sum hstep).trans_eq (Finset.mul_sum ..).symm).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have htel : ∑ k ∈ Finset.Icc 2 (K t),
        (Vb (cumSteps K t + k) - Vb (cumSteps K t + k - 1)) =
        b (t + 1) - Vb (cumSteps K t + 1) := by
      rw [Finset.sum_congr rfl fun k hk ↦ by
          rw [show cumSteps K t + k - 1 = cumSteps K t + (k - 1) by
            rw [Finset.mem_Icc] at hk; omega],
        sum_Icc_two_sub_eq' (u := fun k ↦ Vb (cumSteps K t + k)) (hK t), ← cumSteps_succ]
    rw [← htel]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k hk ↦ sub_nonneg.mpr
      (flatVHatBar_mono hN hK (by rw [Finset.mem_Icc] at hk; omega) j)
  have hzero : ∑ k ∈ Finset.Icc 1 (K 0), (W (cumSteps K 0 + k) j) ^ 2 ≤
      (G_inf ^ 2 / (4 * ε ^ 6)) * (Δ 0) ^ 2 := by
    rw [sum_Icc_one_eq_add_two' (hK 0)]
    set δ₁ : ℝ := Vb (cumSteps K 0 + 1) - b 0
    set δ₂ : ℝ := b 1 - Vb (cumSteps K 0 + 1)
    have hδ₁ : 0 ≤ δ₁ := sub_nonneg.mpr (flatVHatBar_mono hN hK (Nat.le_add_right _ 1) j)
    have hδ₂ : 0 ≤ δ₂ := sub_nonneg.mpr (flatVHatBar_mono hN hK
      (by rw [cumSteps_succ K 0]; have := hK 0; omega) j)
    have heq0 : (1 / (N : ℝ)) *
        ∑ i : Fin N, |V (cumSteps K 0 + 1) i - V (cumSteps K 0) i| = δ₁ := by
      have hlow : ∀ i : Fin N, b 0 ≤ V (cumSteps K 0 + 1) i := fun i ↦
        flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK 0 le_rfl (hK 0) i j
      have hv0 : ∀ i : Fin N, V (cumSteps K 0) i = b 0 := fun i ↦ by
        simp [V, b, Vb, cumSteps_zero, flatVHatBar_zero hN]
      simp_rw [hv0]; rw [sum_abs_sub_lower_eq hN (fun i ↦ V (cumSteps K 0 + 1) i) (b 0) hlow]
      rw [show (1 / (N : ℝ)) * ∑ i : Fin N, V (cumSteps K 0 + 1) i = Vb (cumSteps K 0 + 1) by
        simp only [V, Vb, flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply],
        abs_of_nonneg hδ₁]; field_simp [hNpos.ne']
    have hw1 : (W (cumSteps K 0 + 1) j) ^ 2 ≤ (G_inf ^ 2 / (4 * ε ^ 6)) * δ₁ ^ 2 := by
      have hw := (hW_abs (cumSteps K 0 + 1)).trans_eq (by rw [Nat.add_sub_cancel, heq0])
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hw 2; rw [sq_abs] at hsq
      exact hsq.trans_eq (by ring)
    have hi0 := hinner 0
    have hcomb : δ₁ ^ 2 + δ₂ ^ 2 ≤ (Δ 0) ^ 2 := by
      rw [show Δ 0 = δ₁ + δ₂ by dsimp only [Δ, δ₁, δ₂]; ring]; nlinarith [mul_nonneg hδ₁ hδ₂]
    exact (by linarith : _ ≤ (G_inf ^ 2 / (4 * ε ^ 6)) * (δ₁ ^ 2 + δ₂ ^ 2)).trans
      (mul_le_mul_of_nonneg_left hcomb (by positivity))
  have hsucc : ∀ τ : ℕ, ∑ k ∈ Finset.Icc 1 (K (τ + 1)), (W (cumSteps K (τ + 1) + k) j) ^ 2 ≤
      (G_inf ^ 2 / (4 * ε ^ 6)) *
        (aN ^ 2 * (Δ τ) ^ 2 + 2 * aN * Δ τ * Δ (τ + 1) + (Δ (τ + 1)) ^ 2) := fun τ ↦ by
    rw [sum_Icc_one_eq_add_two' (hK (τ + 1))]
    set δ₁ : ℝ := Vb (cumSteps K (τ + 1) + 1) - b (τ + 1)
    set δ₂ : ℝ := b (τ + 2) - Vb (cumSteps K (τ + 1) + 1)
    have hδ₁ : 0 ≤ δ₁ := sub_nonneg.mpr (flatVHatBar_mono hN hK (Nat.le_add_right _ 1) j)
    have hδ₂ : 0 ≤ δ₂ := sub_nonneg.mpr (flatVHatBar_mono hN hK
      (by rw [cumSteps_succ K (τ + 1)]; have := hK (τ + 1); omega) j)
    have hd1 : ∑ i : Fin N, |V (cumSteps K (τ + 1)) i - b (τ + 1)| ≤
        2 * ((N : ℝ) - 1) * Δ τ := by
      simpa only [V, b, Vb, Δ, flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
        using sum_abs_sub_avg_le hN (fun i ↦ V (cumSteps K (τ + 1)) i) (b τ) (fun i ↦ by
          dsimp only [V, b, Vb]; rw [cumSteps_succ]
          exact flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK τ (hK τ) le_rfl i j)
    have hd2 : ∑ i : Fin N, |V (cumSteps K (τ + 1) + 1) i - b (τ + 1)| = (N : ℝ) * δ₁ := by
      have heq := sum_abs_sub_lower_eq hN (fun i ↦ V (cumSteps K (τ + 1) + 1) i) (b (τ + 1))
        (fun i ↦ flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK (τ + 1) le_rfl
          (hK (τ + 1)) i j)
      rw [show (1 / (N : ℝ)) * ∑ i : Fin N, V (cumSteps K (τ + 1) + 1) i =
        Vb (cumSteps K (τ + 1) + 1) by
          simp only [V, Vb, flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply],
        abs_of_nonneg hδ₁] at heq; exact heq
    have htri : (1 / (N : ℝ)) * ∑ i : Fin N,
        |V (cumSteps K (τ + 1) + 1) i - V (cumSteps K (τ + 1)) i| ≤ aN * Δ τ + δ₁ := by
      have hs : ∑ i : Fin N, |V (cumSteps K (τ + 1) + 1) i - V (cumSteps K (τ + 1)) i| ≤
          (∑ i : Fin N, |V (cumSteps K (τ + 1) + 1) i - b (τ + 1)|) +
            ∑ i : Fin N, |V (cumSteps K (τ + 1)) i - b (τ + 1)| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by
          rw [abs_sub_comm (V (cumSteps K (τ + 1)) i) (b (τ + 1))]
          exact abs_sub_le _ _ _
      exact (mul_le_mul_of_nonneg_left (hs.trans (add_le_add hd2.le hd1))
        (one_div_nonneg.mpr hNpos.le)).trans_eq (by dsimp only [aN]; field_simp [hNpos.ne']; ring)
    have hw1 : (W (cumSteps K (τ + 1) + 1) j) ^ 2 ≤
        (G_inf ^ 2 / (4 * ε ^ 6)) * (aN * Δ τ + δ₁) ^ 2 := by
      have hw0 := hW_abs (cumSteps K (τ + 1) + 1)
      rw [Nat.add_sub_cancel] at hw0
      have hw := hw0.trans (mul_le_mul_of_nonneg_left htri (by positivity))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hw 2; rw [sq_abs] at hsq
      exact hsq.trans_eq (by ring)
    have hi := hinner (τ + 1)
    have hcomb : (aN * Δ τ + δ₁) ^ 2 + δ₂ ^ 2 ≤
        aN ^ 2 * (Δ τ) ^ 2 + 2 * aN * Δ τ * Δ (τ + 1) + (Δ (τ + 1)) ^ 2 := by
      rw [show Δ (τ + 1) = δ₁ + δ₂ by dsimp only [δ₁, δ₂, Δ]; ring]
      nlinarith [mul_nonneg (mul_nonneg haN (hΔ τ)) hδ₂, mul_nonneg hδ₁ hδ₂]
    exact (by linarith : _ ≤ (G_inf ^ 2 / (4 * ε ^ 6)) * ((aN * Δ τ + δ₁) ^ 2 + δ₂ ^ 2)).trans
      (mul_le_mul_of_nonneg_left hcomb (by positivity))
  rw [sum_Icc_cumSteps_eq hK T]; cases T with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    have hs1 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.range m) ↦ hsucc τ
    rw [← Finset.mul_sum] at hs1
    exact (by linarith : _ ≤ (G_inf ^ 2 / (4 * ε ^ 6)) *
      ((∑ τ ∈ Finset.range m, (aN ^ 2 * (Δ τ) ^ 2 + 2 * aN * Δ τ * Δ (τ + 1) +
        (Δ (τ + 1)) ^ 2)) + (Δ 0) ^ 2)).trans
      (mul_le_mul_of_nonneg_left (sum_round_quad_le_two hN hΔ m hsumΔ) (by positivity))

end DeterministicGradThetaDiff

/-! ### 5. Unconditional Borel Measurability of Realized Flattened Trajectories -/

section TrajectoryMeasurability
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ}

/-- Borel measurability of `flatX ... r i` for all `r : ℕ`. -/
theorem measurable_flatX_all (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) (i : Fin N) :
    Measurable (fun ω ↦ flatX mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · exact measurable_const
  · exact (factorsThroughSamples_flatX_of_pos hg_meas ξ hr1 i).measurable hξ_meas

/-- Borel measurability of `flatXBar ... r` for all `r : ℕ`. -/
theorem measurable_flatXBar_all
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Measurable (fun ω ↦ flatXBar mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_flatX_all hg_meas hξ_meas r i).const_smul (1 / (N : ℝ))

/-- Borel measurability of `flatZ ... r` for all `r : ℕ`. -/
theorem measurable_flatZ_all (hN : 0 < N) (hK : ∀ τ, 0 < K τ)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Measurable (fun ω ↦ flatZ mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · rw [show (fun ω ↦ flatZ mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) 0) = fun _ ↦ x0
      from funext fun _ ↦ by simp [flatZ_def, flatXBar_zero hN]]; exact measurable_const
  · exact (factorsThroughSamples_flatZ_of_pos hg_meas ξ hK hr1).measurable hξ_meas

/-- Borel measurability of `flatM ... r i` for all `r : ℕ`. -/
theorem measurable_flatM_all (hK : ∀ τ, 0 < K τ)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) (i : Fin N) :
    Measurable (fun ω ↦ flatM mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · exact measurable_const
  · exact (factorsThroughSamples_flatM_pred hg_meas ξ hK (Nat.succ_pos r) i).measurable hξ_meas

/-- Borel measurability of `flatVHat ... r i` for all `r : ℕ`. -/
theorem measurable_flatVHat_all (hK : ∀ τ, 0 < K τ)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) (i : Fin N) :
    Measurable (fun ω ↦ flatVHat mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · exact measurable_const
  · exact (factorsThroughSamples_flatVHat_pred hg_meas ξ hK (Nat.succ_pos r) i).measurable hξ_meas

/-- Borel measurability of `flatVHatBar ... r` for all `r : ℕ`. -/
theorem measurable_flatVHatBar_all (hK : ∀ τ, 0 < K τ)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Measurable (fun ω ↦ flatVHatBar mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_flatVHat_all hK hg_meas hξ_meas r i).const_smul (1 / (N : ℝ))

/-- Borel measurability of `flatTheta ... r i` for all `r : ℕ`. -/
theorem measurable_flatTheta_all (hK : ∀ τ, 0 < K τ)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) (i : Fin N) :
    Measurable (fun ω ↦ flatTheta mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i) :=
  measurable_vecInvSqrt.comp (measurable_flatVHat_all hK hg_meas hξ_meas r i)

/-- Borel measurability of `flatThetaBar ... r` for all `r : ℕ`. -/
theorem measurable_flatThetaBar_all (hK : ∀ τ, 0 < K τ)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Measurable (fun ω ↦ flatThetaBar mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r) :=
  measurable_vecInvSqrt.comp (measurable_flatVHatBar_all hK hg_meas hξ_meas r)

/-- Borel measurability of `flatG ... r i` for all `r : ℕ`. -/
theorem measurable_flatG_all (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) (i : Fin N) :
    Measurable (fun ω ↦ flatG K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · rw [show (fun ω ↦ flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) 0 i) =
      fun _ ↦ 0 from funext fun _ ↦ rfl]; exact measurable_const
  · rw [show (fun ω ↦ flatG K (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i) =
      fun ω ↦ gradSample i (flatX mom sync x0 α β₁ β₂ ε K
        (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r i)
        (ξ ω (adapRound K r) (adapLocalStep K r) i)
      from funext fun ω ↦ flatG_realizedGrad_eq ξ hr1 i ω]
    exact (hg_meas i).comp ((measurable_flatX_all hg_meas hξ_meas r i).prodMk (hξ_meas _ _ i))

/-- Borel measurability of `flatMomentumDiff ... r` for all `r : ℕ`. -/
theorem measurable_flatMomentumDiff_all (hK : ∀ τ, 0 < K τ)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (r : ℕ) :
    Measurable (fun ω ↦ flatMomentumDiff mom sync x0 α β₁ β₂ ε K
      (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r) := by
  rw [funext fun ω ↦ flatMomentumDiff_def mom sync x0 α β₁ β₂ ε K
    (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample (ξ ω)) r]
  refine ((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul
    (1 / (N : ℝ))).const_smul (α * β₁ / (1 - β₁))
  exact (measurable_hadamard.comp ((measurable_flatM_all hK hg_meas hξ_meas (r - 1) i).prodMk
    (measurable_flatTheta_all hK hg_meas hξ_meas (r - 1) i))).sub (measurable_hadamard.comp
    (((factorsThroughSamples_localM hg_meas ξ _ _ i).measurable hξ_meas).prodMk
      (measurable_flatTheta_all hK hg_meas hξ_meas r i)))

end TrajectoryMeasurability

end Papers.arxiv_2309_09719
