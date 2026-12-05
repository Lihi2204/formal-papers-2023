module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Xuan-Truong Vu, "Almost
   sure behavior of the zeros of iterated derivatives of random polynomials", arXiv:2307.06788,
   https://arxiv.org/abs/2307.06788v1, DOI: https://doi.org/10.1214/24-ecp596. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06788.Anticoncentration
public import Papers.arxiv_2307_06788.ProductNullSets
public import PaperLib.Analysis.Complex.MobiusUniqueness

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Möbius Uniqueness Wrapper, Joint SLLN, and Cluster-Point Inequality

This module formalizes Lemma 1.2, the joint product lift of Fact 3.4, the Möbius pullback of
Lemma 3.3, and Lemma 3.5 of Michelen and Vu (`arXiv:2307.06788`):

- `amp_sphere_equality` (`Lemma 1.2`, `\label{lem:AMP-sphere-equality}`): one-sided
  $\lambda_{\mathcal{M}}$-a.e. domination of $\int \log_- |\psi(z)|$ on $\widehat{\mathbb{C}}$
  implies equality of probability measures.
- `lln_application_joint` (`Fact 3.4`, `\label{fact:LLN-application}`): joint $(\mathbb{P} \otimes
  \lambda_{\mathcal{M}})$-a.e. SLLN convergence $\int_{\mathbb{C}} \log_- |\psi(z)|\,d\mu_n(z) \to
  \int_{\mathbb{C}} \log_- |\psi(z)|\,d\mu(z)$.
- `anti_con_application_mobius`: $(\mathbb{P} \otimes \lambda_{\mathcal{M}}^{\otimes L})$-a.e.
  eventual non-small-ball/non-pole at one of $(\psi_j^{-1}(0))_{j < L}$.
- `cluster_point_eq_sphereLaw` and `cluster_inequality` (`Lemma 3.5`,
  `\label{lem:cluster-inequality}`): for $k \ge 1$ and non-finitely-supported $\mu$, every weak
  cluster point $\widehat{\nu}_\infty$ of $\nu_n^{(k)}$ on $\widehat{\mathbb{C}}$ equals
  `sphereLaw μ` almost surely (and satisfies the $\lambda_{\mathcal{M}}$-a.e. potential bound for
  every $k \in \mathbb{N}$).
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Polynomial Real

namespace Papers.arxiv_2307_06788

/-! ### 1. Lemma 1.2: Angst–Malicet–Poly Sphere Equality -/

/-- **Lemma 1.2** (`\label{lem:AMP-sphere-equality}`, Angst–Malicet–Poly 2023, Lemma 2.7):
if two Borel probability measures $m_1, m_2$ on $\widehat{\mathbb{C}} = \mathrm{OnePoint}\;
\mathbb{C}$ satisfy $\int \log_- |\psi(z)|\,dm_1(z) \le \int \log_- |\psi(z)|\,dm_2(z)$ for
$\lambda_{\mathcal{M}}$-almost every Möbius tuple $\psi = (a, b, c, d)$, then $m_1 = m_2$. -/
theorem amp_sphere_equality
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)]
    (m₁ m₂ : ProbabilityMeasure (OnePoint ℂ))
    (hle : ∀ᵐ p : ℂ × ℂ × ℂ × ℂ ∂volume,
      (∫⁻ z : OnePoint ℂ,
          ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
        ∂(m₁ : Measure (OnePoint ℂ))) ≤
      (∫⁻ z : OnePoint ℂ,
          ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
        ∂(m₂ : Measure (OnePoint ℂ)))) :
    m₁ = m₂ :=
  Complex.amp_sphere_measure_eq_of_lintegral_logMinus_le m0 m₁ m₂ hle

/-! ### 2. Measurability and Joint Lift of Fact 3.4 -/

private lemma measurable_of_onePoint_cases
    {α : Type*} [MeasurableSpace α]
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    (f : α × OnePoint ℂ → ℝ≥0∞)
    (hcoe : Measurable fun q : α × ℂ ↦ f (q.1, (q.2 : OnePoint ℂ)))
    (hinf : Measurable fun a : α ↦ f (a, OnePoint.infty)) :
    Measurable f := by
  let emb : α × ℂ → α × OnePoint ℂ := Prod.map id ((↑) : ℂ → OnePoint ℂ)
  have hemb : MeasurableEmbedding emb :=
    MeasurableEmbedding.id.prodMap (OnePoint.isOpenEmbedding_coe (X := ℂ)).measurableEmbedding
  intro t ht
  rw [(Set.inter_union_compl (f ⁻¹' t) (Set.range emb)).symm]
  refine MeasurableSet.union ?_ ?_
  · have himg : (f ⁻¹' t) ∩ Set.range emb =
        emb '' ((fun q : α × ℂ ↦ f (q.1, (q.2 : OnePoint ℂ))) ⁻¹' t) := by
      ext ⟨a, z⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_range, Set.mem_image, emb]
      refine ⟨fun ⟨hz, ⟨a', w⟩, hpair⟩ ↦ ?_, fun ⟨⟨a', w⟩, hw, hpair⟩ ↦ ?_⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨(a', w), hz, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨hw, ⟨a', w⟩, rfl⟩
    rw [himg]
    exact hemb.measurableSet_image.mpr (hcoe ht)
  · have hcompl : (Set.range emb)ᶜ = Set.univ ×ˢ ({OnePoint.infty} : Set (OnePoint ℂ)) := by
      ext ⟨a, z⟩; cases z <;> simp [emb]
    rw [hcompl]
    have heq_inf : (f ⁻¹' t) ∩ (Set.univ ×ˢ ({OnePoint.infty} : Set (OnePoint ℂ))) =
        ((fun q : α × OnePoint ℂ ↦ f (q.1, OnePoint.infty)) ⁻¹' t) ∩
          (Set.univ ×ˢ ({OnePoint.infty} : Set (OnePoint ℂ))) := by
      ext ⟨a, z⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      exact ⟨fun ⟨h, rfl⟩ ↦ ⟨h, rfl⟩, fun ⟨h, rfl⟩ ↦ ⟨h, rfl⟩⟩
    rw [heq_inf]
    exact ((hinf.comp measurable_fst) ht).inter
      (MeasurableSet.univ.prod (measurableSet_singleton OnePoint.infty))

private lemma measurable_mobiusTuple_fst :
    Measurable fun p : ℂ × ℂ × ℂ × ℂ ↦ p.1 := measurable_fst

private lemma measurable_mobiusTuple_snd1 :
    Measurable fun p : ℂ × ℂ × ℂ × ℂ ↦ p.2.1 := measurable_fst.comp measurable_snd

private lemma measurable_mobiusTuple_snd2 :
    Measurable fun p : ℂ × ℂ × ℂ × ℂ ↦ p.2.2.1 :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)

private lemma measurable_mobiusTuple_snd3 :
    Measurable fun p : ℂ × ℂ × ℂ × ℂ ↦ p.2.2.2 :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

private lemma measurable_logMinus_mobiusModulus_coe_prod :
    Measurable fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
      ENNReal.logMinus
        (Complex.mobiusModulus q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 (q.2 : OnePoint ℂ)) := by
  have heq : (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
      ENNReal.logMinus
        (Complex.mobiusModulus q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 (q.2 : OnePoint ℂ))) =
      fun q ↦ ENNReal.logMinus
        (ENNReal.ofReal ‖q.1.1 * q.2 + q.1.2.1‖ /
          ENNReal.ofReal ‖q.1.2.2.1 * q.2 + q.1.2.2.2‖) := by
    ext q
    exact congrArg ENNReal.logMinus (Complex.mobiusModulus_apply _ _ _ _ _)
  rw [heq]
  have hm_num : Measurable fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ ‖q.1.1 * q.2 + q.1.2.1‖ :=
    (((measurable_mobiusTuple_fst.comp measurable_fst).mul measurable_snd).add
      (measurable_mobiusTuple_snd1.comp measurable_fst)).norm
  have hm_den : Measurable fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ ‖q.1.2.2.1 * q.2 + q.1.2.2.2‖ :=
    (((measurable_mobiusTuple_snd2.comp measurable_fst).mul measurable_snd).add
      (measurable_mobiusTuple_snd3.comp measurable_fst)).norm
  exact ENNReal.continuous_logMinus.measurable.comp
    ((ENNReal.measurable_ofReal.comp hm_num).div (ENNReal.measurable_ofReal.comp hm_den))

private lemma measurable_logMinus_mobiusModulus_prod
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)] :
    Measurable fun q : (ℂ × ℂ × ℂ × ℂ) × OnePoint ℂ ↦
      ENNReal.logMinus (Complex.mobiusModulus q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) := by
  refine measurable_of_onePoint_cases _ measurable_logMinus_mobiusModulus_coe_prod ?_
  have heq : (fun p : ℂ × ℂ × ℂ × ℂ ↦
      ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 OnePoint.infty)) =
      fun p ↦ ENNReal.logMinus (ENNReal.ofReal ‖p.1‖ / ENNReal.ofReal ‖p.2.2.1‖) := by
    ext p
    exact congrArg ENNReal.logMinus (Complex.mobiusModulus_infty _ _ _ _)
  rw [heq]
  exact ENNReal.continuous_logMinus.measurable.comp
    ((ENNReal.measurable_ofReal.comp measurable_mobiusTuple_fst.norm).div
      (ENNReal.measurable_ofReal.comp measurable_mobiusTuple_snd2.norm))

private lemma lintegral_sphereLaw
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {f : OnePoint ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : OnePoint ℂ, f z ∂(sphereLaw (m0 := m0) μ : Measure (OnePoint ℂ))) =
      ∫⁻ z : ℂ, f (z : OnePoint ℂ) ∂μ := by
  let ν : ProbabilityMeasure ℂ := ⟨μ, ‹_›⟩
  change ∫⁻ z : OnePoint ℂ, f z
    ∂((ν.map ((↑) : ℂ → OnePoint ℂ) : ProbabilityMeasure (OnePoint ℂ)) :
      Measure (OnePoint ℂ)) = _
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map hf OnePoint.continuous_coe.measurable]
  rfl

private noncomputable def mobiusPotentialAvg {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ)
    (q : (ℂ × ℂ × ℂ × ℂ) × Ω) : ℝ≥0∞ :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range (n + 1),
    ENNReal.logMinus
      (Complex.mobiusModulus q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 (Z j q.2 : OnePoint ℂ))

private noncomputable def mobiusPotentialLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℂ) (p : ℂ × ℂ × ℂ × ℂ) : ℝ≥0∞ :=
  ∫⁻ z : ℂ, ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ))
    ∂(P.map (Z 0))

private lemma measurable_mobiusPotential_single (p : ℂ × ℂ × ℂ × ℂ) :
    Measurable fun z : ℂ ↦
      ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ)) := by
  have heq : (fun z : ℂ ↦
      ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ))) =
      fun z ↦ ENNReal.logMinus
        (ENNReal.ofReal ‖p.1 * z + p.2.1‖ / ENNReal.ofReal ‖p.2.2.1 * z + p.2.2.2‖) := by
    ext z
    exact congrArg ENNReal.logMinus (Complex.mobiusModulus_apply _ _ _ _ _)
  rw [heq]
  have hm_num : Measurable fun z : ℂ ↦ ‖p.1 * z + p.2.1‖ :=
    ((measurable_const.mul measurable_id).add measurable_const).norm
  have hm_den : Measurable fun z : ℂ ↦ ‖p.2.2.1 * z + p.2.2.2‖ :=
    ((measurable_const.mul measurable_id).add measurable_const).norm
  exact ENNReal.continuous_logMinus.measurable.comp
    ((ENNReal.measurable_ofReal.comp hm_num).div (ENNReal.measurable_ofReal.comp hm_den))

private lemma measurable_mobiusPotentialAvg {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j)) (n : ℕ) :
    Measurable (mobiusPotentialAvg Z n) := by
  unfold mobiusPotentialAvg
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
  have heq : (fun q : (ℂ × ℂ × ℂ × ℂ) × Ω ↦
      ENNReal.logMinus (Complex.mobiusModulus q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2
        (Z j q.2 : OnePoint ℂ))) =
      (fun x : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
        ENNReal.logMinus (Complex.mobiusModulus x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2
          (x.2 : OnePoint ℂ))) ∘
        (fun q : (ℂ × ℂ × ℂ × ℂ) × Ω ↦ (q.1, Z j q.2)) := rfl
  rw [heq]
  exact measurable_logMinus_mobiusModulus_coe_prod.comp
    (measurable_fst.prodMk ((hZ_meas j).comp measurable_snd))

private lemma measurable_mobiusPotentialLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j)) :
    Measurable (mobiusPotentialLaw P Z) := by
  have : IsProbabilityMeasure (P.map (Z 0)) :=
    ⟨by simp [Measure.map_apply (hZ_meas 0) MeasurableSet.univ]⟩
  exact measurable_logMinus_mobiusModulus_coe_prod.lintegral_prod_right'

private lemma lintegral_rootEmpiricalMeasure_succ_eq_mobiusPotentialAvg
    {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (p : ℂ × ℂ × ℂ × ℂ) (ω : Ω) :
    (∫⁻ z : ℂ,
      ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ))
      ∂(rootEmpiricalMeasure Z (n + 1) ω : Measure ℂ)) =
      mobiusPotentialAvg Z n (p, ω) :=
  lintegral_rootEmpiricalMeasure Z (Nat.succ_pos n) ω (measurable_mobiusPotential_single p)

/-- **Fact 3.4 (Joint Product Form)** (`\label{fact:LLN-application}`): for $(\mathbb{P} \otimes
\lambda_{\mathcal{M}})$-almost every $(\omega, (a, b, c, d))$,
$\int_{\mathbb{C}} \log_- |\psi(z)|\,d\mu_n(z) \to \int_{\mathbb{C}} \log_- |\psi(z)|\,d\mu(z)$
as $n \to \infty$. -/
theorem lln_application_joint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P) :
    ∀ᵐ q : Ω × (ℂ × ℂ × ℂ × ℂ) ∂(P.prod (volume : Measure (ℂ × ℂ × ℂ × ℂ))),
      Tendsto
        (fun n ↦ ∫⁻ z : ℂ,
          ENNReal.logMinus (Complex.mobiusModulus q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
            (z : OnePoint ℂ))
          ∂(rootEmpiricalMeasure Z n q.1 : Measure ℂ))
        atTop
        (nhds (∫⁻ z : ℂ,
          ENNReal.logMinus (Complex.mobiusModulus q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
            (z : OnePoint ℂ))
          ∂(P.map (Z 0)))) := by
  let g : (ℂ × ℂ × ℂ × ℂ) × Ω → ℝ≥0∞ := fun q ↦ mobiusPotentialLaw P Z q.1
  have hg_meas : Measurable g := (measurable_mobiusPotentialLaw hZ_meas).comp measurable_fst
  have hmeas_evt : MeasurableSet {q : (ℂ × ℂ × ℂ × ℂ) × Ω |
      Tendsto (fun n ↦ mobiusPotentialAvg Z n q) atTop (nhds (g q))} :=
    MeasureTheory.measurableSet_tendsto_fun (measurable_mobiusPotentialAvg hZ_meas) hg_meas
  have hae_swap : ∀ᵐ q : (ℂ × ℂ × ℂ × ℂ) × Ω
      ∂((volume : Measure (ℂ × ℂ × ℂ × ℂ)).prod P),
      Tendsto (fun n ↦ mobiusPotentialAvg Z n q) atTop (nhds (g q)) := by
    refine (Measure.ae_prod_iff_ae_ae hmeas_evt).mpr ?_
    refine Filter.Eventually.of_forall fun p : ℂ × ℂ × ℂ × ℂ ↦ ?_
    filter_upwards [lln_application hZ_meas hZ_indep hZ_ident p.1 p.2.1 p.2.2.1 p.2.2.2] with ω hω
    have hshift := (tendsto_add_atTop_iff_nat 1 (f := fun n ↦ ∫⁻ z : ℂ,
      ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ))
      ∂(rootEmpiricalMeasure Z n ω : Measure ℂ))).mpr hω
    refine hshift.congr fun n ↦ ?_
    exact lintegral_rootEmpiricalMeasure_succ_eq_mobiusPotentialAvg Z n p ω
  have hnull_swap : ((volume : Measure (ℂ × ℂ × ℂ × ℂ)).prod P)
      {q : (ℂ × ℂ × ℂ × ℂ) × Ω | Tendsto (fun n ↦ mobiusPotentialAvg Z n q) atTop (nhds (g q))}ᶜ =
      0 := ae_iff.mp hae_swap
  have hpre : {q : Ω × (ℂ × ℂ × ℂ × ℂ) |
      ¬ Tendsto (fun n ↦ mobiusPotentialAvg Z n (q.2, q.1)) atTop (nhds (g (q.2, q.1)))} =
      Prod.swap ⁻¹' {q : (ℂ × ℂ × ℂ × ℂ) × Ω |
        Tendsto (fun n ↦ mobiusPotentialAvg Z n q) atTop (nhds (g q))}ᶜ := by
    ext ⟨ω, p⟩
    rfl
  have hae_shift : ∀ᵐ q : Ω × (ℂ × ℂ × ℂ × ℂ) ∂(P.prod (volume : Measure (ℂ × ℂ × ℂ × ℂ))),
      Tendsto (fun n ↦ mobiusPotentialAvg Z n (q.2, q.1)) atTop (nhds (g (q.2, q.1))) := by
    rw [ae_iff, hpre, ← Measure.map_apply measurable_swap hmeas_evt.compl, Measure.prod_swap]
    exact hnull_swap
  filter_upwards [hae_shift] with q hq
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hq.congr fun n ↦ ?_
  exact (lintegral_rootEmpiricalMeasure_succ_eq_mobiusPotentialAvg Z n q.2 q.1).symm

/-! ### 3. Möbius Pullback of Lemma 3.3 and Root-Avoidance Null Sets -/

private lemma quasiMeasurePreserving_mobiusRoot :
    QuasiMeasurePreserving (fun p : ℂ × ℂ × ℂ × ℂ ↦ -p.2.1 / p.1)
      (volume : Measure (ℂ × ℂ × ℂ × ℂ)) (volume : Measure ℂ) := by
  have hm : Measurable fun p : ℂ × ℂ × ℂ × ℂ ↦ -p.2.1 / p.1 :=
    measurable_mobiusTuple_snd1.neg.div measurable_mobiusTuple_fst
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ ?_⟩
  rw [Measure.map_apply hm hS]
  have hmeas_pre : MeasurableSet ((fun p : ℂ × ℂ × ℂ × ℂ ↦ -p.2.1 / p.1) ⁻¹' S) :=
    hS.preimage hm
  have hvol : (volume : Measure (ℂ × ℂ × ℂ × ℂ)) =
      (volume : Measure ℂ).prod
        ((volume : Measure ℂ).prod ((volume : Measure ℂ).prod (volume : Measure ℂ))) := by
    simp [Measure.volume_eq_prod]
  rw [hvol, Measure.measure_prod_null hmeas_pre]
  have ha0_ae : ∀ᵐ a : ℂ ∂volume, a ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [ha0_ae] with a ha0
  have hfib : Prod.mk a ⁻¹' ((fun p : ℂ × ℂ × ℂ × ℂ ↦ -p.2.1 / p.1) ⁻¹' S) =
      {b : ℂ | -b / a ∈ S} ×ˢ (Set.univ : Set (ℂ × ℂ)) := by
    ext ⟨b, c, d⟩; simp
  rw [Pi.zero_apply, hfib, Measure.prod_prod]
  let e : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun b ↦ -b / a
      map_add' := fun x y ↦ by ring
      map_smul' := fun r x ↦ by simp only [Complex.real_smul, RingHom.id_apply]; ring
      invFun := fun w ↦ -(a * w)
      left_inv := fun b ↦ by field_simp [ha0]
      right_inv := fun w ↦ by field_simp [ha0] }
  have hb_null : (volume : Measure ℂ) {b : ℂ | -b / a ∈ S} = 0 := by
    have hpre : {b : ℂ | -b / a ∈ S} = e ⁻¹' S := rfl
    rw [hpre, Measure.addHaar_preimage_linearEquiv volume e S, hS0, mul_zero]
  rw [hb_null, zero_mul]

private lemma quasiMeasurePreserving_prodMap
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {μ₁ : Measure α} {ν₁ : Measure β} {μ₂ : Measure γ} {ν₂ : Measure δ}
    [SigmaFinite μ₂] [SigmaFinite ν₂]
    {f : α → β} {g : γ → δ}
    (hf : QuasiMeasurePreserving f μ₁ ν₁) (hg : QuasiMeasurePreserving g μ₂ ν₂) :
    QuasiMeasurePreserving (Prod.map f g) (μ₁.prod μ₂) (ν₁.prod ν₂) := by
  refine ⟨hf.aemeasurable.prodMap hg.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ ?_⟩
  let f' := hf.aemeasurable.mk f
  let g' := hg.aemeasurable.mk g
  have hf' : Measurable f' := hf.aemeasurable.measurable_mk
  have hg' : Measurable g' := hg.aemeasurable.measurable_mk
  have hf_ae : f =ᵐ[μ₁] f' := hf.aemeasurable.ae_eq_mk
  have hg_ae : g =ᵐ[μ₂] g' := hg.aemeasurable.ae_eq_mk
  have hfg_ae : Prod.map f g =ᵐ[μ₁.prod μ₂] Prod.map f' g' := by
    rw [Filter.EventuallyEq, ae_iff]
    let A := toMeasurable μ₁ {a | f a ≠ f' a}
    let C := toMeasurable μ₂ {c | g c ≠ g' c}
    have hA0 : μ₁ A = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp hf_ae
    have hC0 : μ₂ C = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp hg_ae
    have hsub : {p : α × γ | Prod.map f g p ≠ Prod.map f' g' p} ⊆
        (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ C) := by
      rintro ⟨a, c⟩ hne
      simp only [Set.mem_ofPred_eq, Prod.map_apply, ne_eq, Prod.mk.injEq, not_and_or] at hne
      rcases hne with ha | hc
      · exact Or.inl ⟨subset_toMeasurable _ _ ha, Set.mem_univ c⟩
      · exact Or.inr ⟨Set.mem_univ a, subset_toMeasurable _ _ hc⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hA0, zero_mul]
    · rw [Measure.prod_prod, hC0, mul_zero]
  rw [Measure.map_congr hfg_ae, Measure.map_apply (hf'.prodMap hg') hS,
    Measure.measure_prod_null (hS.preimage (hf'.prodMap hg'))]
  have hae : ∀ᵐ y₁ ∂ν₁, ν₂ (Prod.mk y₁ ⁻¹' S) = 0 := (Measure.measure_prod_null hS).mp hS0
  filter_upwards [hf.ae hae, hf_ae] with x₁ hx₁ hx₁_eq
  have hT_meas : MeasurableSet (Prod.mk (f x₁) ⁻¹' S) :=
    hS.preimage (measurable_const.prodMk measurable_id)
  have hpre : Prod.mk x₁ ⁻¹' (Prod.map f' g' ⁻¹' S) = g' ⁻¹' (Prod.mk (f x₁) ⁻¹' S) := by
    ext x₂
    simp [hx₁_eq]
  rw [Pi.zero_apply, hpre, ← Measure.map_apply hg' hT_meas, Measure.map_congr hg_ae.symm]
  exact hg.2 hx₁

private lemma quasiMeasurePreserving_pi_eval_map
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {f : α → β} (hf : QuasiMeasurePreserving f μ ν) :
    ∀ L : ℕ, QuasiMeasurePreserving (fun (ps : Fin L → α) (j : Fin L) ↦ f (ps j))
      (Measure.pi fun _ : Fin L ↦ μ) (Measure.pi fun _ : Fin L ↦ ν)
  | 0 => by
    refine ⟨(Measurable.of_eval fun j ↦ Fin.elim0 j).aemeasurable,
      Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ ?_⟩
    rw [Measure.map_apply (Measurable.of_eval fun j ↦ Fin.elim0 j) hS]
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have huniv : S = Set.univ := by
        ext y
        simp only [Set.mem_univ, iff_true]
        have hyx : y = x := Subsingleton.elim y x
        rwa [hyx]
      rw [huniv, Measure.pi_empty_univ] at hS0
      exact absurd hS0 one_ne_zero
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.preimage_empty, measure_empty]
  | L + 1 => by
    have ih := quasiMeasurePreserving_pi_eval_map hf L
    have : SigmaFinite (Measure.pi fun _ : Fin L ↦ μ) := Measure.pi.sigmaFinite _
    have : SigmaFinite (Measure.pi fun _ : Fin L ↦ ν) := Measure.pi.sigmaFinite _
    let eα := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ α) 0
    let eβ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ β) 0
    have heα : QuasiMeasurePreserving eα (Measure.pi fun _ : Fin (L + 1) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin L ↦ μ)) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ μ) 0
        ).quasiMeasurePreserving
    have heβ : QuasiMeasurePreserving eβ.symm (ν.prod (Measure.pi fun _ : Fin L ↦ ν))
        (Measure.pi fun _ : Fin (L + 1) ↦ ν) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ ν) 0
        ).symm.quasiMeasurePreserving
    have hcomp : (fun (ps : Fin (L + 1) → α) (j : Fin (L + 1)) ↦ f (ps j)) =
        eβ.symm ∘ Prod.map f (fun (ps : Fin L → α) (j : Fin L) ↦ f (ps j)) ∘ eα := by
      ext ps j
      dsimp only [Function.comp_apply, Prod.map, eα, eβ, MeasurableEquiv.piFinSuccAbove]
      induction j using Fin.cases with
      | zero => rfl
      | succ i => rfl
    rw [hcomp]
    exact heβ.comp ((quasiMeasurePreserving_prodMap hf ih).comp heα)

/-- **Möbius Pullback of Lemma 3.3**: for $k \ge 1$, $L = 2^{k+2} k$, and $\mu$ without finite
support, for $(\mathbb{P} \otimes \lambda_{\mathcal{M}}^{\otimes L})$-almost every $(\omega,
(\psi_j)_{j < L})$, eventually in $n$ some $j < L$ satisfies
`¬ IsSmallOrPole Z k n ω (-(ψ j).2.1 / (ψ j).1)`. -/
theorem anti_con_application_mobius
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hfin : ¬ HasFiniteSupport (P.map (Z 0)))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ q : Ω × (Fin (decouplingDim k) → (ℂ × ℂ × ℂ × ℂ))
        ∂(P.prod (Measure.pi fun _ : Fin (decouplingDim k) ↦ (volume : Measure (ℂ × ℂ × ℂ × ℂ)))),
      ∀ᶠ n : ℕ in atTop,
        ∃ j : Fin (decouplingDim k),
          ¬ IsSmallOrPole Z k n q.1 (-(q.2 j).2.1 / (q.2 j).1) := by
  let L : ℕ := decouplingDim k
  have : SigmaFinite (Measure.pi fun _ : Fin L ↦ (volume : Measure (ℂ × ℂ × ℂ × ℂ))) :=
    Measure.pi.sigmaFinite _
  have : SigmaFinite (Measure.pi fun _ : Fin L ↦ (volume : Measure ℂ)) :=
    Measure.pi.sigmaFinite _
  have hbase := anti_con_application_of_smallBall hZ_meas k L
    (fun z hz ↦ small_ball_n2 hZ_meas hZ_indep hZ_ident hfin hk hz)
  let Φ : (Fin L → (ℂ × ℂ × ℂ × ℂ)) → (Fin L → ℂ) := fun ps j ↦ -(ps j).2.1 / (ps j).1
  have hqmp : QuasiMeasurePreserving (Prod.map id Φ)
      (P.prod (Measure.pi fun _ : Fin L ↦ (volume : Measure (ℂ × ℂ × ℂ × ℂ))))
      (P.prod (Measure.pi fun _ : Fin L ↦ (volume : Measure ℂ))) :=
    quasiMeasurePreserving_prodMap (MeasurePreserving.id P).quasiMeasurePreserving
      (quasiMeasurePreserving_pi_eval_map quasiMeasurePreserving_mobiusRoot L)
  exact hqmp.ae hbase

private lemma volume_eq_zero_mobiusModulus_eq_one (z : ℂ) :
    (volume : Measure (ℂ × ℂ × ℂ × ℂ))
      {p : ℂ × ℂ × ℂ × ℂ | Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ) = 1} =
      0 := by
  let S : Set (ℂ × ℂ × ℂ × ℂ) :=
    {p | Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ) = 1}
  have hS_meas : MeasurableSet S := by
    have heq : (fun p : ℂ × ℂ × ℂ × ℂ ↦
        Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ)) =
        fun p ↦ ENNReal.ofReal ‖p.1 * z + p.2.1‖ / ENNReal.ofReal ‖p.2.2.1 * z + p.2.2.2‖ := by
      ext p; exact Complex.mobiusModulus_apply p.1 p.2.1 p.2.2.1 p.2.2.2 z
    have hm_num : Measurable fun p : ℂ × ℂ × ℂ × ℂ ↦ ‖p.1 * z + p.2.1‖ :=
      ((measurable_mobiusTuple_fst.mul measurable_const).add measurable_mobiusTuple_snd1).norm
    have hm_den : Measurable fun p : ℂ × ℂ × ℂ × ℂ ↦ ‖p.2.2.1 * z + p.2.2.2‖ :=
      ((measurable_mobiusTuple_snd2.mul measurable_const).add measurable_mobiusTuple_snd3).norm
    have hm : Measurable fun p : ℂ × ℂ × ℂ × ℂ ↦
        Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ) := by
      rw [heq]
      exact (ENNReal.measurable_ofReal.comp hm_num).div (ENNReal.measurable_ofReal.comp hm_den)
    exact (measurableSet_singleton (1 : ℝ≥0∞)).preimage hm
  have hvol : (volume : Measure (ℂ × ℂ × ℂ × ℂ)) =
      (volume : Measure ℂ).prod
        ((volume : Measure ℂ).prod ((volume : Measure ℂ).prod (volume : Measure ℂ))) := by
    simp [Measure.volume_eq_prod]
  rw [hvol, Measure.measure_prod_null hS_meas]
  refine Filter.Eventually.of_forall fun a : ℂ ↦ ?_
  let Sa : Set (ℂ × ℂ × ℂ) := Prod.mk a ⁻¹' S
  have hSa_meas : MeasurableSet Sa := hS_meas.preimage (measurable_const.prodMk measurable_id)
  let Sa_swap : Set ((ℂ × ℂ) × ℂ) := Prod.swap ⁻¹' Sa
  have hSa_swap_meas : MeasurableSet Sa_swap := hSa_meas.preimage measurable_swap
  have hswap_eq : (volume : Measure (ℂ × ℂ × ℂ)) Sa =
      ((volume : Measure (ℂ × ℂ)).prod (volume : Measure ℂ)) Sa_swap := by
    change ((volume : Measure ℂ).prod (volume : Measure (ℂ × ℂ))) Sa = _
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hSa_meas]
  change (volume : Measure (ℂ × ℂ × ℂ)) Sa = 0
  rw [hswap_eq, Measure.measure_prod_null hSa_swap_meas]
  refine Filter.Eventually.of_forall fun cd : ℂ × ℂ ↦ ?_
  have hsub : Prod.mk cd ⁻¹' Sa_swap ⊆ Metric.sphere (-(a * z)) ‖cd.1 * z + cd.2‖ := by
    intro b hb
    change Complex.mobiusModulus a b cd.1 cd.2 (z : OnePoint ℂ) = 1 at hb
    rw [Complex.mobiusModulus_apply] at hb
    by_cases hden : ‖cd.1 * z + cd.2‖ = 0
    · rw [hden, ENNReal.ofReal_zero] at hb
      by_cases hnum : ‖a * z + b‖ = 0
      · rw [hnum, ENNReal.ofReal_zero, ENNReal.zero_div] at hb
        exact absurd hb zero_ne_one
      · have hnum_ne : ENNReal.ofReal ‖a * z + b‖ ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnum))).ne'
        rw [ENNReal.div_zero hnum_ne] at hb
        exact absurd hb ENNReal.top_ne_one
    · have hden_pos : 0 < ‖cd.1 * z + cd.2‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hden)
      rw [← ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_eq_one,
        div_eq_one_iff_eq hden] at hb
      rw [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add, add_comm]
      exact hb
  exact measure_mono_null hsub (Measure.addHaar_sphere volume (-(a * z)) ‖cd.1 * z + cd.2‖)

private lemma volume_eq_zero_mobiusRoot_eq (z : ℂ) :
    (volume : Measure (ℂ × ℂ × ℂ × ℂ)) {p : ℂ × ℂ × ℂ × ℂ | -p.2.1 / p.1 = z} = 0 := by
  have hpre : {p : ℂ × ℂ × ℂ × ℂ | -p.2.1 / p.1 = z} =
      (fun p : ℂ × ℂ × ℂ × ℂ ↦ -p.2.1 / p.1) ⁻¹' {z} := rfl
  rw [hpre]
  exact quasiMeasurePreserving_mobiusRoot.preimage_null (measure_singleton z)

/-! ### 4. Lemma 3.5: Cluster-Point Equality and Potential Inequality -/

private lemma logMinus_mobiusModulus_ne_top_of_ne {a b c d z : ℂ} (ha0 : a ≠ 0) (hz : z ≠ -b / a) :
    ENNReal.logMinus (Complex.mobiusModulus a b c d (z : OnePoint ℂ)) ≠ ⊤ := by
  intro htop
  have hx0 : Complex.mobiusModulus a b c d (z : OnePoint ℂ) = 0 := by
    rw [ENNReal.logMinus_def] at htop
    by_cases h0 : Complex.mobiusModulus a b c d (z : OnePoint ℂ) = 0
    · exact h0
    · simp only [h0, ↓reduceIte] at htop
      split_ifs at htop with hle
      · exact absurd htop ENNReal.ofReal_ne_top
      · exact absurd htop ENNReal.zero_ne_top
  rw [Complex.mobiusModulus_apply, ENNReal.div_eq_zero_iff] at hx0
  rcases hx0 with hnum | hden
  · rw [ENNReal.ofReal_eq_zero, norm_le_zero_iff] at hnum
    apply hz
    field_simp [ha0]
    linear_combination hnum
  · exact ENNReal.ofReal_ne_top hden

private lemma multiset_map_sum_ne_top {α : Type*} (m : Multiset α) (f : α → ℝ≥0∞)
    (hf : ∀ x ∈ m, f x ≠ ⊤) :
    (m.map f).sum ≠ ⊤ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact ENNReal.add_ne_top.mpr
      ⟨hf a (Multiset.mem_cons_self a s), ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)⟩

private lemma multiset_map_toReal_sum {α : Type*} (m : Multiset α) (f : α → ℝ≥0∞)
    (hf : ∀ x ∈ m, f x ≠ ⊤) :
    (m.map (fun x ↦ (f x).toReal)).sum = (m.map f).sum.toReal := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : f a ≠ ⊤ := hf a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, f x ≠ ⊤ := fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)
    have hsum_ne : (s.map f).sum ≠ ⊤ := multiset_map_sum_ne_top s f hs
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih hs,
      ENNReal.toReal_add ha hsum_ne]

private lemma tendsto_log_div_nat_atTop {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun m : ℕ ↦ Real.log (φ m : ℝ) / (φ m : ℝ)) atTop (nhds 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hφ)).congr (fun _ ↦ rfl)

private lemma iSup_min_nat_eq {α : Type*} (f : α → ℝ≥0∞) (z : α) :
    (⨆ M : ℕ, min (f z) (M : ℝ≥0∞)) = f z := by
  by_cases hfz : f z = ⊤
  · simp only [hfz, min_top_left, ENNReal.iSup_natCast]
  · obtain ⟨M, hM⟩ := exists_nat_gt (f z).toReal
    refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
    refine le_trans ?_ (le_iSup (fun M : ℕ ↦ min (f z) (M : ℝ≥0∞)) M)
    have hle_M : f z ≤ (M : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hfz, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hM.le
    exact le_of_eq (min_eq_left hle_M).symm

private lemma toReal_lintegral_deriv_eq_sum
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} (Z : ℕ → Ω → ℂ) {k n : ℕ} (hk : k < n) (ω : Ω)
    {f : OnePoint ℂ → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∀ ρ ∈ (iteratedDerivPoly Z k n ω).roots, f (ρ : OnePoint ℂ) ≠ ⊤) :
    ((iteratedDerivPoly Z k n ω).roots.map fun ρ : ℂ ↦ (f (ρ : OnePoint ℂ)).toReal).sum =
      ((n - k : ℕ) : ℝ) *
        (∫⁻ z : OnePoint ℂ, f z
          ∂(derivRootEmpiricalSphereMeasure Z k n ω : Measure (OnePoint ℂ))).toReal ∧
      (∫⁻ z : OnePoint ℂ, f z
        ∂(derivRootEmpiricalSphereMeasure Z k n ω : Measure (OnePoint ℂ))) ≠ ⊤ := by
  have hlt :
      (∫⁻ z : OnePoint ℂ, f z
        ∂(derivRootEmpiricalSphereMeasure Z k n ω : Measure (OnePoint ℂ))) ≠ ⊤ := by
    rw [lintegral_derivRootEmpiricalSphereMeasure m0 Z hk ω hf]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega)))
      (multiset_map_sum_ne_top _ _ hfin)
  refine ⟨?_, hlt⟩
  rw [lintegral_derivRootEmpiricalSphereMeasure m0 Z hk ω hf,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    multiset_map_toReal_sum _ _ hfin]
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hnk_ne]

private lemma toReal_lintegral_root_eq_sum
    {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g)
    (hfin : ∀ j ∈ Finset.range n, g (Z j ω) ≠ ⊤) :
    ∑ j ∈ Finset.range n, (g (Z j ω)).toReal =
      (n : ℝ) * (∫⁻ z : ℂ, g z ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)).toReal := by
  rw [lintegral_rootEmpiricalMeasure Z hn ω hg,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum hfin]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

private lemma div_ratio_le_of_mul_sub_mul_le {A B C : ℝ} {n k : ℕ} (hn : 0 < n)
    (h : ((n - k : ℕ) : ℝ) * A - (n : ℝ) * B ≤ C) :
    (((n - k : ℕ) : ℝ) / (n : ℝ)) * A ≤ B + C / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  calc
    (((n - k : ℕ) : ℝ) / (n : ℝ)) * A =
        (((n - k : ℕ) : ℝ) * A - (n : ℝ) * B) / (n : ℝ) + B := by
      field_simp [hn_ne]
      ring
    _ ≤ C / (n : ℝ) + B := by gcongr
    _ = B + C / (n : ℝ) := by ring

private lemma tendsto_sub_div_one {k : ℕ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun m : ℕ ↦ ((φ m - k : ℕ) : ℝ) / (φ m : ℝ)) atTop (nhds 1) := by
  have h_evt :
      (fun m : ℕ ↦ ((φ m - k : ℕ) : ℝ) / (φ m : ℝ)) =ᶠ[atTop]
        fun m : ℕ ↦ 1 - (k : ℝ) / (φ m : ℝ) := by
    filter_upwards [hφ.eventually (Filter.eventually_gt_atTop k)] with m hm
    have hcast : ((φ m - k : ℕ) : ℝ) = (φ m : ℝ) - (k : ℝ) := Nat.cast_sub hm.le
    have hpos : (φ m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcast, sub_div, div_self hpos]
  rw [Filter.tendsto_congr' h_evt]
  have hzero : Tendsto (fun m : ℕ ↦ (k : ℝ) / (φ m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ)
  simpa only [sub_zero] using tendsto_const_nhds.sub hzero

private lemma lintegral_le_of_trunc_tendsto
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    {νhat : ProbabilityMeasure (OnePoint ℂ)}
    {νs : ℕ → ProbabilityMeasure (OnePoint ℂ)}
    (hlim : Tendsto νs atTop (𝓝 νhat))
    {f : OnePoint ℂ → ℝ≥0∞} (hf_cont : Continuous f)
    {B : ℕ → ℝ} {L : ℝ≥0∞} (hL_top : L ≠ ⊤)
    (hB_lim : Tendsto B atTop (nhds L.toReal))
    (hle : ∀ M : ℕ, ∀ᶠ i : ℕ in atTop,
      (∫⁻ z : OnePoint ℂ, min (f z) (M : ℝ≥0∞)
        ∂(νs i : Measure (OnePoint ℂ))).toReal ≤ B i) :
    (∫⁻ z : OnePoint ℂ, f z ∂(νhat : Measure (OnePoint ℂ))) ≤ L := by
  have htrunc_le : ∀ M : ℕ,
      (∫⁻ z : OnePoint ℂ, min (f z) (M : ℝ≥0∞) ∂(νhat : Measure (OnePoint ℂ))) ≤ L := by
    intro M
    let gM_fun : OnePoint ℂ → ℝ := fun z ↦ (min (f z) (M : ℝ≥0∞)).toReal
    have hgM_cont : Continuous gM_fun := by
      rw [continuous_iff_continuousAt]
      intro z
      have hne_top : min (f z) (M : ℝ≥0∞) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _)
      have hmin_cont : Continuous (fun x : OnePoint ℂ ↦ min (f x) (M : ℝ≥0∞)) :=
        hf_cont.min continuous_const
      exact (ENNReal.continuousAt_toReal hne_top).comp
        (f := fun x : OnePoint ℂ ↦ min (f x) (M : ℝ≥0∞)) (hmin_cont.continuousAt (x := z))
    let gM : OnePoint ℂ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨gM_fun, hgM_cont⟩
    have hgM_eq_ofReal : ∀ z : OnePoint ℂ, min (f z) (M : ℝ≥0∞) = ENNReal.ofReal (gM z) :=
      fun z ↦ (ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))).symm
    have hgM_int_eq : ∀ ρ : ProbabilityMeasure (OnePoint ℂ),
        (∫⁻ z : OnePoint ℂ, min (f z) (M : ℝ≥0∞) ∂(ρ : Measure (OnePoint ℂ))).toReal =
          ∫ z : OnePoint ℂ, gM z ∂(ρ : Measure (OnePoint ℂ)) := by
      intro ρ
      rw [lintegral_congr hgM_eq_ofReal]
      exact (integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        gM.continuous.aestronglyMeasurable).symm
    have hgM_int_νhat :
        (∫⁻ z : OnePoint ℂ, min (f z) (M : ℝ≥0∞) ∂(νhat : Measure (OnePoint ℂ))) =
          ENNReal.ofReal (∫ z : OnePoint ℂ, gM z ∂(νhat : Measure (OnePoint ℂ))) := by
      have hlt :
          (∫⁻ z : OnePoint ℂ, min (f z) (M : ℝ≥0∞) ∂(νhat : Measure (OnePoint ℂ))) < ⊤ :=
        lt_of_le_of_lt (lintegral_mono fun z ↦ min_le_right _ _) (by simp)
      rw [← hgM_int_eq νhat, ENNReal.ofReal_toReal hlt.ne]
    have hconv_ν :
        Tendsto
          (fun i : ℕ ↦ ∫ z : OnePoint ℂ, gM z ∂(νs i : Measure (OnePoint ℂ)))
          atTop (nhds (∫ z : OnePoint ℂ, gM z ∂(νhat : Measure (OnePoint ℂ)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) gM
    have h_evt_le : ∀ᶠ i : ℕ in atTop,
        ∫ z : OnePoint ℂ, gM z ∂(νs i : Measure (OnePoint ℂ)) ≤ B i := by
      filter_upwards [hle M] with i hi
      rwa [← hgM_int_eq (νs i)]
    have hreal_le := le_of_tendsto_of_tendsto hconv_ν hB_lim h_evt_le
    rw [hgM_int_νhat, ← ENNReal.ofReal_toReal hL_top]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hpt : f = fun z ↦ ⨆ M : ℕ, min (f z) (M : ℝ≥0∞) :=
    funext fun z ↦ (iSup_min_nat_eq f z).symm
  calc
    (∫⁻ z : OnePoint ℂ, f z ∂(νhat : Measure (OnePoint ℂ))) =
      ∫⁻ z : OnePoint ℂ, ⨆ M : ℕ, min (f z) (M : ℝ≥0∞) ∂(νhat : Measure (OnePoint ℂ)) := by
      conv_lhs => rw [hpt]
    _ = ⨆ M : ℕ, ∫⁻ z : OnePoint ℂ, min (f z) (M : ℝ≥0∞) ∂(νhat : Measure (OnePoint ℂ)) :=
      lintegral_iSup (fun M ↦ hf_cont.measurable.min measurable_const)
        (fun _ _ hle z ↦ min_le_min_left _ (Nat.cast_le.mpr hle))
    _ ≤ L := iSup_le htrunc_le

private lemma mobius_potential_cluster_le
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} {Z : ℕ → Ω → ℂ} {μ : Measure ℂ}
    (ω : Ω) {k : ℕ} (φ : ℕ → ℕ) (νhat : ProbabilityMeasure (OnePoint ℂ))
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (fun i ↦ derivRootEmpiricalSphereMeasure Z k (φ i) ω) atTop (𝓝 νhat))
    {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (ha0 : a ≠ 0) (hac : ‖a‖ ≠ ‖c‖)
    {C : ℝ}
    (hC_bd : ∀ n : ℕ, max k 2 ≤ n → ∀ w ∈ sphere (0 : ℂ) 1, a - c * w ≠ 0 →
      (∀ j ∈ Finset.range n, (d * w - b) / (a - c * w) ≠ Z j ω) ∧
        ‖ratDerivRatio Z k n ω ((d * w - b) / (a - c * w))‖ ≤ (n : ℝ) ^ C)
    (hLLN_lim : Tendsto
      (fun n ↦ ∫⁻ z : ℂ,
        ENNReal.logMinus (Complex.mobiusModulus a b c d (z : OnePoint ℂ))
        ∂(rootEmpiricalMeasure Z n ω : Measure ℂ))
      atTop
      (nhds (∫⁻ z : ℂ,
        ENNReal.logMinus (Complex.mobiusModulus a b c d (z : OnePoint ℂ)) ∂μ)))
    (hμ_int_lt_top :
      (∫⁻ z : ℂ,
        ENNReal.logMinus (Complex.mobiusModulus a b c d (z : OnePoint ℂ)) ∂μ) < ⊤)
    (hroot_avoid_Z : ∀ n : ℕ, -b / a ≠ Z n ω)
    (hroot_avoid_Q : ∀ n : ℕ, k ≤ n → (iteratedDerivPoly Z k n ω).eval (-b / a) ≠ 0)
    (hroots_circle : ∀ n : ℕ, k ≤ n → ∀ z : ℂ,
      z ∈ (randPoly Z n ω).roots ∨ z ∈ (iteratedDerivPoly Z k n ω).roots →
      Complex.mobiusModulus a b c d (z : OnePoint ℂ) ≠ 1)
    (hfreq : ∃ᶠ i : ℕ in atTop,
      k < φ i ∧ max k 2 ≤ φ i ∧ ¬ IsSmallOrPole Z k (φ i) ω (-b / a)) :
    (∫⁻ z : OnePoint ℂ,
        ENNReal.logMinus (Complex.mobiusModulus a b c d z)
      ∂(νhat : Measure (OnePoint ℂ))) ≤
    (∫⁻ z : ℂ,
        ENNReal.logMinus (Complex.mobiusModulus a b c d (z : OnePoint ℂ))
      ∂μ) := by
  obtain ⟨σ, hσ_mono, hσ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  let f : OnePoint ℂ → ℝ≥0∞ := fun z ↦ ENNReal.logMinus (Complex.mobiusModulus a b c d z)
  have hf_cont : Continuous f :=
    ENNReal.continuous_logMinus.comp (Complex.continuous_mobiusModulus hdet)
  have h_ratio_bound : ∀ m : ℕ,
      (((φ (σ m) - k : ℕ) : ℝ) / (φ (σ m) : ℝ)) *
          (∫⁻ z : OnePoint ℂ, f z
            ∂(derivRootEmpiricalSphereMeasure Z k (φ (σ m)) ω : Measure (OnePoint ℂ))).toReal ≤
        (∫⁻ z : ℂ, f (z : OnePoint ℂ)
          ∂(rootEmpiricalMeasure Z (φ (σ m)) ω : Measure ℂ)).toReal +
          C * (Real.log (φ (σ m) : ℝ) / (φ (σ m) : ℝ)) := by
    intro m
    set n := φ (σ m)
    obtain ⟨hk_lt, hk2_le, hnot_small⟩ := hσ_prop m
    have hnot_norm : ¬ ‖ratDerivRatio Z k n ω (-b / a)‖ ≤ 1 := fun hle ↦
      hnot_small ⟨fun j _ ↦ hroot_avoid_Z j, hle⟩
    have hS_gt1 : 1 < ‖ratDerivRatio Z k n ω (-b / a)‖ := lt_of_not_ge hnot_norm
    have hlogS_nonneg : 0 ≤ Real.log ‖ratDerivRatio Z k n ω (-b / a)‖ :=
      Real.log_nonneg hS_gt1.le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : 0 < (n : ℝ) ^ C := Real.rpow_pos_of_pos hn_pos C
    have hjensen := jensen_mobius_ratDerivRatio_le Z hk_lt.le ω hdet ha0 hac
      (fun j _ ↦ hroot_avoid_Z j) (hroot_avoid_Q n hk_lt.le) (hroots_circle n hk_lt.le)
      hM_pos (hC_bd n hk2_le)
    have hjensen' :
        ((iteratedDerivPoly Z k n ω).roots.map fun ρ : ℂ ↦
            (f (ρ : OnePoint ℂ)).toReal).sum -
          ∑ j ∈ Finset.range n, (f (Z j ω : OnePoint ℂ)).toReal ≤
          C * Real.log (n : ℝ) := by
      calc
        _ ≤ Real.log ((n : ℝ) ^ C) - Real.log ‖ratDerivRatio Z k n ω (-b / a)‖ := hjensen
        _ ≤ Real.log ((n : ℝ) ^ C) := by linarith
        _ = C * Real.log (n : ℝ) := Real.log_rpow hn_pos C
    have hQ_avoid : ∀ ρ ∈ (iteratedDerivPoly Z k n ω).roots, f (ρ : OnePoint ℂ) ≠ ⊤ := by
      intro ρ hρ
      refine logMinus_mobiusModulus_ne_top_of_ne ha0 ?_
      intro hbad
      apply hroot_avoid_Q n hk_lt.le
      rw [← hbad]
      exact Polynomial.isRoot_of_mem_roots hρ
    have hP_avoid : ∀ j ∈ Finset.range n, f (Z j ω : OnePoint ℂ) ≠ ⊤ := fun j _ ↦
      logMinus_mobiusModulus_ne_top_of_ne ha0 (hroot_avoid_Z j).symm
    obtain ⟨hQ_int, _⟩ := toReal_lintegral_deriv_eq_sum Z hk_lt ω hf_cont.measurable hQ_avoid
    have hP_int := toReal_lintegral_root_eq_sum Z (by omega : 1 ≤ n) ω
      (measurable_mobiusPotential_single (a, b, c, d)) hP_avoid
    have hP_int' :
        ∑ j ∈ Finset.range n, (f (Z j ω : OnePoint ℂ)).toReal =
          (n : ℝ) *
            (∫⁻ z : ℂ, f (z : OnePoint ℂ) ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)).toReal :=
      hP_int
    rw [hQ_int, hP_int'] at hjensen'
    refine (div_ratio_le_of_mul_sub_mul_le (by omega) hjensen').trans_eq ?_
    ring
  have hsub_tend : Tendsto (fun m : ℕ ↦ φ (σ m)) atTop atTop :=
    hφ_mono.tendsto_atTop.comp hσ_mono.tendsto_atTop
  have hcoeff_lim :
      Tendsto (fun m : ℕ ↦ ((φ (σ m) - k : ℕ) : ℝ) / (φ (σ m) : ℝ)) atTop (nhds 1) :=
    tendsto_sub_div_one hsub_tend
  have hLLN_real :
      Tendsto
        (fun m : ℕ ↦
          (∫⁻ z : ℂ, f (z : OnePoint ℂ)
            ∂(rootEmpiricalMeasure Z (φ (σ m)) ω : Measure ℂ)).toReal)
        atTop (nhds (∫⁻ z : ℂ, f (z : OnePoint ℂ) ∂μ).toReal) :=
    ((ENNReal.tendsto_toReal hμ_int_lt_top.ne).comp hLLN_lim).comp hsub_tend
  have hlog_lim :
      Tendsto (fun m : ℕ ↦ C * (Real.log (φ (σ m) : ℝ) / (φ (σ m) : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_log_div_nat_atTop hsub_tend).const_mul C
  let B : ℕ → ℝ := fun m ↦
    ((∫⁻ z : ℂ, f (z : OnePoint ℂ)
      ∂(rootEmpiricalMeasure Z (φ (σ m)) ω : Measure ℂ)).toReal +
      C * (Real.log (φ (σ m) : ℝ) / (φ (σ m) : ℝ))) /
      (((φ (σ m) - k : ℕ) : ℝ) / (φ (σ m) : ℝ))
  have hB_lim : Tendsto B atTop (nhds (∫⁻ z : ℂ, f (z : OnePoint ℂ) ∂μ).toReal) := by
    have hdiv := (hLLN_real.add hlog_lim).div hcoeff_lim one_ne_zero
    rw [add_zero, div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  refine lintegral_le_of_trunc_tendsto (hφ_lim.comp hσ_mono.tendsto_atTop) hf_cont
    hμ_int_lt_top.ne hB_lim fun M ↦ Filter.Eventually.of_forall fun m ↦ ?_
  set n := φ (σ m)
  obtain ⟨hk_lt, _, _⟩ := hσ_prop m
  have hQ_avoid : ∀ ρ ∈ (iteratedDerivPoly Z k n ω).roots, f (ρ : OnePoint ℂ) ≠ ⊤ := by
    intro ρ hρ
    refine logMinus_mobiusModulus_ne_top_of_ne ha0 ?_
    intro hbad
    apply hroot_avoid_Q n hk_lt.le
    rw [← hbad]
    exact Polynomial.isRoot_of_mem_roots hρ
  have hIf_ne_top :
      (∫⁻ z : OnePoint ℂ, f z
        ∂(derivRootEmpiricalSphereMeasure Z k n ω : Measure (OnePoint ℂ))) ≠ ⊤ :=
    (toReal_lintegral_deriv_eq_sum Z hk_lt ω hf_cont.measurable hQ_avoid).2
  have htrunc_le_f :
      (∫⁻ z : OnePoint ℂ, min (f z) (M : ℝ≥0∞)
        ∂(derivRootEmpiricalSphereMeasure Z k n ω : Measure (OnePoint ℂ))).toReal ≤
        (∫⁻ z : OnePoint ℂ, f z
          ∂(derivRootEmpiricalSphereMeasure Z k n ω : Measure (OnePoint ℂ))).toReal :=
    ENNReal.toReal_mono hIf_ne_top (lintegral_mono fun _ ↦ min_le_left _ _)
  have hcoeff_pos : 0 < (((n - k : ℕ) : ℝ) / (n : ℝ)) := by
    have h1 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos h1 h2
  dsimp only [B]
  rw [le_div_iff₀ hcoeff_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_left htrunc_le_f hcoeff_pos.le).trans (h_ratio_bound m)

private lemma cluster_point_eq_sphereLaw_pos
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hfin : ¬ HasFiniteSupport (P.map (Z 0)))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ (φ : ℕ → ℕ) (νhat : ProbabilityMeasure (OnePoint ℂ)),
      StrictMono φ →
      Tendsto (fun i ↦ derivRootEmpiricalSphereMeasure Z k (φ i) ω) atTop (𝓝 νhat) →
      νhat = sphereLaw (P.map (Z 0)) := by
  let L : ℕ := decouplingDim k
  have : SigmaFinite (Measure.pi fun _ : Fin L ↦ (volume : Measure (ℂ × ℂ × ℂ × ℂ))) :=
    Measure.pi.sigmaFinite _
  let μ : Measure ℂ := P.map (Z 0)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by simp [μ, Measure.map_apply (hZ_meas 0) MeasurableSet.univ]⟩
  let GoodUB : Set (Ω × (ℂ × ℂ × ℂ × ℂ)) := {q |
    let a := q.2.1; let b := q.2.2.1; let c := q.2.2.2.1; let d := q.2.2.2.2
    a * d - b * c ≠ 0 ∧ a ≠ 0 ∧ c ≠ 0 ∧ ‖a‖ ≠ ‖c‖ ∧
    ∀ k' : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, max k' 2 ≤ n → ∀ w ∈ sphere (0 : ℂ) 1, a - c * w ≠ 0 →
        (∀ j ∈ Finset.range n, (d * w - b) / (a - c * w) ≠ Z j q.1) ∧
          ‖ratDerivRatio Z k' n q.1 ((d * w - b) / (a - c * w))‖ ≤ (n : ℝ) ^ C}
  have hvol_eq : (volume : Measure (ℂ × ℂ × ℂ × ℂ)) =
      volume.prod (volume.prod (volume.prod volume)) := by
    simp [Measure.volume_eq_prod]
  have hUB_ae : ∀ᵐ q : Ω × (ℂ × ℂ × ℂ × ℂ) ∂(P.prod (volume : Measure (ℂ × ℂ × ℂ × ℂ))),
      q ∈ GoodUB := by
    rw [hvol_eq]
    exact upper_bound_potential_mobius hZ_meas hZ_indep hZ_ident
  have hLLN_ae := lln_application_joint hZ_meas hZ_indep hZ_ident
  have hAC_ae := anti_con_application_mobius hZ_meas hZ_indep hZ_ident hfin hk
  let M_UB : Set (Ω × (ℂ × ℂ × ℂ × ℂ)) :=
    (toMeasurable (P.prod (volume : Measure (ℂ × ℂ × ℂ × ℂ))) GoodUBᶜ)ᶜ
  have hM_UB_meas : MeasurableSet M_UB := (measurableSet_toMeasurable _ _).compl
  have hM_UB_sub : M_UB ⊆ GoodUB := fun _ hq ↦
    not_not.mp fun hnot ↦ hq (subset_toMeasurable _ _ hnot)
  have hM_UB_null : (P.prod (volume : Measure (ℂ × ℂ × ℂ × ℂ))) M_UBᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp hUB_ae
  have hω_UB : ∀ᵐ ω ∂P,
      (volume : Measure (ℂ × ℂ × ℂ × ℂ)) {p | (ω, p) ∉ M_UB} = 0 :=
    (Measure.measure_prod_null hM_UB_meas.compl).mp hM_UB_null
  let GoodLLN : Set (Ω × (ℂ × ℂ × ℂ × ℂ)) := {q |
    Tendsto
      (fun n ↦ ∫⁻ z : ℂ,
        ENNReal.logMinus (Complex.mobiusModulus q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (z : OnePoint ℂ))
        ∂(rootEmpiricalMeasure Z n q.1 : Measure ℂ))
      atTop
      (nhds (∫⁻ z : ℂ,
        ENNReal.logMinus (Complex.mobiusModulus q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (z : OnePoint ℂ))
        ∂μ))}
  let M_LLN : Set (Ω × (ℂ × ℂ × ℂ × ℂ)) :=
    (toMeasurable (P.prod (volume : Measure (ℂ × ℂ × ℂ × ℂ))) GoodLLNᶜ)ᶜ
  have hM_LLN_meas : MeasurableSet M_LLN := (measurableSet_toMeasurable _ _).compl
  have hM_LLN_sub : M_LLN ⊆ GoodLLN := fun _ hq ↦
    not_not.mp fun hnot ↦ hq (subset_toMeasurable _ _ hnot)
  have hM_LLN_null : (P.prod (volume : Measure (ℂ × ℂ × ℂ × ℂ))) M_LLNᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp hLLN_ae
  have hω_LLN : ∀ᵐ ω ∂P,
      (volume : Measure (ℂ × ℂ × ℂ × ℂ)) {p | (ω, p) ∉ M_LLN} = 0 :=
    (Measure.measure_prod_null hM_LLN_meas.compl).mp hM_LLN_null
  let GoodAC : Set (Ω × (Fin L → (ℂ × ℂ × ℂ × ℂ))) := {q |
    ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n q.1 (-(q.2 j).2.1 / (q.2 j).1)}
  let M_AC : Set (Ω × (Fin L → (ℂ × ℂ × ℂ × ℂ))) :=
    (toMeasurable (P.prod (Measure.pi fun _ : Fin L ↦ (volume : Measure (ℂ × ℂ × ℂ × ℂ))))
      GoodACᶜ)ᶜ
  have hM_AC_meas : MeasurableSet M_AC := (measurableSet_toMeasurable _ _).compl
  have hM_AC_sub : M_AC ⊆ GoodAC := fun _ hq ↦
    not_not.mp fun hnot ↦ hq (subset_toMeasurable _ _ hnot)
  have hM_AC_null : (P.prod (Measure.pi fun _ : Fin L ↦ (volume : Measure (ℂ × ℂ × ℂ × ℂ))))
      M_ACᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp hAC_ae
  have hω_AC : ∀ᵐ ω ∂P,
      (Measure.pi fun _ : Fin L ↦ (volume : Measure (ℂ × ℂ × ℂ × ℂ)))
        {ps | (ω, ps) ∉ M_AC} = 0 :=
    (Measure.measure_prod_null hM_AC_meas.compl).mp hM_AC_null
  filter_upwards [hω_UB, hω_LLN, hω_AC] with ω hUB_ω hLLN_ω hAC_ω
  intro φ νhat hφ_mono hφ_lim
  refine amp_sphere_equality m0 νhat (sphereLaw μ) ?_
  let E : Set (ℂ × ℂ × ℂ × ℂ) := {p |
    (∫⁻ z : ℂ,
        ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ))
        ∂μ) <
      (∫⁻ z : OnePoint ℂ,
          ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
        ∂(νhat : Measure (OnePoint ℂ)))}
  have hE_null : (volume : Measure (ℂ × ℂ × ℂ × ℂ)) E = 0 := by
    by_contra hE_ne0
    let R_ω : Set ℂ :=
      (⋃ n : ℕ, {Z n ω}) ∪
        (⋃ n : ℕ, ((iteratedDerivPoly Z k n ω).roots.toFinset : Set ℂ))
    have hR_count : R_ω.Countable :=
      (Set.countable_iUnion fun n ↦ Set.countable_singleton (Z n ω)).union
        (Set.countable_iUnion fun n ↦ (iteratedDerivPoly Z k n ω).roots.toFinset.countable_toSet)
    let BadRoot : Set (ℂ × ℂ × ℂ × ℂ) :=
      ⋃ z ∈ R_ω,
        ({p : ℂ × ℂ × ℂ × ℂ | -p.2.1 / p.1 = z} ∪
          {p : ℂ × ℂ × ℂ × ℂ |
            Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ) = 1})
    have hBadRoot_null : (volume : Measure (ℂ × ℂ × ℂ × ℂ)) BadRoot = 0 :=
      (measure_biUnion_null_iff hR_count).mpr fun z _ ↦
        measure_union_null (volume_eq_zero_mobiusRoot_eq z) (volume_eq_zero_mobiusModulus_eq_one z)
    let Bad1 : Set (ℂ × ℂ × ℂ × ℂ) :=
      {p | (ω, p) ∉ M_UB} ∪ {p | (ω, p) ∉ M_LLN} ∪ BadRoot
    have hBad1_null : (volume : Measure (ℂ × ℂ × ℂ × ℂ)) Bad1 = 0 :=
      measure_union_null (measure_union_null hUB_ω hLLN_ω) hBadRoot_null
    let μL : Measure (Fin L → (ℂ × ℂ × ℂ × ℂ)) :=
      Measure.pi fun _ : Fin L ↦ (volume : Measure (ℂ × ℂ × ℂ × ℂ))
    let BadPi : Set (Fin L → (ℂ × ℂ × ℂ × ℂ)) :=
      {ps | (ω, ps) ∉ M_AC} ∪ ⋃ j : Fin L, (Function.eval j) ⁻¹' Bad1
    have hBadPi_null : μL BadPi = 0 := by
      refine measure_union_null hAC_ω (measure_iUnion_null fun j ↦ ?_)
      exact (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin L ↦ (volume : Measure (ℂ × ℂ × ℂ × ℂ))) j).preimage_null hBad1_null
    let Box : Set (Fin L → (ℂ × ℂ × ℂ × ℂ)) := Set.univ.pi fun _ : Fin L ↦ E
    have hBox_ne0 : μL Box ≠ 0 := by
      rw [Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_ne_zero L hE_ne0
    have hex_ps : (Box ∩ BadPiᶜ).Nonempty := by
      by_contra h_empty
      have hsub : Box ⊆ BadPi := fun ps hps ↦
        not_not.mp fun hnot ↦ h_empty ⟨ps, hps, hnot⟩
      exact hBox_ne0 (measure_mono_null hsub hBadPi_null)
    obtain ⟨ps, hps_box, hps_good⟩ := hex_ps
    simp only [Set.mem_compl_iff, BadPi, Set.mem_union, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_ofPred_eq, not_or, not_not, not_exists] at hps_good
    obtain ⟨hps_AC, hps_coords⟩ := hps_good
    have hAC_evt : ∀ᶠ n : ℕ in atTop,
        ∃ j : Fin L, ¬ IsSmallOrPole Z k n ω (-(ps j).2.1 / (ps j).1) :=
      hM_AC_sub hps_AC
    have hfreq_some : ∃ᶠ i : ℕ in atTop,
        k < φ i ∧ max k 2 ≤ φ i ∧
          ∃ j : Fin L, ¬ IsSmallOrPole Z k (φ i) ω (-(ps j).2.1 / (ps j).1) := by
      have h1 : ∀ᶠ i : ℕ in atTop, k < φ i :=
        hφ_mono.tendsto_atTop.eventually (Filter.eventually_gt_atTop k)
      have h2 : ∀ᶠ i : ℕ in atTop, max k 2 ≤ φ i :=
        hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop (max k 2))
      have h3 : ∀ᶠ i : ℕ in atTop,
          ∃ j : Fin L, ¬ IsSmallOrPole Z k (φ i) ω (-(ps j).2.1 / (ps j).1) :=
        hφ_mono.tendsto_atTop.eventually hAC_evt
      exact (h1.and (h2.and h3)).frequently
    have hfreq_j : ∃ j : Fin L, ∃ᶠ i : ℕ in atTop,
        k < φ i ∧ max k 2 ≤ φ i ∧ ¬ IsSmallOrPole Z k (φ i) ω (-(ps j).2.1 / (ps j).1) := by
      by_contra hno
      have hno' := not_exists.mp hno
      have hall : ∀ᶠ i : ℕ in atTop, ∀ j : Fin L,
          ¬ (k < φ i ∧ max k 2 ≤ φ i ∧ ¬ IsSmallOrPole Z k (φ i) ω (-(ps j).2.1 / (ps j).1)) :=
        Filter.eventually_all.mpr fun j ↦ Filter.not_frequently.mp (hno' j)
      exact (hfreq_some.and_eventually hall).exists.elim fun i ⟨⟨hk1, hk2, j, hj⟩, hi⟩ ↦
        hi j ⟨hk1, hk2, hj⟩
    obtain ⟨j₀, hj₀_freq⟩ := hfreq_j
    have hp_E : ps j₀ ∈ E := hps_box j₀ (Set.mem_univ j₀)
    have hp_notBad1 : ps j₀ ∉ Bad1 := hps_coords j₀
    simp only [Bad1, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hp_notBad1
    obtain ⟨⟨hp_UB, hp_LLN⟩, hp_notBadRoot⟩ := hp_notBad1
    obtain ⟨hdet, ha0, _, hac, hC_of⟩ := hM_UB_sub hp_UB
    obtain ⟨C, _, hC_bd⟩ := hC_of k
    have hLLN_lim := hM_LLN_sub hp_LLN
    have hμ_int_lt_top :
        (∫⁻ z : ℂ,
          ENNReal.logMinus (Complex.mobiusModulus (ps j₀).1 (ps j₀).2.1 (ps j₀).2.2.1
            (ps j₀).2.2.2 (z : OnePoint ℂ)) ∂μ) < ⊤ :=
      lt_of_lt_of_le hp_E le_top
    have hroot_avoid_Z : ∀ n : ℕ, -(ps j₀).2.1 / (ps j₀).1 ≠ Z n ω := fun n heq ↦
      hp_notBadRoot (Set.mem_biUnion (Or.inl (Set.mem_iUnion.mpr ⟨n, rfl⟩)) (Or.inl heq))
    have hroot_avoid_Q : ∀ n : ℕ, k ≤ n →
        (iteratedDerivPoly Z k n ω).eval (-(ps j₀).2.1 / (ps j₀).1) ≠ 0 := by
      intro n hkn h0
      have hmem : -(ps j₀).2.1 / (ps j₀).1 ∈ (iteratedDerivPoly Z k n ω).roots :=
        Polynomial.mem_roots'.mpr ⟨iteratedDerivPoly_ne_zero Z hkn ω, h0⟩
      exact hp_notBadRoot (Set.mem_biUnion
        (Or.inr (Set.mem_iUnion.mpr ⟨n, Multiset.mem_toFinset.mpr hmem⟩)) (Or.inl rfl))
    have hroots_circle : ∀ n : ℕ, k ≤ n → ∀ z : ℂ,
        z ∈ (randPoly Z n ω).roots ∨ z ∈ (iteratedDerivPoly Z k n ω).roots →
        Complex.mobiusModulus (ps j₀).1 (ps j₀).2.1 (ps j₀).2.2.1 (ps j₀).2.2.2
          (z : OnePoint ℂ) ≠ 1 := by
      intro n _ z hz
      have hzR : z ∈ R_ω := by
        rcases hz with hzP | hzQ
        · rw [roots_randPoly] at hzP
          obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hzP
          exact Or.inl (Set.mem_iUnion.mpr ⟨j, rfl⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨n, Multiset.mem_toFinset.mpr hzQ⟩)
      exact fun hmob ↦ hp_notBadRoot (Set.mem_biUnion hzR (Or.inr hmob))
    have hfull_le := mobius_potential_cluster_le ω φ νhat hφ_mono hφ_lim hdet ha0 hac
      hC_bd hLLN_lim hμ_int_lt_top hroot_avoid_Z hroot_avoid_Q hroots_circle hj₀_freq
    exact (not_le_of_gt hp_E) hfull_le
  have hae_le : ∀ᵐ p : ℂ × ℂ × ℂ × ℂ ∂volume,
      (∫⁻ z : OnePoint ℂ,
          ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
        ∂(νhat : Measure (OnePoint ℂ))) ≤
      (∫⁻ z : ℂ,
          ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ))
        ∂μ) :=
    ae_iff.mpr (by simpa [E] using hE_null)
  filter_upwards [hae_le] with p hp
  have hrhs_eq :
      (∫⁻ z : OnePoint ℂ,
          ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
        ∂(sphereLaw μ : Measure (OnePoint ℂ))) =
      ∫⁻ z : ℂ,
          ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ))
        ∂μ :=
    lintegral_sphereLaw μ (measurable_logMinus_mobiusModulus_prod.comp
      (measurable_const.prodMk measurable_id))
  rwa [hrhs_eq]

/-- For $k = 0$ and $n \ge 1$, `derivRootEmpiricalSphereMeasure Z 0 n ω` coincides with
`rootEmpiricalSphereMeasure Z n ω`. -/
theorem derivRootEmpiricalSphereMeasure_zero_eq
    {m0 : MeasurableSpace (OnePoint ℂ)}
    {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    derivRootEmpiricalSphereMeasure (m0 := m0) Z 0 n ω =
      rootEmpiricalSphereMeasure (m0 := m0) Z n ω := by
  have hmeas_eq :
      (derivRootEmpiricalMeasure Z 0 n ω : Measure ℂ) =
        (rootEmpiricalMeasure Z n ω : Measure ℂ) := by
    ext s hs
    have hi1 := lintegral_derivRootEmpiricalMeasure Z (k := 0) (by omega : 0 < n) ω
      ((measurable_const : Measurable (fun _ : ℂ ↦ (1 : ℝ≥0∞))).indicator hs)
    have hi2 := lintegral_rootEmpiricalMeasure Z hn ω
      ((measurable_const : Measurable (fun _ : ℂ ↦ (1 : ℝ≥0∞))).indicator hs)
    rw [lintegral_indicator_const hs, one_mul] at hi1 hi2
    have hroots0 : (iteratedDerivPoly Z 0 n ω).roots =
        (Finset.range n).val.map (fun j ↦ Z j ω) := by
      have hpoly : iteratedDerivPoly Z 0 n ω =
          ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (Z j ω)) := by
        rw [iteratedDerivPoly_eq_factorial_mul_sum]
        simp [Finset.powersetCard_zero]
      rw [hpoly, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C]
    rw [hi1, hi2, Nat.sub_zero, hroots0, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  have hprob_eq : derivRootEmpiricalMeasure Z 0 n ω = rootEmpiricalMeasure Z n ω :=
    ProbabilityMeasure.toMeasure_injective hmeas_eq
  change toSphereProbMeasure (derivRootEmpiricalMeasure Z 0 n ω) =
    toSphereProbMeasure (rootEmpiricalMeasure Z n ω)
  rw [hprob_eq]

/-- Almost-sure identification of every weak cluster point on $\widehat{\mathbb{C}}$: when $\mu$
does not have finite support and $k \ge 1$, almost surely every weak cluster point of
$(\nu_n^{(k)})_{n \ge 0}$ equals `sphereLaw μ`. -/
theorem cluster_point_eq_sphereLaw
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hfin : ¬ HasFiniteSupport (P.map (Z 0)))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ (φ : ℕ → ℕ) (νhat : ProbabilityMeasure (OnePoint ℂ)),
      StrictMono φ →
      Tendsto (fun i ↦ derivRootEmpiricalSphereMeasure Z k (φ i) ω) atTop (𝓝 νhat) →
      νhat = sphereLaw (P.map (Z 0)) :=
  cluster_point_eq_sphereLaw_pos hZ_meas hZ_indep hZ_ident hfin hk

/-- **Lemma 3.5** (`\label{lem:cluster-inequality}`): when $\mu$ does not have finite support, for
each $k \in \mathbb{N}$ there exists a full-measure set $\mathcal{E} \subseteq \Omega \times
\mathcal{M}$ such that for every $(\omega, \psi) \in \mathcal{E}$ and every weak cluster point
$\widehat{\nu}_\infty$ of $(\nu_n^{(k)})_{n \ge 0}$ on $\widehat{\mathbb{C}}$,
$\int_{\widehat{\mathbb{C}}} \log_- |\psi(z)|\,d\widehat{\nu}_\infty(z) \le
\int_{\mathbb{C}} \log_- |\psi(z)|\,d\mu(z)$. -/
theorem cluster_inequality
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hfin : ¬ HasFiniteSupport (P.map (Z 0))) (k : ℕ) :
    ∃ E : Set (Ω × (ℂ × ℂ × ℂ × ℂ)),
      (P.prod (volume : Measure (ℂ × ℂ × ℂ × ℂ))) Eᶜ = 0 ∧
      ∀ (ω : Ω) (p : ℂ × ℂ × ℂ × ℂ), (ω, p) ∈ E →
        ∀ (φ : ℕ → ℕ) (νhat : ProbabilityMeasure (OnePoint ℂ)),
          StrictMono φ →
          Tendsto (fun i ↦ derivRootEmpiricalSphereMeasure Z k (φ i) ω) atTop (𝓝 νhat) →
          (∫⁻ z : OnePoint ℂ,
              ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
            ∂(νhat : Measure (OnePoint ℂ))) ≤
          (∫⁻ z : ℂ,
              ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ))
            ∂(P.map (Z 0))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let μ : Measure ℂ := P.map (Z 0)
    have hμ_prob : IsProbabilityMeasure μ :=
      ⟨by simp [μ, Measure.map_apply (hZ_meas 0) MeasurableSet.univ]⟩
    let E : Set (Ω × (ℂ × ℂ × ℂ × ℂ)) := {q |
      q.2.1 * q.2.2.2.2 - q.2.2.1 * q.2.2.2.1 ≠ 0 ∧
      Tendsto
        (fun n ↦ ∫⁻ z : ℂ,
          ENNReal.logMinus (Complex.mobiusModulus q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
            (z : OnePoint ℂ))
          ∂(rootEmpiricalMeasure Z n q.1 : Measure ℂ))
        atTop
        (nhds (∫⁻ z : ℂ,
          ENNReal.logMinus (Complex.mobiusModulus q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
            (z : OnePoint ℂ)) ∂μ))}
    refine ⟨E, ?_, fun ω p hp φ νhat hφ_mono hφ_lim ↦ ?_⟩
    · have hvol_eq : (volume : Measure (ℂ × ℂ × ℂ × ℂ)) =
          volume.prod (volume.prod (volume.prod volume)) := by
        simp [Measure.volume_eq_prod]
      have h1 : ∀ᵐ q : Ω × (ℂ × ℂ × ℂ × ℂ)
          ∂(P.prod (volume : Measure (ℂ × ℂ × ℂ × ℂ))),
          q.2.1 * q.2.2.2.2 - q.2.2.1 * q.2.2.2.1 ≠ 0 := by
        rw [hvol_eq]
        filter_upwards [upper_bound_potential_mobius hZ_meas hZ_indep hZ_ident] with q hq
        exact hq.1
      have h2 := lln_application_joint hZ_meas hZ_indep hZ_ident
      exact ae_iff.mp (h1.and h2)
    · obtain ⟨hdet, hLLN⟩ := hp
      by_cases htop :
          (∫⁻ z : ℂ,
            ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ))
            ∂μ) = ⊤
      · rw [htop]; exact le_top
      · have hμ_lt_top :
            (∫⁻ z : ℂ,
              ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 (z : OnePoint ℂ))
              ∂μ) < ⊤ := lt_top_iff_ne_top.mpr htop
        let f : OnePoint ℂ → ℝ≥0∞ :=
          fun z ↦ ENNReal.logMinus (Complex.mobiusModulus p.1 p.2.1 p.2.2.1 p.2.2.2 z)
        have hf_cont : Continuous f :=
          ENNReal.continuous_logMinus.comp (Complex.continuous_mobiusModulus hdet)
        have hLLN_real :
            Tendsto
              (fun i : ℕ ↦
                (∫⁻ z : ℂ, f (z : OnePoint ℂ)
                  ∂(rootEmpiricalMeasure Z (φ i) ω : Measure ℂ)).toReal)
              atTop (nhds (∫⁻ z : ℂ, f (z : OnePoint ℂ) ∂μ).toReal) :=
          ((ENNReal.tendsto_toReal hμ_lt_top.ne).comp hLLN).comp hφ_mono.tendsto_atTop
        have h_evt_lt_top : ∀ᶠ i : ℕ in atTop,
            (∫⁻ z : ℂ, f (z : OnePoint ℂ)
              ∂(rootEmpiricalMeasure Z (φ i) ω : Measure ℂ)) < ⊤ :=
          (hLLN.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds hμ_lt_top)
        refine lintegral_le_of_trunc_tendsto hφ_lim hf_cont hμ_lt_top.ne hLLN_real fun M ↦ ?_
        filter_upwards [hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop 1),
          h_evt_lt_top] with i hi1 hlt_i
        rw [derivRootEmpiricalSphereMeasure_zero_eq Z hi1 ω]
        refine ENNReal.toReal_mono hlt_i.ne ?_
        rw [lintegral_rootEmpiricalSphereMeasure m0 Z hi1 ω
          (hf_cont.measurable.min measurable_const),
          lintegral_rootEmpiricalMeasure Z hi1 ω (f := fun z : ℂ ↦ f (z : OnePoint ℂ))
            (hf_cont.measurable.comp OnePoint.continuous_coe.measurable)]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _) zero_le
  · have hcp := cluster_point_eq_sphereLaw_pos hZ_meas hZ_indep hZ_ident hfin hk
    let Ω₁ : Set Ω := {ω | ∀ (φ : ℕ → ℕ) (νhat : ProbabilityMeasure (OnePoint ℂ)),
      StrictMono φ →
      Tendsto (fun i ↦ derivRootEmpiricalSphereMeasure Z k (φ i) ω) atTop (𝓝 νhat) →
      νhat = sphereLaw (P.map (Z 0))}
    let M₁ : Set Ω := (toMeasurable P Ω₁ᶜ)ᶜ
    have hM₁_sub : M₁ ⊆ Ω₁ := fun _ hω ↦
      not_not.mp fun hnot ↦ hω (subset_toMeasurable P Ω₁ᶜ hnot)
    have hM₁_null : P M₁ᶜ = 0 := by
      rw [compl_compl, measure_toMeasurable]
      exact ae_iff.mp hcp
    let E : Set (Ω × (ℂ × ℂ × ℂ × ℂ)) := M₁ ×ˢ Set.univ
    refine ⟨E, ?_, fun ω p hp φ νhat hφ_mono hφ_lim ↦ ?_⟩
    · have hcompl : Eᶜ = M₁ᶜ ×ˢ Set.univ := by
        ext ⟨ω, p⟩; simp [E]
      rw [hcompl, Measure.prod_prod, hM₁_null, zero_mul]
    · have hν : νhat = sphereLaw (P.map (Z 0)) := hM₁_sub hp.1 φ νhat hφ_mono hφ_lim
      subst hν
      exact le_of_eq (lintegral_sphereLaw (P.map (Z 0))
        (measurable_logMinus_mobiusModulus_prod.comp (measurable_const.prodMk measurable_id)))

end Papers.arxiv_2307_06788
