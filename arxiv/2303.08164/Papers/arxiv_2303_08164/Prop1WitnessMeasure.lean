module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Adapted

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product Probability Space and Filtrations for the Proposition 1 Multi-Bus Witness

Constructs the i.i.d. product probability space on `ℕ → WitTriple`
(`WitTriple = Bool × Bool × Bool`) and the associated pre-measurement (`witPreFiltration`) and
post-measurement (`witPostFiltration`) filtrations used by `Papers.arxiv_2303_08164.Prop1Witness`.

## Main declarations

- `Papers.arxiv_2303_08164.WitTriple`: per-step Boolean triple `(ξ, Ŝ, α_sign)` encoding the
  disturbance sign, sensitivity estimate branch, and excitation sign.
- `Papers.arxiv_2303_08164.witCoin`, `Papers.arxiv_2303_08164.witPair`,
  `Papers.arxiv_2303_08164.witTriple`: fair Bernoulli probability measure and its two-fold and
  three-fold products, with marginal evaluations and coordinate expectation formula
  `Papers.arxiv_2303_08164.integral_witCoord`.
- `Papers.arxiv_2303_08164.witPreFiltration`, `Papers.arxiv_2303_08164.witPostFiltration`:
  pre-measurement and post-measurement filtrations on `ℕ → WitTriple`, together with
  `Papers.arxiv_2303_08164.wit_indep_eval_pre`,
  `Papers.arxiv_2303_08164.wit_indep_twoOne_post`, and
  `Papers.arxiv_2303_08164.wit_indep_twoTwo_post_twoOne`.

## Source correspondence

Supporting probability infrastructure for the non-vacuity witness of repaired Proposition 1 in
`ACC_2023_Extended_Voltage_control.tex` (`v1`, Section VI, lines 465–540), verified under
standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_08164

/-! ### 1. Fair Coin, Product Measures, and Coordinate Expectations -/

/-- Per-step sample space `Bool × Bool × Bool` encoding the disturbance coin, sensitivity
estimator choice, and null-space excitation sign at each iteration. -/
abbrev WitTriple := Bool × Bool × Bool

/-- Fair Bernoulli probability measure on `Bool` assigning mass `1 / 2` to `true` and `false`. -/
public noncomputable abbrev witCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- Definitional unfolding of `witCoin`. -/
theorem witCoin_def :
    witCoin = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by
  dsimp only [witCoin]
  rw [ProbabilityTheory.bernoulliMeasure_def]
  have h1 : unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ = (1 / 2 : ℝ≥0) := by
    ext; simp
  have h2 : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by constructor <;> norm_num⟩) =
      (1 / 2 : ℝ≥0) := by
    ext; simp; norm_num
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  rw [h1, h2, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, hcoe]

/-- `witCoin` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_witCoin : IsProbabilityMeasure witCoin :=
  inferInstance

/-- Measure of a singleton `{b}` under `witCoin`. -/
theorem witCoin_singleton (b : Bool) : witCoin {b} = (1 / 2 : ℝ≥0∞) := by
  rw [witCoin_def]
  cases b <;> simp

/-- Product of two independent fair Bernoulli measures on `Bool × Bool`. -/
@[expose] noncomputable def witPair : Measure (Bool × Bool) :=
  witCoin.prod witCoin

/-- Definitional unfolding of `witPair`. -/
theorem witPair_def : witPair = witCoin.prod witCoin := by
  rfl

/-- `witPair` is a probability measure on `Bool × Bool`. -/
theorem isProbabilityMeasure_witPair : IsProbabilityMeasure witPair := by
  have := isProbabilityMeasure_witCoin
  dsimp only [witPair]
  infer_instance

/-- Product probability measure on `WitTriple = Bool × Bool × Bool` with independent fair
coordinates. -/
@[expose] noncomputable def witTriple : Measure WitTriple :=
  witCoin.prod witPair

/-- Definitional unfolding of `witTriple`. -/
theorem witTriple_def : witTriple = witCoin.prod witPair := by
  rfl

/-- `witTriple` is a probability measure on `WitTriple`. -/
theorem isProbabilityMeasure_witTriple : IsProbabilityMeasure witTriple := by
  have := isProbabilityMeasure_witCoin
  have := isProbabilityMeasure_witPair
  dsimp only [witTriple]
  infer_instance

/-- Marginal distribution of the `k`-th coordinate under the infinite product measure of
`witTriple`. -/
theorem witTriple_eval_prob (k : ℕ) (s : Set WitTriple) :
    (Measure.infinitePi (fun _ : ℕ ↦ witTriple)) ((fun ω : ℕ → WitTriple ↦ ω k) ⁻¹' s) =
      witTriple s := by
  have := isProbabilityMeasure_witTriple
  exact MeasurePreserving.measure_preimage (measurePreserving_eval_infinitePi _ k)
    MeasurableSet.of_discrete.nullMeasurableSet

/-- First coordinate probability `witTriple {p | p.1 = b} = 1 / 2`. -/
theorem witTriple_fst_prob (b : Bool) :
    witTriple {p : WitTriple | p.1 = b} = 1 / 2 := by
  have := isProbabilityMeasure_witPair
  have heq : {p : WitTriple | p.1 = b} = ({b} : Set Bool) ×ˢ Set.univ := by
    ext ⟨_, _, _⟩; simp
  rw [heq, witTriple, Measure.prod_prod, measure_univ, mul_one]
  exact witCoin_singleton b

/-- Second coordinate probability `witTriple {p | p.2.1 = b} = 1 / 2`. -/
theorem witTriple_twoOne_prob (b : Bool) :
    witTriple {p : WitTriple | p.2.1 = b} = 1 / 2 := by
  have := isProbabilityMeasure_witCoin
  have heq : {p : WitTriple | p.2.1 = b} = Set.univ ×ˢ (({b} : Set Bool) ×ˢ Set.univ) := by
    ext ⟨_, _, _⟩; simp
  rw [heq, witTriple, Measure.prod_prod, witPair, Measure.prod_prod]
  have hu : witCoin Set.univ = 1 := measure_univ
  rw [hu, one_mul, mul_one]
  exact witCoin_singleton b

/-- Third coordinate probability `witTriple {p | p.2.2 = b} = 1 / 2`. -/
theorem witTriple_twoTwo_prob (b : Bool) :
    witTriple {p : WitTriple | p.2.2 = b} = 1 / 2 := by
  have := isProbabilityMeasure_witCoin
  have heq : {p : WitTriple | p.2.2 = b} = Set.univ ×ˢ (Set.univ ×ˢ ({b} : Set Bool)) := by
    ext ⟨_, _, _⟩; simp
  rw [heq, witTriple, Measure.prod_prod, witPair, Measure.prod_prod]
  have hu : witCoin Set.univ = 1 := measure_univ
  rw [hu, one_mul, one_mul]
  exact witCoin_singleton b

/-- Bochner integral of a function of a balanced `Bool`-valued coordinate of `ω k` under the
infinite product measure of `witTriple`. -/
theorem integral_witCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : ℕ) (coord : WitTriple → Bool) (f : Bool → E)
    (hT : witTriple {p | coord p = true} = 1 / 2)
    (hF : witTriple {p | coord p = false} = 1 / 2) :
    ∫ ω, f (coord (ω k)) ∂(Measure.infinitePi (fun _ : ℕ ↦ witTriple)) =
      (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have := isProbabilityMeasure_witTriple
  let μ : Measure (ℕ → WitTriple) := Measure.infinitePi (fun _ ↦ witTriple)
  let A : Set (ℕ → WitTriple) := {ω | coord (ω k) = true}
  have hA_m : MeasurableSet A :=
    ((measurable_of_countable coord).comp (measurable_pi_apply k)) (measurableSet_singleton true)
  have hAc_eq : Aᶜ = {ω | coord (ω k) = false} := by
    ext ω; cases coord (ω k) <;> simp [A]
  have hA_prob : μ.real A = 1 / 2 := by
    rw [measureReal_def,
      show A = (fun ω : ℕ → WitTriple ↦ ω k) ⁻¹' {p | coord p = true} from rfl,
      witTriple_eval_prob, hT]
    norm_num
  have hAc_prob : μ.real Aᶜ = 1 / 2 := by
    rw [measureReal_def, hAc_eq,
      show {ω : ℕ → WitTriple | coord (ω k) = false} =
        (fun ω : ℕ → WitTriple ↦ ω k) ⁻¹' {p | coord p = false} from rfl,
      witTriple_eval_prob, hF]
    norm_num
  have h_eq : (fun ω : ℕ → WitTriple ↦ f (coord (ω k))) =
      fun ω ↦ Set.indicator A (fun _ ↦ f true) ω + Set.indicator Aᶜ (fun _ ↦ f false) ω := by
    ext ω
    by_cases hω : ω ∈ A
    · have h1 : coord (ω k) = true := hω
      simp [A, h1]
    · have h1 : coord (ω k) = false := by cases h : coord (ω k) <;> simp_all [A]
      simp [A, h1]
  have hi1 : Integrable (Set.indicator A (fun _ ↦ f true)) μ :=
    (integrableOn_const (hs := measure_ne_top μ A)).integrable_indicator hA_m
  have hi2 : Integrable (Set.indicator Aᶜ (fun _ ↦ f false)) μ :=
    (integrableOn_const (hs := measure_ne_top μ Aᶜ)).integrable_indicator hA_m.compl
  rw [h_eq, integral_add hi1 hi2, integral_indicator hA_m, integral_indicator hA_m.compl,
    setIntegral_const, setIntegral_const, hA_prob, hAc_prob]

/-! ### 2. Pre- and Post-Measurement Filtrations and Independence -/

/-- Pre-measurement filtration on `ℕ → WitTriple`: at step `0` it is `⊥`, and at step `k + 1` it
is generated by coordinates `0, …, k`. -/
@[expose] def witPreFiltration :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → WitTriple)) where
  seq k := if k = 0 then ⊥ else Filtration.piLE (X := fun _ : ℕ ↦ WitTriple) (k - 1)
  mono' i j hij := by
    change (if i = 0 then ⊥ else _) ≤ (if j = 0 then ⊥ else _)
    split_ifs <;> first | exact le_rfl | exact bot_le | omega |
      exact (Filtration.piLE (X := fun _ : ℕ ↦ WitTriple)).mono (by omega)
  le' k := by
    change (if k = 0 then ⊥ else _) ≤ MeasurableSpace.pi
    split_ifs <;> [exact bot_le; exact (Filtration.piLE (X := fun _ : ℕ ↦ WitTriple)).le _]

/-- Evaluation formula for `witPreFiltration`. -/
theorem witPreFiltration_apply (k : ℕ) :
    witPreFiltration k =
      if k = 0 then ⊥ else Filtration.piLE (X := fun _ : ℕ ↦ WitTriple) (k - 1) := by
  rfl

/-- At step `0`, `witPreFiltration 0` equals `⊥`. -/
theorem witPreFiltration_zero : witPreFiltration 0 = ⊥ := by
  rfl

/-- At step `k + 1`, `witPreFiltration (k + 1)` equals `Filtration.piLE k`. -/
theorem witPreFiltration_succ (k : ℕ) :
    witPreFiltration (k + 1) = Filtration.piLE (X := fun _ : ℕ ↦ WitTriple) k := by
  rfl

/-- The pre-measurement σ-algebra at step `k` is contained in `Filtration.piLE k`. -/
theorem wit_pre_le_piLE (k : ℕ) :
    witPreFiltration k ≤ Filtration.piLE (X := fun _ : ℕ ↦ WitTriple) k := by
  rw [witPreFiltration_apply]
  cases k with
  | zero => exact bot_le
  | succ m => exact (Filtration.piLE (X := fun _ : ℕ ↦ WitTriple)).mono (Nat.le_succ m)

/-- Characterization of `Filtration.piLE m` on `ℕ → WitTriple` as the supremum of coordinate
comap σ-algebras for `j ≤ m`. -/
theorem wit_piLE_eq_iSup (m : ℕ) :
    (Filtration.piLE (X := fun _ : ℕ ↦ WitTriple) m) =
      ⨆ j ∈ Set.Iic m,
        MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ ω j) inferInstance := by
  change MeasurableSpace.pi.comap (Preorder.restrictLe m) = _
  have h1 : (MeasurableSpace.pi : MeasurableSpace (Set.Iic m → WitTriple)).comap
      (Preorder.restrictLe m) =
      ⨆ j : Set.Iic m,
        MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ ω j.1) inferInstance := by
    rw [← MeasurableSpace.comap_process_pi]; rfl
  rw [h1, iSup_subtype']

/-- Coordinate evaluation `ω ↦ ω k` is measurable with respect to `Filtration.piLE m` whenever
`k ≤ m`. -/
theorem wit_measurable_eval_piLE {k m : ℕ} (hkm : k ≤ m) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ WitTriple) m]
      (fun ω : ℕ → WitTriple ↦ ω k) := by
  rw [wit_piLE_eq_iSup]
  exact measurable_iff_comap_le.mpr
    (le_biSup (fun j ↦ MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ ω j) inferInstance) hkm)

/-- Step-`k` sample `ω k` is independent of the pre-measurement σ-algebra `witPreFiltration k`. -/
theorem wit_indep_eval_pre (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ ω k) inferInstance)
      (witPreFiltration k) (Measure.infinitePi (fun _ ↦ witTriple)) := by
  have := isProbabilityMeasure_witTriple
  rw [witPreFiltration_apply]
  cases k with
  | zero => exact indep_bot_right _
  | succ m =>
    have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ witTriple) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
    have hdisj : Disjoint ({m + 1} : Set ℕ) (Set.Iic m) := by
      simp only [Set.disjoint_singleton_left, Set.mem_Iic]; omega
    have hsup := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hind hdisj
    rwa [iSup_singleton, ← wit_piLE_eq_iSup] at hsup

/-- Post-measurement filtration on `ℕ → WitTriple`: extends `witPreFiltration k` by the step-`k`
disturbance coordinate `(ω k).1`. -/
@[expose] def witPostFiltration :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → WitTriple)) where
  seq k := witPreFiltration k ⊔
    MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ (ω k).1) inferInstance
  mono' i j hij := sup_le ((witPreFiltration.mono hij).trans le_sup_left) <| by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_sup_right
    · have hm : Measurable[witPreFiltration j] (fun ω : ℕ → WitTriple ↦ (ω i).1) := by
        rw [witPreFiltration_apply, ite_eq_right_iff.mpr fun h ↦ by omega]
        exact (measurable_of_countable (fun p : WitTriple ↦ p.1)).comp
          (wit_measurable_eval_piLE (by omega))
      exact (measurable_iff_comap_le.mp hm).trans le_sup_left
  le' k := sup_le (witPreFiltration.le k) (measurable_iff_comap_le.mp
    ((measurable_of_countable (fun p : WitTriple ↦ p.1)).comp (measurable_pi_apply k)))

/-- Evaluation formula for `witPostFiltration`. -/
theorem witPostFiltration_apply (k : ℕ) :
    witPostFiltration k =
      witPreFiltration k ⊔
        MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ (ω k).1) inferInstance := by
  rfl

/-- `witPreFiltration k` is contained in `witPostFiltration k`. -/
theorem witPreFiltration_le_witPostFiltration (k : ℕ) :
    witPreFiltration k ≤ witPostFiltration k := by
  rw [witPostFiltration_apply]
  exact le_sup_left

/-- The sensitivity estimator coordinate `(ω k).2.1` is independent of `witPostFiltration k`. -/
theorem wit_indep_twoOne_post (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ (ω k).2.1) inferInstance)
      (witPostFiltration k) (Measure.infinitePi (fun _ ↦ witTriple)) := by
  have := isProbabilityMeasure_witCoin
  have := isProbabilityMeasure_witPair
  have := isProbabilityMeasure_witTriple
  let μ : Measure (ℕ → WitTriple) := Measure.infinitePi (fun _ ↦ witTriple)
  let mk : MeasurableSpace (ℕ → WitTriple) := MeasurableSpace.comap (fun ω ↦ ω k) inferInstance
  let mA : MeasurableSpace (ℕ → WitTriple) :=
    MeasurableSpace.comap (fun ω ↦ (ω k).1) inferInstance
  let mC : MeasurableSpace (ℕ → WitTriple) :=
    MeasurableSpace.comap (fun ω ↦ (ω k).2.1) inferInstance
  let P : Set (Set (ℕ → WitTriple)) :=
    {t | ∃ S A, MeasurableSet[witPreFiltration k] S ∧ MeasurableSet[mA] A ∧ t = S ∩ A}
  have hmA_le : mA ≤ mk := measurable_iff_comap_le.mp
    ((measurable_of_countable (fun p : WitTriple ↦ p.1)).comp
      (measurable_iff_comap_le.mpr le_rfl))
  have hmC_le : mC ≤ mk := measurable_iff_comap_le.mp
    ((measurable_of_countable (fun p : WitTriple ↦ p.2.1)).comp
      (measurable_iff_comap_le.mpr le_rfl))
  have hpi : IsPiSystem P := by
    rintro _ ⟨S₁, A₁, hS₁, hA₁, rfl⟩ _ ⟨S₂, A₂, hS₂, hA₂, rfl⟩ _
    exact ⟨S₁ ∩ S₂, A₁ ∩ A₂, hS₁.inter hS₂, hA₁.inter hA₂,
      by ext ω; simp [and_left_comm, and_assoc]⟩
  have hgen : witPostFiltration k = MeasurableSpace.generateFrom P := by
    rw [witPostFiltration_apply]
    refine le_antisymm (sup_le (fun S hS ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨S, Set.univ, hS, .univ, (Set.inter_univ S).symm⟩)
      (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, A, .univ, hA, (Set.univ_inter A).symm⟩))
      (MeasurableSpace.generateFrom_le ?_)
    rintro _ ⟨S, A, hS, hA, rfl⟩
    exact ((@le_sup_left (MeasurableSpace (ℕ → WitTriple)) _ _ _) S hS).inter
      ((@le_sup_right (MeasurableSpace (ℕ → WitTriple)) _ _ _) A hA)
  have hac_indep : Indep mA mC μ := by
    rw [Indep_iff]; rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
    have hmap : ∀ (s : Set WitTriple), MeasurableSet s →
        μ ((fun ω : ℕ → WitTriple ↦ ω k) ⁻¹' s) = witTriple s := fun s hs ↦ by
      rw [← Measure.map_apply (measurable_pi_apply k) hs,
        Measure.infinitePi_map_eval (fun _ ↦ witTriple) k]
    have hm12 : MeasurableSet (s₁ ×ˢ (s₂ ×ˢ (Set.univ : Set Bool))) :=
      hs₁.prod (hs₂.prod MeasurableSet.univ)
    have hm1 : MeasurableSet (s₁ ×ˢ ((Set.univ : Set Bool) ×ˢ (Set.univ : Set Bool))) :=
      hs₁.prod (MeasurableSet.univ.prod MeasurableSet.univ)
    have hm2 : MeasurableSet ((Set.univ : Set Bool) ×ˢ (s₂ ×ˢ (Set.univ : Set Bool))) :=
      MeasurableSet.univ.prod (hs₂.prod MeasurableSet.univ)
    have hs12 : (fun ω : ℕ → WitTriple ↦ (ω k).1) ⁻¹' s₁ ∩
        (fun ω : ℕ → WitTriple ↦ (ω k).2.1) ⁻¹' s₂ =
        (fun ω ↦ ω k) ⁻¹' (s₁ ×ˢ (s₂ ×ˢ (Set.univ : Set Bool))) := by
      ext ω; simp
    have hs1 : (fun ω : ℕ → WitTriple ↦ (ω k).1) ⁻¹' s₁ =
        (fun ω ↦ ω k) ⁻¹' (s₁ ×ˢ ((Set.univ : Set Bool) ×ˢ (Set.univ : Set Bool))) := by
      ext ω; simp
    have hs2 : (fun ω : ℕ → WitTriple ↦ (ω k).2.1) ⁻¹' s₂ =
        (fun ω ↦ ω k) ⁻¹' ((Set.univ : Set Bool) ×ˢ (s₂ ×ˢ (Set.univ : Set Bool))) := by
      ext ω; simp
    have hu : witCoin Set.univ = 1 := measure_univ
    have hw12 : witTriple (s₁ ×ˢ (s₂ ×ˢ (Set.univ : Set Bool))) = witCoin s₁ * witCoin s₂ := by
      rw [witTriple, Measure.prod_prod, witPair, Measure.prod_prod, hu, mul_one]
    have hw1 :
        witTriple (s₁ ×ˢ ((Set.univ : Set Bool) ×ˢ (Set.univ : Set Bool))) = witCoin s₁ := by
      rw [witTriple, Measure.prod_prod, witPair, Measure.prod_prod, hu, mul_one, mul_one]
    have hw2 :
        witTriple ((Set.univ : Set Bool) ×ˢ (s₂ ×ˢ (Set.univ : Set Bool))) = witCoin s₂ := by
      rw [witTriple, Measure.prod_prod, witPair, Measure.prod_prod, hu, one_mul, mul_one]
    rw [hs12, hs1, hs2, hmap _ hm12, hmap _ hm1, hmap _ hm2, hw12, hw1, hw2]
  have hind_sets : IndepSets {C | MeasurableSet[mC] C} P μ := by
    rw [IndepSets_iff]; rintro C _ hC ⟨S, A, hS, hA, rfl⟩
    have hAC_mk : MeasurableSet[mk] (A ∩ C) := (hmA_le _ hA).inter (hmC_le _ hC)
    have h1 : μ (C ∩ (S ∩ A)) = μ S * μ (A ∩ C) := by
      rw [show C ∩ (S ∩ A) = (A ∩ C) ∩ S by ext ω; simp [and_comm, and_left_comm],
        (Indep_iff _ _ μ).mp (wit_indep_eval_pre k) (A ∩ C) S hAC_mk hS, mul_comm]
    have h2 : μ (A ∩ C) = μ A * μ C := (Indep_iff _ _ μ).mp hac_indep A C hA hC
    have h3 : μ (S ∩ A) = μ S * μ A := by
      rw [Set.inter_comm, (Indep_iff _ _ μ).mp (wit_indep_eval_pre k) A S (hmA_le _ hA) hS,
        mul_comm]
    rw [h1, h2, h3]; ring
  exact IndepSets.indep
    (measurable_iff_comap_le.mp
      ((measurable_of_countable (fun p : WitTriple ↦ p.2.1)).comp (measurable_pi_apply k)))
    (witPostFiltration.le k)
    (@MeasurableSpace.isPiSystem_measurableSet (ℕ → WitTriple) mC)
    hpi (@MeasurableSpace.generateFrom_measurableSet (ℕ → WitTriple) mC).symm hgen hind_sets

/-- The null-space excitation sign `(ω k).2.2` is independent of `witPreFiltration k` joined
with `((ω k).1, (ω k).2.1)`. -/
theorem wit_indep_twoTwo_post_twoOne (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ (ω k).2.2) inferInstance)
      (witPreFiltration k ⊔
        MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ ((ω k).1, (ω k).2.1)) inferInstance)
      (Measure.infinitePi (fun _ ↦ witTriple)) := by
  have := isProbabilityMeasure_witCoin
  have := isProbabilityMeasure_witPair
  have := isProbabilityMeasure_witTriple
  let μ : Measure (ℕ → WitTriple) := Measure.infinitePi (fun _ ↦ witTriple)
  let mk : MeasurableSpace (ℕ → WitTriple) := MeasurableSpace.comap (fun ω ↦ ω k) inferInstance
  let mAC : MeasurableSpace (ℕ → WitTriple) :=
    MeasurableSpace.comap (fun ω ↦ ((ω k).1, (ω k).2.1)) inferInstance
  let mD : MeasurableSpace (ℕ → WitTriple) :=
    MeasurableSpace.comap (fun ω ↦ (ω k).2.2) inferInstance
  let P : Set (Set (ℕ → WitTriple)) :=
    {t | ∃ S AC, MeasurableSet[witPreFiltration k] S ∧ MeasurableSet[mAC] AC ∧ t = S ∩ AC}
  have hmAC_le : mAC ≤ mk := measurable_iff_comap_le.mp
    ((measurable_of_countable (fun p : WitTriple ↦ (p.1, p.2.1))).comp
      (measurable_iff_comap_le.mpr le_rfl))
  have hmD_le : mD ≤ mk := measurable_iff_comap_le.mp
    ((measurable_of_countable (fun p : WitTriple ↦ p.2.2)).comp
      (measurable_iff_comap_le.mpr le_rfl))
  have hpi : IsPiSystem P := by
    rintro _ ⟨S₁, AC₁, hS₁, hAC₁, rfl⟩ _ ⟨S₂, AC₂, hS₂, hAC₂, rfl⟩ _
    exact ⟨S₁ ∩ S₂, AC₁ ∩ AC₂, hS₁.inter hS₂, hAC₁.inter hAC₂,
      by ext ω; simp [and_left_comm, and_assoc]⟩
  have hgen : witPreFiltration k ⊔ mAC = MeasurableSpace.generateFrom P := by
    refine le_antisymm (sup_le (fun S hS ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨S, Set.univ, hS, .univ, (Set.inter_univ S).symm⟩)
      (fun AC hAC ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, AC, .univ, hAC, (Set.univ_inter AC).symm⟩))
      (MeasurableSpace.generateFrom_le ?_)
    rintro _ ⟨S, AC, hS, hA, rfl⟩
    exact ((@le_sup_left (MeasurableSpace (ℕ → WitTriple)) _ _ _) S hS).inter
      ((@le_sup_right (MeasurableSpace (ℕ → WitTriple)) _ _ _) AC hA)
  have hacd_indep : Indep mAC mD μ := by
    rw [Indep_iff]; rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
    have hmap : ∀ (s : Set WitTriple), MeasurableSet s →
        μ ((fun ω : ℕ → WitTriple ↦ ω k) ⁻¹' s) = witTriple s := fun s hs ↦ by
      rw [← Measure.map_apply (measurable_pi_apply k) hs,
        Measure.infinitePi_map_eval (fun _ ↦ witTriple) k]
    let t12 : Set WitTriple := {p | (p.1, p.2.1) ∈ s₁ ∧ p.2.2 ∈ s₂}
    let t1 : Set WitTriple := {p | (p.1, p.2.1) ∈ s₁}
    let t2 : Set WitTriple := {p | p.2.2 ∈ s₂}
    have hs12 : (fun ω : ℕ → WitTriple ↦ ((ω k).1, (ω k).2.1)) ⁻¹' s₁ ∩
        (fun ω : ℕ → WitTriple ↦ (ω k).2.2) ⁻¹' s₂ = (fun ω ↦ ω k) ⁻¹' t12 := rfl
    have hs1' : (fun ω : ℕ → WitTriple ↦ ((ω k).1, (ω k).2.1)) ⁻¹' s₁ =
        (fun ω ↦ ω k) ⁻¹' t1 := rfl
    have hs2' : (fun ω : ℕ → WitTriple ↦ (ω k).2.2) ⁻¹' s₂ =
        (fun ω ↦ ω k) ⁻¹' t2 := rfl
    rw [hs12, hs1', hs2', hmap _ .of_discrete, hmap _ .of_discrete, hmap _ .of_discrete]
    have hpair_prod : ∀ b₁ : Bool,
        witPair {q : Bool × Bool | (b₁, q.1) ∈ s₁ ∧ q.2 ∈ s₂} =
          witCoin {b : Bool | (b₁, b) ∈ s₁} * witCoin s₂ := fun b₁ ↦ by
      rw [show {q : Bool × Bool | (b₁, q.1) ∈ s₁ ∧ q.2 ∈ s₂} =
          {b : Bool | (b₁, b) ∈ s₁} ×ˢ s₂ by ext ⟨_, _⟩; simp,
        witPair, Measure.prod_prod]
    have hpair1 : ∀ b₁ : Bool,
        witPair {q : Bool × Bool | (b₁, q.1) ∈ s₁} =
          witCoin {b : Bool | (b₁, b) ∈ s₁} := fun b₁ ↦ by
      rw [show {q : Bool × Bool | (b₁, q.1) ∈ s₁} =
          {b : Bool | (b₁, b) ∈ s₁} ×ˢ Set.univ by ext ⟨_, _⟩; simp,
        witPair, Measure.prod_prod, measure_univ, mul_one]
    have ht2 : witTriple t2 = witCoin s₂ := by
      have ht2_eq : t2 = Set.univ ×ˢ (Set.univ ×ˢ s₂) := by ext ⟨_, _, _⟩; simp [t2]
      rw [ht2_eq, witTriple, Measure.prod_prod, witPair, Measure.prod_prod,
        measure_univ, one_mul, one_mul]
    have h12 : witTriple t12 =
        ∫⁻ b₁, witPair {q : Bool × Bool | (b₁, q.1) ∈ s₁ ∧ q.2 ∈ s₂} ∂witCoin := by
      rw [witTriple, Measure.prod_apply .of_discrete]; rfl
    have h1 : witTriple t1 =
        ∫⁻ b₁, witPair {q : Bool × Bool | (b₁, q.1) ∈ s₁} ∂witCoin := by
      rw [witTriple, Measure.prod_apply .of_discrete]; rfl
    rw [h12, h1, ht2]
    simp_rw [hpair_prod, hpair1]
    exact lintegral_mul_const _ (Measurable.of_discrete)
  have hind_sets : IndepSets {D | MeasurableSet[mD] D} P μ := by
    rw [IndepSets_iff]; rintro D _ hD ⟨S, AC, hS, hAC, rfl⟩
    have hACD_mk : MeasurableSet[mk] (AC ∩ D) := (hmAC_le _ hAC).inter (hmD_le _ hD)
    have h1 : μ (D ∩ (S ∩ AC)) = μ S * μ (AC ∩ D) := by
      rw [show D ∩ (S ∩ AC) = (AC ∩ D) ∩ S by ext ω; simp [and_comm, and_left_comm],
        (Indep_iff _ _ μ).mp (wit_indep_eval_pre k) (AC ∩ D) S hACD_mk hS, mul_comm]
    have h2 : μ (AC ∩ D) = μ AC * μ D := (Indep_iff _ _ μ).mp hacd_indep AC D hAC hD
    have h3 : μ (S ∩ AC) = μ S * μ AC := by
      rw [Set.inter_comm, (Indep_iff _ _ μ).mp (wit_indep_eval_pre k) AC S (hmAC_le _ hAC) hS,
        mul_comm]
    rw [h1, h2, h3]; ring
  exact IndepSets.indep
    (measurable_iff_comap_le.mp
      ((measurable_of_countable (fun p : WitTriple ↦ p.2.2)).comp (measurable_pi_apply k)))
    (sup_le (witPreFiltration.le k) (measurable_iff_comap_le.mp
      ((measurable_of_countable (fun p : WitTriple ↦ (p.1, p.2.1))).comp
        (measurable_pi_apply k))))
    (@MeasurableSpace.isPiSystem_measurableSet (ℕ → WitTriple) mD)
    hpi (@MeasurableSpace.generateFrom_measurableSet (ℕ → WitTriple) mD).symm hgen hind_sets

end Papers.arxiv_2303_08164

end
