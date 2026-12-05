module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Virgo, "Unifilar Machines and the
   Adjoint Structure of Bayesian Filtering", arXiv:2305.02826 (v2),
   https://arxiv.org/abs/2305.02826, DOI: https://doi.org/10.4204/EPTCS.397.18. Original paper
   copyright (c) 2023 Nathaniel Virgo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.BinaryPolya
public import Papers.arxiv_2305_02826.DeFinettiObstruction
public import Papers.arxiv_2305_02826.SequenceFiltering

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Exchangeable Generators, Empirical-Frequency Readout, and Multi-Step Runs

Formalization of the full subcategory `ExchangeableGenerator C O` of exchangeable stochastic
generators, the measurable shift-invariant empirical-frequency map `empFreqBool`, and the
`n`-step joint emission-transition morphisms `generatorRun` and adjacent coordinate swaps
`tensorPowAdjSwap` for `act2023.tex` (Section 2.1,
lines 2195–2212) of Nathaniel Virgo, *Unifilar Machines and the Adjoint Structure of Bayesian
Filtering* (`arXiv:2305.02826v2`), under standard Lean axioms.

## Main declarations

* `ExchangeableGenerator`, `forgetExchangeableGenerator`, `sampGeneratorExchStochBool`,
  `sampGeneratorExchBorelBool`: full subcategory of exchangeable generators and its nonparametric
  Bernoulli sampling objects.
* `empFreqReal`, `empFreqBool`, `empFreqBool_shift`, `empFreqBool_ae_eq_infinitePi`,
  `map_empFreqBool_deFinettiBarycenter`: measurable shift-invariant empirical-frequency map on
  binary sequences recovering any de Finetti mixing measure.
* `generatorRun`, `tensorPowAdjSwap`, `marginalFst_generatorRun_comp_tensorPowAdjSwap`: `n`-step
  generator runs and invariance of their output marginals under adjacent transpositions.
-/

public section

universe v u

namespace Papers.arxiv_2305_02826

open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory PaperLib.ProbabilityTheory
  BraidedCategory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### 1. The full subcategory of exchangeable generators -/

section ExchangeableCategory

/-- Full subcategory of `Generator C O` consisting of exchangeable generators. -/
@[ext]
structure ExchangeableGenerator (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] (O : C) where
  /-- The underlying stochastic generator. -/
  toGenerator : Generator C O
  /-- Witness that the two-step emission-transition morphism is swap-invariant. -/
  exchangeable : IsExchangeableGenerator toGenerator

namespace ExchangeableGenerator

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- Underlying state space of an exchangeable generator. -/
abbrev state {O : C} (M : ExchangeableGenerator C O) : C := M.toGenerator.state

/-- Underlying step morphism of an exchangeable generator. -/
abbrev step {O : C} (M : ExchangeableGenerator C O) : 𝟙_ C ⊗ M.state ⟶ O ⊗ M.state :=
  M.toGenerator.step

/-- Underlying readout morphism of an exchangeable generator. -/
abbrev readout {O : C} (M : ExchangeableGenerator C O) : M.state ⟶ O := M.toGenerator.readout

/-- Category structure on `ExchangeableGenerator C O` inherited from `Generator C O`. -/
instance instCategory (O : C) : Category.{v} (ExchangeableGenerator C O) where
  Hom M N := M.toGenerator ⟶ N.toGenerator
  id M := 𝟙 M.toGenerator
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- Extensionality for morphisms of exchangeable generators. -/
@[ext]
theorem hom_ext {O : C} {M N : ExchangeableGenerator C O} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  CombMachine.hom_ext h

/-- Underlying state morphism of the identity on `M : ExchangeableGenerator C O`. -/
@[simp]
theorem id_hom {O : C} (M : ExchangeableGenerator C O) :
    (𝟙 M : M ⟶ M).hom = 𝟙 M.toGenerator.state := rfl

/-- Underlying state morphism of a composite in `ExchangeableGenerator C O`. -/
@[simp]
theorem comp_hom {O : C} {M N K : ExchangeableGenerator C O} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

end ExchangeableGenerator

/-- Full and faithful forgetful functor from `ExchangeableGenerator C O` to `Generator C O`. -/
@[expose, simps]
def forgetExchangeableGenerator (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] (O : C) :
    ExchangeableGenerator C O ⥤ Generator C O where
  obj M := M.toGenerator
  map f := f

/-- `forgetExchangeableGenerator C O` is full. -/
instance instFullForgetExchangeableGenerator (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] (O : C) :
    (forgetExchangeableGenerator C O).Full where
  map_surjective f := ⟨f, rfl⟩

/-- `forgetExchangeableGenerator C O` is faithful. -/
instance instFaithfulForgetExchangeableGenerator (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] (O : C) :
    (forgetExchangeableGenerator C O).Faithful where
  map_injective h := h

/-- The nonparametric Bernoulli sampling generator in
`ExchangeableGenerator Stoch.{0} boolStoch`. -/
noncomputable abbrev sampGeneratorExchStochBool :
    ExchangeableGenerator Stoch.{0} boolStoch :=
  ⟨sampGeneratorStochBool, isExchangeable_sampGeneratorStochBool⟩

/-- The nonparametric Bernoulli sampling generator in
`ExchangeableGenerator BorelStoch.{0} (BorelStoch.of Bool)`. -/
noncomputable abbrev sampGeneratorExchBorelBool :
    ExchangeableGenerator BorelStoch.{0} (BorelStoch.of Bool) :=
  ⟨sampGenerator (BorelStoch.of Bool), isExchangeable_sampGenerator (BorelStoch.of Bool)⟩

end ExchangeableCategory

/-! ### 2. Measurable shift-invariant empirical-frequency readout -/

section EmpiricalFrequency

open scoped Function

private lemma boolIndicator_nonneg (k : ℕ) (ω : ℕ → Bool) : 0 ≤ boolIndicator k ω := by
  rw [boolIndicator_apply]
  split_ifs <;> norm_num

private lemma boolIndicator_le_one (k : ℕ) (ω : ℕ → Bool) : boolIndicator k ω ≤ 1 := by
  rw [boolIndicator_apply]
  split_ifs <;> norm_num

private noncomputable def empAvgReal (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), boolIndicator k ω) / (n + 1 : ℝ)

private lemma empAvgReal_nonneg (n : ℕ) (ω : ℕ → Bool) : 0 ≤ empAvgReal n ω :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ boolIndicator_nonneg k ω) (by positivity)

private lemma empAvgReal_le_one (n : ℕ) (ω : ℕ → Bool) : empAvgReal n ω ≤ 1 := by
  rw [empAvgReal, div_le_one (by positivity)]
  have hsum : (∑ k ∈ Finset.range (n + 1), boolIndicator k ω) ≤
      ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
    Finset.sum_le_sum fun k _ ↦ boolIndicator_le_one k ω
  simpa using hsum

private lemma measurable_empAvgReal (n : ℕ) : Measurable (empAvgReal n) :=
  (Finset.measurable_sum _ fun k _ ↦ measurable_boolIndicator k).div_const _

/-- Asymptotic upper empirical frequency `limsup_n (1 / (n + 1)) ∑_{k ≤ n} 1_{ω_k = true}`
of a binary sequence `ω : ℕ → Bool`. -/
noncomputable def empFreqReal (ω : ℕ → Bool) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ empAvgReal n ω) Filter.atTop

@[fun_prop]
private lemma measurable_empFreqReal : Measurable empFreqReal :=
  Measurable.limsup measurable_empAvgReal

private lemma isBoundedUnder_empAvgReal (ω : ℕ → Bool) :
    Filter.atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦ empAvgReal n ω) :=
  ⟨1, Filter.eventually_atTop.2 ⟨0, fun n _ ↦ empAvgReal_le_one n ω⟩⟩

private lemma isCoboundedUnder_empAvgReal (ω : ℕ → Bool) :
    Filter.atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ empAvgReal n ω) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.eventually_atTop.2 ⟨0, fun n _ ↦ empAvgReal_nonneg n ω⟩)

private lemma abs_empAvgReal_shift_sub_le (n : ℕ) (ω : ℕ → Bool) :
    |empAvgReal n (fun k ↦ ω (k + 1)) - empAvgReal n ω| ≤ 1 / (n + 1 : ℝ) := by
  let ω' : ℕ → Bool := fun k ↦ ω (k + 1)
  have h1 : ∑ k ∈ Finset.range (n + 2), boolIndicator k ω =
      boolIndicator 0 ω + ∑ k ∈ Finset.range (n + 1), boolIndicator k ω' := by
    rw [Finset.sum_range_succ']
    simp [add_comm, ω', boolIndicator_apply]
  have h2 : ∑ k ∈ Finset.range (n + 2), boolIndicator k ω =
      (∑ k ∈ Finset.range (n + 1), boolIndicator k ω) + boolIndicator (n + 1) ω :=
    Finset.sum_range_succ _ (n + 1)
  have hdiff : (∑ k ∈ Finset.range (n + 1), boolIndicator k ω') -
      (∑ k ∈ Finset.range (n + 1), boolIndicator k ω) =
      boolIndicator (n + 1) ω - boolIndicator 0 ω := by
    linarith
  have heq : empAvgReal n ω' - empAvgReal n ω =
      (boolIndicator (n + 1) ω - boolIndicator 0 ω) / (n + 1 : ℝ) := by
    simp only [empAvgReal, ← sub_div, hdiff]
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [abs_le]
  constructor
  · linarith [boolIndicator_nonneg (n + 1) ω, boolIndicator_le_one 0 ω]
  · linarith [boolIndicator_le_one (n + 1) ω, boolIndicator_nonneg 0 ω]

private lemma limsup_le_of_abs_sub_le (f g : ℕ → ℝ)
    (hf_c : Filter.atTop.IsCoboundedUnder (· ≤ ·) f)
    (hg_b : Filter.atTop.IsBoundedUnder (· ≤ ·) g)
    (hg_c : Filter.atTop.IsCoboundedUnder (· ≤ ·) g)
    (hd : ∀ n : ℕ, |f n - g n| ≤ 1 / (n + 1 : ℝ)) :
    Filter.limsup f Filter.atTop ≤ Filter.limsup g Filter.atTop := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hgv : ∀ᶠ n in Filter.atTop, g n < Filter.limsup g Filter.atTop + δ / 2 :=
    (Filter.limsup_le_iff hg_c hg_b).mp le_rfl (Filter.limsup g Filter.atTop + δ / 2)
      (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < δ / 2)
  refine Filter.limsup_le_of_le (hf := hf_c) ?_
  filter_upwards [hgv, Filter.eventually_ge_atTop N] with n hn1 hn2
  have h1 : f n - g n ≤ 1 / (n + 1 : ℝ) := (abs_le.mp (hd n)).2
  have h2 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn2 1)
  linarith [hn1.le]

private lemma empFreqReal_shift (ω : ℕ → Bool) :
    empFreqReal (fun k ↦ ω (k + 1)) = empFreqReal ω := by
  let ω' : ℕ → Bool := fun k ↦ ω (k + 1)
  refine le_antisymm
    (limsup_le_of_abs_sub_le _ _ (isCoboundedUnder_empAvgReal ω')
      (isBoundedUnder_empAvgReal ω) (isCoboundedUnder_empAvgReal ω)
      fun n ↦ abs_empAvgReal_shift_sub_le n ω)
    (limsup_le_of_abs_sub_le _ _ (isCoboundedUnder_empAvgReal ω)
      (isBoundedUnder_empAvgReal ω') (isCoboundedUnder_empAvgReal ω')
      fun n ↦ by rw [abs_sub_comm]; exact abs_empAvgReal_shift_sub_le n ω)

/-- Measurable, shift-invariant empirical-frequency map `(ℕ → Bool) → ProbabilityMeasure Bool`
sending `ω` to the Bernoulli distribution with bias `limsup_n (1/n) ∑_{k < n} ω_k`. -/
@[expose] noncomputable def empFreqBool (ω : ℕ → Bool) : ProbabilityMeasure Bool :=
  TauCeti.Probability.coinKernel (Set.projIcc 0 1 zero_le_one (empFreqReal ω))

/-- Definitional formula for `empFreqBool`. -/
theorem empFreqBool_def (ω : ℕ → Bool) :
    empFreqBool ω =
      TauCeti.Probability.coinKernel (Set.projIcc 0 1 zero_le_one (empFreqReal ω)) := rfl

/-- `empFreqBool` is measurable with respect to the Giry σ-algebra on `ProbabilityMeasure Bool`. -/
@[fun_prop]
theorem measurable_empFreqBool : Measurable empFreqBool :=
  TauCeti.Probability.measurable_coinKernel.comp
    (continuous_projIcc.measurable.comp measurable_empFreqReal)

/-- `empFreqBool` is strictly invariant under the one-sided shift on `ℕ → Bool`. -/
theorem empFreqBool_shift (ω : ℕ → Bool) :
    empFreqBool (fun k ↦ ω (k + 1)) = empFreqBool ω := by
  simp only [empFreqBool, empFreqReal_shift]

/-- Under an i.i.d. Bernoulli path law `q^{⊗ℕ}`, `empFreqBool` equals `q` almost surely by the
strong law of large numbers. -/
theorem empFreqBool_ae_eq_infinitePi (q : ProbabilityMeasure Bool) :
    empFreqBool =ᵐ[Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)] fun _ ↦ q := by
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)
  let Y : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ boolIndicator k ω
  have hY_meas : ∀ k, Measurable (Y k) := measurable_boolIndicator
  have hint : Integrable (Y 0) μ := by
    refine Integrable.of_bound (hY_meas 0).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [boolIndicator_nonneg 0 ω], boolIndicator_le_one 0 ω⟩
  have hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Y) := by
    let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hφ : Measurable φ := measurable_of_countable φ
    exact fun i j hij ↦ (iIndepFun_infinitePi (X := fun _ : ℕ ↦ φ) fun _ ↦ hφ).indepFun hij
  have hident : ∀ k, IdentDistrib (Y k) (Y 0) μ μ := fun k ↦ by
    let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hφ : Measurable φ := measurable_of_countable φ
    refine ⟨(hY_meas k).aemeasurable, (hY_meas 0).aemeasurable, ?_⟩
    have hcomp : ∀ j, Y j = φ ∘ (fun ω : ℕ → Bool ↦ ω j) := fun j ↦ rfl
    rw [hcomp k, hcomp 0, ← Measure.map_map hφ (measurable_pi_apply k),
      ← Measure.map_map hφ (measurable_pi_apply 0),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ (q : Measure Bool)) k,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ (q : Measure Bool)) 0]
  have hexp : μ[Y 0] = (evalTrueUnit q : ℝ) := by
    let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hφ : Measurable φ := measurable_of_countable φ
    change ∫ ω : ℕ → Bool, φ ((fun ω : ℕ → Bool ↦ ω 0) ω) ∂μ = (evalTrueUnit q : ℝ)
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hφ.aestronglyMeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ (q : Measure Bool)) 0]
    have hind : φ = ({true} : Set Bool).indicator (1 : Bool → ℝ) := by
      ext b; cases b <;> simp [φ]
    rw [hind, integral_indicator_one (measurableSet_singleton true), coe_evalTrueUnit,
      measureReal_def]
  have hslln := ProbabilityTheory.strong_law_ae_real Y hint hindep hident
  rw [hexp] at hslln
  filter_upwards [hslln] with ω hω
  have hshift : Filter.Tendsto (fun n : ℕ ↦ empAvgReal n ω) Filter.atTop
      (𝓝 (evalTrueUnit q : ℝ)) := by
    have h1 := hω.comp (Filter.tendsto_add_atTop_nat 1)
    refine h1.congr' (.of_forall fun n ↦ ?_)
    simp [empAvgReal, Y, div_eq_inv_mul]
  have hlim : empFreqReal ω = (evalTrueUnit q : ℝ) := hshift.limsup_eq
  have hproj : Set.projIcc 0 1 zero_le_one (empFreqReal ω) = evalTrueUnit q := by
    ext
    rw [hlim, Set.projIcc_of_mem zero_le_one (evalTrueUnit q).2]
  rw [empFreqBool_def, hproj, coinKernel_evalTrueUnit]

/-- Pushing the de Finetti barycenter of any mixing law
`π : ProbabilityMeasure (ProbabilityMeasure Bool)` forward along `empFreqBool` recovers `π`. -/
theorem map_empFreqBool_deFinettiBarycenter
    (π : ProbabilityMeasure (ProbabilityMeasure Bool)) :
    (Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure Bool))).map empFreqBool =
      (π : Measure (ProbabilityMeasure Bool)) := by
  rw [Measure.deFinettiBarycenter_def,
    Measure.map_bind TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable
      measurable_empFreqBool.aemeasurable]
  have hconst : ∀ q : ProbabilityMeasure Bool,
      (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)).map empFreqBool = Measure.dirac q :=
    fun q ↦ by
      rw [Measure.map_congr (empFreqBool_ae_eq_infinitePi q), Measure.map_const, measure_univ,
        one_smul]
  simp_rw [hconst, Measure.bind_dirac]

end EmpiricalFrequency

/-! ### 3. Multi-step generator runs and adjacent coordinate transpositions -/

section MultiStep

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- `n`-step joint emission-transition morphism
`generatorRun M n : M.state ⟶ TauCeti.tensorPow O n ⊗ M.state` of `M : Generator C O`. -/
@[expose] def generatorRun {O : C} (M : Generator C O) :
    ∀ n : ℕ, M.state ⟶ TauCeti.tensorPow O n ⊗ M.state
  | 0 => (λ_ M.state).inv
  | n + 1 =>
      generatorStep M ≫ (O ◁ generatorRun M n) ≫
        (α_ O (TauCeti.tensorPow O n) M.state).inv

/-- Definitional formula for `generatorRun M 0`. -/
@[simp]
theorem generatorRun_zero {O : C} (M : Generator C O) :
    generatorRun M 0 = (λ_ M.state).inv := rfl

/-- Definitional recurrence for `generatorRun M (n + 1)`. -/
@[simp]
theorem generatorRun_succ {O : C} (M : Generator C O) (n : ℕ) :
    generatorRun M (n + 1) =
      generatorStep M ≫ (O ◁ generatorRun M n) ≫
        (α_ O (TauCeti.tensorPow O n) M.state).inv := rfl

private lemma marginalFst_generatorRun_zero {O : C} (M : Generator C O) :
    marginalFst (generatorRun M 0) = ε[M.state] := by
  rw [generatorRun_zero, marginalFst_def]
  change (λ_ M.state).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ ε[M.state]) ≫ (ρ_ (𝟙_ C)).hom = ε[M.state]
  rw [id_tensorHom, ← unitors_equal, leftUnitor_naturality, Iso.inv_hom_id_assoc]

private lemma marginalFst_generatorRun_succ {O : C} (M : Generator C O) (n : ℕ) :
    marginalFst (generatorRun M (n + 1)) =
      generatorStep M ≫ (𝟙 O ⊗ₘ marginalFst (generatorRun M n)) := by
  rw [generatorRun_succ, marginalFst_def, Category.assoc, Category.assoc]
  have hassoc :
      (α_ O (TauCeti.tensorPow O n) M.state).inv ≫
          (𝟙 (O ⊗ TauCeti.tensorPow O n) ⊗ₘ ε[M.state]) ≫
          (ρ_ (O ⊗ TauCeti.tensorPow O n)).hom =
        𝟙 O ⊗ₘ ((𝟙 (TauCeti.tensorPow O n) ⊗ₘ ε[M.state]) ≫
          (ρ_ (TauCeti.tensorPow O n)).hom) := by
    rw [id_tensorHom, id_tensorHom, whiskerLeft_comp, ← Category.assoc]
    slice_lhs 1 2 => rw [← associator_inv_naturality_right]
    slice_lhs 2 3 =>
      rw [show (α_ O (TauCeti.tensorPow O n) (𝟙_ C)).inv ≫
          (ρ_ (O ⊗ TauCeti.tensorPow O n)).hom =
        O ◁ (ρ_ (TauCeti.tensorPow O n)).hom by monoidal_coherence]
    rw [id_tensorHom]
  rw [← Category.assoc, hassoc, ← id_tensorHom O (generatorRun M n),
    Category.assoc (generatorStep M), tensorHom_comp_tensorHom, Category.id_comp,
    ← marginalFst_def]

private lemma generatorRun_add_two {O : C} (M : Generator C O) (m : ℕ) :
    generatorRun M (m + 2) =
      generatorTwoStep M ≫ ((O ⊗ O) ◁ generatorRun M m) ≫
        (α_ (O ⊗ O) (TauCeti.tensorPow O m) M.state).inv ≫
        ((α_ O O (TauCeti.tensorPow O m)).hom ▷ M.state) := by
  rw [generatorRun_succ, generatorRun_succ, generatorTwoStep_def]
  simp only [Category.assoc]
  rw [id_tensorHom O (generatorStep M),
    ← associator_inv_naturality_right_assoc O O (generatorRun M m)]
  congr 1
  rw [whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]
  congr 2
  change (O ◁ (α_ O (TauCeti.tensorPow O m) M.state).inv) ≫
      (α_ O (O ⊗ TauCeti.tensorPow O m) M.state).inv =
    (α_ O O (TauCeti.tensorPow O m ⊗ M.state)).inv ≫
      (α_ (O ⊗ O) (TauCeti.tensorPow O m) M.state).inv ≫
      ((α_ O O (TauCeti.tensorPow O m)).hom ▷ M.state)
  monoidal_coherence

/-- Adjacent transposition of coordinates `k` and `k + 1` on `TauCeti.tensorPow O n` (acting as
the identity when `k + 1 ≥ n`). -/
@[expose] def tensorPowAdjSwap (O : C) :
    ∀ (n _k : ℕ), TauCeti.tensorPow O n ⟶ TauCeti.tensorPow O n
  | 0, _ => 𝟙 (𝟙_ C)
  | 1, _ => 𝟙 (O ⊗ 𝟙_ C)
  | n + 2, 0 =>
      (α_ O O (TauCeti.tensorPow O n)).inv ≫
        ((β_ O O).hom ▷ TauCeti.tensorPow O n) ≫
        (α_ O O (TauCeti.tensorPow O n)).hom
  | n + 2, k + 1 => O ◁ tensorPowAdjSwap O (n + 1) k

/-- Definitional formula for `tensorPowAdjSwap O 0 k`. -/
@[simp]
theorem tensorPowAdjSwap_zero (O : C) (k : ℕ) :
    tensorPowAdjSwap O 0 k = 𝟙 (𝟙_ C) := rfl

/-- Definitional formula for `tensorPowAdjSwap O 1 k`. -/
@[simp]
theorem tensorPowAdjSwap_one (O : C) (k : ℕ) :
    tensorPowAdjSwap O 1 k = 𝟙 (O ⊗ 𝟙_ C) := rfl

/-- Definitional formula for `tensorPowAdjSwap O (n + 2) 0`. -/
@[simp]
theorem tensorPowAdjSwap_succ_succ_zero (O : C) (n : ℕ) :
    tensorPowAdjSwap O (n + 2) 0 =
      (α_ O O (TauCeti.tensorPow O n)).inv ≫
        ((β_ O O).hom ▷ TauCeti.tensorPow O n) ≫
        (α_ O O (TauCeti.tensorPow O n)).hom := rfl

/-- Definitional recurrence for `tensorPowAdjSwap O (n + 2) (k + 1)`. -/
@[simp]
theorem tensorPowAdjSwap_succ_succ_succ (O : C) (n k : ℕ) :
    tensorPowAdjSwap O (n + 2) (k + 1) = O ◁ tensorPowAdjSwap O (n + 1) k := rfl

private lemma generatorRun_comp_tensorPowAdjSwap {O : C} {M : Generator C O}
    (hM : IsExchangeableGenerator M) :
    ∀ (n k : ℕ), generatorRun M n ≫ (tensorPowAdjSwap O n k ▷ M.state) = generatorRun M n
  | 0, _ => by simp
  | 1, _ => by simp
  | m + 2, 0 => by
      rw [generatorRun_add_two M m, tensorPowAdjSwap_succ_succ_zero]
      simp only [Category.assoc]
      rw [← comp_whiskerRight, Iso.hom_inv_id_assoc, comp_whiskerRight,
        ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, reassoc_of% hM]
  | m + 2, k + 1 => by
      change generatorRun M (m + 2) ≫ ((O ◁ tensorPowAdjSwap O (m + 1) k) ▷ M.state) =
        generatorRun M (m + 2)
      rw [generatorRun_succ M (m + 1), Category.assoc, Category.assoc,
        ← associator_inv_naturality_middle, ← Category.assoc (O ◁ generatorRun M (m + 1)),
        ← whiskerLeft_comp, generatorRun_comp_tensorPowAdjSwap hM (m + 1) k]

/-- For any exchangeable generator `M : Generator C O`, the `n`-step output marginal
`marginalFst (generatorRun M n)` is invariant under every adjacent coordinate transposition
`tensorPowAdjSwap O n k`. -/
theorem marginalFst_generatorRun_comp_tensorPowAdjSwap {O : C} {M : Generator C O}
    (hM : IsExchangeableGenerator M) (n k : ℕ) :
    marginalFst (generatorRun M n) ≫ tensorPowAdjSwap O n k = marginalFst (generatorRun M n) := by
  have h := congr_arg marginalFst (generatorRun_comp_tensorPowAdjSwap hM n k)
  rwa [marginalFst_comp_whiskerRight] at h

end MultiStep

end Papers.arxiv_2305_02826
