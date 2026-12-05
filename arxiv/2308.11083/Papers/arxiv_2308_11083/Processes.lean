module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.ExponentialMoments
public import Papers.arxiv_2308_11083.GraphicalConductance
public import Papers.arxiv_2308_11083.MajorizationCoupling

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Order.Filter.Finite
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Balanced Allocation Processes on Countable i.i.d. Spaces

Discrete uniform, Bernoulli, and graph-edge probability measures
(`interedges_univ_nonempty_of_isRegularOfDegree`), potential integrability, rank disintegration,
and concrete balanced allocation trajectories of `arXiv:2308.11083` on `iidMeasure`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset TauCeti MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Uniform, Bernoulli, and Graph-Edge Probability Measures -/

section DiscreteMeasures
/-- Uniform probability measure on any finite discrete type $\alpha$. -/
noncomputable def unifFintypeMeasure (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  ENNReal.ofReal (1 / (Fintype.card α : ℝ)) • ∑ a : α, Measure.dirac a
lemma unifFintypeMeasure_def (α : Type*) [Fintype α] [MeasurableSpace α] :
    unifFintypeMeasure α =
      ENNReal.ofReal (1 / (Fintype.card α : ℝ)) • ∑ a : α, Measure.dirac a := by rfl
theorem unifFintypeMeasure_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (a : α) :
    unifFintypeMeasure α {a} = ENNReal.ofReal (1 / (Fintype.card α : ℝ)) := by
  classical
  rw [unifFintypeMeasure_def, smul_apply, sum_apply, sum_eq_single a
    (fun b _ hba ↦ by rw [Measure.dirac_apply' b MeasurableSet.of_discrete,
      Set.indicator_of_notMem (by simp [hba])]) (fun ha ↦ absurd (mem_univ a) ha),
    Measure.dirac_apply_of_mem (Set.mem_singleton a), smul_eq_mul, mul_one]
instance instIsProbabilityMeasureUnifFintypeMeasure (α : Type*) [Fintype α] [MeasurableSpace α]
    [Nonempty α] : IsProbabilityMeasure (unifFintypeMeasure α) := ⟨by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [unifFintypeMeasure_def, smul_apply, sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), sum_const, card_univ, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    one_div_mul_cancel hpos.ne', ENNReal.ofReal_one]⟩
theorem integral_unifFintypeMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Nonempty α] (f : α → ℝ) :
    ∫ a, f a ∂(unifFintypeMeasure α) = (∑ a : α, f a) / (Fintype.card α : ℝ) := by
  rw [integral_fintype Integrable.of_finite, sum_div]; exact sum_congr rfl fun a _ ↦ by
    rw [measureReal_def, unifFintypeMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, one_div_mul_eq_div]
theorem measureReal_unifFintypeMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Nonempty α] (s : Set α) [DecidablePred (· ∈ s)] :
    (unifFintypeMeasure α).real s = ((univ.filter (· ∈ s)).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_unifFintypeMeasure]; congr 1
  rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun a _ ↦ by simp [Set.indicator_apply]

/-- Uniform probability measure on `Fin n` for $n > 0$. -/
noncomputable def unifFinMeasure (n : ℕ) (_hn : 0 < n) : Measure (Fin n) := unifFintypeMeasure _
lemma unifFinMeasure_def (n : ℕ) (hn : 0 < n) : unifFinMeasure n hn = unifFintypeMeasure _ := by rfl
instance instIsProbabilityMeasureUnifFinMeasure (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (unifFinMeasure n hn) := by
  rw [unifFinMeasure_def]; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance
theorem measureReal_unifFinMeasure {n : ℕ} (hn : 0 < n) (s : Set (Fin n)) [DecidablePred (· ∈ s)] :
    (unifFinMeasure n hn).real s = ((univ.filter (· ∈ s)).card : ℝ) / (n : ℝ) := by
  have := Fin.pos_iff_nonempty.mp hn; rw [unifFinMeasure_def, measureReal_unifFintypeMeasure]; simp
theorem integral_unifFinMeasure {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∫ i, f i ∂(unifFinMeasure n hn) = (∑ i : Fin n, f i) / (n : ℝ) := by
  have := Fin.pos_iff_nonempty.mp hn; rw [unifFinMeasure_def, integral_unifFintypeMeasure]; simp
theorem unifFinMeasure_prod_eq {n : ℕ} (hn : 0 < n) :
    (unifFinMeasure n hn).prod (unifFinMeasure n hn) = unifFintypeMeasure (Fin n × Fin n) :=
  Measure.ext_iff_singleton.mpr fun ⟨a, b⟩ ↦ by
    rw [unifFintypeMeasure_singleton, show ({(a, b)} : Set (Fin n × Fin n)) =
        ({a} : Set (Fin n)) ×ˢ ({b} : Set (Fin n)) by ext ⟨x, y⟩; simp [Prod.ext_iff],
      Measure.prod_prod, unifFinMeasure_def, unifFintypeMeasure_singleton,
      unifFintypeMeasure_singleton, ← ENNReal.ofReal_mul (by positivity)]
    simp [Fintype.card_prod, Fintype.card_fin, one_div]
theorem pi_unifFinMeasure_eq {n d : ℕ} (hn : 0 < n) :
    Measure.pi (fun _ : Fin d ↦ unifFinMeasure n hn) = unifFintypeMeasure (Fin d → Fin n) :=
  Measure.ext_iff_singleton.mpr fun cand ↦ by
    rw [unifFintypeMeasure_singleton, show ({cand} : Set (Fin d → Fin n)) =
        Set.univ.pi (fun j : Fin d ↦ ({cand j} : Set (Fin n))) by ext g; simp [funext_iff],
      Measure.pi_pi]
    simp only [unifFinMeasure_def, unifFintypeMeasure_singleton, Fintype.card_fin, Fintype.card_fun,
      prod_const, card_univ]
    rw [← ENNReal.ofReal_pow (by positivity), Nat.cast_pow, one_div_pow]

/-- Bernoulli measure $(1 - \beta)\,\delta_{\mathrm{false}} + \beta\,\delta_{\mathrm{true}}$. -/
noncomputable def bernoulliRealMeasure (β : ℝ) (_hβ : β ∈ Set.Icc 0 1) : Measure Bool :=
  ENNReal.ofReal (1 - β) • Measure.dirac false + ENNReal.ofReal β • Measure.dirac true
lemma bernoulliRealMeasure_def (β : ℝ) (hβ : β ∈ Set.Icc 0 1) :
    bernoulliRealMeasure β hβ =
      ENNReal.ofReal (1 - β) • Measure.dirac false + ENNReal.ofReal β • Measure.dirac true := by rfl
instance instIsProbabilityMeasureBernoulliRealMeasure (β : ℝ) (hβ : β ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (bernoulliRealMeasure β hβ) := ⟨by
  rw [bernoulliRealMeasure_def, add_apply, smul_apply, smul_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hβ.2) hβ.1, sub_add_cancel, ENNReal.ofReal_one]⟩
theorem integral_bernoulliRealMeasure {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (f : Bool → ℝ) :
    ∫ b, f b ∂(bernoulliRealMeasure β hβ) = (1 - β) * f false + β * f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have hf0 : (bernoulliRealMeasure β hβ).real {false} = 1 - β := by
    simp [measureReal_def, bernoulliRealMeasure_def, ENNReal.toReal_ofReal (sub_nonneg.mpr hβ.2)]
  have hf1 : (bernoulliRealMeasure β hβ).real {true} = β := by
    rw [measureReal_def, bernoulliRealMeasure_def]; simp [ENNReal.toReal_ofReal hβ.1]
  rw [hf1, hf0, smul_eq_mul, smul_eq_mul, add_comm]

/-- Uniform probability measure on ordered adjacent pairs `{p : Fin n × Fin n // G.Adj p.1 p.2}`. -/
noncomputable def unifEdgeMeasure {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (_hne : (G.interedges univ univ).Nonempty) : Measure {p : Fin n × Fin n // G.Adj p.1 p.2} :=
  unifFintypeMeasure {p : Fin n × Fin n // G.Adj p.1 p.2}
lemma unifEdgeMeasure_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hne : (G.interedges univ univ).Nonempty) :
    unifEdgeMeasure G hne = unifFintypeMeasure {p : Fin n × Fin n // G.Adj p.1 p.2} := by rfl
theorem interedges_univ_nonempty_of_isRegularOfDegree {n d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn : 1 ≤ n) (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) :
    (G.interedges univ univ).Nonempty := by
  rw [← Finset.card_pos, card_interedges_univ_of_isRegularOfDegree hreg]; exact Nat.mul_pos hd hn
instance instIsProbabilityMeasureUnifEdgeMeasure {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hne : (G.interedges univ univ).Nonempty) :
    IsProbabilityMeasure (unifEdgeMeasure G hne) := by
  rw [unifEdgeMeasure_def]; obtain ⟨p, hp⟩ := hne
  have : Nonempty {p : Fin n × Fin n // G.Adj p.1 p.2} := ⟨⟨p, ((G.mem_interedges_iff).mp hp).2.2⟩⟩
  infer_instance
end DiscreteMeasures

/-! ### 2. Potential Integrability & Product-Measure Rank Disintegration -/

section TrajectoryMaster
/-- Master potential-integrability bound under `IsFiniteMgfWeight S μ` for $|\gamma| \le 1 / S$. -/
theorem integrable_potentials_of_step_add_weight {n : ℕ} {E₀ : Type*} [MeasurableSpace E₀]
    (κ : Measure E₀) [IsProbabilityMeasure κ] {S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {X : ℕ → (ℕ → E₀ × ℝ) → Fin n → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX0 : ∀ ω, X 0 ω = 0)
    (hstep : ∀ s ω, ∃ i : Fin n, X (s + 1) ω = Function.update (X s ω) i (X s ω i + (ω s).2))
    {γ : ℝ} (hγ : |γ| ≤ 1 / S) (t : ℕ) :
    Integrable (fun ω ↦ overloadPot γ (X t ω)) (iidMeasure (κ.prod μ)) ∧
      Integrable (fun ω ↦ underloadPot γ (X t ω)) (iidMeasure (κ.prod μ)) ∧
      Integrable (fun ω ↦ coshPot γ (X t ω)) (iidMeasure (κ.prod μ)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hbound : ∀ m ω, maxAbsNormLoad (X m ω) ≤ ∑ s ∈ range m, |(ω s).2| :=
    Nat.rec (fun ω ↦ by simp [hX0 ω]) fun m ih ω ↦ by
      obtain ⟨i, hi⟩ := hstep m ω; rw [hi, sum_range_succ]
      linarith [maxAbsNormLoad_update_add_le (X m ω) i (ω m).2, ih ω]
  have hmap_w : ∀ s, (iidMeasure (κ.prod μ)).map (fun ω : ℕ → E₀ × ℝ ↦ (ω s).2) = μ := fun s ↦ by
    rw [show (fun ω : ℕ → E₀ × ℝ ↦ (ω s).2) = Prod.snd ∘ fun ω ↦ ω s from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply s),
      (hasLaw_iidMeasure_eval (κ.prod μ) s).map_eq, ← Measure.snd, Measure.snd_prod]
  have hae_nn : ∀ s, ∀ᵐ ω ∂(iidMeasure (κ.prod μ)), 0 ≤ (ω s).2 := fun s ↦
    (ae_map_iff (f := fun ω : ℕ → E₀ × ℝ ↦ (ω s).2)
      (measurable_snd.comp (measurable_pi_apply s)).aemeasurable measurableSet_Ici).mp
      (by rw [hmap_w s]; exact hμ.ae_nonneg)
  have hover : ∀ β : ℝ, |β| ≤ 1 / S →
      Integrable (fun ω ↦ overloadPot β (X t ω)) (iidMeasure (κ.prod μ)) := fun β hβ ↦ by
    have hprod : ∀ m, Integrable
        (fun ω : ℕ → E₀ × ℝ ↦ ∏ s ∈ range m, Real.exp (|β| * (ω s).2)) (iidMeasure (κ.prod μ)) :=
      Nat.rec (by simp) fun m ih ↦ by
        simp_rw [prod_range_succ]
        have hind0 := indep_iidFiltration_eval (κ.prod μ) m; rw [iidFiltration_apply] at hind0
        change IndepFun (iidPrefixProj (E₀ × ℝ) m) (fun ω ↦ ω m) (iidMeasure (κ.prod μ)) at hind0
        have hindep : (fun ω : ℕ → E₀ × ℝ ↦ ∏ s ∈ range m, Real.exp (|β| * (ω s).2))
            ⟂ᵢ[iidMeasure (κ.prod μ)] (fun ω : ℕ → E₀ × ℝ ↦ Real.exp (|β| * (ω m).2)) := by
          rw [show (fun ω : ℕ → E₀ × ℝ ↦ ∏ s ∈ range m, Real.exp (|β| * (ω s).2)) =
              (fun p : Fin m → E₀ × ℝ ↦ ∏ s : Fin m, Real.exp (|β| * (p s).2)) ∘
                iidPrefixProj (E₀ × ℝ) m by
              ext ω; simp only [Function.comp_apply, iidPrefixProj_apply]
              rw [← Fin.prod_univ_eq_prod_range (fun s ↦ Real.exp (|β| * (ω s).2)) m],
            show (fun ω : ℕ → E₀ × ℝ ↦ Real.exp (|β| * (ω m).2)) =
              (fun ew : E₀ × ℝ ↦ Real.exp (|β| * ew.2)) ∘ fun ω ↦ ω m from rfl]
          exact hind0.comp (by fun_prop) (by fun_prop)
        have hexp : Integrable (fun w : ℝ ↦ Real.exp (|β| * w))
            ((iidMeasure (κ.prod μ)).map fun ω : ℕ → E₀ × ℝ ↦ (ω m).2) := by
          rw [hmap_w m]; exact hμ.integrable_exp_mul_of_abs_le (by simpa [abs_abs] using hβ)
        exact hindep.integrable_mul ih
          (hexp.comp_measurable (measurable_snd.comp (measurable_pi_apply m)))
    refine ((hprod t).const_mul (n : ℝ)).mono'
      ((measurable_overloadPot β).comp (hX_meas t)).aestronglyMeasurable ?_
    filter_upwards [(Filter.eventually_all_finset (range t)).mpr fun s _ ↦ hae_nn s] with ω hω
    rw [Real.norm_of_nonneg (overloadPot_nonneg β (X t ω)), overloadPot_def]
    have hterm : ∀ r : Fin n,
        overloadPotBin β (X t ω) r ≤ ∏ s ∈ range t, Real.exp (|β| * (ω s).2) := fun r ↦ by
      rw [overloadPotBin_apply, ← Real.exp_sum]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((abs_mul _ _).le.trans ((mul_le_mul_of_nonneg_left
          ((abs_sortedNormLoad_le_maxAbsNormLoad _ r).trans (hbound t ω)) (abs_nonneg β)).trans_eq
          (by rw [mul_sum]; exact sum_congr rfl fun s hs ↦ by rw [abs_of_nonneg (hω s hs)]))))
    exact (sum_le_sum fun r _ ↦ hterm r).trans (by simp)
  have hu : Integrable (fun ω ↦ underloadPot γ (X t ω)) (iidMeasure (κ.prod μ)) := by
    rw [show (fun ω ↦ underloadPot γ (X t ω)) = fun ω ↦ overloadPot (-γ) (X t ω) by
      ext ω; simp [underloadPot_def, overloadPot_def]]; exact hover (-γ) (by simpa using hγ)
  exact ⟨hover γ hγ, hu, by simp_rw [coshPot_def]; exact (hover γ hγ).add hu⟩

/-- Master potential-integrability theorem for deterministically bounded load vectors. -/
theorem integrable_potentials_of_bounded {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin n → ℝ} (hX : Measurable X)
    {C : ℝ} (hC : ∀ ω, maxAbsNormLoad (X ω) ≤ C) (γ : ℝ) :
    Integrable (fun ω ↦ overloadPot γ (X ω)) P ∧
      Integrable (fun ω ↦ underloadPot γ (X ω)) P ∧
      Integrable (fun ω ↦ coshPot γ (X ω)) P := by
  have hover : ∀ β : ℝ, Integrable (fun ω ↦ overloadPot β (X ω)) P := fun β ↦
    Integrable.of_bound ((measurable_overloadPot β).comp hX).aestronglyMeasurable
      ((n : ℝ) * Real.exp (|β| * max C 0)) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (overloadPot_nonneg β (X ω)), overloadPot_def]
        have hterm : ∀ r : Fin n, overloadPotBin β (X ω) r ≤ Real.exp (|β| * max C 0) := fun r ↦ by
          rw [overloadPotBin_apply]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans
            ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left
              ((abs_sortedNormLoad_le_maxAbsNormLoad _ r).trans ((hC ω).trans (le_max_left C 0)))
              (abs_nonneg β))))
        exact (sum_le_sum fun r _ ↦ hterm r).trans (by simp))
  have hu : Integrable (fun ω ↦ underloadPot γ (X ω)) P := by
    rw [show (fun ω ↦ underloadPot γ (X ω)) = fun ω ↦ overloadPot (-γ) (X ω) by
      ext ω; simp [underloadPot_def, overloadPot_def]]; exact hover (-γ)
  exact ⟨hover γ, hu, by simp_rw [coshPot_def]; exact (hover γ).add hu⟩

theorem integrable_potentials_singleBallWeightedTraj {n : ℕ} {E₀ : Type*} [MeasurableSpace E₀]
    (κ : Measure E₀) [IsProbabilityMeasure κ] {S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {selectBin : ℕ → (Fin n → ℝ) → E₀ → Fin n}
    (hsel : ∀ t, Measurable (Function.uncurry (selectBin t))) {γ : ℝ} (hγ : |γ| ≤ 1 / S) (t : ℕ) :
    Integrable (fun ω ↦ overloadPot γ (singleBallWeightedTraj selectBin t ω))
        (iidMeasure (κ.prod μ)) ∧
      Integrable (fun ω ↦ underloadPot γ (singleBallWeightedTraj selectBin t ω))
        (iidMeasure (κ.prod μ)) ∧
      Integrable (fun ω ↦ coshPot γ (singleBallWeightedTraj selectBin t ω))
        (iidMeasure (κ.prod μ)) :=
  integrable_potentials_of_step_add_weight κ hμ
    (fun m ↦ (adapted_singleBallWeightedTraj hsel m).mono ((iidFiltration _).le m) le_rfl)
    (fun _ ↦ by simp [singleBallWeightedTraj_def])
    (fun s ω ↦ ⟨selectBin s (singleBallWeightedTraj selectBin s ω) (ω s).1, by
      rw [singleBallWeightedTraj_def, iidTraj_succ]⟩) hγ t

/-- Master product-measure disintegration by selected rank. -/
theorem integral_prod_binRank_eq_sum {n : ℕ} {E₀ : Type*} [MeasurableSpace E₀]
    (κ : Measure E₀) [IsProbabilityMeasure κ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : Fin n → ℝ) {sel : E₀ → Fin n} (hsel : Measurable sel) {p : Fin n → ℝ}
    (hp : ∀ r : Fin n, κ.real {e | binRank x (sel e) = r} = p r)
    {Φ : Fin n → ℝ → ℝ} (hΦ : ∀ r : Fin n, Integrable (Φ r) μ) :
    Integrable (fun ew : E₀ × ℝ ↦ Φ (binRank x (sel ew.1)) ew.2) (κ.prod μ) ∧
      ∫ ew, Φ (binRank x (sel ew.1)) ew.2 ∂(κ.prod μ) = ∑ r : Fin n, p r * ∫ w, Φ r w ∂μ := by
  let A : Fin n → Set E₀ := fun r ↦ {e | binRank x (sel e) = r}
  have hA : ∀ r : Fin n, MeasurableSet (A r) := fun r ↦
    ((Measurable.of_discrete (f := binRank x)).comp hsel) (measurableSet_singleton r)
  have hterm : ∀ r : Fin n,
      Integrable (fun ew : E₀ × ℝ ↦ (A r).indicator (1 : E₀ → ℝ) ew.1 * Φ r ew.2) (κ.prod μ) :=
    fun r ↦ ((integrable_const (1 : ℝ)).indicator (hA r)).mul_prod (hΦ r)
  rw [show (fun ew : E₀ × ℝ ↦ Φ (binRank x (sel ew.1)) ew.2) =
      fun ew ↦ ∑ r : Fin n, ((A r).indicator (1 : E₀ → ℝ) ew.1) * Φ r ew.2 by
    ext ⟨e, w⟩; simp [A, Set.indicator_apply]]
  exact ⟨integrable_finsetSum univ fun r _ ↦ hterm r,
    (integral_finsetSum univ fun r _ ↦ hterm r).trans (sum_congr rfl fun r _ ↦ by
      rw [integral_prod_mul, integral_indicator_one (hA r), hp r])⟩
end TrajectoryMaster

/-! ### 3. Concrete Combinatorial & Batched Balanced Allocation Processes -/

section ConcreteProcesses
private lemma measurable_binRank_comp {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Fin n → ℝ} {idx : α → Fin n} (hf : Measurable f) (hidx : Measurable idx) :
    Measurable (fun a ↦ binRank (f a) (idx a)) :=
  (measurable_of_binRank_cases measurable_fst (g := fun σ p ↦ σ p.2) fun σ ↦
    (Measurable.of_discrete (f := σ)).comp measurable_snd).comp (hf.prodMk hidx)
private lemma measurable_update_add_comp {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Fin n → ℝ} {idx : α → Fin n} {w : α → ℝ}
    (hf : Measurable f) (hidx : Measurable idx) (hw : Measurable w) :
    Measurable (fun a ↦ Function.update (f a) (idx a) (f a (idx a) + w a)) :=
  measurable_function_update_add.comp (hf.prodMk (hidx.prodMk hw))
private lemma measurable_chooseLighter_comp {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Fin n → ℝ} {i₁ i₂ : α → Fin n}
    (hf : Measurable f) (h1 : Measurable i₁) (h2 : Measurable i₂) :
    Measurable (fun a ↦ chooseLighterHigherIndex (f a) (i₁ a) (i₂ a)) :=
  measurable_chooseLighterHigherIndex.comp (hf.prodMk (h1.prodMk h2))
private lemma card_filter_eq_sub_lt {n : ℕ} {α : Type*} [Fintype α] (f : α → Fin n) (r : Fin n) :
    (univ.filter fun a : α ↦ f a = r).card = (univ.filter fun a : α ↦ (f a).1 < r.1 + 1).card -
      (univ.filter fun a : α ↦ (f a).1 < r.1).card := by
  classical
  rw [← card_sdiff_of_subset (fun a ha ↦ mem_filter.mpr ⟨mem_univ a,
    Nat.lt_succ_of_lt (mem_filter.mp ha).2⟩)]; congr 1
  ext a; simp only [mem_filter, mem_sdiff, mem_univ, true_and, Fin.ext_iff]; omega
private lemma quantile_light_sum_identity {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    (r : Fin n) :
    (∑ q : Fin n, if (n : ℝ) * δ < (q.1 + 1 : ℝ) then
        (if q = r then (1 : ℝ) else 0) - 1 / (n : ℝ) else 0) / (n : ℝ) =
      quantileProbVec n δ r - 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_le := Nat.floor_le (mul_nonneg hn_pos.le hδ.1); set k₀ := Nat.floor ((n : ℝ) * δ)
  have hk_le_n : k₀ ≤ n := by exact_mod_cast hk_le.trans (mul_le_of_le_one_right hn_pos.le hδ.2)
  have hle_iff : ∀ q : Fin n, (q.1 + 1 : ℝ) ≤ (n : ℝ) * δ ↔ q.1 < k₀ := fun q ↦
    ⟨fun h ↦ by have := Nat.le_floor (by exact_mod_cast h); omega,
      fun h ↦ (by exact_mod_cast Nat.succ_le_of_lt h : (q.1 + 1 : ℝ) ≤ (k₀ : ℝ)).trans hk_le⟩
  let L := univ.filter fun q : Fin n ↦ (n : ℝ) * δ < (q.1 + 1 : ℝ)
  have hcard : L.card = n - k₀ := by
    rw [show L = univ.filter (fun q : Fin n ↦ k₀ ≤ q.1) by
      ext q; simp only [L, mem_filter, mem_univ, true_and]; rw [← not_le, hle_iff q, not_lt],
      card_filter_val_ge]
  rw [← sum_filter, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hk_le_n,
    quantileProbVec_apply, gridQuantileOf_def]
  change ((∑ q ∈ L, if q = r then (1 : ℝ) else 0) - ((n : ℝ) - (k₀ : ℝ)) * (1 / (n : ℝ))) /
      (n : ℝ) = (if (r.1 + 1 : ℝ) ≤ (n : ℝ) * δ then (k₀ : ℝ) / (n : ℝ) / (n : ℝ)
      else (1 + (k₀ : ℝ) / (n : ℝ)) / (n : ℝ)) - 1 / (n : ℝ)
  by_cases hr : (r.1 + 1 : ℝ) ≤ (n : ℝ) * δ
  · rw [sum_eq_zero fun q hq ↦ ite_eq_right
        (fun h : q = r ↦ not_lt.mpr hr (h ▸ (mem_filter.mp hq).2)),
      ite_eq_left hr]; field_simp [hn_pos.ne']; ring
  · have hrm : r ∈ L := mem_filter.mpr ⟨mem_univ r, not_le.mp hr⟩
    rw [← add_sum_erase _ _ hrm, ite_eq_left rfl,
      sum_eq_zero fun q hq ↦ ite_eq_right (mem_erase.mp hq).1, add_zero, ite_eq_right hr]
    field_simp [hn_pos.ne']; ring
private lemma normLoad_update_rank_sub {n : ℕ} (x : Fin n → ℝ) (i r : Fin n) (w : ℝ) :
    normLoad (Function.update x i (x i + w)) ((binRank x).symm r) - sortedNormLoad x r =
      (if binRank x i = r then w else 0) - w / (n : ℝ) := by
  rw [normLoad_update_add, normLoad_binRank_symm]; by_cases hri : binRank x i = r
  · rw [ite_eq_left ((binRank x).symm_apply_eq.mpr hri.symm), ite_eq_left hri]; ring
  · rw [ite_eq_right (mt (fun h ↦ ((binRank x).symm_apply_eq.mp h).symm) hri), ite_eq_right hri]
    ring
private lemma abs_centered_indicator_le_two {n : ℕ} (hn : 0 < n) {w : ℝ}
    (hw0 : 0 ≤ w) (hw2 : w ≤ 2) (b : Prop) [Decidable b] :
    |(if b then w else 0) - w / (n : ℝ)| ≤ 2 := by
  have hdiv : 0 ≤ w / (n : ℝ) ∧ w / (n : ℝ) ≤ w :=
    ⟨div_nonneg hw0 (by positivity), div_le_self hw0 (Nat.one_le_cast.mpr hn)⟩
  split_ifs <;> (rw [abs_le]; constructor <;> linarith)
private lemma sum_sq_centered_indicator_le_four {n : ℕ} (hn : 0 < n) {wt : Fin n → ℝ}
    (hwt : ∀ q, 0 ≤ wt q ∧ wt q ≤ 2) (r : Fin n) :
    ∑ q : Fin n, ((if q = r then wt q else 0) - wt q / (n : ℝ)) ^ 2 ≤ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← add_sum_erase univ _ (mem_univ r), ite_eq_left rfl]; obtain ⟨hwr0, hwr2⟩ := hwt r
  have hself : (wt r - wt r / (n : ℝ)) ^ 2 ≤ 4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2) := by
    rw [show (wt r - wt r / (n : ℝ)) ^ 2 = (wt r) ^ 2 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2) by
      field_simp [hn_pos.ne']]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)) (sq_nonneg _)
  have hrest : ∑ q ∈ univ.erase r, ((if q = r then wt q else 0) - wt q / (n : ℝ)) ^ 2 ≤
      4 * ((n : ℝ) - 1) / ((n : ℝ) ^ 2) :=
    (sum_le_sum (g := fun _ ↦ (4 : ℝ) / (n : ℝ) ^ 2) fun q hq ↦ by
      rw [ite_eq_right (mem_erase.mp hq).1, zero_sub, neg_sq, div_pow]; obtain ⟨hw0, hw2⟩ := hwt q
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)).trans_eq (by
      rw [sum_const, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hn, Nat.cast_one]; ring)
  have hcomb : 4 * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2) + 4 * ((n : ℝ) - 1) / ((n : ℝ) ^ 2) =
      4 * ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
  linarith [hself, hrest, hcomb, (div_le_iff₀ hn_pos).mpr (by linarith : 4 * ((n : ℝ) - 1) ≤ 4 * n)]

/-- **$\mathrm{OneChoice}$ weighted trajectory**. -/
noncomputable def oneChoiceTraj (n : ℕ) : ℕ → (ℕ → Fin n × ℝ) → Fin n → ℝ :=
  singleBallWeightedTraj fun _ _ i ↦ i
lemma oneChoiceTraj_def (n : ℕ) :
    oneChoiceTraj n = singleBallWeightedTraj fun _ _ i ↦ i := by rfl
theorem adapted_oneChoiceTraj (n : ℕ) : Adapted (iidFiltration (Fin n × ℝ)) (oneChoiceTraj n) :=
  adapted_singleBallWeightedTraj fun _ ↦ measurable_snd
theorem rankProb_oneChoice {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (r : Fin n) :
    (unifFinMeasure n hn).real {i | binRank x i = r} = oneChoiceProbVec n r := by
  classical rw [measureReal_unifFinMeasure hn, oneChoiceProbVec_apply,
    show (univ.filter fun i : Fin n ↦ i ∈ ({i | binRank x i = r} : Set (Fin n))) =
      {(binRank x).symm r} by ext i; simp [(binRank x).eq_symm_apply], card_singleton, Nat.cast_one]

/-- **$\mathrm{TwoChoice}$ weighted trajectory**. -/
noncomputable def twoChoiceTraj (n : ℕ) : ℕ → (ℕ → (Fin n × Fin n) × ℝ) → Fin n → ℝ :=
  singleBallWeightedTraj fun _ x p ↦ chooseLighterHigherIndex x p.1 p.2
lemma twoChoiceTraj_def (n : ℕ) :
    twoChoiceTraj n = singleBallWeightedTraj fun _ x p ↦ chooseLighterHigherIndex x p.1 p.2 := by
  rfl
theorem adapted_twoChoiceTraj (n : ℕ) :
    Adapted (iidFiltration ((Fin n × Fin n) × ℝ)) (twoChoiceTraj n) :=
  adapted_singleBallWeightedTraj fun _ ↦ measurable_chooseLighterHigherIndex
theorem rankProb_twoChoice {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (r : Fin n) :
    ((unifFinMeasure n hn).prod (unifFinMeasure n hn)).real
      {p : Fin n × Fin n | binRank x (chooseLighterHigherIndex x p.1 p.2) = r} =
      twoChoiceProbVec n r := by
  classical have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  rw [unifFinMeasure_prod_eq hn, measureReal_unifFintypeMeasure, Fintype.card_prod,
    Fintype.card_fin, ← sq, Nat.cast_pow, twoChoiceProbVec_apply]; congr 1
  have hlt : ∀ k : ℕ, k ≤ n → (univ.filter fun p : Fin n × Fin n ↦
      (binRank x (chooseLighterHigherIndex x p.1 p.2)).1 < k).card = k ^ 2 := fun k hk ↦ by
    rw [show (univ.filter fun p : Fin n × Fin n ↦
        (binRank x (chooseLighterHigherIndex x p.1 p.2)).1 < k) =
        (univ.filter fun i ↦ (binRank x i).1 < k) ×ˢ (univ.filter fun i ↦ (binRank x i).1 < k) by
      ext ⟨a, b⟩; simp [binRank_chooseLighterHigherIndex, max_lt_iff],
      card_product, card_perm_val_lt hk (binRank x), sq]
  change ((univ.filter fun p : Fin n × Fin n ↦
    binRank x (chooseLighterHigherIndex x p.1 p.2) = r).card : ℝ) = _
  rw [card_filter_eq_sub_lt (fun p : Fin n × Fin n ↦ binRank x (chooseLighterHigherIndex x p.1 p.2))
    r, hlt (r.1 + 1) r.2, hlt r.1 r.2.le,
    show (r.1 + 1) ^ 2 - r.1 ^ 2 = 2 * r.1 + 1 from Nat.sub_eq_of_eq_add (by ring)]
  push_cast; ring

/-- Candidate selector for $d\text{-}\mathrm{Choice}$ ($d \ge 1$). -/
noncomputable def chooseLighterDChoice {n d : ℕ} (hd : 1 ≤ d) (x : Fin n → ℝ)
    (cand : Fin d → Fin n) : Fin n :=
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  (binRank x).symm (univ.sup' univ_nonempty fun j ↦ binRank x (cand j))
lemma chooseLighterDChoice_def {n d : ℕ} (hd : 1 ≤ d) (x : Fin n → ℝ) (cand : Fin d → Fin n) :
    chooseLighterDChoice hd x cand =
      (binRank x).symm (univ.sup' ⟨⟨0, hd⟩, mem_univ _⟩ fun j ↦ binRank x (cand j)) := by rfl
/-- **$d\text{-}\mathrm{Choice}$ weighted trajectory** ($d \ge 1$). -/
noncomputable def dChoiceTraj (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ℕ → (ℕ → (Fin d → Fin n) × ℝ) → Fin n → ℝ :=
  singleBallWeightedTraj fun _ x cand ↦ chooseLighterDChoice hd x cand
lemma dChoiceTraj_def (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    dChoiceTraj n hd = singleBallWeightedTraj fun _ x cand ↦ chooseLighterDChoice hd x cand := by
  rfl
theorem adapted_dChoiceTraj (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Adapted (iidFiltration ((Fin d → Fin n) × ℝ)) (dChoiceTraj n hd) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact adapted_singleBallWeightedTraj fun _ ↦ measurable_of_binRank_cases measurable_fst
    (g := fun σ (p : (Fin n → ℝ) × (Fin d → Fin n)) ↦
      σ.symm (univ.sup' univ_nonempty fun j ↦ σ (p.2 j))) fun σ ↦
        (Measurable.of_discrete (f := fun cand : Fin d → Fin n ↦
          σ.symm (univ.sup' univ_nonempty fun j ↦ σ (cand j)))).comp measurable_snd
theorem rankProb_dChoice {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (x : Fin n → ℝ) (r : Fin n) :
    (Measure.pi fun _ : Fin d ↦ unifFinMeasure n hn).real
      {cand : Fin d → Fin n | binRank x (chooseLighterDChoice hd x cand) = r} =
      dChoiceProbVec n d r := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; have : Nonempty (Fin d → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  rw [pi_unifFinMeasure_eq hn, measureReal_unifFintypeMeasure, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, dChoiceProbVec_apply]; congr 1
  have hlt : ∀ k : ℕ, k ≤ n → (univ.filter fun cand : Fin d → Fin n ↦
      (binRank x (chooseLighterDChoice hd x cand)).1 < k).card = k ^ d := fun k hk ↦ by
    rw [show (univ.filter fun cand : Fin d → Fin n ↦
        (binRank x (chooseLighterDChoice hd x cand)).1 < k) =
        Fintype.piFinset fun _ : Fin d ↦ univ.filter fun i : Fin n ↦ (binRank x i).1 < k by
      ext cand; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset,
        chooseLighterDChoice, Equiv.apply_symm_apply]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [Nat.not_lt_zero, false_iff]; exact fun h ↦ h ⟨0, hd⟩
      · have hlt_iff : ∀ a : Fin n, a.1 < k ↔ a ≤ ⟨k - 1, by omega⟩ := fun a ↦ by
          rw [Fin.le_def]; dsimp only; omega
        rw [hlt_iff, sup'_le_iff]; simp [hlt_iff],
      Fintype.card_piFinset_const, card_perm_val_lt hk (binRank x)]
  change ((univ.filter fun cand : Fin d → Fin n ↦
    binRank x (chooseLighterDChoice hd x cand) = r).card : ℝ) = _
  rw [card_filter_eq_sub_lt (fun cand : Fin d → Fin n ↦ binRank x (chooseLighterDChoice hd x cand))
    r, hlt (r.1 + 1) r.2, hlt r.1 r.2.le,
    Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ r.1) d), Nat.cast_pow, Nat.cast_pow]

/-- **$(1 + \beta)$-process weighted trajectory**. -/
noncomputable def onePlusBetaTraj (n : ℕ) :
    ℕ → (ℕ → ((Fin n × Fin n) × Bool) × ℝ) → Fin n → ℝ :=
  singleBallWeightedTraj fun _ x pb ↦
    if pb.2 then chooseLighterHigherIndex x pb.1.1 pb.1.2 else pb.1.1
lemma onePlusBetaTraj_def (n : ℕ) :
    onePlusBetaTraj n = singleBallWeightedTraj fun _ x pb ↦
      if pb.2 then chooseLighterHigherIndex x pb.1.1 pb.1.2 else pb.1.1 := by rfl
theorem adapted_onePlusBetaTraj (n : ℕ) :
    Adapted (iidFiltration (((Fin n × Fin n) × Bool) × ℝ)) (onePlusBetaTraj n) :=
  adapted_singleBallWeightedTraj fun _ ↦
    Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
      (measurable_chooseLighter_comp measurable_fst
        (measurable_fst.comp (measurable_fst.comp measurable_snd))
        (measurable_snd.comp (measurable_fst.comp measurable_snd)))
      (measurable_fst.comp (measurable_fst.comp measurable_snd))
theorem rankProb_onePlusBeta {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (x : Fin n → ℝ) (r : Fin n) :
    (((unifFinMeasure n hn).prod (unifFinMeasure n hn)).prod (bernoulliRealMeasure β hβ)).real
      {pb : (Fin n × Fin n) × Bool |
        binRank x (if pb.2 then chooseLighterHigherIndex x pb.1.1 pb.1.2 else pb.1.1) = r} =
      onePlusBetaProbVec n β r := by
  let S : Set ((Fin n × Fin n) × Bool) :=
    {pb | binRank x (if pb.2 then chooseLighterHigherIndex x pb.1.1 pb.1.2 else pb.1.1) = r}
  let A₁ : Set (Fin n × Fin n) := {q | binRank x q.1 = r}
  let A₂ : Set (Fin n × Fin n) := {q | binRank x (chooseLighterHigherIndex x q.1 q.2) = r}
  rw [← integral_indicator_one (s := S) MeasurableSet.of_discrete,
    integral_prod (f := S.indicator 1) Integrable.of_finite]
  simp_rw [integral_bernoulliRealMeasure hβ]
  rw [show (fun p : Fin n × Fin n ↦ (1 - β) * S.indicator 1 (p, false) +
        β * S.indicator 1 (p, true)) = fun p ↦ (1 - β) * A₁.indicator 1 p +
        β * A₂.indicator 1 p by ext p; simp [S, A₁, A₂, Set.indicator_apply],
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul,
    integral_indicator_one MeasurableSet.of_discrete,
    integral_indicator_one MeasurableSet.of_discrete, rankProb_twoChoice hn x r,
    show A₁ = ({i : Fin n | binRank x i = r} : Set (Fin n)) ×ˢ Set.univ by ext ⟨a, b⟩; simp [A₁],
    measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
    rankProb_oneChoice hn x r, oneChoiceProbVec_apply, twoChoiceProbVec_apply,
    onePlusBetaProbVec_apply]; ring

/-- **$\mathrm{Quantile}(\delta)$ weighted trajectory**. -/
noncomputable def quantileTraj (n : ℕ) (δ : ℝ) :
    ℕ → (ℕ → (Fin n × Fin n) × ℝ) → Fin n → ℝ :=
  singleBallWeightedTraj fun _ x p ↦
    if (n : ℝ) * δ < ((binRank x p.1).1 + 1 : ℝ) then p.1 else p.2
lemma quantileTraj_def (n : ℕ) (δ : ℝ) :
    quantileTraj n δ = singleBallWeightedTraj fun _ x p ↦
      if (n : ℝ) * δ < ((binRank x p.1).1 + 1 : ℝ) then p.1 else p.2 := by rfl
theorem adapted_quantileTraj (n : ℕ) (δ : ℝ) :
    Adapted (iidFiltration ((Fin n × Fin n) × ℝ)) (quantileTraj n δ) :=
  adapted_singleBallWeightedTraj fun _ ↦ Measurable.ite (measurableSet_lt measurable_const
    ((Measurable.of_discrete (f := fun q : Fin n ↦ (q.1 + 1 : ℝ))).comp
      (measurable_binRank_comp measurable_fst (measurable_fst.comp measurable_snd))))
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
theorem rankProb_quantile {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    (x : Fin n → ℝ) (r : Fin n) :
    ((unifFinMeasure n hn).prod (unifFinMeasure n hn)).real
      {p : Fin n × Fin n |
        binRank x (if (n : ℝ) * δ < ((binRank x p.1).1 + 1 : ℝ) then p.1 else p.2) = r} =
      quantileProbVec n δ r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let E : Set (Fin n × Fin n) :=
    {p | binRank x (if (n : ℝ) * δ < ((binRank x p.1).1 + 1 : ℝ) then p.1 else p.2) = r}
  rw [← integral_indicator_one (s := E) MeasurableSet.of_discrete,
    integral_prod (f := E.indicator 1) Integrable.of_finite]
  have hin : ∀ i₁ : Fin n, ∫ i₂, E.indicator (1 : Fin n × Fin n → ℝ) (i₁, i₂)
        ∂(unifFinMeasure n hn) = 1 / (n : ℝ) + if (n : ℝ) * δ < ((binRank x i₁).1 + 1 : ℝ) then
        (if binRank x i₁ = r then (1 : ℝ) else 0) - 1 / (n : ℝ) else 0 := fun i₁ ↦ by
    rw [integral_unifFinMeasure hn, ← Equiv.sum_comp (binRank x).symm]
    by_cases hq : (n : ℝ) * δ < ((binRank x i₁).1 + 1 : ℝ)
    · simp only [E, Set.indicator_apply, Set.mem_ofPred_eq, hq, ↓reduceIte, Pi.one_apply]
      by_cases hqr : binRank x i₁ = r
      · simp only [hqr, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [hn_pos.ne']; ring
      · simp [hqr]
    · simp [E, Set.indicator_apply, Equiv.apply_symm_apply, hq]
  simp_rw [hin]; rw [integral_unifFinMeasure hn, ← Equiv.sum_comp (binRank x).symm]
  simp only [Equiv.apply_symm_apply, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div_cancel hn_pos.ne', add_div]
  rw [quantile_light_sum_identity hn hδ r]; ring

/-- **$\mathrm{Graphical}(G)$ weighted trajectory**. -/
noncomputable def graphicalTraj {n : ℕ} (G : SimpleGraph (Fin n)) :
    ℕ → (ℕ → {p : Fin n × Fin n // G.Adj p.1 p.2} × ℝ) → Fin n → ℝ :=
  singleBallWeightedTraj fun _ x e ↦ chooseLighterHigherIndex x e.1.1 e.1.2
lemma graphicalTraj_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphicalTraj G =
      singleBallWeightedTraj fun _ x e ↦ chooseLighterHigherIndex x e.1.1 e.1.2 := by rfl
theorem adapted_graphicalTraj {n : ℕ} (G : SimpleGraph (Fin n)) :
    Adapted (iidFiltration ({p : Fin n × Fin n // G.Adj p.1 p.2} × ℝ)) (graphicalTraj G) :=
  adapted_singleBallWeightedTraj fun _ ↦ measurable_chooseLighter_comp measurable_fst
    (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd))
    (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd))
theorem rankProb_graphical {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hne : (G.interedges univ univ).Nonempty) (x : Fin n → ℝ) (r : Fin n) :
    (unifEdgeMeasure G hne).real
      {e : {p : Fin n × Fin n // G.Adj p.1 p.2} |
        binRank x (chooseLighterHigherIndex x e.1.1 e.1.2) = r} = graphicalProbVec G x r := by
  classical let Sub := {p : Fin n × Fin n // G.Adj p.1 p.2}
  rw [unifEdgeMeasure_def]; obtain ⟨p₀, hp₀⟩ := hne
  have : Nonempty Sub := ⟨⟨p₀, ((G.mem_interedges_iff).mp hp₀).2.2⟩⟩
  rw [measureReal_unifFintypeMeasure, graphicalProbVec_eq_interedges,
    Fintype.card_of_subtype (G.interedges univ univ) (fun p ↦ by simp [G.mem_interedges_iff])]
  congr 2; exact card_bij (fun e _ ↦ e.1)
    (fun e he ↦ by
      simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        binRank_chooseLighterHigherIndex] at he
      exact mem_filter.mpr ⟨(G.mem_interedges_iff).mpr ⟨mem_univ _, mem_univ _, e.2⟩, he⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ⟨⟨p, ((G.mem_interedges_iff).mp
      (mem_filter.mp hp).1).2.2⟩,
      by simpa [Set.mem_ofPred_eq, binRank_chooseLighterHigherIndex] using (mem_filter.mp hp).2,
      rfl⟩)

/-- Single-step update of $\mathrm{TwinningWithQuantile}(\delta)$. -/
noncomputable def twinningWithQuantileStep {n : ℕ} (δ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    Fin n → ℝ :=
  Function.update x i (x i + if (n : ℝ) * δ < ((binRank x i).1 + 1 : ℝ) then 2 else 1)
lemma twinningWithQuantileStep_def {n : ℕ} (δ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    twinningWithQuantileStep δ x i =
      Function.update x i (x i + if (n : ℝ) * δ < ((binRank x i).1 + 1 : ℝ) then 2 else 1) := by
  rfl
/-- **$\mathrm{TwinningWithQuantile}(\delta)$ trajectory**. -/
noncomputable def twinningWithQuantileTraj (n : ℕ) (δ : ℝ) : ℕ → (ℕ → Fin n) → Fin n → ℝ :=
  iidTraj 0 fun _ x i ↦ twinningWithQuantileStep δ x i
lemma twinningWithQuantileTraj_def (n : ℕ) (δ : ℝ) :
    twinningWithQuantileTraj n δ = iidTraj 0 fun _ x i ↦ twinningWithQuantileStep δ x i := by rfl
theorem adapted_twinningWithQuantileTraj (n : ℕ) (δ : ℝ) :
    Adapted (iidFiltration (Fin n)) (twinningWithQuantileTraj n δ) :=
  adapted_iidTraj 0 fun _ ↦ measurable_update_add_comp measurable_fst measurable_snd
    ((Measurable.of_discrete (f := fun q : Fin n ↦
      if (n : ℝ) * δ < (q.1 + 1 : ℝ) then (2 : ℝ) else 1)).comp
      (measurable_binRank_comp measurable_fst measurable_snd))
theorem twinningWithQuantile_step_moments {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    (x : Fin n → ℝ) (r : Fin n) :
    (∀ i : Fin n,
      |normLoad (twinningWithQuantileStep δ x i) ((binRank x).symm r) - sortedNormLoad x r| ≤ 2) ∧
    (∫ i, (normLoad (twinningWithQuantileStep δ x i) ((binRank x).symm r) - sortedNormLoad x r)
      ∂(unifFinMeasure n hn) = quantileProbVec n δ r - 1 / (n : ℝ)) ∧
    (∫ i, (normLoad (twinningWithQuantileStep δ x i) ((binRank x).symm r) - sortedNormLoad x r) ^ 2
      ∂(unifFinMeasure n hn) ≤ 5 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let wt : Fin n → ℝ := fun q ↦ if (n : ℝ) * δ < (q.1 + 1 : ℝ) then 2 else 1
  have hZ : ∀ i : Fin n,
      normLoad (twinningWithQuantileStep δ x i) ((binRank x).symm r) - sortedNormLoad x r =
        (if binRank x i = r then wt (binRank x i) else 0) - wt (binRank x i) / (n : ℝ) :=
    fun i ↦ normLoad_update_rank_sub x i r (wt (binRank x i))
  have hwt : ∀ q : Fin n, 0 ≤ wt q ∧ wt q ≤ 2 := fun _ ↦ by
    dsimp only [wt]; split_ifs <;> constructor <;> norm_num
  refine ⟨fun i ↦ by rw [hZ i]; exact abs_centered_indicator_le_two hn (hwt _).1 (hwt _).2 _,
    ?_, ?_⟩
  · simp_rw [hZ]; rw [integral_unifFinMeasure hn, ← Equiv.sum_comp (binRank x).symm]
    simp only [Equiv.apply_symm_apply]
    have hsplit : ∀ q : Fin n, (if q = r then wt q else 0) - wt q / (n : ℝ) =
        ((if q = r then (1 : ℝ) else 0) - 1 / (n : ℝ)) + if (n : ℝ) * δ < (q.1 + 1 : ℝ) then
          (if q = r then (1 : ℝ) else 0) - 1 / (n : ℝ) else 0 := fun _ ↦ by
      dsimp only [wt]; split_ifs <;> ring
    simp_rw [hsplit]; rw [sum_add_distrib, show ∑ q : Fin n,
        ((if q = r then (1 : ℝ) else 0) - 1 / (n : ℝ)) = 0 by
      rw [sum_sub_distrib, show (∑ q : Fin n, if q = r then (1 : ℝ) else 0) = 1 by simp,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hn_pos.ne',
        sub_self], zero_add, quantile_light_sum_identity hn hδ r]
  · simp_rw [hZ]; rw [integral_unifFinMeasure hn, ← Equiv.sum_comp (binRank x).symm]
    simp only [Equiv.apply_symm_apply]
    exact div_le_div_of_nonneg_right
      (by linarith [sum_sq_centered_indicator_le_four hn hwt r]) hn_pos.le

/-- Single-step update of $\mathrm{QuantileWithPenalty}(\delta)$. -/
noncomputable def quantileWithPenaltyStep {n : ℕ} (δ : ℝ) (x : Fin n → ℝ)
    (p : Fin n × Fin n) : Fin n → ℝ :=
  if (n : ℝ) * δ < ((binRank x p.1).1 + 1 : ℝ) then Function.update x p.1 (x p.1 + 1)
  else Function.update x p.2 (x p.2 + 2)
lemma quantileWithPenaltyStep_def {n : ℕ} (δ : ℝ) (x : Fin n → ℝ) (p : Fin n × Fin n) :
    quantileWithPenaltyStep δ x p =
      if (n : ℝ) * δ < ((binRank x p.1).1 + 1 : ℝ) then Function.update x p.1 (x p.1 + 1)
      else Function.update x p.2 (x p.2 + 2) := by rfl
/-- **$\mathrm{QuantileWithPenalty}(\delta)$ trajectory**. -/
noncomputable def quantileWithPenaltyTraj (n : ℕ) (δ : ℝ) :
    ℕ → (ℕ → Fin n × Fin n) → Fin n → ℝ :=
  iidTraj 0 fun _ x p ↦ quantileWithPenaltyStep δ x p
lemma quantileWithPenaltyTraj_def (n : ℕ) (δ : ℝ) :
    quantileWithPenaltyTraj n δ = iidTraj 0 fun _ x p ↦ quantileWithPenaltyStep δ x p := by rfl
theorem adapted_quantileWithPenaltyTraj (n : ℕ) (δ : ℝ) :
    Adapted (iidFiltration (Fin n × Fin n)) (quantileWithPenaltyTraj n δ) :=
  adapted_iidTraj 0 fun _ ↦ Measurable.ite (measurableSet_lt measurable_const
    ((Measurable.of_discrete (f := fun q : Fin n ↦ (q.1 + 1 : ℝ))).comp
      (measurable_binRank_comp measurable_fst (measurable_fst.comp measurable_snd))))
    (measurable_update_add_comp measurable_fst
      (measurable_fst.comp measurable_snd) measurable_const)
    (measurable_update_add_comp measurable_fst
      (measurable_snd.comp measurable_snd) measurable_const)
theorem quantileWithPenalty_step_moments {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    (x : Fin n → ℝ) (r : Fin n) :
    (∀ p : Fin n × Fin n,
      |normLoad (quantileWithPenaltyStep δ x p) ((binRank x).symm r) - sortedNormLoad x r| ≤ 2) ∧
    (∫ p, (normLoad (quantileWithPenaltyStep δ x p) ((binRank x).symm r) - sortedNormLoad x r)
      ∂((unifFinMeasure n hn).prod (unifFinMeasure n hn)) = quantileProbVec n δ r - 1 / (n : ℝ)) ∧
    (∫ p, (normLoad (quantileWithPenaltyStep δ x p) ((binRank x).symm r) - sortedNormLoad x r) ^ 2
      ∂((unifFinMeasure n hn).prod (unifFinMeasure n hn)) ≤ 5 / (n : ℝ)) := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hZ : ∀ i₁ i₂ : Fin n,
      normLoad (quantileWithPenaltyStep δ x (i₁, i₂)) ((binRank x).symm r) - sortedNormLoad x r =
        if (n : ℝ) * δ < ((binRank x i₁).1 + 1 : ℝ) then
          (if binRank x i₁ = r then 1 else 0) - 1 / (n : ℝ)
        else (if binRank x i₂ = r then 2 else 0) - 2 / (n : ℝ) := fun i₁ i₂ ↦ by
    dsimp only [quantileWithPenaltyStep]
    by_cases hc : (n : ℝ) * δ < ((binRank x i₁).1 + 1 : ℝ) <;>
      [rw [ite_eq_left hc, ite_eq_left hc]; rw [ite_eq_right hc, ite_eq_right hc]] <;>
      exact normLoad_update_rank_sub _ _ _ _
  refine ⟨fun ⟨i₁, i₂⟩ ↦ ?_, ?_, ?_⟩
  · rw [hZ i₁ i₂]; by_cases hc : (n : ℝ) * δ < ((binRank x i₁).1 + 1 : ℝ)
    · rw [ite_eq_left hc]; exact abs_centered_indicator_le_two hn zero_le_one (by norm_num) _
    · rw [ite_eq_right hc]; exact abs_centered_indicator_le_two hn zero_le_two le_rfl _
  · rw [integral_prod _ Integrable.of_finite]
    have hin : ∀ i₁ : Fin n, ∫ i₂, (normLoad (quantileWithPenaltyStep δ x (i₁, i₂))
          ((binRank x).symm r) - sortedNormLoad x r) ∂(unifFinMeasure n hn) =
        if (n : ℝ) * δ < ((binRank x i₁).1 + 1 : ℝ) then
          (if binRank x i₁ = r then (1 : ℝ) else 0) - 1 / (n : ℝ) else 0 := fun i₁ ↦ by
      simp_rw [hZ i₁]; rw [integral_unifFinMeasure hn]
      by_cases hc : (n : ℝ) * δ < ((binRank x i₁).1 + 1 : ℝ)
      · simp_rw [ite_eq_left hc]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hn_pos.ne']
      · simp_rw [ite_eq_right hc]; rw [← Equiv.sum_comp (binRank x).symm]
        simp only [Equiv.apply_symm_apply, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, show (∑ q : Fin n, if q = r then (2 : ℝ) else 0) = 2 by simp]
        field_simp [hn_pos.ne']; ring
    simp_rw [hin]; rw [integral_unifFinMeasure hn, ← Equiv.sum_comp (binRank x).symm]
    simpa only [Equiv.apply_symm_apply] using quantile_light_sum_identity hn hδ r
  · rw [integral_prod _ Integrable.of_finite]
    have hsq : ∀ i₁ : Fin n, ∫ i₂, (normLoad (quantileWithPenaltyStep δ x (i₁, i₂))
          ((binRank x).symm r) - sortedNormLoad x r) ^ 2 ∂(unifFinMeasure n hn) ≤
        (if binRank x i₁ = r then (1 : ℝ) else 0) + 4 / (n : ℝ) := fun i₁ ↦ by
      simp_rw [hZ i₁]; rw [integral_unifFinMeasure hn]
      by_cases hc : (n : ℝ) * δ < ((binRank x i₁).1 + 1 : ℝ)
      · simp_rw [ite_eq_left hc]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hn_pos.ne']
        by_cases h1 : binRank x i₁ = r
        · simp only [h1, ↓reduceIte]; have : 0 ≤ 4 / (n : ℝ) := by positivity
          nlinarith [div_nonneg zero_le_one hn_pos.le, div_le_self zero_le_one hn1]
        · simp only [h1, ↓reduceIte, zero_sub, neg_sq, zero_add]
          rw [sq, show (4 : ℝ) / (n : ℝ) = 4 * (1 / (n : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [div_le_self zero_le_one hn1])
            (by positivity)
      · simp_rw [ite_eq_right hc]; rw [← Equiv.sum_comp (binRank x).symm]
        simp only [Equiv.apply_symm_apply]
        have h4 := div_le_div_of_nonneg_right (sum_sq_centered_indicator_le_four hn
          (wt := fun _ ↦ 2) (fun _ ↦ ⟨zero_le_two, le_rfl⟩) r) hn_pos.le
        have : 0 ≤ (if binRank x i₁ = r then (1 : ℝ) else 0) := by split_ifs <;> positivity
        linarith
    exact (integral_mono Integrable.of_finite Integrable.of_finite hsq).trans_eq (by
      rw [integral_unifFinMeasure hn, ← Equiv.sum_comp (binRank x).symm]
      simp only [Equiv.apply_symm_apply, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, show (∑ q : Fin n, if q = r then (1 : ℝ) else 0) = 1 by simp]
      field_simp [hn_pos.ne']; ring)

/-- **$\mathrm{ResetMemory}$ state trajectory**. -/
noncomputable def resetMemoryTraj {n : ℕ} (hn : 0 < n) :
    ℕ → (ℕ → Fin n × ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × Fin n :=
  iidTraj (0, 0, ⟨0, hn⟩) fun s st iw ↦
    if s % 2 = 0 then (Function.update st.1 iw.1 (st.1 iw.1 + iw.2), st.1, iw.1)
    else (Function.update st.1 (chooseLighterHigherIndex st.2.1 st.2.2 iw.1)
      (st.1 (chooseLighterHigherIndex st.2.1 st.2.2 iw.1) + iw.2), st.2.1, st.2.2)
lemma resetMemoryTraj_def {n : ℕ} (hn : 0 < n) :
    resetMemoryTraj hn = iidTraj (0, 0, ⟨0, hn⟩) fun s st iw ↦
      if s % 2 = 0 then (Function.update st.1 iw.1 (st.1 iw.1 + iw.2), st.1, iw.1)
      else (Function.update st.1 (chooseLighterHigherIndex st.2.1 st.2.2 iw.1)
        (st.1 (chooseLighterHigherIndex st.2.1 st.2.2 iw.1) + iw.2), st.2.1, st.2.2) := by rfl
/-- Load-vector trajectory $x^s$ of $\mathrm{ResetMemory}$. -/
noncomputable def resetMemoryLoads {n : ℕ} (hn : 0 < n) (s : ℕ) (ω : ℕ → Fin n × ℝ) : Fin n → ℝ :=
  (resetMemoryTraj hn s ω).1
lemma resetMemoryLoads_def {n : ℕ} (hn : 0 < n) (s : ℕ) (ω : ℕ → Fin n × ℝ) :
    resetMemoryLoads hn s ω = (resetMemoryTraj hn s ω).1 := by rfl
@[simp, grind =] theorem resetMemoryLoads_zero {n : ℕ} (hn : 0 < n) (ω : ℕ → Fin n × ℝ) :
    resetMemoryLoads hn 0 ω = 0 := by simp [resetMemoryLoads, resetMemoryTraj]
theorem resetMemoryLoads_even_succ {n : ℕ} (hn : 0 < n) (t : ℕ) (ω : ℕ → Fin n × ℝ) :
    resetMemoryLoads hn (2 * t + 1) ω =
      Function.update (resetMemoryLoads hn (2 * t) ω) (ω (2 * t)).1
        (resetMemoryLoads hn (2 * t) ω (ω (2 * t)).1 + (ω (2 * t)).2) := by
  dsimp only [resetMemoryLoads, resetMemoryTraj]
  rw [iidTraj_succ, ite_eq_left (Nat.mul_mod_right 2 t)]
theorem resetMemoryLoads_odd_succ {n : ℕ} (hn : 0 < n) (t : ℕ) (ω : ℕ → Fin n × ℝ) :
    resetMemoryLoads hn (2 * t + 2) ω =
      let target := chooseLighterHigherIndex (resetMemoryLoads hn (2 * t) ω)
        (ω (2 * t)).1 (ω (2 * t + 1)).1
      Function.update (resetMemoryLoads hn (2 * t + 1) ω) target
        (resetMemoryLoads hn (2 * t + 1) ω target + (ω (2 * t + 1)).2) := by
  dsimp only [resetMemoryLoads, resetMemoryTraj]
  rw [show 2 * t + 2 = (2 * t + 1) + 1 by omega, iidTraj_succ, ite_eq_right (by omega),
    iidTraj_succ, ite_eq_left (Nat.mul_mod_right 2 t)]
theorem adapted_resetMemoryLoads {n : ℕ} (hn : 0 < n) :
    Adapted (iidFiltration (Fin n × ℝ)) (resetMemoryLoads hn) := by
  have hst : Adapted (iidFiltration (Fin n × ℝ)) (resetMemoryTraj hn) :=
    adapted_iidTraj _ fun s ↦
      Measurable.ite (MeasurableSet.const (s % 2 = 0))
        ((measurable_update_add_comp (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
        ((measurable_update_add_comp (measurable_fst.comp measurable_fst)
          (measurable_chooseLighter_comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
            (measurable_snd.comp (measurable_snd.comp measurable_fst))
            (measurable_fst.comp measurable_snd))
          (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  exact fun s ↦ measurable_fst.comp (hst s)
theorem integrable_potentials_resetMemoryLoads {n : ℕ} (hn : 0 < n) {S : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfWeight S μ) {γ : ℝ} (hγ : |γ| ≤ 1 / S) (s : ℕ) :
    Integrable (fun ω ↦ overloadPot γ (resetMemoryLoads hn s ω))
        (iidMeasure ((unifFinMeasure n hn).prod μ)) ∧
      Integrable (fun ω ↦ underloadPot γ (resetMemoryLoads hn s ω))
        (iidMeasure ((unifFinMeasure n hn).prod μ)) ∧
      Integrable (fun ω ↦ coshPot γ (resetMemoryLoads hn s ω))
        (iidMeasure ((unifFinMeasure n hn).prod μ)) := by
  refine integrable_potentials_of_step_add_weight (unifFinMeasure n hn) hμ
    (fun m ↦ (adapted_resetMemoryLoads hn m).mono ((iidFiltration _).le m) le_rfl)
    (resetMemoryLoads_zero hn) (fun m ω ↦ ?_) hγ s
  dsimp only [resetMemoryLoads, resetMemoryTraj]; rw [iidTraj_succ]
  by_cases hm : m % 2 = 0
  · exact ⟨(ω m).1, by rw [ite_eq_left hm]⟩
  · exact ⟨chooseLighterHigherIndex _ _ (ω m).1, by rw [ite_eq_right hm]⟩

/-- One round of the **$b$-batched unit-weight process**. -/
noncomputable def batchedStep {n b : ℕ} (hn : 0 < n) (p x : Fin n → ℝ) (u : Fin b → ℝ) :
    Fin n → ℝ :=
  fun i ↦ x i + ∑ j : Fin b, if invCdfRank hn p (u j) = binRank x i then 1 else 0
lemma batchedStep_def {n b : ℕ} (hn : 0 < n) (p x : Fin n → ℝ) (u : Fin b → ℝ) :
    batchedStep hn p x u =
      fun i ↦ x i + ∑ j : Fin b, if invCdfRank hn p (u j) = binRank x i then 1 else 0 := by rfl
/-- **$b$-batched trajectory** on `iidMeasure (Measure.pi fun _ : Fin b ↦ unif01Measure)`. -/
noncomputable def batchedTraj {n : ℕ} (hn : 0 < n) (b : ℕ)
    (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) : ℕ → (ℕ → (Fin b → ℝ)) → Fin n → ℝ :=
  iidTraj 0 fun t x u ↦ batchedStep hn (pStep t x) x u
lemma batchedTraj_def {n : ℕ} (hn : 0 < n) (b : ℕ) (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) :
    batchedTraj hn b pStep = iidTraj 0 fun t x u ↦ batchedStep hn (pStep t x) x u := by rfl
theorem adapted_batchedTraj {n : ℕ} (hn : 0 < n) (b : ℕ)
    {pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ t, Measurable (pStep t)) :
    Adapted (iidFiltration (Fin b → ℝ)) (batchedTraj hn b pStep) :=
  adapted_iidTraj 0 fun t ↦ measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).add (Finset.measurable_sum univ fun j _ ↦
      Measurable.ite (measurableSet_eq_fun ((measurable_invCdfRank hn).comp
        (((hp t).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)))
        ((measurable_binRank_apply i).comp measurable_fst)) measurable_const measurable_const)
theorem batchedStep_normLoad_and_mgf {n b : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbVec p)
    (x : Fin n → ℝ) (r : Fin n) (s : ℝ) :
    (∀ u : Fin b → ℝ,
      normLoad (batchedStep hn p x u) ((binRank x).symm r) - sortedNormLoad x r =
        (∑ j : Fin b, if invCdfRank hn p (u j) = r then (1 : ℝ) else 0) - (b : ℝ) / (n : ℝ)) ∧
    (∫ u, (normLoad (batchedStep hn p x u) ((binRank x).symm r) - sortedNormLoad x r)
      ∂(Measure.pi fun _ : Fin b ↦ unif01Measure) = (p r - 1 / (n : ℝ)) * (b : ℝ)) ∧
    (∫ u, Real.exp (s * (normLoad (batchedStep hn p x u) ((binRank x).symm r) - sortedNormLoad x r))
      ∂(Measure.pi fun _ : Fin b ↦ unif01Measure) =
      (1 + p r * (Real.exp s - 1)) ^ b * Real.exp (-s * (b : ℝ) / (n : ℝ))) := by
  have htw (u : Fin b → ℝ) : totalWeight (batchedStep hn p x u) = totalWeight x + (b : ℝ) := by
    simp only [totalWeight_def, batchedStep, sum_add_distrib]; congr 1; rw [sum_comm]
    simp [show ∀ j : Fin b, (∑ i : Fin n, if invCdfRank hn p (u j) = binRank x i then (1 : ℝ)
      else 0) = 1 from fun j ↦ by rw [← Equiv.sum_comp (binRank x).symm]; simp]
  have hZ (u : Fin b → ℝ) : normLoad (batchedStep hn p x u) ((binRank x).symm r) -
      sortedNormLoad x r = (∑ j : Fin b, if invCdfRank hn p (u j) = r then (1 : ℝ) else 0) -
        (b : ℝ) / (n : ℝ) := by
    rw [← normLoad_binRank_symm x r, normLoad_apply, normLoad_apply, htw u]
    dsimp only [batchedStep]; rw [Equiv.apply_symm_apply, add_div]; ring
  have hm : MeasurableSet {v : ℝ | invCdfRank hn p v = r} := measurableSet_eq_fun
    ((measurable_invCdfRank hn).comp (measurable_const.prodMk measurable_id)) measurable_const
  let ind1 : ℝ → ℝ := ({v : ℝ | invCdfRank hn p v = r}).indicator 1; refine ⟨hZ, ?_, ?_⟩
  · simp_rw [hZ, show ∀ v : ℝ, (if invCdfRank hn p v = r then (1 : ℝ) else 0) = ind1 v from
      fun v ↦ by simp [ind1, Set.indicator_apply]]
    have hint : ∀ j ∈ (univ : Finset (Fin b)),
        Integrable (fun u : Fin b → ℝ ↦ ind1 (u j)) (Measure.pi fun _ : Fin b ↦ unif01Measure) :=
      fun j _ ↦ integrable_comp_eval (μ := fun _ : Fin b ↦ unif01Measure)
        ((integrable_const _).indicator hm)
    rw [integral_sub (integrable_finsetSum univ hint) (integrable_const _),
      integral_finsetSum univ hint, integral_const, probReal_univ, one_smul,
      sum_congr rfl fun j _ ↦ by
        rw [integral_comp_eval (μ := fun _ : Fin b ↦ unif01Measure) (i := j) (f := ind1)
            ((measurable_const.indicator hm).aestronglyMeasurable),
          integral_indicator_one hm, measureReal_unif01Measure_invCdfRank_eq hn hp r],
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · simp_rw [hZ]; let g : ℝ → ℝ := fun v ↦ Real.exp (s * if invCdfRank hn p v = r then 1 else 0)
    have hexp : ∀ u : Fin b → ℝ,
        Real.exp (s * ((∑ j : Fin b, if invCdfRank hn p (u j) = r then (1 : ℝ) else 0) -
          (b : ℝ) / (n : ℝ))) =
          (∏ j : Fin b, g (u j)) * Real.exp (-s * (b : ℝ) / (n : ℝ)) := fun u ↦ by
      dsimp only [g]; rw [← Real.exp_sum, ← Real.exp_add]; congr 1; rw [mul_sub, mul_sum]; ring
    simp_rw [hexp]; rw [integral_mul_const, integral_fintype_prod_eq_pow g, Fintype.card_fin]
    congr 2; rw [show g = fun v ↦ 1 + ({v' : ℝ | invCdfRank hn p v' = r}).indicator
          (fun _ ↦ Real.exp s - 1) v by
        ext v; dsimp only [g]; by_cases hv : invCdfRank hn p v = r <;> simp [hv],
      integral_add (integrable_const 1) ((integrable_const _).indicator hm),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hm, smul_eq_mul,
      measureReal_unif01Measure_invCdfRank_eq hn hp r]
end ConcreteProcesses

end Papers.arxiv_2308_11083
