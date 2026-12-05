module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Berger, Diana Conache, Anders
   Johannson, Anders Öberg, "Doeblin measures: uniqueness and mixing properties",
   arXiv:2303.13891, https://arxiv.org/abs/2303.13891. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.DoeblinMeasure
public import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# `Y`-Marginal Invariance and Future Independence for BHS `g`-Chains

Formalization of the shared fair-Bernoulli `y`-marginal and future `y`-independence used in
Appendix A (`main.tex:1207-1226`) of `arXiv:2303.13891` (*Doeblin measures: uniqueness and mixing
properties*, Berger–Conache–Johansson–Öberg):

* For any BHS rule `(S, \xi)`, one step of `transferKernel` emits `y_0 \in \{0, 1\}` with equal
  probability `1 / 2` regardless of the history (`transferKernel_bhs_eval_fst_eq`).
* Under `markovChainLaw \nu (transferKernel g hg)`, successive states satisfy
  `shift (\omega (t + 1)) = \omega t` almost surely (`ae_shift_markovChainLaw`), and the future
  `y`-sequence `m \mapsto ((\omega (m + 1)) 0).1` is i.i.d. `Ber(1 / 2)` independent of the
  initial state `\omega 0` (`markovChainLaw_map_evalZero_futY`).
* Every `g`-chain `\mu` has one-sided `y`-marginal `bernoulliHomMeasure ℕ fairCoinParam`
  (`isGChain_map_y`), and its two-sided extension `twoSidedGChainLaw g hg \mu` has two-sided
  `y`-marginal `bernoulliHomMeasure ℤ fairCoinParam` (`twoSidedGChainLaw_map_y`) with joint law
  of `(twoSidedBackwardProj z, fun j \mapsto (z j).1)` determined by `spliceY`
  (`twoSidedGChainLaw_map_backward_and_y`).

## Source correspondence

* `main.tex` (Appendix A, `main.tex:1207-1226`):
  * Common `(y_j)`-marginal across all `g`-chains and two-sided extensions:
    `transferKernel_bhs_eval_fst_eq`, `markovChainLaw_map_headY_prefix`,
    `markovChainLaw_map_evalZero_futY`, `isGChain_map_y`, `twoSidedGChainLaw_map_backward_and_y`,
    `twoSidedGChainLaw_map_y`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology unitInterval

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

/-! ### Bernoulli Product Helpers and Almost-Sure Shift Consistency -/

section ProductAndShiftHelpers

lemma bernoulliMeasure_fairCoinParam_singleton (b : Bool) :
    ProbabilityTheory.bernoulliMeasure true false fairCoinParam {b} = (1 / 2 : ℝ≥0∞) := by
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem fairCoinParam (measurableSet_singleton false)
      (by simp) rfl]
    have hσ : (σ fairCoinParam : ℝ) = 1 / 2 := by
      rw [unitInterval.coe_symm_eq, fairCoinParam_coe]
      norm_num
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, hσ, one_div, one_div,
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem fairCoinParam (measurableSet_singleton true)
      rfl (by simp)]
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, fairCoinParam_coe, one_div,
      one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma bernoulliHomMeasure_prefixProj (n : ℕ) (p : Fin n → Bool) :
    bernoulliHomMeasure ℕ fairCoinParam
        {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool n y = p} =
      (1 / 2 : ℝ≥0∞) ^ n := by
  let t : ℕ → Set Bool := fun i ↦ if h : i < n then {p ⟨i, h⟩} else Set.univ
  have hset : {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool n y = p} =
      (Finset.range n : Set ℕ).pi t := by
    ext y
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, funext_iff,
      TauCeti.Probability.prefixProj_apply]
    constructor
    · intro h i hi; simpa [t, hi] using h ⟨i, hi⟩
    · intro h ⟨i, hi⟩; simpa [t, hi] using h i hi
  rw [hset, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    @Measure.infinitePi_pi ℕ (fun _ ↦ Bool) (fun _ ↦ inferInstance)
      (fun _ ↦ bernoulliMeasure true false fairCoinParam) (fun _ ↦ inferInstance)
      (Finset.range n) t (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod : ∏ i ∈ Finset.range n,
      bernoulliMeasure true false fairCoinParam (t i) =
      ∏ _i ∈ Finset.range n, (1 / 2 : ℝ≥0∞) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    dsimp only [t]
    rw [dite_eq_left hin]
    exact bernoulliMeasure_fairCoinParam_singleton (p ⟨i, hin⟩)
  rw [hprod, Finset.prod_const, Finset.card_range]

lemma bernoulliHomMeasure_fin_singleton (n : ℕ) (p : Fin n → Bool) :
    bernoulliHomMeasure (Fin n) fairCoinParam {p} = (1 / 2 : ℝ≥0∞) ^ n := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
  have hprod : (∏ i : Fin n,
      if p i then (unitInterval.toNNReal fairCoinParam : ℝ≥0∞)
      else (unitInterval.toNNReal (σ fairCoinParam) : ℝ≥0∞)) =
      ∏ _i : Fin n, (1 / 2 : ℝ≥0∞) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : (unitInterval.toNNReal fairCoinParam : ℝ≥0∞) = 1 / 2 := by
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, fairCoinParam_coe, one_div,
        one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have h2 : (unitInterval.toNNReal (σ fairCoinParam) : ℝ≥0∞) = 1 / 2 := by
      have hσ : (σ fairCoinParam : ℝ) = 1 / 2 := by
        rw [unitInterval.coe_symm_eq, fairCoinParam_coe]
        norm_num
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, hσ, one_div, one_div,
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    cases p i <;> simp [h1, h2]
  rw [hprod, Finset.prod_const, Finset.card_fin]

private lemma map_prefixProj_bernoulliHomMeasure (n : ℕ) :
    (bernoulliHomMeasure ℕ fairCoinParam).map (TauCeti.Probability.prefixProj Bool n) =
      bernoulliHomMeasure (Fin n) fairCoinParam := by
  refine Measure.ext_of_singleton fun p ↦ ?_
  rw [Measure.map_apply (TauCeti.Probability.measurable_prefixProj n) (measurableSet_singleton p)]
  change bernoulliHomMeasure ℕ fairCoinParam
      {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool n y = p} =
    bernoulliHomMeasure (Fin n) fairCoinParam {p}
  rw [bernoulliHomMeasure_prefixProj, bernoulliHomMeasure_fin_singleton]

private lemma map_snoc_bernoulliHomMeasure (n : ℕ) :
    ((bernoulliHomMeasure (Fin n) fairCoinParam).prod
        (bernoulliMeasure true false fairCoinParam)).map
        (fun q : (Fin n → Bool) × Bool ↦ Fin.snoc q.1 q.2) =
      bernoulliHomMeasure (Fin (n + 1)) fairCoinParam := by
  refine Measure.ext_of_singleton fun p ↦ ?_
  have hpre : (fun q : (Fin n → Bool) × Bool ↦ Fin.snoc q.1 q.2) ⁻¹' {p} =
      ({Fin.init p} : Set (Fin n → Bool)) ×ˢ ({p (Fin.last n)} : Set Bool) := by
    ext ⟨v, b⟩
    simp only [mem_preimage, mem_singleton_iff, mem_prod]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [← h, Fin.init_snoc]
      · rw [← h, Fin.snoc_last]
    · rintro ⟨hv, hb⟩
      rw [hv, hb, Fin.snoc_init_self]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton p), hpre,
    Measure.prod_prod, bernoulliHomMeasure_fin_singleton, bernoulliHomMeasure_fin_singleton,
    bernoulliMeasure_fairCoinParam_singleton, ← pow_succ]

lemma map_splitZero_bernoulliHomMeasure (n : ℕ) :
    (bernoulliHomMeasure (Fin (n + 1)) fairCoinParam).map
        (fun u : Fin (n + 1) → Bool ↦ (u 0, Fin.tail u)) =
      (bernoulliMeasure true false fairCoinParam).prod
        (bernoulliHomMeasure (Fin n) fairCoinParam) := by
  refine Measure.ext_of_singleton fun q ↦ ?_
  rcases q with ⟨b, v⟩
  have hpre : (fun u : Fin (n + 1) → Bool ↦ (u 0, Fin.tail u)) ⁻¹' {(b, v)} =
      ({Fin.cons b v} : Set (Fin (n + 1) → Bool)) := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h0, htail⟩
      rw [← h0, ← htail, Fin.cons_self_tail]
    · rintro rfl
      simp
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (b, v)), hpre,
    bernoulliHomMeasure_fin_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    bernoulliMeasure_fairCoinParam_singleton, bernoulliHomMeasure_fin_singleton, pow_succ']

/-- Two equal-mass finite measures on `ℕ → α` (`α` countable with measurable singletons) that
agree on all finite-prefix cylinders `{x | prefixProj α n x = p}` are equal. -/
theorem eq_of_map_prefixProj_eq {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ₁ μ₂ : Measure (ℕ → α)} [IsFiniteMeasure μ₁]
    (huniv : μ₁ Set.univ = μ₂ Set.univ)
    (hpref : ∀ (n : ℕ) (p : Fin n → α),
      μ₁ {x | TauCeti.Probability.prefixProj α n x = p} =
        μ₂ {x | TauCeti.Probability.prefixProj α n x = p}) :
    μ₁ = μ₂ := by
  by_contra hne
  obtain ⟨n, p, hp⟩ := exists_prefixProj_ne huniv hne
  exact hp (hpref n p)

/-- Under `markovChainLaw ν (transferKernel g hg)`, successive states satisfy `shift A (ω (t + 1))
= ω t` for all `t : ℕ` almost surely. -/
theorem ae_shift_markovChainLaw {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (ν : Measure (ℕ → A)) [SFinite ν] :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (transferKernel g hg),
      ∀ t : ℕ, TauCeti.Probability.shift A (ω (t + 1)) = ω t := by
  rw [ae_all_iff]
  intro t
  let D : Set ((ℕ → A) × (ℕ → A)) := {p | TauCeti.Probability.shift A p.2 ≠ p.1}
  have hD_open : IsOpen D :=
    (isClosed_eq (continuous_pathShift.comp continuous_snd) continuous_fst).isOpen_compl
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  have hpair_meas : Measurable (fun ω : ℕ → (ℕ → A) ↦ (ω t, ω (t + 1))) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  rw [ae_iff]
  have hset : {ω : ℕ → (ℕ → A) | ¬ TauCeti.Probability.shift A (ω (t + 1)) = ω t} =
      (fun ω : ℕ → (ℕ → A) ↦ (ω t, ω (t + 1))) ⁻¹' D := rfl
  rw [hset, ← Measure.map_apply hpair_meas hD_meas,
    TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply hD_meas]
  refine (lintegral_eq_zero_iff'
      ((transferKernel g hg).measurable_kernel_prodMk_left hD_meas).aemeasurable).mpr
    (ae_of_all _ fun w ↦ ?_)
  dsimp only
  change (transferKernel g hg w) (Prod.mk w ⁻¹' D) = 0
  rw [transferKernel_apply, Measure.sum_apply _ (measurable_prodMk_left hD_meas), tsum_fintype]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hnot : prependSymbol a w ∉ Prod.mk w ⁻¹' D := by
    simp [D, shift_prependSymbol]
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurable_prodMk_left hD_meas),
    Set.indicator_of_notMem hnot, mul_zero]

end ProductAndShiftHelpers

/-! ### `Y`-Marginal and Future Independence for BHS `g`-Chains -/

section BHSYMarginal

/-- For any BHS rule `(S, ξ)`, the `y_0` projection of `transferKernel` gives `1 / 2` on both
`true` and `false`. -/
theorem transferKernel_bhs_eval_fst_eq {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (w : ℕ → BHSAlphabet) (y₀ : Bool) :
    transferKernel (bhsTransitionFun S ξ) hrule.isDoeblinFunction w
      {u : ℕ → BHSAlphabet | (u 0).1 = y₀} = (1 / 2 : ℝ≥0∞) := by
  let g := bhsTransitionFun S ξ
  let hg := hrule.isDoeblinFunction
  let E : Set (ℕ → BHSAlphabet) := {u : ℕ → BHSAlphabet | (u 0).1 = y₀}
  have hE_meas : MeasurableSet E :=
    (measurableSet_singleton y₀).preimage (measurable_fst.comp (measurable_pi_apply 0))
  change transferKernel g hg w E = (1 / 2 : ℝ≥0∞)
  rw [transferKernel_apply, Measure.sum_apply _ hE_meas, tsum_fintype, Fintype.sum_prod_type]
  have hother : ∀ b : Bool, b ≠ y₀ →
      ∑ x₀ : Bool, (ENNReal.ofReal (g (prependSymbol (b, x₀) w)) •
        Measure.dirac (prependSymbol (b, x₀) w)) E = 0 := by
    intro b hb
    refine Finset.sum_eq_zero fun x₀ _ ↦ ?_
    have hnot : prependSymbol (b, x₀) w ∉ E := by simp [E, hb]
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE_meas, Set.indicator_of_notMem hnot,
      mul_zero]
  rw [Finset.sum_eq_single y₀ (fun b _ hb ↦ hother b hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hsame : ∀ x₀ : Bool, (ENNReal.ofReal (g (prependSymbol (y₀, x₀) w)) •
      Measure.dirac (prependSymbol (y₀, x₀) w)) E = ENNReal.ofReal (g (prependSymbol (y₀, x₀) w)) :=
    fun x₀ ↦ by
      have hmem : prependSymbol (y₀, x₀) w ∈ E := by simp [E]
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE_meas, Set.indicator_of_mem hmem,
        Pi.one_apply, mul_one]
  simp_rw [hsame]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x₀ _ ↦ hg.nonneg _),
    bhsTransitionFun_sum_x hrule.1 ξ w y₀, one_div, one_div,
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma map_fst_zero_transferKernel_bhs {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (w : ℕ → BHSAlphabet) :
    (transferKernel (bhsTransitionFun S ξ) hrule.isDoeblinFunction w).map
        (fun u : ℕ → BHSAlphabet ↦ (u 0).1) =
      ProbabilityTheory.bernoulliMeasure true false fairCoinParam := by
  refine Measure.ext_of_singleton fun y₀ ↦ ?_
  have hm : Measurable (fun u : ℕ → BHSAlphabet ↦ (u 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  rw [Measure.map_apply hm (measurableSet_singleton y₀), bernoulliMeasure_fairCoinParam_singleton]
  exact transferKernel_bhs_eval_fst_eq hrule w y₀

/-- Finite future `y`-prefix `(y_1, ..., y_n)` in `markovChainLaw` is i.i.d. `Ber(1/2)` and
independent of the initial state `ω 0`. -/
theorem markovChainLaw_map_headY_prefix {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (ν : Measure (ℕ → BHSAlphabet)) [IsProbabilityMeasure ν] (n : ℕ) :
    (TauCeti.Probability.markovChainLaw ν
        (transferKernel (bhsTransitionFun S ξ) hrule.isDoeblinFunction)).map
        (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ (ω 0, fun i : Fin n ↦ ((ω (i.1 + 1)) 0).1)) =
      ν.prod (bernoulliHomMeasure (Fin n) fairCoinParam) := by
  let κ := transferKernel (bhsTransitionFun S ξ) hrule.isDoeblinFunction
  induction n with
  | zero =>
    refine Measure.ext_prod fun {E F} hE hF ↦ ?_
    have hm : Measurable
        (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ (ω 0, fun i : Fin 0 ↦ ((ω (i.1 + 1)) 0).1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i)
    rw [Measure.map_apply hm (hE.prod hF), Measure.prod_prod]
    by_cases h0 : (Fin.elim0 : Fin 0 → Bool) ∈ F
    · have hF_univ : F = Set.univ := by
        ext v; simp only [mem_univ, iff_true]; rwa [Subsingleton.elim v Fin.elim0]
      subst hF_univ
      have hpre : (fun ω : ℕ → (ℕ → BHSAlphabet) ↦
          (ω 0, fun i : Fin 0 ↦ ((ω (i.1 + 1)) 0).1)) ⁻¹' (E ×ˢ Set.univ) =
          (fun ω ↦ ω 0) ⁻¹' E := by ext ω; simp
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hE,
        TauCeti.Probability.markovChainLaw_map_eval_zero, measure_univ, mul_one]
    · have hF_empty : F = ∅ := by
        ext v; simp only [mem_empty_iff_false, iff_false]
        rwa [Subsingleton.elim v Fin.elim0]
      subst hF_empty
      simp
  | succ n ih =>
    have hmap_pair := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν κ n
    let f : (Fin (n + 1) → (ℕ → BHSAlphabet)) → (ℕ → BHSAlphabet) × (Fin n → Bool) :=
      fun w ↦ (w 0, fun i : Fin n ↦ ((w i.succ) 0).1)
    let g₀ : (ℕ → BHSAlphabet) → Bool := fun u ↦ (u 0).1
    have hf : Measurable f := (measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp
        ((measurable_pi_apply 0).comp (measurable_pi_apply i.succ)))
    have hg₀ : Measurable g₀ := measurable_fst.comp (measurable_pi_apply 0)
    have hsnoc_fin : Measurable (fun p : (Fin n → Bool) × Bool ↦
        Fin.snoc (α := fun _ : Fin (n + 1) ↦ Bool) p.1 p.2) :=
      Measurable.of_discrete
    have hsnoc : Measurable (fun q : ((ℕ → BHSAlphabet) × (Fin n → Bool)) × Bool ↦
        (q.1.1, Fin.snoc (α := fun _ : Fin (n + 1) ↦ Bool) q.1.2 q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (hsnoc_fin.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hcomp_snoc :
        (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ (ω 0, fun i : Fin (n + 1) ↦ ((ω (i.1 + 1)) 0).1)) =
        (fun q : ((ℕ → BHSAlphabet) × (Fin n → Bool)) × Bool ↦
          (q.1.1, Fin.snoc q.1.2 q.2)) ∘
        (Prod.map f g₀ ∘ fun ω : ℕ → (ℕ → BHSAlphabet) ↦
          ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) := by
      funext ω
      refine Prod.ext rfl (funext <| Fin.lastCases ?_ fun i ↦ ?_)
      · simp [f, g₀]
      · simp [f, g₀]
    have hpref_succ_meas : Measurable
        (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply (n + 1))
    have hprod_step :
        (((TauCeti.Probability.markovChainLaw ν κ).map
            (fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1)))).map
            (Prod.map f g₀)) =
          (ν.prod (bernoulliHomMeasure (Fin n) fairCoinParam)).prod
            (ProbabilityTheory.bernoulliMeasure true false fairCoinParam) := by
      rw [hmap_pair]
      refine Measure.ext_prod fun {E F} hE hF ↦ ?_
      have hlast : Measurable (fun w : Fin (n + 1) → (ℕ → BHSAlphabet) ↦ w (Fin.last n)) :=
        measurable_pi_apply (Fin.last n)
      have hpre : Prod.map f g₀ ⁻¹' (E ×ˢ F) = (f ⁻¹' E) ×ˢ (g₀ ⁻¹' F) := by ext p; simp
      rw [Measure.map_apply (hf.prodMap hg₀) (hE.prod hF), hpre,
        Measure.compProd_apply_prod (hE.preimage hf) (hF.preimage hg₀), Measure.prod_prod]
      have hconst : ∀ w : Fin (n + 1) → (ℕ → BHSAlphabet),
          (κ.comap (fun w : Fin (n + 1) → (ℕ → BHSAlphabet) ↦ w (Fin.last n)) hlast) w
            (g₀ ⁻¹' F) = ProbabilityTheory.bernoulliMeasure true false fairCoinParam F := by
        intro w
        rw [Kernel.comap_apply, ← Measure.map_apply hg₀ hF, map_fst_zero_transferKernel_bhs hrule]
      simp_rw [hconst]
      rw [setLIntegral_const]
      have hpref_map : ((TauCeti.Probability.markovChainLaw ν κ).map
          (fun ω (i : Fin (n + 1)) ↦ ω i.1)) (f ⁻¹' E) =
          (ν.prod (bernoulliHomMeasure (Fin n) fairCoinParam)) E := by
        rw [← Measure.map_apply hf hE,
          Measure.map_map hf (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1), ← ih]
        rfl
      rw [hpref_map, mul_comm]
    rw [hcomp_snoc, ← Measure.map_map hsnoc ((hf.prodMap hg₀).comp hpref_succ_meas),
      ← Measure.map_map (hf.prodMap hg₀) hpref_succ_meas, hprod_step]
    refine Measure.ext_prod fun {E F} hE hF ↦ ?_
    have hpre : (fun q : ((ℕ → BHSAlphabet) × (Fin n → Bool)) × Bool ↦
        (q.1.1, Fin.snoc q.1.2 q.2)) ⁻¹' (E ×ˢ F) =
        MeasurableEquiv.prodAssoc ⁻¹'
          (E ×ˢ ((fun q : (Fin n → Bool) × Bool ↦ Fin.snoc q.1 q.2) ⁻¹' F)) := by
      ext ⟨⟨x, v⟩, b⟩; simp [MeasurableEquiv.prodAssoc]
    rw [Measure.map_apply hsnoc (hE.prod hF), hpre,
      ← Measure.map_apply MeasurableEquiv.prodAssoc.measurable
        (hE.prod (Measurable.of_discrete hF)),
      Measure.prodAssoc_prod, Measure.prod_prod,
      ← Measure.map_apply Measurable.of_discrete hF, map_snoc_bernoulliHomMeasure,
      Measure.prod_prod]

/-- Full future `y`-sequence `m ↦ ((ω (m + 1)) 0).1` in `markovChainLaw` is i.i.d. `Ber(1/2)`
and independent of the initial state `ω 0`. -/
theorem markovChainLaw_map_evalZero_futY {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (ν : Measure (ℕ → BHSAlphabet)) [IsProbabilityMeasure ν] :
    (TauCeti.Probability.markovChainLaw ν
        (transferKernel (bhsTransitionFun S ξ) hrule.isDoeblinFunction)).map
        (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ (ω 0, fun m : ℕ ↦ ((ω (m + 1)) 0).1)) =
      ν.prod (bernoulliHomMeasure ℕ fairCoinParam) := by
  let κ := transferKernel (bhsTransitionFun S ξ) hrule.isDoeblinFunction
  let Φ : (ℕ → (ℕ → BHSAlphabet)) → (ℕ → BHSAlphabet) × (ℕ → Bool) :=
    fun ω ↦ (ω 0, fun m : ℕ ↦ ((ω (m + 1)) 0).1)
  have hΦ : Measurable Φ := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr fun m ↦ measurable_fst.comp
      ((measurable_pi_apply 0).comp (measurable_pi_apply (m + 1))))
  let P₁ := (TauCeti.Probability.markovChainLaw ν κ).map Φ
  let P₂ := ν.prod (bernoulliHomMeasure ℕ fairCoinParam)
  have hP₁_prob : IsProbabilityMeasure P₁ :=
    ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  let μ₁ : Measure (ℕ → Bool) := (P₁.restrict (E ×ˢ Set.univ)).map Prod.snd
  let μ₂ : Measure (ℕ → Bool) := (P₂.restrict (E ×ˢ Set.univ)).map Prod.snd
  have hμ₁_apply : ∀ T : Set (ℕ → Bool), MeasurableSet T → μ₁ T = P₁ (E ×ˢ T) := by
    intro T hT
    rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply' (hE.prod MeasurableSet.univ)]
    congr 1; ext ⟨w, y⟩; simp [and_comm]
  have hμ₂_apply : ∀ T : Set (ℕ → Bool), MeasurableSet T → μ₂ T = P₂ (E ×ˢ T) := by
    intro T hT
    rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply' (hE.prod MeasurableSet.univ)]
    congr 1; ext ⟨w, y⟩; simp [and_comm]
  have hμ_fin : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [hμ₁_apply _ MeasurableSet.univ]
    exact measure_lt_top P₁ _
  have huniv : μ₁ Set.univ = μ₂ Set.univ := by
    rw [hμ₁_apply _ MeasurableSet.univ, hμ₂_apply _ MeasurableSet.univ]
    have hP₁_E : P₁ (E ×ˢ Set.univ) = ν E := by
      rw [Measure.map_apply hΦ (hE.prod MeasurableSet.univ)]
      have hpre : Φ ⁻¹' (E ×ˢ Set.univ) = (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ ω 0) ⁻¹' E := by
        ext ω; simp [Φ]
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hE,
        TauCeti.Probability.markovChainLaw_map_eval_zero]
    rw [hP₁_E, Measure.prod_prod, measure_univ, mul_one]
  have heq : μ₁ = μ₂ := by
    refine eq_of_map_prefixProj_eq huniv fun n p ↦ ?_
    have hcyl_meas : MeasurableSet
        {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool n y = p} :=
      (TauCeti.Probability.measurable_prefixProj n) (measurableSet_singleton p)
    rw [hμ₁_apply _ hcyl_meas, hμ₂_apply _ hcyl_meas]
    have hpre_p : Prod.map (id : (ℕ → BHSAlphabet) → (ℕ → BHSAlphabet))
        (TauCeti.Probability.prefixProj Bool n) ⁻¹' (E ×ˢ {p}) =
        E ×ˢ {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool n y = p} := by
      ext ⟨w, y⟩; simp
    have hm_map : Measurable (Prod.map (id : (ℕ → BHSAlphabet) → (ℕ → BHSAlphabet))
        (TauCeti.Probability.prefixProj Bool n)) :=
      measurable_id.prodMap (TauCeti.Probability.measurable_prefixProj n)
    rw [← hpre_p, ← Measure.map_apply hm_map (hE.prod (measurableSet_singleton p)),
      ← Measure.map_apply hm_map (hE.prod (measurableSet_singleton p))]
    have hP₁_proj : P₁.map (Prod.map id (TauCeti.Probability.prefixProj Bool n)) =
        ν.prod (bernoulliHomMeasure (Fin n) fairCoinParam) := by
      rw [Measure.map_map hm_map hΦ]
      exact markovChainLaw_map_headY_prefix hrule ν n
    have hP₂_proj : P₂.map (Prod.map id (TauCeti.Probability.prefixProj Bool n)) =
        ν.prod (bernoulliHomMeasure (Fin n) fairCoinParam) := by
      dsimp only [P₂]
      rw [← Measure.map_prod_map ν (bernoulliHomMeasure ℕ fairCoinParam) measurable_id
        (TauCeti.Probability.measurable_prefixProj n), Measure.map_id,
        map_prefixProj_bernoulliHomMeasure]
    rw [hP₁_proj, hP₂_proj]
  rw [← hμ₁_apply F hF, ← hμ₂_apply F hF, heq]

/-- Every `g`-chain for a BHS rule `(S, ξ)` has `y`-marginal
`bernoulliHomMeasure ℕ fairCoinParam`. -/
theorem isGChain_map_y {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ) :
    μ.map (fun w d ↦ (w d).1) = bernoulliHomMeasure ℕ fairCoinParam := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  let g := bhsTransitionFun S ξ
  let hg := hrule.isDoeblinFunction
  let κ := transferKernel g hg
  have hmap_y_meas : Measurable (fun w : ℕ → BHSAlphabet ↦ fun d : ℕ ↦ (w d).1) :=
    measurable_pi_iff.mpr fun d ↦ measurable_fst.comp (measurable_pi_apply d)
  have hprob_y : IsProbabilityMeasure (μ.map (fun w d ↦ (w d).1)) :=
    ⟨by rw [Measure.map_apply hmap_y_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine eq_of_map_prefixProj_eq (by rw [measure_univ, measure_univ]) fun n p ↦ ?_
  cases n with
  | zero =>
    have hcyl : MeasurableSet {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool 0 y = p} :=
      (TauCeti.Probability.measurable_prefixProj 0) (measurableSet_singleton p)
    have h1 : {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool 0 y = p} = Set.univ := by
      ext y; simp [funext_iff]
    rw [Measure.map_apply hmap_y_meas hcyl, h1, preimage_univ, measure_univ, measure_univ]
  | succ n =>
    let m := n + 1
    let ν := μ.map ((TauCeti.Probability.shift BHSAlphabet)^[m])
    have hν_prob : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply (TauCeti.Probability.measurable_shift.iterate m) MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    have hage : (dualTransferOp g hg)^[m] ν = μ := (hμ.2 m (Nat.le_add_left 1 n)).2
    have hmc_eval : (TauCeti.Probability.markovChainLaw ν κ).map (fun ω ↦ ω m) =
        (dualTransferOp g hg)^[m] ν := by
      have hm_eval : ∀ k : ℕ, (TauCeti.Probability.markovChainLaw ν κ).map (fun ω ↦ ω k) =
          (dualTransferOp g hg)^[k] ν := by
        intro k
        induction k with
        | zero => exact TauCeti.Probability.markovChainLaw_map_eval_zero ν κ
        | succ k ih =>
          rw [TauCeti.Probability.markovChainLaw_map_eval_succ, ih, Function.iterate_succ_apply']
          rfl
      exact hm_eval m
    have hμ_pref :
        μ.map (TauCeti.Probability.prefixProj Bool m ∘ fun w d ↦ (w d).1) =
          (TauCeti.Probability.markovChainLaw ν κ).map
            (fun ω ↦ fun k : Fin m ↦ ((ω (m - k.1)) 0).1) := by
      rw [← hage, ← hmc_eval,
        Measure.map_map ((TauCeti.Probability.measurable_prefixProj m).comp hmap_y_meas)
          (measurable_pi_apply m)]
      refine Measure.map_congr ?_
      filter_upwards [ae_shift_markovChainLaw g hg ν] with ω hω
      ext ⟨k, hk⟩
      simp only [Function.comp_apply, TauCeti.Probability.prefixProj_apply]
      have hshift_eq : ∀ (t k : ℕ), (ω (t + k)) k = (ω t) 0 := by
        intro t k
        induction k generalizing t with
        | zero => simp
        | succ k ihk =>
          have h1 : TauCeti.Probability.shift BHSAlphabet (ω (t + (k + 1))) = ω (t + k) := by
            simpa [Nat.add_assoc] using hω (t + k)
          have hk_eq := congrFun h1 k
          simp only [TauCeti.Probability.shift_apply] at hk_eq
          exact hk_eq.trans (ihk t)
      have hmk : (m - k) + k = m := by omega
      have hcoord := hshift_eq (m - k) k
      rw [hmk] at hcoord
      rw [hcoord]
    let e : Fin m ≃ Fin m := Fin.revPerm
    let futHy : (ℕ → (ℕ → BHSAlphabet)) → (Fin m → Bool) := fun ω i ↦ ((ω (i.1 + 1)) 0).1
    have hfutHy : Measurable futHy := measurable_pi_iff.mpr fun i ↦
      measurable_fst.comp ((measurable_pi_apply 0).comp (measurable_pi_apply (i.1 + 1)))
    have hcomp_rev :
        (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ fun k : Fin m ↦ ((ω (m - k.1)) 0).1) =
        MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ Bool) e ∘ futHy := by
      ext ω ⟨k, hk⟩
      have he_symm : (Fin.revPerm.symm ⟨k, hk⟩).1 + 1 = m - k := by
        simp [Fin.revPerm, Fin.rev]; omega
      simp only [Function.comp_apply, futHy]
      have hpc : (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ Bool) e)
          (fun i ↦ (ω (i.1 + 1) 0).1) ⟨k, hk⟩ = (ω ((e.symm ⟨k, hk⟩).1 + 1) 0).1 := by
        conv_lhs =>
          rw [MeasurableEquiv.coe_piCongrLeft, ← e.apply_symm_apply ⟨k, hk⟩,
            Equiv.piCongrLeft_apply_apply (fun _ : Fin m ↦ Bool) e]
      rw [hpc]
      dsimp only [e]
      rw [he_symm]
    have hproj_head :
        (TauCeti.Probability.markovChainLaw ν κ).map futHy =
          bernoulliHomMeasure (Fin m) fairCoinParam := by
      have hm_hy : Measurable (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ (ω 0, futHy ω)) :=
        (measurable_pi_apply 0).prodMk hfutHy
      have h := congrArg (fun M : Measure ((ℕ → BHSAlphabet) × (Fin m → Bool)) ↦ M.map Prod.snd)
        (markovChainLaw_map_headY_prefix hrule ν m)
      rw [Measure.map_map measurable_snd hm_hy] at h
      change (TauCeti.Probability.markovChainLaw ν κ).map futHy =
        (ν.prod (bernoulliHomMeasure (Fin m) fairCoinParam)).snd at h
      rwa [Measure.snd_prod] at h
    have hfin_eq :
        μ.map (TauCeti.Probability.prefixProj Bool m ∘ fun w d ↦ (w d).1) =
          bernoulliHomMeasure (Fin m) fairCoinParam := by
      rw [hμ_pref, hcomp_rev, ← Measure.map_map (MeasurableEquiv.measurable _) hfutHy,
        hproj_head, bernoulliHomMeasure_def]
      exact map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ fairCoinParam) e
    have hcyl_meas : MeasurableSet
        {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool m y = p} :=
      (TauCeti.Probability.measurable_prefixProj m) (measurableSet_singleton p)
    have hlhs :
        μ ((fun w d ↦ (w d).1) ⁻¹' {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool m y = p}) =
          (μ.map (TauCeti.Probability.prefixProj Bool m ∘ fun w d ↦ (w d).1)) {p} := by
      rw [Measure.map_apply ((TauCeti.Probability.measurable_prefixProj m).comp hmap_y_meas)
        (measurableSet_singleton p)]
      rfl
    rw [Measure.map_apply hmap_y_meas hcyl_meas, hlhs, hfin_eq, bernoulliHomMeasure_fin_singleton]
    exact (bernoulliHomMeasure_prefixProj (n + 1) p).symm

/-- Splicing a backward one-sided history `w : ℕ → BHSAlphabet` (on `j ≤ 0`) and a future binary
sequence `yf : ℕ → Bool` (on `j ≥ 1`) into a two-sided sequence `ℤ → Bool`. -/
@[expose] def spliceY (w : ℕ → BHSAlphabet) (yf : ℕ → Bool) : ℤ → Bool
  | Int.ofNat 0 => (w 0).1
  | Int.ofNat (m + 1) => yf m
  | Int.negSucc m => (w (m + 1)).1

@[simp]
theorem spliceY_zero (w : ℕ → BHSAlphabet) (yf : ℕ → Bool) :
    spliceY w yf 0 = (w 0).1 := rfl

@[simp]
theorem spliceY_succ (w : ℕ → BHSAlphabet) (yf : ℕ → Bool) (m : ℕ) :
    spliceY w yf ((m : ℤ) + 1) = yf m := by
  change spliceY w yf ((m + 1 : ℕ) : ℤ) = yf m
  rfl

@[simp]
theorem spliceY_negSucc (w : ℕ → BHSAlphabet) (yf : ℕ → Bool) (m : ℕ) :
    spliceY w yf (Int.negSucc m) = (w (m + 1)).1 := rfl

lemma spliceY_neg_nat (w : ℕ → BHSAlphabet) (yf : ℕ → Bool) (d : ℕ) :
    spliceY w yf (-(d : ℤ)) = (w d).1 := by
  cases d with
  | zero => rfl
  | succ m =>
    have h : -((m + 1 : ℕ) : ℤ) = Int.negSucc m := rfl
    rw [h, spliceY_negSucc]

lemma measurable_spliceY :
    Measurable (fun p : (ℕ → BHSAlphabet) × (ℕ → Bool) ↦ spliceY p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  cases j with
  | ofNat n =>
    cases n with
    | zero => exact measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)
    | succ m => exact (measurable_pi_apply m).comp measurable_snd
  | negSucc m => exact measurable_fst.comp ((measurable_pi_apply (m + 1)).comp measurable_fst)

/-- Joint law of `(twoSidedBackwardProj z, fun j ↦ (z j).1)` under `twoSidedGChainLaw`. -/
theorem twoSidedGChainLaw_map_backward_and_y {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (μ : Measure (ℕ → BHSAlphabet)) [IsProbabilityMeasure μ] :
    (twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ).map
        (fun z : ℤ → BHSAlphabet ↦ (twoSidedBackwardProj z, fun j : ℤ ↦ (z j).1)) =
      (μ.prod (bernoulliHomMeasure ℕ fairCoinParam)).map
        (fun p : (ℕ → BHSAlphabet) × (ℕ → Bool) ↦ (p.1, spliceY p.1 p.2)) := by
  have hm1 : Measurable
      (fun z : ℤ → BHSAlphabet ↦ (twoSidedBackwardProj z, fun j : ℤ ↦ (z j).1)) :=
    measurable_twoSidedBackwardProj.prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))
  have hm2 : Measurable (fun p : (ℕ → BHSAlphabet) × (ℕ → Bool) ↦ (p.1, spliceY p.1 p.2)) :=
    measurable_fst.prodMk measurable_spliceY
  rw [twoSidedGChainLaw_def, Measure.map_map hm1 measurable_twoSidedPath,
    ← markovChainLaw_map_evalZero_futY hrule μ,
    Measure.map_map hm2 ((measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun m ↦ measurable_fst.comp
        ((measurable_pi_apply 0).comp (measurable_pi_apply (m + 1)))))]
  congr 1
  funext ω
  refine Prod.ext (twoSidedBackwardProj_comp_twoSidedPath ω) (funext fun j ↦ ?_)
  cases j with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m => rfl
  | negSucc m => rfl

private lemma piCongrLeft_bool_apply {α β : Type*} (e' : α ≃ β) (f : α → Bool) (b : β) :
    MeasurableEquiv.piCongrLeft (fun _ : β ↦ Bool) e' f b = f (e'.symm b) := by
  conv_lhs =>
    rw [MeasurableEquiv.coe_piCongrLeft, ← e'.apply_symm_apply b,
      Equiv.piCongrLeft_apply_apply (fun _ : β ↦ Bool) e' f (e'.symm b)]

/-- Under any `g`-chain `μ` of a BHS rule, the full two-sided `y`-sequence in `twoSidedGChainLaw`
has law `bernoulliHomMeasure ℤ fairCoinParam`. -/
theorem twoSidedGChainLaw_map_y {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ) :
    (twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ).map
        (fun z : ℤ → BHSAlphabet ↦ fun j : ℤ ↦ (z j).1) =
      bernoulliHomMeasure ℤ fairCoinParam := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  let spliceY' : (ℕ → Bool) × (ℕ → Bool) → (ℤ → Bool) := fun p j ↦ match j with
    | Int.ofNat 0 => p.1 0
    | Int.ofNat (m + 1) => p.2 m
    | Int.negSucc m => p.1 (m + 1)
  have hmap_y :
      (twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ).map
          (fun z : ℤ → BHSAlphabet ↦ fun j : ℤ ↦ (z j).1) =
        ((bernoulliHomMeasure ℕ fairCoinParam).prod (bernoulliHomMeasure ℕ fairCoinParam)).map
          spliceY' := by
    have hm_back_y : Measurable
        (fun z : ℤ → BHSAlphabet ↦ (twoSidedBackwardProj z, fun j : ℤ ↦ (z j).1)) :=
      measurable_twoSidedBackwardProj.prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))
    have hm_sp : Measurable (fun p : (ℕ → BHSAlphabet) × (ℕ → Bool) ↦ (p.1, spliceY p.1 p.2)) :=
      measurable_fst.prodMk measurable_spliceY
    have h1 := congrArg (fun M : Measure ((ℕ → BHSAlphabet) × (ℤ → Bool)) ↦ M.map Prod.snd)
      (twoSidedGChainLaw_map_backward_and_y hrule μ)
    rw [Measure.map_map measurable_snd hm_back_y, Measure.map_map measurable_snd hm_sp] at h1
    change (twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ).map
        (fun z j ↦ (z j).1) =
      (μ.prod (bernoulliHomMeasure ℕ fairCoinParam)).map
        (fun p : (ℕ → BHSAlphabet) × (ℕ → Bool) ↦ spliceY p.1 p.2) at h1
    have hcomp :
        (fun p : (ℕ → BHSAlphabet) × (ℕ → Bool) ↦ spliceY p.1 p.2) =
        spliceY' ∘ Prod.map (fun w d ↦ (w d).1) id := by
      funext ⟨w, yf⟩
      funext j
      cases j with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ m => rfl
      | negSucc m => rfl
    have hm_y : Measurable (fun w : ℕ → BHSAlphabet ↦ fun d : ℕ ↦ (w d).1) :=
      measurable_pi_iff.mpr fun d ↦ measurable_fst.comp (measurable_pi_apply d)
    have hm_sp' : Measurable spliceY' := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      cases j with
      | ofNat n =>
        cases n with
        | zero => exact (measurable_pi_apply 0).comp measurable_fst
        | succ m => exact (measurable_pi_apply m).comp measurable_snd
      | negSucc m => exact (measurable_pi_apply (m + 1)).comp measurable_fst
    rw [h1, hcomp, ← Measure.map_map hm_sp' (hm_y.prodMap measurable_id),
      ← Measure.map_prod_map μ (bernoulliHomMeasure ℕ fairCoinParam) hm_y measurable_id,
      Measure.map_id, isGChain_map_y hrule hμ]
  rw [hmap_y]
  let S₀ : Set ℤ := {j : ℤ | j ≤ 0}
  let eL : ℕ ≃ S₀ :=
    { toFun := fun d ↦ ⟨-(d : ℤ), by change -(d : ℤ) ≤ 0; omega⟩
      invFun := fun j ↦ (-j.1).toNat
      left_inv := fun d ↦ by simp
      right_inv := fun ⟨j, hj⟩ ↦ by
        refine Subtype.ext ?_
        have hj' : j ≤ 0 := hj
        change -(((-j).toNat : ℕ) : ℤ) = j
        omega }
  let eR : ℕ ≃ (S₀ᶜ : Set ℤ) :=
    { toFun := fun m ↦ ⟨(m : ℤ) + 1, by simp only [S₀, mem_compl_iff, mem_ofPred_eq]; omega⟩
      invFun := fun j ↦ (j.1 - 1).toNat
      left_inv := fun m ↦ by simp
      right_inv := fun ⟨j, hj⟩ ↦ by
        refine Subtype.ext ?_
        have hj' : ¬ j ≤ 0 := by simpa [S₀] using hj
        change ((j - 1).toNat : ℤ) + 1 = j
        omega }
  have hcomp_eq : spliceY' =
      (splitSetMeasurableEquiv S₀).symm ∘
        Prod.map (MeasurableEquiv.piCongrLeft (fun _ : S₀ ↦ Bool) eL)
          (MeasurableEquiv.piCongrLeft (fun _ : (S₀ᶜ : Set ℤ) ↦ Bool) eR) := by
    funext ⟨yb, yf⟩
    funext j
    by_cases hj : j ∈ S₀
    · rw [Function.comp_apply, splitSetMeasurableEquiv_symm_apply_of_mem S₀ _ hj]
      simp only [Prod.map_apply, piCongrLeft_bool_apply]
      cases j with
      | ofNat n =>
        cases n with
        | zero =>
          have hes : eL.symm ⟨0, hj⟩ = 0 := by simp [eL]
          change yb 0 = yb (eL.symm ⟨0, hj⟩)
          rw [hes]
        | succ m => exfalso; simp [S₀] at hj; omega
      | negSucc m =>
        have hes : eL.symm ⟨Int.negSucc m, hj⟩ = m + 1 := by simp [eL]
        change yb (m + 1) = yb (eL.symm ⟨Int.negSucc m, hj⟩)
        rw [hes]
    · rw [Function.comp_apply, splitSetMeasurableEquiv_symm_apply_of_notMem S₀ _ hj]
      simp only [Prod.map_apply, piCongrLeft_bool_apply]
      cases j with
      | ofNat n =>
        cases n with
        | zero => exfalso; apply hj; simp [S₀]
        | succ m =>
          have hes : eR.symm ⟨Int.ofNat (m + 1), hj⟩ = m := by simp [eR]
          change yf m = yf (eR.symm ⟨Int.ofNat (m + 1), hj⟩)
          rw [hes]
      | negSucc m => exfalso; apply hj; simp [S₀]; omega
  rw [hcomp_eq, ← Measure.map_map (splitSetMeasurableEquiv S₀).symm.measurable
      ((MeasurableEquiv.measurable _).prodMap (MeasurableEquiv.measurable _)),
    ← Measure.map_prod_map (bernoulliHomMeasure ℕ fairCoinParam)
      (bernoulliHomMeasure ℕ fairCoinParam) (MeasurableEquiv.measurable _)
      (MeasurableEquiv.measurable _),
    bernoulliHomMeasure_def]
  have hL : (bernoulliProdMeasure (fun _ : ℕ ↦ fairCoinParam)).map
      (MeasurableEquiv.piCongrLeft (fun _ : S₀ ↦ Bool) eL) =
      bernoulliProdMeasure (fun _ : S₀ ↦ fairCoinParam) :=
    map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ fairCoinParam) eL
  have hR : (bernoulliProdMeasure (fun _ : ℕ ↦ fairCoinParam)).map
      (MeasurableEquiv.piCongrLeft (fun _ : (S₀ᶜ : Set ℤ) ↦ Bool) eR) =
      bernoulliProdMeasure (fun _ : (S₀ᶜ : Set ℤ) ↦ fairCoinParam) :=
    map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ fairCoinParam) eR
  rw [hL, hR,
    (measurePreserving_splitSetMeasurableEquiv (fun _ ↦ fairCoinParam) S₀).symm.map_eq,
    ← bernoulliHomMeasure_def]

end BHSYMarginal

end Papers.arxiv_2303_13891
