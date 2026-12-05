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

public import Papers.arxiv_2305_02826.BayesianInference
public import Papers.arxiv_2305_02826.DistTransducers
public import Papers.arxiv_2305_02826.SequenceFiltering

/-!
# Concrete Non-Degenerate Filtering Witnesses in `Dist`

Concrete, non-degenerate witnesses in the strongly representable Markov category `Dist.{0}`
(finitely supported real probability distributions) for Bayesian filtering, Jacobs' filtering
equations, belief-MDP stochasticity, expected-behaviour monad algebras, finite-sequence
filtering, conjugate priors, and exchangeability (`arXiv:2305.02826v2`, Section 2, Section 2.1,
Section 3, Appendix A.3, and Appendix A.4), verified under standard Lean axioms.

## Main declarations

* `bernBoolDist`, `uniformBoolDist`, `bscDist`, `noisyBitCombDist`:
  Bernoulli distributions on `Bool`, the binary symmetric channel `bscDist` with crossover
  probability `1 / 4`, and the hidden-state noisy-observation comb machine `noisyBitCombDist`.
* `not_deterministic_bscDist`, `not_deterministic_beliefMDP_noisyBitCombDist`:
  non-determinism of `bscDist` and non-determinism of `(beliefMDP noisyBitCombDist).step` at the
  uniform prior (`act2023.tex`, line 1483).
* `bscPosteriorProb`, `bscBayesInv`, `isBayesianInverse_bscBayesInv`,
  `isConjugatePrior_bscDist`, `noisyBitPriorGenerator`,
  `exists_hom_bayesianFilter_noisyBitPriorGenerator`, `isExchangeable_noisyBitCombDist`,
  `isExchangeable_bayesianFilter_noisyBitCombDist`, `isGASEq₂_twoStepBayes_swap_bscDist`:
  explicit closed-form universal Bayesian inverse, conjugate prior, and exchangeability
  witnesses (`act2023.tex`, Section 2.1 and Appendix A.4).
* `noisyBitInterpretationComb`, `exists_hom_bayesianFilterComb_noisyBit`,
  `jacobs_filtering_eq_noisyBit`, `noisyBitInterpretationMealy`,
  `jacobs_filtering_mealy_eq_noisyBit`, `transducerExpectedBehaviourAlgebra_a_apply`,
  `noisyBitExpectedBehaviourAlgebra`, `nonempty_unique_hom_transducerDist_noisyBit`:
  non-degenerate comb and Mealy interpretation-map witnesses for Jacobs' filtering equations,
  the Eilenberg–Moore expected-behaviour algebra, and transducer terminality on
  `transducerUnifilarCombDist` (`act2023.tex`, Section 2 and Section 3).
* `isConditional_seqJointRun_noisyBit_two`, `isGASEq₂_detLift_chainedUpdate_noisyBit_two`,
  `prob_noisyBit_seqStep_two_true_false`, `prob_noisyBit_seqStep_two_true_true`,
  `not_deterministic_noisyBit_seqStep_two`:
  two-step sequential Bayesian filtering and exact transition probabilities (`act2023.tex`,
  Appendix A.3).
-/

public noncomputable section

universe u

namespace Papers.arxiv_2305_02826

open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory Convexity TauCeti

/-! ### 1. Bernoulli distributions and the binary symmetric channel in `Dist.{0}` -/

private lemma finsupp_sum_bool (a b : ℝ) :
    (Finsupp.single true a + Finsupp.single false b).sum (fun _ r ↦ r) = a + b := by
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl]

private lemma bool_simplex_weights_sum (p : StdSimplex ℝ Bool) :
    p.weights true + p.weights false = 1 := by
  have htot := p.total
  rw [Finsupp.sum] at htot
  have huniv : p.support ⊆ ({true, false} : Finset Bool) := fun b _ ↦ by
    cases b <;> simp
  have hsum :=
    (Finset.sum_subset huniv fun b _ hb ↦ Finsupp.notMem_support_iff.mp hb).symm.trans htot
  rwa [Finset.sum_pair (by decide)] at hsum

private lemma comonObj_tensor_comul_eq {C : Type*} [Category C] [MonoidalCategory C]
    [MarkovCategory C] (X Y : C) :
    @ComonObj.comul C _ _ (X ⊗ Y) (Comon.instComonObjTensorObj X Y) =
      @ComonObj.comul C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) := by
  rw [Comon.tensorObj_comul, copy_tensor]

private lemma isGASEq_of_deterministic {C : Type*} [Category C] [MonoidalCategory C]
    [MarkovCategory C] {A B X Y : C} (p : A ⟶ X) (u : X ⊗ (B ⊗ A) ⟶ Y) [Deterministic u] :
    IsGASEq p (u ≫ Δ[Y]) (Δ[X ⊗ (B ⊗ A)] ≫ (u ⊗ₘ u)) := by
  rw [isGASEq_def, Deterministic.copy_natural u]
  congr 3
  rw [Comon.tensorObj_comul, Comon.tensorObj_comul, copy_tensor, copy_tensor]

private lemma isGASEq₂_of_deterministic {C : Type*} [Category C] [MonoidalCategory C]
    [MarkovCategory C] {A X Y : C} (p : A ⟶ X) (u : X ⊗ A ⟶ Y) [Deterministic u] :
    IsGASEq₂ p (u ≫ Δ[Y]) (Δ[X ⊗ A] ≫ (u ⊗ₘ u)) := by
  rw [isGASEq₂_def, Deterministic.copy_natural u]
  congr 3
  exact (comonObj_tensor_comul_eq X A).symm

/-- Bernoulli distribution on `Bool` assigning probability `r` to `true` and `1 - r` to `false`. -/
def bernBoolDist (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : StdSimplex ℝ Bool where
  weights := Finsupp.single true r + Finsupp.single false (1 - r)
  nonneg b := by
    cases b
    · simp [hr1]
    · simp [hr0]
  total := by
    rw [finsupp_sum_bool, add_sub_cancel]

@[simp] theorem weights_bernBoolDist_true (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (bernBoolDist r hr0 hr1).weights true = r := by
  simp [bernBoolDist]

@[simp] theorem weights_bernBoolDist_false (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (bernBoolDist r hr0 hr1).weights false = 1 - r := by
  simp [bernBoolDist]

/-- Uniform probability distribution `(1/2, 1/2)` on `Bool`. -/
def uniformBoolDist : StdSimplex ℝ Bool :=
  bernBoolDist (1 / 2) (by norm_num) (by norm_num)

@[simp] theorem weights_uniformBoolDist_true : uniformBoolDist.weights true = 1 / 2 := by
  simp [uniformBoolDist]

@[simp] theorem weights_uniformBoolDist_false : uniformBoolDist.weights false = 1 / 2 := by
  simp [uniformBoolDist]; norm_num

/-- Binary symmetric channel `Dist.of Bool ⟶ Dist.of Bool` preserving the bit with probability
`3 / 4` and flipping it with probability `1 / 4`. -/
def bscDist : Dist.of Bool ⟶ Dist.of Bool :=
  Dist.homMk (fun b : Bool ↦
    bernBoolDist (if b then 3 / 4 else 1 / 4)
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))

@[simp] theorem prob_bscDist_true_true : Dist.prob bscDist true true = 3 / 4 := by
  rw [Dist.prob_def]; simp [bscDist]

@[simp] theorem prob_bscDist_true_false : Dist.prob bscDist true false = 1 / 4 := by
  rw [Dist.prob_def]; simp [bscDist]; norm_num

@[simp] theorem prob_bscDist_false_true : Dist.prob bscDist false true = 1 / 4 := by
  rw [Dist.prob_def]; simp [bscDist]

@[simp] theorem prob_bscDist_false_false : Dist.prob bscDist false false = 3 / 4 := by
  rw [Dist.prob_def]; simp [bscDist]; norm_num

/-- `bscDist` is genuinely stochastic (not deterministic in `Dist.{0}`). -/
theorem not_deterministic_bscDist : ¬ Deterministic bscDist := by
  rw [deterministic_dist_iff]
  intro h
  obtain ⟨y, hy⟩ := h true
  have hw := congr_arg (fun q : StdSimplex ℝ Bool ↦ q.weights true) hy
  have h1 : (bscDist.of true).weights true = 3 / 4 := prob_bscDist_true_true
  rw [h1, StdSimplex.weights_single, Finsupp.single_apply] at hw
  by_cases hy_eq : y = true
  · simp [hy_eq] at hw; norm_num at hw
  · simp [hy_eq] at hw

/-- The static hidden-bit noisy-observation comb machine in `Dist.{0}` with input `Dist.of PUnit`,
state `Dist.of Bool`, and output `Dist.of Bool`, equal on the nose to `statModelComb bscDist`. -/
@[expose] def noisyBitCombDist : CombMachine Dist.{0} (Dist.of PUnit) (Dist.of Bool) where
  state := Dist.of Bool
  step := (λ_ (Dist.of Bool)).hom ≫ Δ[Dist.of Bool] ≫ (bscDist ⊗ₘ 𝟙 (Dist.of Bool))
  readout := bscDist
  marginalFst_step := (statModelComb bscDist).marginalFst_step

/-- Definitional identification `noisyBitCombDist = statModelComb bscDist`. -/
theorem noisyBitCombDist_eq_statModelComb :
    noisyBitCombDist = statModelComb bscDist := rfl

private lemma weights_map_pair_snd (w : StdSimplex ℝ Bool) (s o s' : Bool) :
    (w.map (·, s)).weights (o, s') = if s' = s then w.weights o else 0 := by
  rw [StdSimplex.weights_map]
  by_cases hs : s' = s
  · subst hs
    have hinj : Function.Injective (fun b : Bool ↦ (b, s')) := fun _ _ h ↦ (Prod.mk.inj h).1
    rw [show (if s' = s' then w.weights o else 0) = w.weights o from by simp,
      show (o, s') = (fun b : Bool ↦ (b, s')) o from rfl,
      Finsupp.mapDomain_apply_of_injective hinj]
  · have hnot : (o, s') ∉ Set.range (fun b : Bool ↦ (b, s)) := by
      rintro ⟨b, hb⟩; exact hs (Prod.mk.inj hb).2.symm
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]

private lemma noisyBitCombDist_step_of (s : Bool) :
    (noisyBitCombDist.step : Dist.of PUnit ⊗ Dist.of Bool ⟶ Dist.of Bool ⊗ Dist.of Bool).of
      (PUnit.unit, s) = (bscDist.of s).map (·, s) := by
  change ((Dist.detMk (Prod.snd : PUnit × Bool → Bool) ≫ Dist.detMk (fun x ↦ (x, x)) ≫
    (bscDist ⊗ₘ 𝟙 (Dist.of Bool))).of (PUnit.unit, s)) = _
  rw [Dist.detMk_comp, Dist.detMk_comp, Dist.homMk_of, TypeCat.ofHom_apply]
  change Dist.prodDist (bscDist.of s) (StdSimplex.single s) = _
  ext ⟨o', s'⟩
  rw [Dist.weights_prodDist, StdSimplex.weights_single, Finsupp.single_apply, weights_map_pair_snd]
  by_cases hs : s' = s <;> simp [hs, Ne.symm]

private lemma prob_noisyBit_joint (p : StdSimplex ℝ Bool) (o s : Bool) :
    Dist.prob ((𝟙 (Dist.of PUnit) ⊗ₘ samp (Dist.of Bool)) ≫
      (noisyBitCombDist.step : Dist.of PUnit ⊗ Dist.of Bool ⟶ Dist.of Bool ⊗ Dist.of Bool))
      (PUnit.unit, p) (o, s) = p.weights s * Dist.prob bscDist s o := by
  let st : Dist.of PUnit ⊗ Dist.of Bool ⟶ Dist.of Bool ⊗ Dist.of Bool := noisyBitCombDist.step
  have hcomp :
      (((𝟙 (Dist.of PUnit) ⊗ₘ samp (Dist.of Bool)) ≫ st).of (PUnit.unit, p)) =
      stdSimplexBind p (fun s' ↦ (bscDist.of s').map (·, s')) := by
    rw [Dist.comp_of_apply, ← Dist.detMk_id (Dist.of PUnit), tensorHom_dist_eq,
      Dist.homMk_of, TypeCat.ofHom_apply]
    dsimp only
    have hprod :
        Dist.prodDist ((Dist.detMk (id : PUnit → PUnit)).of PUnit.unit)
          ((samp (Dist.of Bool)).of p) = p.map (PUnit.unit, ·) := by
      rw [Dist.detMk_of, samp_dist_of]
      ext ⟨u, s'⟩; simp [Dist.weights_prodDist]
    rw [hprod, stdSimplexBind_map]
    refine congr_arg (stdSimplexBind p) (funext fun s' ↦ noisyBitCombDist_step_of s')
  change (((𝟙 (Dist.of PUnit) ⊗ₘ samp (Dist.of Bool)) ≫ st).of (PUnit.unit, p)).weights (o, s) = _
  rw [hcomp, weights_stdSimplexBind_apply, Finsupp.sum]
  have huniv : p.support ⊆ ({true, false} : Finset Bool) := fun b _ ↦ by
    cases b <;> simp
  refine (Finset.sum_subset huniv fun b _ hb ↦ ?_).trans ?_
  · simp [Finsupp.notMem_support_iff.mp hb]
  · rw [Finset.sum_pair (by decide), weights_map_pair_snd, weights_map_pair_snd, Dist.prob_def]
    cases s <;> simp

/-! ### 2. Belief MDP non-determinism (`act2023.tex`, line 1483) -/

/-- The belief MDP transition `(beliefMDP noisyBitCombDist).step` is stochastic (not
deterministic in `Dist.{0}`): from the uniform prior `(1/2, 1/2)`, observations `true` and
`false` occur with probability `1/2` each and update the belief to distinct posteriors
`(3/4, 1/4)` and `(1/4, 3/4)`. -/
theorem not_deterministic_beliefMDP_noisyBitCombDist :
    ¬ Deterministic (beliefMDP noisyBitCombDist).step := by
  let f : Dist.of PUnit ⊗ distObj (Dist.of Bool) ⟶ Dist.of Bool ⊗ Dist.of Bool :=
    (𝟙 (Dist.of PUnit) ⊗ₘ samp (Dist.of Bool)) ≫ noisyBitCombDist.step
  let a0 : PUnit × StdSimplex ℝ Bool := (PUnit.unit, uniformBoolDist)
  have hjoint : ∀ o s : Bool,
      Dist.prob f a0 (o, s) = uniformBoolDist.weights s * Dist.prob bscDist s o :=
    fun o s ↦ prob_noisyBit_joint uniformBoolDist o s
  have hmarg : ∀ o : Bool, Dist.prob (marginalFst f) a0 o = 1 / 2 := by
    intro o
    let w0 : StdSimplex ℝ (Bool × Bool) := f.of a0
    rw [Dist.prob_def, marginalFst_dist_of]
    change (w0.map Prod.fst).weights o = 1 / 2
    rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    have huniv : w0.support ⊆
        ({(true, true), (true, false), (false, true), (false, false)} : Finset (Bool × Bool)) :=
      fun z _ ↦ by rcases z with ⟨_ | _, _ | _⟩ <;> simp
    refine (Finset.sum_subset huniv fun z _ hz ↦ ?_).trans ?_
    · simp [Finsupp.notMem_support_iff.mp hz]
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h00 : w0.weights (false, false) = 3 / 8 := by
        change Dist.prob f a0 (false, false) = 3 / 8
        rw [hjoint]; simp; norm_num
      have h01 : w0.weights (false, true) = 1 / 8 := by
        change Dist.prob f a0 (false, true) = 1 / 8
        rw [hjoint]; simp; norm_num
      have h10 : w0.weights (true, false) = 1 / 8 := by
        change Dist.prob f a0 (true, false) = 1 / 8
        rw [hjoint]; simp; norm_num
      have h11 : w0.weights (true, true) = 3 / 8 := by
        change Dist.prob f a0 (true, true) = 3 / 8
        rw [hjoint]; simp; norm_num
      rw [h11, h10, h01, h00]
      cases o <;> simp <;> norm_num
  have hpos_true : 0 < Dist.prob (marginalFst f) a0 true := by rw [hmarg]; norm_num
  have hne_slice : distCondSlice f a0 true ≠ distCondSlice f a0 false := by
    intro heq
    have hw := congr_arg (fun q : StdSimplex ℝ Bool ↦ q.weights true) heq
    rw [weights_distCondSlice_of_pos f hpos_true true,
      weights_distCondSlice_of_pos f (by rw [hmarg]; norm_num) true, hmarg, hmarg] at hw
    have h1 : Dist.prob f a0 (true, true) = 3 / 8 := by
      rw [hjoint]; simp; norm_num
    have h2 : Dist.prob f a0 (false, true) = 1 / 8 := by
      rw [hjoint]; simp; norm_num
    rw [h1, h2] at hw; norm_num at hw
  have hstep_prob :
      Dist.prob (beliefMDP noisyBitCombDist).step a0 (PUnit.unit, distCondSlice f a0 true) =
        1 / 2 := by
    let g : Bool → PUnit × StdSimplex ℝ Bool := fun o ↦ (PUnit.unit, distCondSlice f a0 o)
    have hstep_eq :
        ((marginalSnd (distCondDist f) ≫ (λ_ (distObj (Dist.of Bool))).inv).of a0) =
          ((marginalFst f).of a0).map g := by
      rw [leftUnitor_inv_dist_eq, Dist.comp_detMk, Dist.homMk_of, TypeCat.ofHom_apply,
        marginalSnd_dist_of]
      change (((distCondDist f).of a0).map Prod.snd).map (PUnit.unit, ·) = _
      rw [distCondDist_def, Dist.homMk_of, TypeCat.ofHom_apply, StdSimplex.map_map,
        StdSimplex.map_map]
    have hinj : Function.Injective g := by
      intro o₁ o₂ h
      cases o₁ <;> cases o₂
      · rfl
      · exact absurd (Prod.mk.inj h).2 hne_slice.symm
      · exact absurd (Prod.mk.inj h).2 hne_slice
      · rfl
    change ((marginalSnd (distCondDist f) ≫
      (λ_ (distObj (Dist.of Bool))).inv).of a0).weights (g true) = 1 / 2
    rw [hstep_eq, StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hinj]
    exact hmarg true
  classical
  rw [deterministic_dist_iff]
  intro hdet
  obtain ⟨y, hy⟩ := hdet a0
  let y' : PUnit × StdSimplex ℝ Bool := y
  have hw := congr_arg
    (fun q : StdSimplex ℝ (PUnit × StdSimplex ℝ Bool) ↦
      q.weights (PUnit.unit, distCondSlice f a0 true)) hy
  change Dist.prob (beliefMDP noisyBitCombDist).step a0 (PUnit.unit, distCondSlice f a0 true) =
    (StdSimplex.single y').weights (PUnit.unit, distCondSlice f a0 true) at hw
  rw [hstep_prob, StdSimplex.weights_single, Finsupp.single_apply] at hw
  by_cases hy_eq : y' = (PUnit.unit, distCondSlice f a0 true)
  · simp [hy_eq] at hw
  · simp [hy_eq] at hw

/-! ### 3. Closed-form Bayesian inverse, conjugate prior, and exchangeability (`Section 2.1`,
  `A.4`) -/

/-- Closed-form posterior probability `P(S = true | O = o, prior = p)` for the binary symmetric
channel `bscDist`. -/
def bscPosteriorProb (o : Bool) (p : StdSimplex ℝ Bool) : ℝ :=
  match o with
  | true => (3 * p.weights true) / (3 * p.weights true + p.weights false)
  | false => p.weights true / (p.weights true + 3 * p.weights false)

private lemma bscPosteriorProb_denom_true_pos (p : StdSimplex ℝ Bool) :
    0 < 3 * p.weights true + p.weights false := by
  have hsum := bool_simplex_weights_sum p
  have ht : 0 ≤ p.weights true := p.nonneg true
  linarith

private lemma bscPosteriorProb_denom_false_pos (p : StdSimplex ℝ Bool) :
    0 < p.weights true + 3 * p.weights false := by
  have hsum := bool_simplex_weights_sum p
  have hf : 0 ≤ p.weights false := p.nonneg false
  linarith

/-- Nonnegativity of `bscPosteriorProb`. -/
theorem bscPosteriorProb_nonneg (o : Bool) (p : StdSimplex ℝ Bool) :
    0 ≤ bscPosteriorProb o p := by
  have ht : 0 ≤ p.weights true := p.nonneg true
  cases o
  · exact div_nonneg ht (bscPosteriorProb_denom_false_pos p).le
  · exact div_nonneg (by linarith) (bscPosteriorProb_denom_true_pos p).le

/-- Upper bound `bscPosteriorProb o p ≤ 1`. -/
theorem bscPosteriorProb_le_one (o : Bool) (p : StdSimplex ℝ Bool) :
    bscPosteriorProb o p ≤ 1 := by
  have hf : 0 ≤ p.weights false := p.nonneg false
  cases o
  · rw [bscPosteriorProb, div_le_one (bscPosteriorProb_denom_false_pos p)]
    linarith
  · rw [bscPosteriorProb, div_le_one (bscPosteriorProb_denom_true_pos p)]
    linarith

/-- Explicit universal Bayesian inverse `bscBayesInv : Dist.of Bool ⊗ distObj (Dist.of Bool) ⟶
Dist.of Bool` of `bscDist` with respect to `samp (Dist.of Bool)`. -/
def bscBayesInv : Dist.of Bool ⊗ distObj (Dist.of Bool) ⟶ Dist.of Bool :=
  Dist.homMk (fun op : Bool × StdSimplex ℝ Bool ↦
    bernBoolDist (bscPosteriorProb op.1 op.2)
      (bscPosteriorProb_nonneg op.1 op.2) (bscPosteriorProb_le_one op.1 op.2))

@[simp] theorem prob_bscBayesInv_true (o : Bool) (p : StdSimplex ℝ Bool) :
    Dist.prob bscBayesInv (o, p) true = bscPosteriorProb o p := by
  rw [Dist.prob_def]
  dsimp only [bscBayesInv]
  rw [Dist.homMk_of, TypeCat.ofHom_apply]
  exact weights_bernBoolDist_true _ _ _

@[simp] theorem prob_bscBayesInv_false (o : Bool) (p : StdSimplex ℝ Bool) :
    Dist.prob bscBayesInv (o, p) false = 1 - bscPosteriorProb o p := by
  rw [Dist.prob_def]
  dsimp only [bscBayesInv]
  rw [Dist.homMk_of, TypeCat.ofHom_apply]
  exact weights_bernBoolDist_false _ _ _

/-- `bscBayesInv` is a universal Bayesian inverse of `bscDist` with respect to
`samp (Dist.of Bool)`. -/
theorem isBayesianInverse_bscBayesInv :
    IsBayesianInverse (samp (Dist.of Bool)) bscDist bscBayesInv := by
  rw [isBayesianInverse_samp_iff]
  refine Dist.ext_prob fun (p : StdSimplex ℝ Bool) os ↦ ?_
  rcases os with ⟨o, s⟩
  have hlhs :
      Dist.prob (samp (Dist.of Bool) ≫ Δ[Dist.of Bool] ≫ (bscDist ⊗ₘ 𝟙 (Dist.of Bool))) p (o, s) =
        p.weights s * Dist.prob bscDist s o := by
    have hcomp :
        (samp (Dist.of Bool) ≫ Δ[Dist.of Bool] ≫ (bscDist ⊗ₘ 𝟙 (Dist.of Bool))).of p =
          stdSimplexBind p (fun s' ↦ (bscDist.of s').map (·, s')) := by
      rw [Dist.comp_of_apply, samp_dist_of]
      refine congr_arg (stdSimplexBind p) (funext fun s' ↦ ?_)
      have h1 := noisyBitCombDist_step_of s'
      dsimp only [noisyBitCombDist] at h1
      rw [leftUnitor_hom_dist_eq, Dist.detMk_comp] at h1
      exact h1
    change ((samp (Dist.of Bool) ≫ Δ[Dist.of Bool] ≫ (bscDist ⊗ₘ 𝟙 (Dist.of Bool))).of p).weights
      (o, s) = _
    rw [hcomp, weights_stdSimplexBind_apply, Finsupp.sum]
    have huniv : p.support ⊆ ({true, false} : Finset Bool) := fun b _ ↦ by
      cases b <;> simp
    refine (Finset.sum_subset huniv fun b _ hb ↦ ?_).trans ?_
    · simp [Finsupp.notMem_support_iff.mp hb]
    · rw [Finset.sum_pair (by decide), weights_map_pair_snd, weights_map_pair_snd, Dist.prob_def]
      cases s <;> simp
  have hmarg :
      Dist.prob (distMap bscDist ≫ samp (Dist.of Bool)) p o =
        p.weights true * Dist.prob bscDist true o +
          p.weights false * Dist.prob bscDist false o := by
    rw [Dist.prob_def, Dist.comp_of_apply, distMap_dist_of, stdSimplexBind_single, samp_dist_of,
      weights_stdSimplexBind_apply, Finsupp.sum]
    have huniv : p.support ⊆ ({true, false} : Finset Bool) := fun b _ ↦ by
      cases b <;> simp
    refine (Finset.sum_subset huniv fun b _ hb ↦ ?_).trans ?_
    · simp [Finsupp.notMem_support_iff.mp hb]
    · rw [Finset.sum_pair (by decide)]
      rfl
  rw [hlhs, prob_condSource_comp, hmarg]
  have hd_true : 3 * p.weights true + p.weights false ≠ 0 :=
    (bscPosteriorProb_denom_true_pos p).ne'
  have hd_false : p.weights true + 3 * p.weights false ≠ 0 :=
    (bscPosteriorProb_denom_false_pos p).ne'
  cases o <;> cases s
  · rw [prob_bscDist_false_false, prob_bscDist_true_false, prob_bscBayesInv_false,
      bscPosteriorProb]
    have h1 : 1 - p.weights true / (p.weights true + 3 * p.weights false) =
        (3 * p.weights false) / (p.weights true + 3 * p.weights false) := by
      rw [one_sub_div hd_false]; ring
    rw [h1]
    calc
      p.weights false * (3 / 4) =
          ((p.weights true + 3 * p.weights false) * (3 * p.weights false) /
            (p.weights true + 3 * p.weights false)) / 4 := by
        rw [mul_div_cancel_left₀ _ hd_false]; ring
      _ = (p.weights true * (1 / 4) + p.weights false * (3 / 4)) *
            ((3 * p.weights false) / (p.weights true + 3 * p.weights false)) := by ring
  · rw [prob_bscDist_true_false, prob_bscDist_false_false, prob_bscBayesInv_true,
      bscPosteriorProb]
    calc
      p.weights true * (1 / 4) =
          ((p.weights true + 3 * p.weights false) * p.weights true /
            (p.weights true + 3 * p.weights false)) / 4 := by
        rw [mul_div_cancel_left₀ _ hd_false]; ring
      _ = (p.weights true * (1 / 4) + p.weights false * (3 / 4)) *
            (p.weights true / (p.weights true + 3 * p.weights false)) := by ring
  · rw [prob_bscDist_false_true, prob_bscDist_true_true, prob_bscBayesInv_false,
      bscPosteriorProb]
    have h1 : 1 - (3 * p.weights true) / (3 * p.weights true + p.weights false) =
        p.weights false / (3 * p.weights true + p.weights false) := by
      rw [one_sub_div hd_true]; ring
    rw [h1]
    calc
      p.weights false * (1 / 4) =
          ((3 * p.weights true + p.weights false) * p.weights false /
            (3 * p.weights true + p.weights false)) / 4 := by
        rw [mul_div_cancel_left₀ _ hd_true]; ring
      _ = (p.weights true * (3 / 4) + p.weights false * (1 / 4)) *
            (p.weights false / (3 * p.weights true + p.weights false)) := by ring
  · rw [prob_bscDist_true_true, prob_bscDist_false_true, prob_bscBayesInv_true,
      bscPosteriorProb]
    calc
      p.weights true * (3 / 4) =
          ((3 * p.weights true + p.weights false) * (3 * p.weights true) /
            (3 * p.weights true + p.weights false)) / 4 := by
        rw [mul_div_cancel_left₀ _ hd_true]; ring
      _ = (p.weights true * (3 / 4) + p.weights false * (1 / 4)) *
            ((3 * p.weights true) / (3 * p.weights true + p.weights false)) := by ring

/-- Exact posterior evaluation of `bscBayesInv` at the uniform prior `(1/2, 1/2)`. -/
theorem bscBayesInv_uniformBoolDist :
    bscBayesInv.of (true, uniformBoolDist) =
        bernBoolDist (3 / 4) (by norm_num) (by norm_num) ∧
      bscBayesInv.of (false, uniformBoolDist) =
        bernBoolDist (1 / 4) (by norm_num) (by norm_num) := by
  constructor <;> refine StdSimplex.ext (Finsupp.ext fun b ↦ ?_) <;> cases b <;>
    simp [bscBayesInv, bscPosteriorProb] <;> norm_num

/-- `samp (Dist.of Bool)` is a conjugate prior for `bscDist` with deterministic hyperparameter
update `detLift bscBayesInv`. -/
theorem isConjugatePrior_bscDist :
    IsConjugatePrior bscDist (samp (Dist.of Bool)) (detLift bscBayesInv) :=
  isConjugatePrior_samp_detLift isBayesianInverse_bscBayesInv

/-- `bayesUpdateMap bscBayesInv` is an update map of
`(bayesianFilterComb.obj noisyBitCombDist).toComb`. -/
theorem isUpdateMap_bayesUpdateMap_bscDist :
    (bayesianFilterComb.obj noisyBitCombDist).toComb.IsUpdateMap (bayesUpdateMap bscBayesInv) :=
  isUpdateMap_bayesUpdateMap isBayesianInverse_bscBayesInv

/-- Generalised almost-sure determinism of `detLift bscBayesInv`. -/
theorem det_detLift_bscBayesInv :
    IsGASEq₂ (samp (Dist.of Bool) ≫ bscDist)
      (detLift bscBayesInv ≫ Δ[distObj (Dist.of Bool)])
      (Δ[Dist.of Bool ⊗ distObj (Dist.of Bool)] ≫
        (detLift bscBayesInv ⊗ₘ detLift bscBayesInv)) := by
  let _ : Deterministic (detLift bscBayesInv) :=
    RepresentableMarkovCategory.det_detLift bscBayesInv
  exact isGASEq₂_of_deterministic _ _

/-- Concrete conjugate-prior unifilar generator `unifilarGeneratorOfPrior` for `bscDist`. -/
@[expose] def noisyBitPriorGenerator : UnifilarGenerator Dist.{0} (Dist.of Bool) :=
  unifilarGeneratorOfPrior bscDist (samp (Dist.of Bool)) (detLift bscBayesInv)
    det_detLift_bscBayesInv

/-- `detLift (samp (Dist.of Bool))` underlies a morphism from `noisyBitPriorGenerator` to
`bayesianFilterComb.obj noisyBitCombDist`. -/
theorem exists_hom_bayesianFilter_noisyBitPriorGenerator :
    ∃ g : noisyBitPriorGenerator ⟶ bayesianFilterComb.obj noisyBitCombDist,
      g.hom = detLift (samp (Dist.of Bool)) :=
  (exists_hom_bayesianFilter_unifilarGeneratorOfPrior_iff bscDist (samp (Dist.of Bool))
    (detLift bscBayesInv) det_detLift_bscBayesInv).mpr isConjugatePrior_bscDist

/-- The binary symmetric channel generator `noisyBitCombDist` is exchangeable. -/
theorem isExchangeable_noisyBitCombDist : IsExchangeableGenerator noisyBitCombDist :=
  isExchangeable_statModelComb bscDist

/-- The Bayesian-filtered generator
`forgetUnifilarComb.obj (bayesianFilterComb.obj noisyBitCombDist)` is exchangeable. -/
theorem isExchangeable_bayesianFilter_noisyBitCombDist :
    IsExchangeableGenerator (forgetUnifilarComb.obj (bayesianFilterComb.obj noisyBitCombDist)) :=
  isExchangeable_bayesianFilter_statModelComb bscDist

/-- Two-step Bayesian posterior updates for `bscDist` via `detLift bscBayesInv` commute up to
two-sample generalised almost-sure equality. -/
theorem isGASEq₂_twoStepBayes_swap_bscDist :
    let BF := (bayesianFilterComb.obj noisyBitCombDist).toComb
    let u₂ := ((β_ (Dist.of Bool) (Dist.of Bool)).hom ▷ distObj (Dist.of Bool)) ≫
      (α_ (Dist.of Bool) (Dist.of Bool) (distObj (Dist.of Bool))).hom ≫
      (𝟙 (Dist.of Bool) ⊗ₘ detLift bscBayesInv) ≫ detLift bscBayesInv
    IsGASEq₂ (marginalFst (generatorTwoStep BF))
      (((β_ (Dist.of Bool) (Dist.of Bool)).hom ▷ distObj (Dist.of Bool)) ≫ u₂) u₂ :=
  isGASEq₂_twoStepBayes_swap isBayesianInverse_bscBayesInv

/-! ### 4. Jacobs' filtering equations and expected-behaviour algebra (`Section 2`, `Section 3`) -/

/-- Generalised almost-sure determinism of `bayesUpdateMap bscBayesInv` for comb filtering. -/
theorem det_bayesUpdateMap_bscDist :
    IsGASEq (samp (Dist.of Bool) ≫ noisyBitCombDist.readout)
      (bayesUpdateMap bscBayesInv ≫ Δ[distObj (Dist.of Bool)])
      (Δ[Dist.of Bool ⊗ (Dist.of PUnit ⊗ distObj (Dist.of Bool))] ≫
        (bayesUpdateMap bscBayesInv ⊗ₘ bayesUpdateMap bscBayesInv)) :=
  isGASEq_of_deterministic _ _

/-- Concrete unifilar comb machine `unifilarCombOfInterpretation` on `distObj (Dist.of Bool)`
interpreting `noisyBitCombDist` via `samp (Dist.of Bool)` and `bayesUpdateMap bscBayesInv`. -/
@[expose] def noisyBitInterpretationComb :
    UnifilarComb Dist.{0} (Dist.of PUnit) (Dist.of Bool) :=
  unifilarCombOfInterpretation noisyBitCombDist (samp (Dist.of Bool))
    (bayesUpdateMap bscBayesInv) det_bayesUpdateMap_bscDist

/-- Concrete instance of Jacobs' filtering equation (`jacobs_filtering_eq`) for
`noisyBitCombDist` in `Dist.{0}`. -/
theorem jacobs_filtering_eq_noisyBit :
    (𝟙 (Dist.of PUnit) ⊗ₘ samp (Dist.of Bool)) ≫ noisyBitCombDist.step =
      (β_ (Dist.of PUnit) (distObj (Dist.of Bool))).hom ≫
        gasSource (samp (Dist.of Bool) ≫ noisyBitCombDist.readout) (Dist.of PUnit) ≫
        (𝟙 (Dist.of Bool) ⊗ₘ (bayesUpdateMap bscBayesInv ≫ samp (Dist.of Bool))) := by
  have h1 := bayesianFilterStep_comp_samp noisyBitCombDist
  have h2 :=
    bayesianFilterComb_step_eq_gasSource noisyBitCombDist isUpdateMap_bayesUpdateMap_bscDist
  change bayesianFilterStep noisyBitCombDist ≫ (𝟙 (Dist.of Bool) ⊗ₘ samp (Dist.of Bool)) =
    (𝟙 (Dist.of PUnit) ⊗ₘ samp (Dist.of Bool)) ≫ noisyBitCombDist.step at h1
  change bayesianFilterStep noisyBitCombDist =
    (β_ (Dist.of PUnit) (distObj (Dist.of Bool))).hom ≫
      gasSource (distMap noisyBitCombDist.readout ≫ samp (Dist.of Bool)) (Dist.of PUnit) ≫
      (𝟙 (Dist.of Bool) ⊗ₘ bayesUpdateMap bscBayesInv) at h2
  rw [← h1, h2]
  dsimp only [noisyBitCombDist]
  rw [← distMap_samp bscDist, Category.assoc, Category.assoc, tensorHom_comp_tensorHom,
    Category.id_comp]

/-- Existence of a unifilar comb morphism
`noisyBitInterpretationComb ⟶ bayesianFilterComb.obj noisyBitCombDist` with underlying morphism
`detLift (samp (Dist.of Bool))`. -/
theorem exists_hom_bayesianFilterComb_noisyBit :
    ∃ g : noisyBitInterpretationComb ⟶ bayesianFilterComb.obj noisyBitCombDist,
      g.hom = detLift (samp (Dist.of Bool)) :=
  (exists_hom_bayesianFilterComb_unifilarCombOfInterpretation_iff
    noisyBitCombDist (samp (Dist.of Bool)) (bayesUpdateMap bscBayesInv)
    det_bayesUpdateMap_bscDist).mpr jacobs_filtering_eq_noisyBit

/-- Underlying Mealy machine of `noisyBitCombDist` with explicit state `Dist.of Bool`. -/
@[expose] def noisyBitMealyDist : MealyMachine Dist.{0} (Dist.of PUnit) (Dist.of Bool) :=
  combToMealy.obj noisyBitCombDist

/-- Definitional identification `noisyBitMealyDist = combToMealy.obj noisyBitCombDist`. -/
theorem noisyBitMealyDist_eq_combToMealy :
    noisyBitMealyDist = combToMealy.obj noisyBitCombDist := rfl

private lemma noisyBitMealyDist_step_of (s : Bool) :
    (noisyBitMealyDist.step : Dist.of PUnit ⊗ Dist.of Bool ⟶ Dist.of Bool ⊗ Dist.of Bool).of
      (PUnit.unit, s) = (bscDist.of s).map (·, s) :=
  noisyBitCombDist_step_of s

/-- Generalised almost-sure determinism of `bayesUpdateMap bscBayesInv` for Mealy filtering. -/
theorem det_bayesUpdateMap_bscDist_mealy :
    IsGASEq₂
      ((𝟙 (Dist.of PUnit) ⊗ₘ samp noisyBitMealyDist.state) ≫ marginalFst noisyBitMealyDist.step)
      (bayesUpdateMap bscBayesInv ≫ Δ[distObj (Dist.of Bool)])
      (Δ[Dist.of Bool ⊗ (Dist.of PUnit ⊗ distObj (Dist.of Bool))] ≫
        (bayesUpdateMap bscBayesInv ⊗ₘ bayesUpdateMap bscBayesInv)) := by
  change IsGASEq₂
    ((𝟙 (Dist.of PUnit) ⊗ₘ samp (Dist.of Bool)) ≫ marginalFst noisyBitCombDist.step)
    (bayesUpdateMap bscBayesInv ≫ Δ[distObj (Dist.of Bool)])
    (Δ[Dist.of Bool ⊗ (Dist.of PUnit ⊗ distObj (Dist.of Bool))] ≫
      (bayesUpdateMap bscBayesInv ⊗ₘ bayesUpdateMap bscBayesInv))
  rw [isGASEq₂_def, Deterministic.copy_natural (bayesUpdateMap bscBayesInv),
    Comon.tensorObj_comul, copy_tensor (Dist.of Bool) (Dist.of PUnit ⊗ distObj (Dist.of Bool)),
    Comon.tensorObj_comul, copy_tensor (Dist.of PUnit) (distObj (Dist.of Bool))]

/-- Concrete unifilar Mealy machine `unifilarMealyOfInterpretation` corresponding to
`combToMealy.obj noisyBitCombDist`. -/
@[expose] def noisyBitInterpretationMealy :
    UnifilarMealy Dist.{0} (Dist.of PUnit) (Dist.of Bool) :=
  unifilarMealyOfInterpretation noisyBitMealyDist (samp noisyBitMealyDist.state)
    (bayesUpdateMap bscBayesInv) det_bayesUpdateMap_bscDist_mealy

/-- Concrete instance of the Mealy Jacobs filtering equation (`jacobs_filtering_mealy_eq`) on
`combToMealy.obj noisyBitCombDist`. -/
theorem jacobs_filtering_mealy_eq_noisyBit :
    (𝟙 (Dist.of PUnit) ⊗ₘ samp (combToMealy.obj noisyBitCombDist).state) ≫
        (combToMealy.obj noisyBitCombDist).step =
      condSource ((𝟙 (Dist.of PUnit) ⊗ₘ samp (combToMealy.obj noisyBitCombDist).state) ≫
        marginalFst (combToMealy.obj noisyBitCombDist).step) ≫
        (𝟙 (Dist.of Bool) ⊗ₘ
          (bayesUpdateMap bscBayesInv ≫ samp (combToMealy.obj noisyBitCombDist).state)) := by
  have hmarg :
      (𝟙 (Dist.of PUnit) ⊗ₘ samp noisyBitCombDist.state) ≫
          marginalFst (combToMealy.obj noisyBitCombDist).step =
        (ε[Dist.of PUnit] ⊗ₘ (samp noisyBitCombDist.state ≫ noisyBitCombDist.readout)) ≫
          (λ_ (Dist.of Bool)).hom := by
    have hm1 := congrArg (fun m ↦ (𝟙 (Dist.of PUnit) ⊗ₘ samp noisyBitCombDist.state) ≫ m)
      noisyBitCombDist.marginalFst_step
    refine hm1.trans ?_
    rw [← Category.assoc, tensorHom_comp_tensorHom, discard_natural]
  change (𝟙 (Dist.of PUnit) ⊗ₘ samp noisyBitCombDist.state) ≫ noisyBitCombDist.step =
    condSource ((𝟙 (Dist.of PUnit) ⊗ₘ samp noisyBitCombDist.state) ≫
      marginalFst (combToMealy.obj noisyBitCombDist).step) ≫
      (𝟙 (Dist.of Bool) ⊗ₘ (bayesUpdateMap bscBayesInv ≫ samp noisyBitCombDist.state))
  rw [hmarg, condSource_discard_tensor_eq_braiding_gasSource, Category.assoc]
  exact jacobs_filtering_eq_noisyBit

/-- Existence of a unifilar Mealy morphism
`noisyBitInterpretationMealy ⟶ bayesianFilterMealy.obj (combToMealy.obj noisyBitCombDist)` with
underlying morphism `detLift (samp (combToMealy.obj noisyBitCombDist).state)`. -/
theorem exists_hom_bayesianFilterMealy_noisyBit :
    ∃ g : noisyBitInterpretationMealy ⟶
        bayesianFilterMealy.obj (combToMealy.obj noisyBitCombDist),
      g.hom = detLift (samp (combToMealy.obj noisyBitCombDist).state) :=
  (exists_hom_bayesianFilterMealy_unifilarMealyOfInterpretation_iff
    noisyBitMealyDist (samp noisyBitMealyDist.state) (bayesUpdateMap bscBayesInv)
    det_bayesUpdateMap_bscDist_mealy).mpr jacobs_filtering_mealy_eq_noisyBit

/-- Nonemptiness of `OutputFirstCSP Dist.{0} (Dist.of PUnit) (Dist.of Bool)`, witnessed by the
output-first controlled stochastic process generated by `noisyBitCombDist` from `true`. -/
theorem nonempty_outputFirstCSP_unit_bool :
    Nonempty (OutputFirstCSP Dist.{0} (Dist.of PUnit) (Dist.of Bool)) :=
  ⟨noisyBitCombDist.behaviourDist true⟩

/-- For every nonempty input `I : Dist.{u}`, every output `O : Dist.{u}`, and every
distribution `μ` over output-first controlled stochastic processes, the canonical Eilenberg–Moore
expected-behaviour algebra map on `transducerUnifilarCombDist I O` acts as the Dirac point mass at
`OutputFirstCSP.mixture μ` (`act2023.tex:2367–2371`). -/
theorem transducerExpectedBehaviourAlgebra_a_apply (I O : Dist.{u}) [Nonempty (Kleisli.of I)]
    (μ : StdSimplex ℝ (OutputFirstCSP Dist.{u} I O)) :
    (terminalExpectedBehaviourAlgebraComb (isTerminalTransducerCombDist I O)).a.hom.of μ =
      StdSimplex.single (R := ℝ) (OutputFirstCSP.mixture μ) :=
  (terminalFrom_bayesianFilterTransducerCombDist I O).2 μ

/-- Canonical Eilenberg–Moore expected-behaviour monad algebra on the terminal unifilar comb
transducer `transducerUnifilarCombDist (Dist.of PUnit) (Dist.of Bool)`. -/
@[expose] def noisyBitExpectedBehaviourAlgebra :
    Monad.Algebra
      (forgetUnifilarCombAdj (C := Dist.{0}) (I := Dist.of PUnit) (O := Dist.of Bool)).toMonad :=
  terminalExpectedBehaviourAlgebraComb
    (isTerminalTransducerCombDist (Dist.of PUnit) (Dist.of Bool))

/-- Explicit evaluation of `noisyBitExpectedBehaviourAlgebra.a`: on any distribution `μ` over
output-first controlled stochastic processes, the algebra structure map acts as the Dirac point
mass at the convex mixture `OutputFirstCSP.mixture μ`. -/
theorem noisyBitExpectedBehaviourAlgebra_a_apply
    (μ : StdSimplex ℝ (OutputFirstCSP Dist.{0} (Dist.of PUnit) (Dist.of Bool))) :
    noisyBitExpectedBehaviourAlgebra.a.hom.of μ =
      StdSimplex.single (R := ℝ) (OutputFirstCSP.mixture μ) :=
  transducerExpectedBehaviourAlgebra_a_apply (Dist.of PUnit) (Dist.of Bool) μ

/-- Non-degenerate witness of terminal unifilar transducer uniqueness: `noisyBitInterpretationComb`
admits a unique morphism in `UnifilarComb Dist.{0} (Dist.of PUnit) (Dist.of Bool)` into
`transducerUnifilarCombDist (Dist.of PUnit) (Dist.of Bool)`. -/
theorem nonempty_unique_hom_transducerDist_noisyBit :
    Nonempty (Unique (noisyBitInterpretationComb ⟶
      transducerUnifilarCombDist (Dist.of PUnit) (Dist.of Bool))) :=
  ⟨{ default := (isTerminalTransducerCombDist (Dist.of PUnit) (Dist.of Bool)).from
        noisyBitInterpretationComb
     uniq := fun f ↦
       (isTerminalTransducerCombDist (Dist.of PUnit) (Dist.of Bool)).hom_ext f _ }⟩

/-! ### 5. Two-step finite-sequence filtering witness (`Appendix A.3`) -/

private lemma prob_seqComp_dist {I₁ I₂ O₁ O₂ S T U : Dist.{u}}
    (f₁ : I₁ ⊗ S ⟶ O₁ ⊗ T) (f₂ : I₂ ⊗ T ⟶ O₂ ⊗ U)
    (i₁ : Kleisli.of I₁) (i₂ : Kleisli.of I₂) (s : Kleisli.of S)
    (o₁ : Kleisli.of O₁) (o₂ : Kleisli.of O₂) (u : Kleisli.of U) :
    Dist.prob (seqComp f₁ f₂) ((i₁, i₂), s) ((o₁, o₂), u) =
      let _ := Classical.decEq (Kleisli.of O₁)
      (f₁.of (i₁, s)).weights.sum (fun ot r ↦
        if ot.1 = o₁ then r * Dist.prob f₂ (i₂, ot.2) (o₂, u) else 0) := by
  let _ := Classical.decEq (Kleisli.of O₁)
  have h1 : seqInSwap I₁ I₂ S =
      Dist.detMk (fun p : (Kleisli.of I₁ × Kleisli.of I₂) × Kleisli.of S ↦
        (p.1.2, (p.1.1, p.2))) := by
    rw [seqInSwap_def]
    dsimp only [associator]
    rw [braiding_hom_dist_eq, whiskerRight_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  have h2 : seqMidSwap I₂ O₁ T =
      Dist.detMk (fun p : Kleisli.of I₂ × (Kleisli.of O₁ × Kleisli.of T) ↦
        (p.2.1, (p.1, p.2.2))) := by
    rw [seqMidSwap_def]
    dsimp only [associator]
    rw [braiding_hom_dist_eq, whiskerRight_detMk, Dist.detMk_comp_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  have h3 : ((O₁ ◁ f₂) ≫ (α_ O₁ O₂ U).inv) =
      Dist.homMk (fun p : Kleisli.of O₁ × (Kleisli.of I₂ × Kleisli.of T) ↦
        (f₂.of p.2).map (fun o₂u ↦ ((p.1, o₂u.1), o₂u.2))) := by
    dsimp only [associator]
    rw [← id_tensorHom, tensorHom_dist_eq, Dist.comp_detMk]
    refine Dist.hom_ext_apply fun p ↦ ?_
    change ((Dist.prodDist (StdSimplex.single p.1) (f₂.of p.2)).map
      (fun q : Kleisli.of O₁ × (Kleisli.of O₂ × Kleisli.of U) ↦ ((q.1, q.2.1), q.2.2))) = _
    rw [Dist.prodDist_def, stdSimplexBind_single, StdSimplex.map_map]
    rfl
  dsimp only [seqComp]
  rw [h1, h2, h3, Dist.detMk_comp, Dist.prob_homMk, Dist.detMk_comp]
  dsimp only
  rw [Dist.comp_of_apply]
  have hleft : (I₂ ◁ f₁).of (i₂, (i₁, s)) = (f₁.of (i₁, s)).map (i₂, ·) := by
    rw [← id_tensorHom, tensorHom_dist_eq, Dist.homMk_of, TypeCat.ofHom_apply]
    refine StdSimplex.ext (Finsupp.ext fun ⟨a, ot⟩ ↦ ?_)
    dsimp only
    rw [Dist.weights_prodDist, StdSimplex.weights_map, Dist.id_of_apply]
    dsimp only
    by_cases ha : i₂ = a
    · subst ha
      rw [StdSimplex.weights_single, Finsupp.single_eq_same, one_mul,
        show (i₂, ot) = (fun x ↦ (i₂, x)) ot from rfl,
        Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective i₂)]
    · rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne (Ne.symm ha), zero_mul,
        Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨_, h⟩; exact ha (Prod.mk.inj h).1)]
  rw [hleft, stdSimplexBind_map, weights_stdSimplexBind_apply]
  refine Finsupp.sum_congr fun ot _ ↦ ?_
  by_cases ho : ot.1 = o₁
  · subst ho
    have hinj : Function.Injective
        (fun o₂u : Kleisli.of O₂ × Kleisli.of U ↦ ((ot.1, o₂u.1), o₂u.2)) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h' := Prod.mk.inj h
      exact Prod.ext (Prod.mk.inj h'.1).2 h'.2
    change (f₁.of (i₁, s)).weights ot *
        (Finsupp.mapDomain (fun o₂u : Kleisli.of O₂ × Kleisli.of U ↦ ((ot.1, o₂u.1), o₂u.2))
          (f₂.of (i₂, ot.2)).weights) ((ot.1, o₂), u) =
      if ot.1 = ot.1 then (f₁.of (i₁, s)).weights ot * Dist.prob f₂ (i₂, ot.2) (o₂, u) else 0
    rw [show ((ot.1, o₂), u) = (fun o₂u : Kleisli.of O₂ × Kleisli.of U ↦ ((ot.1, o₂u.1), o₂u.2))
        (o₂, u) from rfl,
      Finsupp.mapDomain_apply_of_injective hinj, Dist.prob_def]
    simp
  · have hnot : ((o₁, o₂), u) ∉ Set.range
        (fun o₂u : Kleisli.of O₂ × Kleisli.of U ↦ ((ot.1, o₂u.1), o₂u.2)) := by
      rintro ⟨⟨a, b⟩, hab⟩
      exact ho (Prod.mk.inj (Prod.mk.inj hab).1).1
    change (f₁.of (i₁, s)).weights ot *
        (Finsupp.mapDomain (fun o₂u : Kleisli.of O₂ × Kleisli.of U ↦ ((ot.1, o₂u.1), o₂u.2))
          (f₂.of (i₂, ot.2)).weights) ((o₁, o₂), u) =
      if ot.1 = o₁ then (f₁.of (i₁, s)).weights ot * Dist.prob f₂ (i₂, ot.2) (o₂, u) else 0
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
    simp [ho]

private lemma prob_noisyBit_seqStep_one (s o₁ s' : Bool) :
    Dist.prob (noisyBitMealyDist.seqStep 1)
      ((PUnit.unit, PUnit.unit), s) ((o₁, PUnit.unit), s') =
      if s = s' then Dist.prob bscDist s o₁ else 0 := by
  let st : Dist.of PUnit ⊗ Dist.of Bool ⟶ Dist.of Bool ⊗ Dist.of Bool := noisyBitMealyDist.step
  let st0 : tensorPow (Dist.of PUnit) 0 ⊗ Dist.of Bool ⟶
      tensorPow (Dist.of Bool) 0 ⊗ Dist.of Bool := noisyBitMealyDist.seqStep 0
  have hstep :
      Dist.prob (noisyBitMealyDist.seqStep 1)
        ((PUnit.unit, PUnit.unit), s) ((o₁, PUnit.unit), s') =
      Dist.prob (seqComp st st0) ((PUnit.unit, PUnit.unit), s) ((o₁, PUnit.unit), s') := rfl
  rw [hstep, prob_seqComp_dist]
  change (st.of (PUnit.unit, s)).weights.sum _ = _
  rw [show st.of (PUnit.unit, s) = (bscDist.of s).map (·, s) from noisyBitMealyDist_step_of s,
    Finsupp.sum]
  have huniv : ((bscDist.of s).map (·, s)).support ⊆
      ({(true, true), (true, false), (false, true), (false, false)} : Finset (Bool × Bool)) :=
    fun z _ ↦ by rcases z with ⟨_ | _, _ | _⟩ <;> simp
  refine (Finset.sum_subset huniv fun z _ hz ↦ ?_).trans ?_
  · rw [Finsupp.notMem_support_iff.mp hz]; split_ifs <;> simp
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0 : ∀ b : Bool, Dist.prob st0 (PUnit.unit, b) (PUnit.unit, s') =
        if b = s' then 1 else 0 := by
      intro b
      classical
      have hst0 : st0 = 𝟙 (𝟙_ Dist.{0} ⊗ Dist.of Bool) := MealyMachine.seqStep_zero _
      rw [hst0, Dist.prob_def, Dist.id_of_apply, StdSimplex.weights_single, Finsupp.single_apply]
      by_cases hbs : b = s'
      · subst hbs; simp
      · simp only [hbs, ↓reduceIte]
        split_ifs with h
        · exact absurd (congrArg Prod.snd h) hbs
        · rfl
    rw [h0 true, h0 false, weights_map_pair_snd, weights_map_pair_snd,
      weights_map_pair_snd, weights_map_pair_snd]
    cases s <;> cases o₁ <;> cases s' <;> simp [bscDist]

private lemma prob_noisyBit_seqStep_two (s o₁ o₂ s' : Bool) :
    Dist.prob (noisyBitMealyDist.seqStep 2)
      ((PUnit.unit, (PUnit.unit, PUnit.unit)), s) ((o₁, (o₂, PUnit.unit)), s') =
      if s = s' then Dist.prob bscDist s o₁ * Dist.prob bscDist s o₂ else 0 := by
  let st : Dist.of PUnit ⊗ Dist.of Bool ⟶ Dist.of Bool ⊗ Dist.of Bool := noisyBitMealyDist.step
  let st1 : tensorPow (Dist.of PUnit) 1 ⊗ Dist.of Bool ⟶
      tensorPow (Dist.of Bool) 1 ⊗ Dist.of Bool := noisyBitMealyDist.seqStep 1
  have hstep :
      Dist.prob (noisyBitMealyDist.seqStep 2)
        ((PUnit.unit, (PUnit.unit, PUnit.unit)), s) ((o₁, (o₂, PUnit.unit)), s') =
      Dist.prob (seqComp st st1)
        ((PUnit.unit, (PUnit.unit, PUnit.unit)), s) ((o₁, (o₂, PUnit.unit)), s') := rfl
  rw [hstep, prob_seqComp_dist]
  change (st.of (PUnit.unit, s)).weights.sum _ = _
  rw [show st.of (PUnit.unit, s) = (bscDist.of s).map (·, s) from noisyBitMealyDist_step_of s,
    Finsupp.sum]
  have huniv : ((bscDist.of s).map (·, s)).support ⊆
      ({(true, true), (true, false), (false, true), (false, false)} : Finset (Bool × Bool)) :=
    fun z _ ↦ by rcases z with ⟨_ | _, _ | _⟩ <;> simp
  refine (Finset.sum_subset huniv fun z _ hz ↦ ?_).trans ?_
  · rw [Finsupp.notMem_support_iff.mp hz]; split_ifs <;> simp
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : ∀ b : Bool, Dist.prob st1 ((PUnit.unit, PUnit.unit), b) ((o₂, PUnit.unit), s') =
        if b = s' then Dist.prob bscDist b o₂ else 0 :=
      fun b ↦ prob_noisyBit_seqStep_one b o₂ s'
    rw [h1 true, h1 false, weights_map_pair_snd, weights_map_pair_snd,
      weights_map_pair_snd, weights_map_pair_snd]
    cases s <;> cases o₁ <;> cases o₂ <;> cases s' <;> simp [bscDist]

/-- Exact two-step transition probability `(3 / 4) * (1 / 4) = 3 / 16` for `noisyBitCombDist`
emitting `(true, false)` from hidden state `true`. -/
theorem prob_noisyBit_seqStep_two_true_false :
    Dist.prob (noisyBitMealyDist.seqStep 2)
      ((PUnit.unit, (PUnit.unit, PUnit.unit)), true)
      ((true, (false, PUnit.unit)), true) = 3 / 16 := by
  rw [prob_noisyBit_seqStep_two]
  simp; norm_num

/-- Exact two-step transition probability `(3 / 4) * (3 / 4) = 9 / 16` for `noisyBitCombDist`
emitting `(true, true)` from hidden state `true`. -/
theorem prob_noisyBit_seqStep_two_true_true :
    Dist.prob (noisyBitMealyDist.seqStep 2)
      ((PUnit.unit, (PUnit.unit, PUnit.unit)), true)
      ((true, (true, PUnit.unit)), true) = 9 / 16 := by
  rw [prob_noisyBit_seqStep_two]
  simp; norm_num

/-- The two-step transition morphism `noisyBitMealyDist.seqStep 2` is genuinely stochastic
(not deterministic in `Dist.{0}`). -/
theorem not_deterministic_noisyBit_seqStep_two :
    ¬ Deterministic (noisyBitMealyDist.seqStep 2) := by
  classical
  rw [deterministic_dist_iff]
  intro hdet
  obtain ⟨y, hy⟩ := hdet ((PUnit.unit, (PUnit.unit, PUnit.unit)), true)
  let y' : (Bool × (Bool × PUnit)) × Bool := y
  have hw := congr_arg
    (fun q : StdSimplex ℝ ((Bool × (Bool × PUnit)) × Bool) ↦
      q.weights ((true, (false, PUnit.unit)), true)) hy
  change Dist.prob (noisyBitMealyDist.seqStep 2)
      ((PUnit.unit, (PUnit.unit, PUnit.unit)), true)
      ((true, (false, PUnit.unit)), true) =
    (StdSimplex.single y').weights ((true, (false, PUnit.unit)), true) at hw
  rw [prob_noisyBit_seqStep_two_true_false, StdSimplex.weights_single, Finsupp.single_apply] at hw
  by_cases hy_eq : y' = ((true, (false, PUnit.unit)), true)
  · simp [hy_eq] at hw; norm_num at hw
  · simp [hy_eq] at hw

/-- Two-step sequence-filtering conditional witness (`isConditional_seqJointRun_chainedUpdate_samp`)
on `noisyBitCombDist` in `Dist.{0}`. -/
theorem isConditional_seqJointRun_noisyBit_two :
    IsConditional (seqJointRun noisyBitCombDist 2)
      (chainedUpdate (bayesUpdateMap bscBayesInv) 2 ≫ samp (Dist.of Bool)) :=
  isConditional_seqJointRun_chainedUpdate_samp noisyBitCombDist isUpdateMap_bayesUpdateMap_bscDist 2

/-- Two-step sequence-filtering posterior uniqueness witness
(`isGASEq₂_detLift_chainedUpdate_samp`) on `noisyBitCombDist` in `Dist.{0}`. -/
theorem isGASEq₂_detLift_chainedUpdate_noisyBit_two :
    IsGASEq₂ (marginalFst (seqJointRun noisyBitCombDist 2))
      (detLift (chainedUpdate (bayesUpdateMap bscBayesInv) 2 ≫ samp (Dist.of Bool)))
      (chainedUpdate (bayesUpdateMap bscBayesInv) 2) :=
  isGASEq₂_detLift_chainedUpdate_samp noisyBitCombDist isUpdateMap_bayesUpdateMap_bscDist 2

end Papers.arxiv_2305_02826
