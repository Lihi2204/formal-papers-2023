module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fardad Vakilipoor, Luca Barletta, Stefano
   Bregni, Maurizio Magarini, "Achievable Information Rate Analysis in Diffusive Channels with
   Memory and Markov Source", arXiv:2308.03042 (v1), https://arxiv.org/abs/2308.03042. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2308_03042.ChannelModel
public import TauCeti.Probability.Process.MarkovChain

/-!
# Mutual Information, Achievable Information Rate, and Markov Source Formulas

Formalizes the information-theoretic definitions, finite-horizon chain rule and causality lower
bound, first-order binary Markov source stationary distribution and entropy rate, and closed-form
mutual information and capacity formulas from Section 3 and Appendix A of Vakilipoor, Barletta,
Bregni, and Magarini, *Achievable Information Rate Analysis in Diffusive Channels with Memory
and Markov Source* (`arXiv:2308.03042v1`).

## Main declarations
- `condProb`, `condProb_three_events`: Appendix A three-event Bayes conditioning identity (Eq. 59).
- `shannonEntropyBits`, `condEntropyBits`, `mutualInfoBits`, `condMutualInfoBits`:
  base-2 entropy and mutual information quantities built on `InformationTheory`.
- `finiteHorizonMI`, `finiteHorizonMI_eq_sum_condEntropy`, `causal_lower_bound_finiteHorizonMI`,
  `finiteMemory_condEntropy_le`, `isiUnaware_condEntropy_le`: general chain rule, causality
  lower bound, finite-memory truncation, and ISI-unaware conditioning bounds
  (Eqs. 27–29, 38, 46).
- `achievableInfoRate`, `memorylessCapacity`: AIR and memoryless channel capacity (Eqs. 24–25).
- `markovTransProb`, `markovStatProbZero`, `markovStatProbOne`, `markovStatProb`,
  `markovSeqProb`, `markovEntropyRate`, `markovSourceLaw`: first-order binary Markov source
  model, stationary distribution, and entropy rate (Eqs. 30–35, 44).
- `miISIACorr`, `miISIUCorr`, `miISIAInd`, `miISIUInd` (and `rawPrintedMiISIUCorr`,
  `rawPrintedMiISIUInd`), plus `capISIACorr`, `capISIUCorr`, `capISIAInd`, `capISIUInd`:
  closed-form mutual information and capacity expressions across all four scenarios
  (Eqs. 45, 53, 57, 58).

## Source correspondence
In `MAIN_double.tex` (`arXiv:2308.03042v1`):
- Appendix A (`\label{FirstAppendix}`, Eq. 59): `condProb`, `condProb_three_events`.
- Section 3 (`\label{sec:capacity}`, `\label{eq:capacity}`, `\label{eq:MIn}`, `\label{eq:Hs}`):
  `achievableInfoRate`, `memorylessCapacity`, `finiteHorizonMI`,
  `finiteHorizonMI_eq_sum_condEntropy`, `causal_lower_bound_finiteHorizonMI`.
- Section 3.1 (`\label{eq:MKVmat}`, `\label{eq:pi0stationany}`, `\label{eq:pi1stationany}`,
  `\label{eq:sourceH}`, `\label{eq:HCoSrc}`): `markovTransProb`, `markovStatProbZero`,
  `markovStatProbOne`, `markovStatProb_invariant`, `markovEntropyRate`, `markovSourceLaw`,
  `markovSourceLaw_prefixLaw_singleton`.
- Section 3.1.1 (`\label{eq:I_ISIA_CRR}`, Eq. 45): `finiteMemory_condEntropy_le`, `miISIACorr`.
- Section 3.1.2 (`\label{eq:ISIA<ISIU}`, Eq. 46; `\label{eq:I_ISIU_CRR}`, Eq. 53):
  `isiUnaware_condEntropy_le`, `miISIUCorr`, `rawPrintedMiISIUCorr`.
- Section 3.2 (`\label{eq:indSrc}`, Eq. 56; `\label{eq:I_ISIA_IND}`, Eq. 57;
  `\label{eq:I_ISIU_IND}`, Eq. 58): `miISIAInd`, `miISIUInd`, `rawPrintedMiISIUInd`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2308_03042

/-! ### Appendix A: Three-Event Bayes Conditioning Identity -/

/-- Conditional probability $P(E \mid F) = P(E \cap F) / P(F)$ on a finite measure space. -/
def condProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E F : Set Ω) : ℝ :=
  P.real (E ∩ F) / P.real F

/-- Appendix A (`\label{FirstAppendix}`): Bayes expansion of $P(A = a \mid B = b, C = c)$
by conditioning on $A$ and marginalizing over $y \in \alpha$. -/
theorem condProb_three_events {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsFiniteMeasure P]
    (A : Ω → α) (B : Ω → β) (C : Ω → γ)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (a : α) (b : β) (c : γ)
    (hCB : P.real (C ⁻¹' {c} ∩ B ⁻¹' {b}) ≠ 0)
    (hsupp : ∀ y : α, P.real (A ⁻¹' {y} ∩ B ⁻¹' {b}) = 0 →
      P.real (C ⁻¹' {c} ∩ (A ⁻¹' {y} ∩ B ⁻¹' {b})) = 0) :
    condProb P (A ⁻¹' {a}) (B ⁻¹' {b} ∩ C ⁻¹' {c}) =
      (condProb P (C ⁻¹' {c}) (A ⁻¹' {a} ∩ B ⁻¹' {b}) *
        condProb P (A ⁻¹' {a}) (B ⁻¹' {b})) /
      ∑ y : α, condProb P (C ⁻¹' {c}) (A ⁻¹' {y} ∩ B ⁻¹' {b}) *
        condProb P (A ⁻¹' {y}) (B ⁻¹' {b}) := by
  classical
  have hterm : ∀ y : α,
      condProb P (C ⁻¹' {c}) (A ⁻¹' {y} ∩ B ⁻¹' {b}) *
        condProb P (A ⁻¹' {y}) (B ⁻¹' {b}) * P.real (B ⁻¹' {b}) =
      P.real (C ⁻¹' {c} ∩ (A ⁻¹' {y} ∩ B ⁻¹' {b})) := by
    intro y
    unfold condProb
    by_cases hy : P.real (A ⁻¹' {y} ∩ B ⁻¹' {b}) = 0
    · simp [hy, hsupp y hy]
    · have hB0 : P.real (B ⁻¹' {b}) ≠ 0 := by
        intro h0
        apply hy
        have hle : P.real (A ⁻¹' {y} ∩ B ⁻¹' {b}) ≤ P.real (B ⁻¹' {b}) :=
          MeasureTheory.measureReal_mono Set.inter_subset_right
        have hnn : 0 ≤ P.real (A ⁻¹' {y} ∩ B ⁻¹' {b}) := MeasureTheory.measureReal_nonneg
        linarith
      field_simp [hy, hB0]
  have hpart :
      ∑ y : α, P.real (C ⁻¹' {c} ∩ (A ⁻¹' {y} ∩ B ⁻¹' {b})) =
        P.real (C ⁻¹' {c} ∩ B ⁻¹' {b}) := by
    have hmeasCB : MeasurableSet (C ⁻¹' {c} ∩ B ⁻¹' {b}) :=
      (hC (measurableSet_singleton c)).inter (hB (measurableSet_singleton b))
    have hsets : ∀ y : α,
        P.real (C ⁻¹' {c} ∩ (A ⁻¹' {y} ∩ B ⁻¹' {b})) =
          (P.restrict (C ⁻¹' {c} ∩ B ⁻¹' {b})).real (A ⁻¹' {y}) := by
      intro y
      rw [MeasureTheory.measureReal_restrict_apply (hA (measurableSet_singleton y))]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      tauto
    simp_rw [hsets]
    have hmeasA : ∀ y ∈ (Finset.univ : Finset α), MeasurableSet (A ⁻¹' {y}) :=
      fun y _ ↦ hA (measurableSet_singleton y)
    have hdisj : (↑(Finset.univ : Finset α) : Set α).PairwiseDisjoint (fun y ↦ A ⁻¹' {y}) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    have hunion : (⋃ y ∈ (Finset.univ : Finset α), A ⁻¹' {y}) = Set.univ := by
      ext ω; simp
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj hmeasA, hunion,
      MeasureTheory.measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hden :
      (∑ y : α, condProb P (C ⁻¹' {c}) (A ⁻¹' {y} ∩ B ⁻¹' {b}) *
        condProb P (A ⁻¹' {y}) (B ⁻¹' {b})) * P.real (B ⁻¹' {b}) =
      P.real (C ⁻¹' {c} ∩ B ⁻¹' {b}) := by
    rw [Finset.sum_mul]
    simp_rw [hterm]
    exact hpart
  have hden0 :
      (∑ y : α, condProb P (C ⁻¹' {c}) (A ⁻¹' {y} ∩ B ⁻¹' {b}) *
        condProb P (A ⁻¹' {y}) (B ⁻¹' {b})) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hden
    exact hCB hden.symm
  have hnum := hterm a
  have hset_lhs :
      A ⁻¹' {a} ∩ (B ⁻¹' {b} ∩ C ⁻¹' {c}) = C ⁻¹' {c} ∩ (A ⁻¹' {a} ∩ B ⁻¹' {b}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    tauto
  have hset_rhs : B ⁻¹' {b} ∩ C ⁻¹' {c} = C ⁻¹' {c} ∩ B ⁻¹' {b} := Set.inter_comm _ _
  rw [condProb, hset_lhs, hset_rhs, div_eq_div_iff hCB hden0, ← hnum, ← hden]
  ring

/-! ### Bit-Scaled Entropies, Finite-Horizon Chain Rule, and Causality Lower Bound -/

/-- Shannon entropy $H_2(U)$ in bits. -/
def shannonEntropyBits {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) : ℝ :=
  InformationTheory.shannonEntropyRVReal U P / Real.log 2

/-- Conditional Shannon entropy $H_2(U \mid V)$ in bits. -/
def condEntropyBits {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  InformationTheory.condEntropyRVReal U V P / Real.log 2

/-- Mutual information $I_2(U; V)$ in bits for random variables. -/
def mutualInfoBits {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (InformationTheory.mutualInfoRV U V P).toReal / Real.log 2

/-- Conditional mutual information $I_2(U; V \mid W)$ in bits. -/
def condMutualInfoBits {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  InformationTheory.condMutualInfoRVReal U V W P / Real.log 2

/-- Prefix map extracting the first `k` symbols $(X_0, \ldots, X_{k-1})$ of a process. -/
def prefixVec {Ω γ : Type*} (X : ℕ → Ω → γ) (k : ℕ) (ω : Ω) : Fin k → γ :=
  fun i ↦ X i.val ω

/-- Finite-horizon mutual information $I_2(S_0^{n-1}; \hat{S}_0^{n-1})$ in bits. -/
def finiteHorizonMI {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (S : ℕ → Ω → α) (SHat : ℕ → Ω → β) (P : Measure Ω) (n : ℕ) : ℝ :=
  mutualInfoBits (prefixVec S n) (prefixVec SHat n) P

private lemma measurable_prefixVec {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {X : ℕ → Ω → γ} (hX : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (prefixVec X k) :=
  Measurable.of_eval fun i ↦ hX i.val

private def finSuccEquiv (γ : Type*) [MeasurableSpace γ] (k : ℕ) :
    (Fin (k + 1) → γ) ≃ᵐ (γ × (Fin k → γ)) where
  toFun v := (v (Fin.last k), fun i : Fin k ↦ v i.castSucc)
  invFun p := Fin.snoc p.2 p.1
  left_inv v := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext <;> simp
  measurable_toFun :=
    (measurable_pi_apply (Fin.last k)).prodMk
      (Measurable.of_eval fun i ↦
        measurable_pi_apply (X := fun _ : Fin (k + 1) ↦ γ) i.castSucc)
  measurable_invFun := by
    refine Measurable.of_eval fun i ↦ ?_
    refine Fin.lastCases ?_ ?_ i
    · simpa using measurable_fst
    · intro j
      simp only [Equiv.coe_fn_symm_mk, Fin.snoc_castSucc]
      exact (measurable_pi_apply (X := fun _ : Fin k ↦ γ) j).comp measurable_snd

/-- Chain rule for finite-horizon mutual information (Eqs. 27–28, `\label{eq:Hs}`):
$$I_2(S_0^{n-1}; \hat{S}_0^{n-1}) =
  \sum_{i=0}^{n-1}
    \left(H_2(S_i \mid S_0^{i-1}) - H_2(S_i \mid S_0^{i-1}, \hat{S}_0^{n-1})\right).$$ -/
theorem finiteHorizonMI_eq_sum_condEntropy {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → α} {SHat : ℕ → Ω → β}
    (hS : ∀ i, Measurable (S i)) (hSHat : ∀ i, Measurable (SHat i)) (n : ℕ) :
    finiteHorizonMI S SHat P n =
      ∑ i ∈ Finset.range n,
        (condEntropyBits (S i) (prefixVec S i) P -
          condEntropyBits (S i) (fun ω ↦ (prefixVec S i ω, prefixVec SHat n ω)) P) := by
  have hH_chain : ∀ k : ℕ,
      InformationTheory.shannonEntropyRVReal (prefixVec S k) P / Real.log 2 =
        ∑ i ∈ Finset.range k, condEntropyBits (S i) (prefixVec S i) P := by
    intro k
    induction k with
    | zero =>
      have hconst : prefixVec S 0 = fun _ : Ω ↦ (Fin.elim0 : Fin 0 → α) := by
        ext ω i; exact Fin.elim0 i
      simp [hconst, InformationTheory.shannonEntropyRVReal_const]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hcomp : (finSuccEquiv α m) ∘ prefixVec S (m + 1) =
          fun ω ↦ (S m ω, prefixVec S m ω) := by
        ext ω <;> rfl
      have h1 : InformationTheory.shannonEntropyRVReal (prefixVec S (m + 1)) P =
          InformationTheory.shannonEntropyRVReal (fun ω ↦ (S m ω, prefixVec S m ω)) P := by
        rw [← hcomp]
        exact (InformationTheory.shannonEntropyRVReal_comp_equiv (finSuccEquiv α m)
          (measurable_prefixVec hS (m + 1)).aemeasurable).symm
      rw [h1, InformationTheory.shannonEntropyRVReal_prod_eq_right
        (hS m).aemeasurable (measurable_prefixVec hS m).aemeasurable, add_div]
      rfl
  have hHcond_chain : ∀ (k : ℕ) (W : Ω → (Fin n → β)), Measurable W →
      InformationTheory.condEntropyRVReal (prefixVec S k) W P / Real.log 2 =
        ∑ i ∈ Finset.range k,
          condEntropyBits (S i) (fun ω ↦ (prefixVec S i ω, W ω)) P := by
    intro k W hW
    induction k with
    | zero =>
      have hconst : prefixVec S 0 = fun _ : Ω ↦ (Fin.elim0 : Fin 0 → α) := by
        ext ω i; exact Fin.elim0 i
      rw [hconst, InformationTheory.condEntropyRVReal_const_left (Fin.elim0 : Fin 0 → α)
        hW.aemeasurable]
      simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hcomp : (finSuccEquiv α m) ∘ prefixVec S (m + 1) =
          fun ω ↦ (S m ω, prefixVec S m ω) := by
        ext ω <;> rfl
      have h1 : InformationTheory.condEntropyRVReal (prefixVec S (m + 1)) W P =
          InformationTheory.condEntropyRVReal (fun ω ↦ (S m ω, prefixVec S m ω)) W P := by
        rw [← hcomp]
        exact (InformationTheory.condEntropyRVReal_comp_equiv_left (finSuccEquiv α m)
          (measurable_prefixVec hS (m + 1)).aemeasurable hW.aemeasurable).symm
      rw [h1, InformationTheory.condEntropyRVReal_prod_left
        (U := S m) (V := prefixVec S m) (W := W)
        (hS m).aemeasurable (measurable_prefixVec hS m).aemeasurable hW.aemeasurable, add_div]
      rfl
  rw [finiteHorizonMI, mutualInfoBits,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (measurable_prefixVec hS n).aemeasurable (measurable_prefixVec hSHat n).aemeasurable,
    sub_div, hH_chain n, hHcond_chain n (prefixVec SHat n) (measurable_prefixVec hSHat n),
    Finset.sum_sub_distrib]

/-- Conditioning on additional observations never increases conditional entropy:
if $f(W_1) = W_2$ for a measurable map $f$, then $H_2(U \mid W_1) \le H_2(U \mid W_2)$. -/
theorem condEntropyBits_le_of_factor {Ω X Z₁ Z₂ : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z₁] [MeasurableSpace Z₁] [MeasurableSingletonClass Z₁]
    [Fintype Z₂] [MeasurableSpace Z₂] [MeasurableSingletonClass Z₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} {W₁ : Ω → Z₁} {W₂ : Ω → Z₂}
    (hU : Measurable U) (hW₁ : Measurable W₁) {f : Z₁ → Z₂} (hf : Measurable f)
    (hfac : f ∘ W₁ = W₂) :
    condEntropyBits U W₁ P ≤ condEntropyBits U W₂ P := by
  unfold condEntropyBits
  rw [← hfac]
  exact div_le_div_of_nonneg_right
    (InformationTheory.condEntropyRVReal_le_comp_right hU.aemeasurable hW₁.aemeasurable hf)
    (Real.log_nonneg one_le_two)

/-- Causality lower bound (Eq. 29): discarding future outputs $\hat{S}_{i+1}^{n-1}$ and
past outputs $\hat{S}_0^{i-1}$ yields a lower bound on $I_2(S_0^{n-1}; \hat{S}_0^{n-1})$. -/
theorem causal_lower_bound_finiteHorizonMI {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → α} {SHat : ℕ → Ω → β}
    (hS : ∀ i, Measurable (S i)) (hSHat : ∀ i, Measurable (SHat i)) (n : ℕ) :
    ∑ i ∈ Finset.range n,
      (condEntropyBits (S i) (prefixVec S i) P -
        condEntropyBits (S i) (fun ω ↦ (prefixVec S i ω, SHat i ω)) P) ≤
      finiteHorizonMI S SHat P n := by
  rw [finiteHorizonMI_eq_sum_condEntropy hS hSHat n]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  refine sub_le_sub_left ?_ _
  refine condEntropyBits_le_of_factor (hS i)
    ((measurable_prefixVec hS i).prodMk (measurable_prefixVec hSHat n))
    (measurable_fst.prodMk ((measurable_pi_apply ⟨i, hin⟩).comp measurable_snd)) ?_
  ext ω <;> rfl

/-- Finite-memory truncation inequality (Eq. 38): discarding symbols transmitted prior to the
effective memory window $[i - M + 1, i - 1]$ increases conditional entropy:
$H_2(S_i \mid S_0^{i-1}, \hat{S}_i) \le H_2(S_i \mid S_{i-M+1}^{i-1}, \hat{S}_i)$. -/
theorem finiteMemory_condEntropy_le {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → α} {SHat : ℕ → Ω → β}
    (hS : ∀ k, Measurable (S k)) (hSHat : ∀ k, Measurable (SHat k))
    {M i : ℕ} (hi : M - 1 ≤ i) :
    condEntropyBits (S i) (fun ω ↦ (prefixVec S i ω, SHat i ω)) P ≤
      condEntropyBits (S i)
        (fun ω ↦ ((fun j : Fin (M - 1) ↦ S (i - (M - 1) + j.val) ω), SHat i ω)) P := by
  let f : (Fin i → α) × β → (Fin (M - 1) → α) × β :=
    fun p ↦ ((fun j : Fin (M - 1) ↦ p.1 ⟨i - (M - 1) + j.val, by omega⟩), p.2)
  have hf : Measurable f :=
    (Measurable.of_eval fun j : Fin (M - 1) ↦
      (measurable_pi_apply (⟨i - (M - 1) + j.val, by omega⟩ : Fin i)).comp measurable_fst).prodMk
      measurable_snd
  refine condEntropyBits_le_of_factor (hS i)
    ((measurable_prefixVec hS i).prodMk (hSHat i)) hf ?_
  ext ω <;> rfl

/-- ISI-unaware conditioning inequality (Eq. 46, `\label{eq:ISIA<ISIU}`):
disregarding the preceding symbols $S_{i-M+1}^{i-1}$ increases conditional entropy:
$H_2(S_i \mid S_{i-M+1}^{i-1}, \hat{S}_i) \le H_2(S_i \mid \hat{S}_i)$. -/
theorem isiUnaware_condEntropy_le {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → α} {SHat : ℕ → Ω → β}
    (hS : ∀ k, Measurable (S k)) (hSHat : ∀ k, Measurable (SHat k))
    (M i : ℕ) :
    condEntropyBits (S i)
        (fun ω ↦ ((fun j : Fin (M - 1) ↦ S (i - (M - 1) + j.val) ω), SHat i ω)) P ≤
      condEntropyBits (S i) (SHat i) P := by
  refine condEntropyBits_le_of_factor (hS i)
    ((Measurable.of_eval fun j : Fin (M - 1) ↦
      hS (i - (M - 1) + j.val)).prodMk (hSHat i))
    measurable_snd ?_
  rfl

/-- Achievable Information Rate $\mathrm{AIR} = I(S; \hat{S}) / T_{\mathrm{sym}}$ in bit/s
(Eq. 25). -/
def achievableInfoRate (miBits T_sym : ℝ) : ℝ :=
  miBits / T_sym

/-- Memoryless channel capacity $C = \sup_{P_S} \mathrm{AIR}$ over a feasible input-parameter
set (Eq. 24, `\label{eq:capacity}`). -/
def memorylessCapacity {ι : Type*} (feasible : Set ι) (air : ι → ℝ) : ℝ :=
  sSup (air '' feasible)

/-! ### First-Order Binary Markov Source and Entropy Rate -/

/-- One-step transition probability $P_{S_i \mid S_{i-1}}(s_{\mathrm{curr}} \mid s_{\mathrm{prev}})$
for the two-state binary Markov chain (`false` = `"0"`, `true` = `"1"`) with crossover
probabilities $p = P(1 \mid 0)$ and $q = P(0 \mid 1)$ (Eq. 30, `\label{eq:MKVmat}`). -/
def markovTransProb (p q : ℝ) (sPrev sCurr : Bool) : ℝ :=
  match sPrev, sCurr with
  | false, false => 1 - p
  | false, true => p
  | true, false => q
  | true, true => 1 - q

/-- Non-negativity of `markovTransProb` for $p, q \in [0, 1]$. -/
theorem markovTransProb_nonneg {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (sPrev sCurr : Bool) :
    0 ≤ markovTransProb p q sPrev sCurr := by
  cases sPrev <;> cases sCurr <;> simp [markovTransProb] <;> linarith

/-- Each row of the binary Markov transition matrix sums to `1`. -/
theorem markovTransProb_sum_one (p q : ℝ) (sPrev : Bool) :
    ∑ sCurr : Bool, markovTransProb p q sPrev sCurr = 1 := by
  cases sPrev <;> simp [markovTransProb]

/-- Stationary probability $\pi_0 = \frac{q}{p + q}$ of symbol `"0"` (`false`),
defaulting to $1/2$ at the degenerate absorbing point $p = q = 0$
(Eq. 31, `\label{eq:pi0stationany}`). -/
def markovStatProbZero (p q : ℝ) : ℝ :=
  if p + q = 0 then 2⁻¹ else q / (p + q)

/-- Stationary probability $\pi_1 = \frac{p}{p + q}$ of symbol `"1"` (`true`),
defaulting to $1/2$ at the degenerate absorbing point $p = q = 0$
(Eq. 32, `\label{eq:pi1stationany}`). -/
def markovStatProbOne (p q : ℝ) : ℝ :=
  if p + q = 0 then 2⁻¹ else p / (p + q)

/-- Stationary probability $\pi_{s}$ of symbol $s \in \{\mathrm{false}, \mathrm{true}\}$. -/
def markovStatProb (p q : ℝ) (s : Bool) : ℝ :=
  if s then markovStatProbOne p q else markovStatProbZero p q

/-- Non-negativity of `markovStatProb` for $p, q \ge 0$. -/
theorem markovStatProb_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (s : Bool) :
    0 ≤ markovStatProb p q s := by
  cases s
  · simp only [markovStatProb, Bool.false_eq_true, ↓reduceIte, markovStatProbZero]
    split_ifs
    · norm_num
    · exact div_nonneg hq (add_nonneg hp hq)
  · simp only [markovStatProb, ↓reduceIte, markovStatProbOne]
    split_ifs
    · norm_num
    · exact div_nonneg hp (add_nonneg hp hq)

/-- Normalization $\pi_0 + \pi_1 = 1$ for all $p, q \in \mathbb{R}$. -/
theorem markovStatProb_sum_one (p q : ℝ) :
    ∑ s : Bool, markovStatProb p q s = 1 := by
  unfold markovStatProb markovStatProbOne markovStatProbZero
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  split_ifs with h
  · norm_num
  · rw [← add_div, div_self h]

/-- When $p = q$, the stationary Markov distribution is equiprobable:
$\pi_0 = \pi_1 = 1/2$ (Sec. 4). -/
theorem markovStatProb_eq_half_of_eq {p q : ℝ} (hpq : p = q) :
    markovStatProbZero p q = 2⁻¹ ∧ markovStatProbOne p q = 2⁻¹ := by
  subst hpq
  unfold markovStatProbZero markovStatProbOne
  split_ifs with h
  · exact ⟨rfl, rfl⟩
  · have hp0 : p ≠ 0 := by intro hp; apply h; simp [hp]
    have heq : p / (p + p) = 2⁻¹ := by field_simp [hp0]; ring
    exact ⟨heq, heq⟩

/-- Stationarity invariance $\sum_{s_{\mathrm{prev}}} \pi_{s_{\mathrm{prev}}}
P(s_{\mathrm{curr}} \mid s_{\mathrm{prev}}) = \pi_{s_{\mathrm{curr}}}$ for $p, q \ge 0$
(Eq. 30, `\label{eq:MKVmat}`). -/
theorem markovStatProb_invariant {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (sCurr : Bool) :
    ∑ sPrev : Bool, markovStatProb p q sPrev * markovTransProb p q sPrev sCurr =
      markovStatProb p q sCurr := by
  unfold markovStatProb markovStatProbOne markovStatProbZero markovTransProb
  cases sCurr <;> simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] <;>
    split_ifs with h
  · linarith
  · field_simp [h]; ring
  · linarith
  · field_simp [h]; ring

/-- Joint stationary probability of a finite binary sequence $s_0^{k-1}$ under the first-order
Markov source (Eq. 44, `\label{eq:hatSJpreS}`). -/
def markovSeqProb (p q : ℝ) {k : ℕ} (s : Fin k → Bool) : ℝ :=
  match k with
  | 0 => 1
  | m + 1 =>
    markovStatProb p q (s 0) *
      ∏ j : Fin m, markovTransProb p q (s j.castSucc) (s j.succ)

/-- Conditional next-symbol probability $P_{S_i \mid S_{i-M+1}^{i-1}}(s_i \mid s_{i-M+1}^{i-1})$:
$P_{S_i \mid S_{i-1}}(s_i \mid s_{i-1})$ when $M \ge 2$, and $\pi_{s_i}$ when $M \le 1$. -/
def markovNextProb (p q : ℝ) {M : ℕ} (sPast : Fin (M - 1) → Bool) (sCurr : Bool) : ℝ :=
  if hM : 2 ≤ M then
    markovTransProb p q (sPast ⟨M - 2, by omega⟩) sCurr
  else
    markovStatProb p q sCurr

private lemma markovSeqProb_snoc (p q : ℝ) {m : ℕ} (s : Fin (m + 1) → Bool) (b : Bool) :
    markovSeqProb p q (Fin.snoc s b) =
      markovSeqProb p q s * markovTransProb p q (s (Fin.last m)) b := by
  unfold markovSeqProb
  dsimp only
  rw [Fin.prod_univ_castSucc]
  have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
  simp only [h0, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- Product rule $P(s_{i-M+1}^{i-1}) P(s_i \mid s_{i-M+1}^{i-1}) = P(s_{i-M+1}^i)$
for $M \ge 2$. -/
theorem markovSeqProb_mul_markovNextProb (p q : ℝ) {M : ℕ} (hM : 2 ≤ M)
    (sPast : Fin (M - 1) → Bool) (sCurr : Bool) :
    markovSeqProb p q sPast * markovNextProb p q sPast sCurr =
      markovSeqProb p q (Fin.snoc sPast sCurr) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  simp only [markovNextProb, le_add_iff_nonneg_left, zero_le, ↓reduceDIte]
  exact (markovSeqProb_snoc p q (m := m) sPast sCurr).symm

/-- Stationary entropy rate $H(S_i \mid S_{i-1}) = \pi_0 H_2(p) + \pi_1 H_2(q)$ of the
first-order binary Markov source in bits per symbol (Eq. 35, `\label{eq:HCoSrc}`). -/
def markovEntropyRate (p q : ℝ) : ℝ :=
  markovStatProbZero p q * binEntropy2 p + markovStatProbOne p q * binEntropy2 q

/-- Non-negativity of `markovEntropyRate` for $p, q \in [0, 1]$. -/
theorem markovEntropyRate_nonneg {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ markovEntropyRate p q := by
  unfold markovEntropyRate
  exact add_nonneg
    (mul_nonneg (markovStatProb_nonneg hp0 hq0 false) (binEntropy2_nonneg hp0 hp1))
    (mul_nonneg (markovStatProb_nonneg hp0 hq0 true) (binEntropy2_nonneg hq0 hq1))

/-- Upper bound `markovEntropyRate p q ≤ 1` bit for $p, q \in [0, 1]$. -/
theorem markovEntropyRate_le_one {p q : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) :
    markovEntropyRate p q ≤ 1 := by
  unfold markovEntropyRate
  have h0 : 0 ≤ markovStatProbZero p q := markovStatProb_nonneg hp0 hq0 false
  have h1 : 0 ≤ markovStatProbOne p q := markovStatProb_nonneg hp0 hq0 true
  have hsum : markovStatProbOne p q + markovStatProbZero p q = 1 := by
    simpa [markovStatProb] using markovStatProb_sum_one p q
  nlinarith [binEntropy2_le_one p, binEntropy2_le_one q]

/-- Initial stationary probability mass function on `Bool` for the Markov source. -/
def markovInitPMF (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) : PMF Bool :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (markovStatProb p q s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ markovStatProb_nonneg hp hq s),
      markovStatProb_sum_one, ENNReal.ofReal_one])

/-- One-step Markov transition kernel on `Bool` for the correlated binary source. -/
def markovStepKernel (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ProbabilityTheory.Kernel Bool Bool where
  toFun sPrev :=
    (PMF.ofFintype (fun sCurr ↦ ENNReal.ofReal (markovTransProb p q sPrev sCurr)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun sCurr _ ↦
          markovTransProb_nonneg hp0 hp1 hq0 hq1 sPrev sCurr),
        markovTransProb_sum_one, ENNReal.ofReal_one])).toMeasure
  measurable' := Measurable.of_discrete

instance instIsMarkovKernel_markovStepKernel (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ProbabilityTheory.IsMarkovKernel (markovStepKernel p q hp0 hp1 hq0 hq1) where
  isProbabilityMeasure _ := PMF.toMeasure.isProbabilityMeasure _

/-- Trajectory measure on `ℕ → Bool` of the stationary first-order binary Markov source,
constructed via `TauCeti.Probability.markovChainLaw`. -/
def markovSourceLaw (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Measure (ℕ → Bool) :=
  TauCeti.Probability.markovChainLaw
    (markovInitPMF p q hp0 hq0).toMeasure
    (markovStepKernel p q hp0 hp1 hq0 hq1)

/-! ### Closed-Form Mutual Information and Capacity Formulas (Eqs. 45, 53, 57, 58) -/

/-- Helper computing $-x \log_2 x$ with $0 \log_2 0 = 0$. -/
def negMulLog2 (x : ℝ) : ℝ :=
  Real.negMulLog x / Real.log 2

/-- Closed-form mutual information $I_{\mathrm{ISIA}}^{\mathrm{CRR}}$ for a correlated Markov
source with an ISI-aware threshold receiver (Eq. 45, `\label{eq:I_ISIA_CRR}`). -/
def miISIACorr (p q : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) : ℝ :=
  posPart (markovEntropyRate p q -
    ∑ sPast : Fin (M - 1) → Bool, ∑ sHat : Bool,
      let denom := ∑ x : Bool, W sPast x sHat * markovNextProb p q sPast x
      (denom * markovSeqProb p q sPast) *
        ∑ sCurr : Bool,
          negMulLog2 ((W sPast sCurr sHat * markovNextProb p q sPast sCurr) / denom))

/-- Closed-form mutual information $I_{\mathrm{ISIU}}^{\mathrm{CRR}}$ for a correlated Markov
source with an ISI-unaware threshold receiver, incorporating the current-symbol factor
$P_{S_i \mid S_{i-1}}(s_i \mid s_{i-1})$ in the outer joint weight
(corrected Eq. 53, `\label{eq:I_ISIU_CRR}`). -/
def miISIUCorr (p q : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) : ℝ :=
  posPart (markovEntropyRate p q -
    ∑ sCurr : Bool, ∑ sHat : Bool,
      let num := ∑ sPast : Fin (M - 1) → Bool,
        W sPast sCurr sHat * markovSeqProb p q sPast * markovNextProb p q sPast sCurr
      let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
        W sPast x sHat * markovSeqProb p q sPast * markovNextProb p q sPast x
      num * (-Real.log (num / den) / Real.log 2))

/-- Literal printed expression of Eq. (53) (`\label{eq:I_ISIU_CRR}`) in the source paper,
where the outer sum omits $P_{S_i \mid S_{i-1}}(s_i \mid s_{i-1})$. -/
def rawPrintedMiISIUCorr (p q : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) : ℝ :=
  posPart (markovEntropyRate p q +
    ∑ sCurr : Bool, ∑ sHat : Bool,
      let outer := ∑ sPast : Fin (M - 1) → Bool,
        W sPast sCurr sHat * markovSeqProb p q sPast
      let num := ∑ sPast : Fin (M - 1) → Bool,
        W sPast sCurr sHat * markovSeqProb p q sPast * markovNextProb p q sPast sCurr
      let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
        W sPast x sHat * markovSeqProb p q sPast * markovNextProb p q sPast x
      outer * (Real.log (num / den) / Real.log 2))

/-- Bernoulli sequence weight $\lambda_0^{k - w_H(s)} \lambda_1^{w_H(s)}$ for an independent
binary source with $\lambda_1 = 1 - \lambda_0$ (Eq. 56, `\label{eq:indSrc}`). -/
def indSeqProb (lam0 : ℝ) {k : ℕ} (s : Fin k → Bool) : ℝ :=
  lam0 ^ (k - hammingWeight s) * (1 - lam0) ^ hammingWeight s

/-- Closed-form mutual information $I_{\mathrm{ISIA}}^{\mathrm{IND}}$ for an independent source
with an ISI-aware threshold receiver (Eq. 57, `\label{eq:I_ISIA_IND}`). -/
def miISIAInd (lam0 : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) : ℝ :=
  posPart (binEntropy2 lam0 -
    ∑ sPast : Fin (M - 1) → Bool, ∑ sHat : Bool,
      let pCurr (b : Bool) : ℝ := if b then 1 - lam0 else lam0
      let denom := ∑ x : Bool, pCurr x * W sPast x sHat
      (indSeqProb lam0 sPast * denom) *
        ∑ sCurr : Bool,
          negMulLog2 ((pCurr sCurr * W sPast sCurr sHat) / denom))

/-- Closed-form mutual information $I_{\mathrm{ISIU}}^{\mathrm{IND}}$ for an independent source
with an ISI-unaware threshold receiver, incorporating the current-symbol factor
$\lambda_0^{1-s_i}\lambda_1^{s_i}$ in the outer joint weight
(corrected Eq. 58, `\label{eq:I_ISIU_IND}`). -/
def miISIUInd (lam0 : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) : ℝ :=
  posPart (binEntropy2 lam0 -
    ∑ sCurr : Bool, ∑ sHat : Bool,
      let pCurr (b : Bool) : ℝ := if b then 1 - lam0 else lam0
      let num := ∑ sPast : Fin (M - 1) → Bool,
        indSeqProb lam0 sPast * pCurr sCurr * W sPast sCurr sHat
      let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
        indSeqProb lam0 sPast * pCurr x * W sPast x sHat
      num * (-Real.log (num / den) / Real.log 2))

/-- Literal printed expression of Eq. (58) (`\label{eq:I_ISIU_IND}`) in the source paper,
where the outer sum omits $\lambda_0^{1-s_i}\lambda_1^{s_i}$. -/
def rawPrintedMiISIUInd (lam0 : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) : ℝ :=
  posPart (binEntropy2 lam0 +
    ∑ sCurr : Bool, ∑ sHat : Bool,
      let pCurr (b : Bool) : ℝ := if b then 1 - lam0 else lam0
      let outer := ∑ sPast : Fin (M - 1) → Bool,
        indSeqProb lam0 sPast * W sPast sCurr sHat
      let num := ∑ sPast : Fin (M - 1) → Bool,
        indSeqProb lam0 sPast * pCurr sCurr * W sPast sCurr sHat
      let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
        indSeqProb lam0 sPast * pCurr x * W sPast x sHat
      outer * (Real.log (num / den) / Real.log 2))

/-- Memoryless capacity $C_{\mathrm{ISIA}}^{\mathrm{CRR}}$ maximizing AIR over $(p, q) \in [0, 1]^2$
and detector threshold $\tau \in \mathbb{R}$. -/
def capISIACorr (N_T μ_E σ_E_sq T_sym : ℝ) (h : ℕ → ℝ) (M : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
    r = achievableInfoRate
      (miISIACorr p q (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym }

/-- Memoryless capacity $C_{\mathrm{ISIU}}^{\mathrm{CRR}}$ maximizing AIR over $(p, q) \in [0, 1]^2$
and detector threshold $\tau \in \mathbb{R}$. -/
def capISIUCorr (N_T μ_E σ_E_sq T_sym : ℝ) (h : ℕ → ℝ) (M : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
    r = achievableInfoRate
      (miISIUCorr p q (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym }

/-- Memoryless capacity $C_{\mathrm{ISIA}}^{\mathrm{IND}}$ maximizing AIR over
$\lambda_0 \in [0, 1]$ and detector threshold $\tau \in \mathbb{R}$. -/
def capISIAInd (N_T μ_E σ_E_sq T_sym : ℝ) (h : ℕ → ℝ) (M : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ lam0 ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
    r = achievableInfoRate
      (miISIAInd lam0 (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym }

/-- Memoryless capacity $C_{\mathrm{ISIU}}^{\mathrm{IND}}$ maximizing AIR over
$\lambda_0 \in [0, 1]$ and detector threshold $\tau \in \mathbb{R}$. -/
def capISIUInd (N_T μ_E σ_E_sq T_sym : ℝ) (h : ℕ → ℝ) (M : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ lam0 ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
    r = achievableInfoRate
      (miISIUInd lam0 (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym }

/-! ### Definitional Unfolding Lemmas and Trajectory-Law Bridge -/

/-- Definitional unfolding of `shannonEntropyBits`. -/
theorem shannonEntropyBits_def {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) :
    shannonEntropyBits U P = InformationTheory.shannonEntropyRVReal U P / Real.log 2 := by
  unfold shannonEntropyBits; rfl

/-- Definitional unfolding of `condEntropyBits`. -/
theorem condEntropyBits_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyBits U V P = InformationTheory.condEntropyRVReal U V P / Real.log 2 := by
  unfold condEntropyBits; rfl

/-- Definitional unfolding of `mutualInfoBits`. -/
theorem mutualInfoBits_def {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    mutualInfoBits U V P = (InformationTheory.mutualInfoRV U V P).toReal / Real.log 2 := by
  unfold mutualInfoBits; rfl

/-- Definitional unfolding of `condMutualInfoBits`. -/
theorem condMutualInfoBits_def {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [Fintype Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    condMutualInfoBits U V W P = InformationTheory.condMutualInfoRVReal U V W P / Real.log 2 := by
  unfold condMutualInfoBits; rfl

/-- Definitional unfolding of `prefixVec`. -/
theorem prefixVec_def {Ω γ : Type*} (X : ℕ → Ω → γ) (k : ℕ) (ω : Ω) :
    prefixVec X k ω = fun i ↦ X i.val ω := by
  unfold prefixVec; rfl

/-- Definitional unfolding of `achievableInfoRate`. -/
theorem achievableInfoRate_def (miBits T_sym : ℝ) :
    achievableInfoRate miBits T_sym = miBits / T_sym := by
  unfold achievableInfoRate; rfl

/-- Definitional unfolding of `memorylessCapacity`. -/
theorem memorylessCapacity_def {ι : Type*} (feasible : Set ι) (air : ι → ℝ) :
    memorylessCapacity feasible air = sSup (air '' feasible) := by
  unfold memorylessCapacity; rfl

/-- Definitional unfolding of `markovTransProb`. -/
theorem markovTransProb_def (p q : ℝ) (sPrev sCurr : Bool) :
    markovTransProb p q sPrev sCurr =
      match sPrev, sCurr with
      | false, false => 1 - p
      | false, true => p
      | true, false => q
      | true, true => 1 - q := by
  unfold markovTransProb; rfl

/-- Definitional unfolding of `markovStatProbZero`. -/
theorem markovStatProbZero_def (p q : ℝ) :
    markovStatProbZero p q = if p + q = 0 then 2⁻¹ else q / (p + q) := by
  unfold markovStatProbZero; rfl

/-- Definitional unfolding of `markovStatProbOne`. -/
theorem markovStatProbOne_def (p q : ℝ) :
    markovStatProbOne p q = if p + q = 0 then 2⁻¹ else p / (p + q) := by
  unfold markovStatProbOne; rfl

/-- Definitional unfolding of `markovStatProb`. -/
theorem markovStatProb_def (p q : ℝ) (s : Bool) :
    markovStatProb p q s = if s then markovStatProbOne p q else markovStatProbZero p q := by
  unfold markovStatProb; rfl

/-- Definitional unfolding of `markovSeqProb` at length `0`. -/
theorem markovSeqProb_zero (p q : ℝ) (s : Fin 0 → Bool) :
    markovSeqProb p q s = 1 := by
  unfold markovSeqProb; rfl

/-- Definitional unfolding of `markovSeqProb` at successor length `m + 1`. -/
theorem markovSeqProb_succ (p q : ℝ) {m : ℕ} (s : Fin (m + 1) → Bool) :
    markovSeqProb p q s =
      markovStatProb p q (s 0) *
        ∏ j : Fin m, markovTransProb p q (s j.castSucc) (s j.succ) := by
  unfold markovSeqProb; rfl

/-- Definitional unfolding of `markovNextProb`. -/
theorem markovNextProb_def (p q : ℝ) {M : ℕ} (sPast : Fin (M - 1) → Bool) (sCurr : Bool) :
    markovNextProb p q sPast sCurr =
      if hM : 2 ≤ M then markovTransProb p q (sPast ⟨M - 2, by omega⟩) sCurr
      else markovStatProb p q sCurr := by
  unfold markovNextProb; rfl

/-- Definitional unfolding of `markovEntropyRate`. -/
theorem markovEntropyRate_def (p q : ℝ) :
    markovEntropyRate p q =
      markovStatProbZero p q * binEntropy2 p + markovStatProbOne p q * binEntropy2 q := by
  unfold markovEntropyRate; rfl

/-- Definitional unfolding of `negMulLog2`. -/
theorem negMulLog2_def (x : ℝ) :
    negMulLog2 x = Real.negMulLog x / Real.log 2 := by
  unfold negMulLog2; rfl

/-- Definitional unfolding of `indSeqProb`. -/
theorem indSeqProb_def (lam0 : ℝ) {k : ℕ} (s : Fin k → Bool) :
    indSeqProb lam0 s = lam0 ^ (k - hammingWeight s) * (1 - lam0) ^ hammingWeight s := by
  unfold indSeqProb; rfl

/-- Definitional unfolding of `miISIACorr`. -/
theorem miISIACorr_def (p q : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) :
    miISIACorr p q W =
      posPart (markovEntropyRate p q -
        ∑ sPast : Fin (M - 1) → Bool, ∑ sHat : Bool,
          let denom := ∑ x : Bool, W sPast x sHat * markovNextProb p q sPast x
          (denom * markovSeqProb p q sPast) *
            ∑ sCurr : Bool,
              negMulLog2 ((W sPast sCurr sHat * markovNextProb p q sPast sCurr) / denom)) := by
  unfold miISIACorr; rfl

/-- Definitional unfolding of `miISIUCorr`. -/
theorem miISIUCorr_def (p q : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) :
    miISIUCorr p q W =
      posPart (markovEntropyRate p q -
        ∑ sCurr : Bool, ∑ sHat : Bool,
          let num := ∑ sPast : Fin (M - 1) → Bool,
            W sPast sCurr sHat * markovSeqProb p q sPast * markovNextProb p q sPast sCurr
          let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
            W sPast x sHat * markovSeqProb p q sPast * markovNextProb p q sPast x
          num * (-Real.log (num / den) / Real.log 2)) := by
  unfold miISIUCorr; rfl

/-- Definitional unfolding of `rawPrintedMiISIUCorr`. -/
theorem rawPrintedMiISIUCorr_def (p q : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) :
    rawPrintedMiISIUCorr p q W =
      posPart (markovEntropyRate p q +
        ∑ sCurr : Bool, ∑ sHat : Bool,
          let outer := ∑ sPast : Fin (M - 1) → Bool,
            W sPast sCurr sHat * markovSeqProb p q sPast
          let num := ∑ sPast : Fin (M - 1) → Bool,
            W sPast sCurr sHat * markovSeqProb p q sPast * markovNextProb p q sPast sCurr
          let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
            W sPast x sHat * markovSeqProb p q sPast * markovNextProb p q sPast x
          outer * (Real.log (num / den) / Real.log 2)) := by
  unfold rawPrintedMiISIUCorr; rfl

/-- Definitional unfolding of `miISIAInd`. -/
theorem miISIAInd_def (lam0 : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) :
    miISIAInd lam0 W =
      posPart (binEntropy2 lam0 -
        ∑ sPast : Fin (M - 1) → Bool, ∑ sHat : Bool,
          let pCurr (b : Bool) : ℝ := if b then 1 - lam0 else lam0
          let denom := ∑ x : Bool, pCurr x * W sPast x sHat
          (indSeqProb lam0 sPast * denom) *
            ∑ sCurr : Bool,
              negMulLog2 ((pCurr sCurr * W sPast sCurr sHat) / denom)) := by
  unfold miISIAInd; rfl

/-- Definitional unfolding of `miISIUInd`. -/
theorem miISIUInd_def (lam0 : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) :
    miISIUInd lam0 W =
      posPart (binEntropy2 lam0 -
        ∑ sCurr : Bool, ∑ sHat : Bool,
          let pCurr (b : Bool) : ℝ := if b then 1 - lam0 else lam0
          let num := ∑ sPast : Fin (M - 1) → Bool,
            indSeqProb lam0 sPast * pCurr sCurr * W sPast sCurr sHat
          let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
            indSeqProb lam0 sPast * pCurr x * W sPast x sHat
          num * (-Real.log (num / den) / Real.log 2)) := by
  unfold miISIUInd; rfl

/-- Definitional unfolding of `rawPrintedMiISIUInd`. -/
theorem rawPrintedMiISIUInd_def (lam0 : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) :
    rawPrintedMiISIUInd lam0 W =
      posPart (binEntropy2 lam0 +
        ∑ sCurr : Bool, ∑ sHat : Bool,
          let pCurr (b : Bool) : ℝ := if b then 1 - lam0 else lam0
          let outer := ∑ sPast : Fin (M - 1) → Bool,
            indSeqProb lam0 sPast * W sPast sCurr sHat
          let num := ∑ sPast : Fin (M - 1) → Bool,
            indSeqProb lam0 sPast * pCurr sCurr * W sPast sCurr sHat
          let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
            indSeqProb lam0 sPast * pCurr x * W sPast x sHat
          outer * (Real.log (num / den) / Real.log 2)) := by
  unfold rawPrintedMiISIUInd; rfl

/-- Definitional unfolding of `capISIACorr`. -/
theorem capISIACorr_def (N_T μ_E σ_E_sq T_sym : ℝ) (h : ℕ → ℝ) (M : ℕ) :
    capISIACorr N_T μ_E σ_E_sq T_sym h M =
      sSup { r : ℝ | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
        r = achievableInfoRate
          (miISIACorr p q (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym } := by
  unfold capISIACorr; rfl

/-- Definitional unfolding of `capISIUCorr`. -/
theorem capISIUCorr_def (N_T μ_E σ_E_sq T_sym : ℝ) (h : ℕ → ℝ) (M : ℕ) :
    capISIUCorr N_T μ_E σ_E_sq T_sym h M =
      sSup { r : ℝ | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
        r = achievableInfoRate
          (miISIUCorr p q (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym } := by
  unfold capISIUCorr; rfl

/-- Definitional unfolding of `capISIAInd`. -/
theorem capISIAInd_def (N_T μ_E σ_E_sq T_sym : ℝ) (h : ℕ → ℝ) (M : ℕ) :
    capISIAInd N_T μ_E σ_E_sq T_sym h M =
      sSup { r : ℝ | ∃ lam0 ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
        r = achievableInfoRate
          (miISIAInd lam0 (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym } := by
  unfold capISIAInd; rfl

/-- Definitional unfolding of `capISIUInd`. -/
theorem capISIUInd_def (N_T μ_E σ_E_sq T_sym : ℝ) (h : ℕ → ℝ) (M : ℕ) :
    capISIUInd N_T μ_E σ_E_sq T_sym h M =
      sSup { r : ℝ | ∃ lam0 ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
        r = achievableInfoRate
          (miISIUInd lam0 (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym } := by
  unfold capISIUInd; rfl

/-- Cylinder probabilities of `markovSourceLaw` on length `n + 1` match `markovSeqProb`
(Eq. 44). -/
theorem markovSourceLaw_prefixLaw_singleton {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (w : Fin (n + 1) → Bool) :
    ((markovSourceLaw p q hp0 hp1 hq0 hq1).map (fun x (i : Fin (n + 1)) ↦ x i.1)).real {w} =
      markovSeqProb p q w := by
  rw [MeasureTheory.measureReal_def, markovSourceLaw,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  have hinit : ((markovInitPMF p q hp0 hq0).toMeasure {w 0}).toReal =
      markovStatProb p q (w 0) := by
    unfold markovInitPMF
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [ENNReal.toReal_ofReal (markovStatProb_nonneg hp0 hq0 _)]
  have hstep : ∀ j : Fin n,
      (markovStepKernel p q hp0 hp1 hq0 hq1 (w j.castSucc) {w j.succ}).toReal =
        markovTransProb p q (w j.castSucc) (w j.succ) := by
    intro j
    have hk : markovStepKernel p q hp0 hp1 hq0 hq1 (w j.castSucc) =
        (PMF.ofFintype (fun sCurr ↦ ENNReal.ofReal (markovTransProb p q (w j.castSucc) sCurr))
          (by rw [← ENNReal.ofReal_sum_of_nonneg (fun sCurr _ ↦
              markovTransProb_nonneg hp0 hp1 hq0 hq1 (w j.castSucc) sCurr),
            markovTransProb_sum_one, ENNReal.ofReal_one])).toMeasure := by
      unfold markovStepKernel; rfl
    rw [hk, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [ENNReal.toReal_ofReal (markovTransProb_nonneg hp0 hp1 hq0 hq1 _ _)]
  rw [ENNReal.toReal_mul, hinit, ENNReal.toReal_prod, markovSeqProb_succ]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ hstep j

end Papers.arxiv_2308_03042
