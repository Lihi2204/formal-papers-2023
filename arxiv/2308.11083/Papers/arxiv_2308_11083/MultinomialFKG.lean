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

public import PaperLib.Probability.StatisticalMechanics.LatticeCorrelation
public import Papers.arxiv_2308_11083.StochasticTools
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Thinned Multinomial Negative Association, Overload Variance, and Adapted Thinning

Thinned-multinomial correlation inequalities (`ProbabilityTheory.fkg_sum_monotone` on
`Fin K → Fin 3`), overload Chebyshev bounds, and martingale thinning domination for Section 7 of
`arXiv:2308.11083`.
Errata: None. -/

public section
namespace Papers.arxiv_2308_11083
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Thinned Multinomial Law, Bin Counts, and Binomial Marginals -/

/-- Every singleton in `Option (Fin n)` is measurable under `Option.instMeasurableSpace`. -/
theorem measurableSet_singleton_optionFin {n : ℕ} (o : Option (Fin n)) :
    MeasurableSet ({o} : Set (Option (Fin n))) :=
  o.casesOn Option.measurableSet_none fun i ↦ by
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton i)
/-- Preimage measurability of any configuration set under coordinatewise measurable maps. -/
theorem measurableSet_preimage_config {K n : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {Y : Fin K → Ω → Option (Fin n)} (hY : ∀ t, Measurable[m] (Y t))
    (E : Set (Fin K → Option (Fin n))) : MeasurableSet[m] {ω | (fun t ↦ Y t ω) ∈ E} := by
  classical
  have hcyl : ∀ y₀ : Fin K → Option (Fin n), MeasurableSet[m] {ω | ∀ t, Y t ω = y₀ t} := fun y₀ ↦ by
    rw [show {ω | ∀ t, Y t ω = y₀ t} = ⋂ t : Fin K, Y t ⁻¹' {y₀ t} by ext ω; simp]
    exact MeasurableSet.iInter fun t ↦ hY t (measurableSet_singleton_optionFin (y₀ t))
  rw [show {ω | (fun t ↦ Y t ω) ∈ E} =
      ⋃ y₀ ∈ (univ : Finset (Fin K → Option (Fin n))).filter (· ∈ E), {ω | ∀ t, Y t ω = y₀ t} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ ⟨fun t ↦ Y t ω, h, fun _ ↦ rfl⟩,
      fun ⟨y₀, hy₀, h⟩ ↦ by rwa [show (fun t ↦ Y t ω) = y₀ from funext h]⟩]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun y₀ _ ↦ hcyl y₀
private lemma integrable_comp_config {k n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Fin k → Ω → Option (Fin n)} (hY : ∀ s, Measurable (Y s))
    (F : (Fin k → Option (Fin n)) → ℝ) : Integrable (fun ω ↦ F (fun s ↦ Y s ω)) P :=
  (integrable_const (univ.sup' ⟨fun _ ↦ none, mem_univ _⟩ fun y ↦ ‖F y‖)).mono'
    ((show Measurable fun ω ↦ F (fun s ↦ Y s ω) from
      fun s _ ↦ measurableSet_preimage_config hY (F ⁻¹' s))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ le_sup' (fun y ↦ ‖F y‖) (mem_univ (fun s ↦ Y s ω)))
/-- Single-trial mass on `Option (Fin n)` assigning $q / n$ to `some i` and $1 - q$ to `none`. -/
noncomputable def thinnedBinProb {n : ℕ} (q : ℝ) : Option (Fin n) → ℝ
  | none => 1 - q | some _ => q / (n : ℝ)
lemma thinnedBinProb_def {n : ℕ} (q : ℝ) (o : Option (Fin n)) :
    thinnedBinProb q o = match o with | none => 1 - q | some _ => q / (n : ℝ) := by rfl
@[simp, grind =] lemma thinnedBinProb_none {n : ℕ} (q : ℝ) :
    thinnedBinProb (n := n) q none = 1 - q := by rfl
@[simp, grind =] lemma thinnedBinProb_some {n : ℕ} (q : ℝ) (i : Fin n) :
    thinnedBinProb q (some i) = q / (n : ℝ) := by rfl
/-- Nonnegativity of `thinnedBinProb q` when $q \in [0, 1]$. -/
theorem thinnedBinProb_nonneg {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (o : Option (Fin n)) :
    0 ≤ thinnedBinProb q o := by
  cases o with | none => exact sub_nonneg.mpr hq.2 | some _ => exact div_nonneg hq.1 n.cast_nonneg
/-- For $n > 0$, `thinnedBinProb q` sums to $1$ across `Option (Fin n)`. -/
theorem sum_thinnedBinProb {n : ℕ} (hn : 0 < n) (q : ℝ) :
    ∑ o : Option (Fin n), thinnedBinProb q o = 1 := by
  rw [Fintype.sum_option]; simp only [thinnedBinProb_none, thinnedBinProb_some, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
/-- For $n > 0$, product weights `∏ t, thinnedBinProb q (y t)` sum to $1$. -/
theorem sum_prod_thinnedBinProb {K n : ℕ} (hn : 0 < n) (q : ℝ) :
    ∑ y : Fin K → Option (Fin n), (∏ t : Fin K, thinnedBinProb q (y t)) = 1 := by
  simp only [← Fintype.prod_sum, sum_thinnedBinProb hn, prod_const_one]
/-- Number of trials in `y : Fin K → Option (Fin n)` landing on `some i`. -/
def configBinCount {K n : ℕ} (y : Fin K → Option (Fin n)) (i : Fin n) : ℕ :=
  (univ.filter fun t : Fin K ↦ y t = some i).card
lemma configBinCount_def {K n : ℕ} (y : Fin K → Option (Fin n)) (i : Fin n) :
    configBinCount y i = (univ.filter fun t : Fin K ↦ y t = some i).card := by rfl
/-- Sample-path count of rounds `t : Fin K` in which `Y t ω = some i`. -/
def binCount {K n : ℕ} {Ω : Type*} (Y : Fin K → Ω → Option (Fin n)) (i : Fin n) (ω : Ω) : ℕ :=
  configBinCount (fun t ↦ Y t ω) i
lemma binCount_def {K n : ℕ} {Ω : Type*} (Y : Fin K → Ω → Option (Fin n)) (i : Fin n) (ω : Ω) :
    binCount Y i ω = configBinCount (fun t ↦ Y t ω) i := by rfl
@[simp, grind =] lemma binCount_apply {K n : ℕ} {Ω : Type*} (Y : Fin K → Ω → Option (Fin n))
    (i : Fin n) (ω : Ω) : binCount Y i ω = (univ.filter fun t ↦ Y t ω = some i).card := by rfl
/-- Binomial upper-tail sum $\sum_{k=T}^K \binom{K}{k} p^k (1 - p)^{K - k}$. -/
noncomputable def binomTailProb (K : ℕ) (p : ℝ) (T : ℕ) : ℝ :=
  ∑ k ∈ Icc T K, (Nat.choose K k : ℝ) * p ^ k * (1 - p) ^ (K - k)
lemma binomTailProb_def (K : ℕ) (p : ℝ) (T : ℕ) :
    binomTailProb K p T = ∑ k ∈ Icc T K, (Nat.choose K k : ℝ) * p ^ k * (1 - p) ^ (K - k) := by rfl
/-- `binomTailProb K p T` is nonnegative for $p \in [0, 1]$. -/
theorem binomTailProb_nonneg {K T : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ binomTailProb K p T :=
  sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 k))
    (pow_nonneg (sub_nonneg.mpr hp.2) (K - k))
/-- Point-mass bound $\binom{K}{T} p^T (1 - p)^{K - T} \le \mathrm{binomTailProb}(K, p, T)$. -/
theorem single_le_binomTailProb {K T : ℕ} (hTK : T ≤ K) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (Nat.choose K T : ℝ) * p ^ T * (1 - p) ^ (K - T) ≤ binomTailProb K p T :=
  single_le_sum (fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 k))
    (pow_nonneg (sub_nonneg.mpr hp.2) (K - k))) (mem_Icc.mpr ⟨le_rfl, hTK⟩)
/-- Joint law of $K$ independent `Option (Fin n)` trials distributed as `thinnedBinProb q`. -/
def IsThinnedMultinomial {K n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (q : ℝ) (Y : Fin K → Ω → Option (Fin n)) : Prop :=
  0 < n ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ t, Measurable (Y t)) ∧ ∀ y₀ : Fin K → Option (Fin n),
    P.real {ω | ∀ t, Y t ω = y₀ t} = ∏ t : Fin K, thinnedBinProb q (y₀ t)
lemma isThinnedMultinomial_def {K n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (q : ℝ) (Y : Fin K → Ω → Option (Fin n)) :
    IsThinnedMultinomial P q Y = (0 < n ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ t, Measurable (Y t)) ∧
      ∀ y₀ : Fin K → Option (Fin n),
        P.real {ω | ∀ t, Y t ω = y₀ t} = ∏ t : Fin K, thinnedBinProb q (y₀ t)) := by rfl
/-- Finite-sum formula for the probability of any event depending on `(Y 0 ω, ..., Y (K - 1) ω)`. -/
theorem IsThinnedMultinomial.measureReal_event {K n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {q : ℝ} {Y : Fin K → Ω → Option (Fin n)}
    (hY : IsThinnedMultinomial P q Y) (E : (Fin K → Option (Fin n)) → Prop) [DecidablePred E] :
    P.real {ω | E (fun t ↦ Y t ω)} =
      ∑ y : Fin K → Option (Fin n) with E y, ∏ t : Fin K, thinnedBinProb q (y t) := by
  classical rcases hY with ⟨_, _, hmeas, hcyl⟩
  let Φ : Ω → (Fin K → Option (Fin n)) := fun ω t ↦ Y t ω
  have hdisj : ((univ.filter E : Finset _) : Set _).PairwiseDisjoint (fun y₀ ↦ {ω | Φ ω = y₀}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [show {ω | E (Φ ω)} = ⋃ y₀ ∈ univ.filter E, {ω | Φ ω = y₀} by ext ω; simp,
    measureReal_biUnion_finset hdisj (fun y₀ _ ↦ measurableSet_preimage_config hmeas {y₀})]
  exact sum_congr rfl fun y₀ _ ↦ by
    rw [show {ω | Φ ω = y₀} = {ω | ∀ t, Y t ω = y₀ t} by ext ω; simp [Φ, funext_iff], hcyl y₀]
/-- Finite-sum expectation formula for any observable of `(Y 0 ω, ..., Y (K - 1) ω)`. -/
theorem IsThinnedMultinomial.integral_comp {K n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ} {Y : Fin K → Ω → Option (Fin n)}
    (hY : IsThinnedMultinomial P q Y) (F : (Fin K → Option (Fin n)) → ℝ) :
    ∫ ω, F (fun t ↦ Y t ω) ∂P =
      ∑ y : Fin K → Option (Fin n), (∏ t : Fin K, thinnedBinProb q (y t)) * F y := by
  classical let Φ : Ω → (Fin K → Option (Fin n)) := fun ω t ↦ Y t ω
  let g : (Fin K → Option (Fin n)) → Ω → ℝ := fun y₀ ω ↦ F y₀ * {ω' | Φ ω' = y₀}.indicator 1 ω
  have hΦ_m : ∀ y₀, MeasurableSet {ω | Φ ω = y₀} :=
    fun y₀ ↦ measurableSet_preimage_config hY.2.2.1 {y₀}
  rw [show (fun ω ↦ F (Φ ω)) = fun ω ↦ ∑ y₀, g y₀ ω from funext fun ω ↦ by
      simp_rw [show ∀ y₀, g y₀ ω = if y₀ = Φ ω then F (Φ ω) else 0 from fun y₀ ↦ by
        dsimp only [g]; by_cases hy : y₀ = Φ ω; · subst hy; simp
        · simp [hy, Ne.symm hy]]; simp,
    integral_finsetSum univ (f := g) fun y₀ _ ↦
      ((integrable_const (1 : ℝ)).indicator (hΦ_m y₀)).const_mul (F y₀)]
  refine sum_congr rfl fun y₀ _ ↦ ?_; dsimp only [g]
  rw [integral_const_mul, integral_indicator_one (hΦ_m y₀),
    show {ω' | Φ ω' = y₀} = {ω' | ∀ t, Y t ω' = y₀ t} by ext ω'; simp [Φ, funext_iff],
    hY.2.2.2 y₀, mul_comm]
private lemma sum_prod_hitSet {K n : ℕ} (hn : 0 < n) (q : ℝ) (i : Fin n) (A : Finset (Fin K)) :
    (∑ y : Fin K → Option (Fin n) with (univ.filter fun t ↦ y t = some i) = A,
      ∏ t : Fin K, thinnedBinProb q (y t)) =
      (q / (n : ℝ)) ^ A.card * (1 - q / (n : ℝ)) ^ (K - A.card) := by
  classical let S_c : Fin K → Finset (Option (Fin n)) :=
    fun t ↦ if t ∈ A then {some i} else univ.erase (some i)
  have hfilt : (univ.filter fun y : Fin K → Option (Fin n) ↦
      (univ.filter fun t ↦ y t = some i) = A) = Fintype.piFinset S_c := by
    ext y; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun hA t ↦ by subst hA; by_cases ht : y t = some i <;> simp [S_c, ht], fun hy ↦ ?_⟩
    ext t; simp only [mem_filter, mem_univ, true_and]; have hyt := hy t; by_cases htA : t ∈ A
    · simp only [S_c, ite_eq_left htA, mem_singleton] at hyt; exact ⟨fun _ ↦ htA, fun _ ↦ hyt⟩
    · simp only [S_c, ite_eq_right htA, mem_erase] at hyt
      exact ⟨fun h ↦ absurd h hyt.1, fun h ↦ absurd h htA⟩
  rw [hfilt, ← Finset.prod_univ_sum]; simp_rw [show ∀ t, (∑ o ∈ S_c t, thinnedBinProb q o) =
      if t ∈ A then q / (n : ℝ) else 1 - q / (n : ℝ) from fun t ↦ by
    by_cases ht : t ∈ A; · simp [S_c, ht]
    · simp only [S_c, ite_eq_right ht]; have htot := sum_thinnedBinProb hn q
      rw [← add_sum_erase univ _ (mem_univ (some i)), thinnedBinProb_some] at htot; linarith]
  rw [prod_ite, prod_const, prod_const]; have hA_eq : univ.filter (· ∈ A) = A := by ext t; simp
  have hcard := card_filter_add_card_filter_not (p := (· ∈ A)) (s := (univ : Finset (Fin K)))
  rw [hA_eq, card_univ, Fintype.card_fin] at hcard
  rw [hA_eq, show (univ.filter (fun t : Fin K ↦ t ∉ A)).card = K - A.card by omega]

/-- Exact binomial point-mass formula for `binCount Y i` under `IsThinnedMultinomial`. -/
theorem IsThinnedMultinomial.measureReal_binCount_eq {K n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {q : ℝ} {Y : Fin K → Ω → Option (Fin n)}
    (hY : IsThinnedMultinomial P q Y) (i : Fin n) (k : ℕ) : P.real {ω | binCount Y i ω = k} =
      (Nat.choose K k : ℝ) * (q / (n : ℝ)) ^ k * (1 - q / (n : ℝ)) ^ (K - k) := by
  classical change P.real {ω | configBinCount (fun t ↦ Y t ω) i = k} = _
  rw [hY.measureReal_event (fun y ↦ configBinCount y i = k)]; simp only [configBinCount_def]
  rw [show (univ.filter fun y : Fin K → Option (Fin n) ↦
      (univ.filter fun t ↦ y t = some i).card = k) = (univ.powersetCard k).biUnion fun A ↦
      univ.filter fun y ↦ (univ.filter fun t ↦ y t = some i) = A by ext y; simp [mem_powersetCard],
    sum_biUnion]
  · rw [sum_congr rfl fun A hA ↦ by
      simpa only [(mem_powersetCard.mp hA).2] using sum_prod_hitSet hY.1 q i A,
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  · exact fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ hy₁ hy₂ ↦
      hne ((mem_filter.mp hy₁).2.symm.trans (mem_filter.mp hy₂).2)
/-- Exact binomial upper-tail probability for `binCount Y i` under `IsThinnedMultinomial`. -/
theorem IsThinnedMultinomial.measureReal_le_binCount {K n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {q : ℝ} {Y : Fin K → Ω → Option (Fin n)}
    (hY : IsThinnedMultinomial P q Y) (i : Fin n) (T : ℕ) :
    P.real {ω | T ≤ binCount Y i ω} = binomTailProb K (q / (n : ℝ)) T := by
  classical have hle : ∀ ω, binCount Y i ω ≤ K :=
    fun ω ↦ by simpa using card_filter_le (univ : Finset (Fin K)) (fun t ↦ Y t ω = some i)
  have hdisj : (Icc T K : Set ℕ).PairwiseDisjoint (fun k ↦ {ω | binCount Y i ω = k}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [show ({ω | T ≤ binCount Y i ω} : Set Ω) = ⋃ k ∈ Icc T K, {ω | binCount Y i ω = k} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_Icc]
      exact ⟨fun h ↦ ⟨binCount Y i ω, ⟨h, hle ω⟩, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk.1⟩,
    measureReal_biUnion_finset hdisj
      (fun k _ ↦ measurableSet_preimage_config hY.2.2.1 {y | configBinCount y i = k}),
    binomTailProb_def]; exact sum_congr rfl fun k _ ↦ hY.measureReal_binCount_eq i k
/-- Survival probability $\mathbb{P}(B_i < T) = 1 - \mathrm{binomTailProb}$. -/
theorem IsThinnedMultinomial.measureReal_binCount_lt {K n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ} {Y : Fin K → Ω → Option (Fin n)}
    (hY : IsThinnedMultinomial P q Y) (i : Fin n) (T : ℕ) :
    P.real {ω | binCount Y i ω < T} = 1 - binomTailProb K (q / (n : ℝ)) T := by
  have hm : MeasurableSet {ω | T ≤ binCount Y i ω} :=
    measurableSet_preimage_config hY.2.2.1 {y | T ≤ configBinCount y i}
  rw [show ({ω | binCount Y i ω < T} : Set Ω) = {ω | T ≤ binCount Y i ω}ᶜ by ext ω; simp [not_le],
    measureReal_compl hm, probReal_univ, hY.measureReal_le_binCount i T]

/-! ### 2. Three-Chain FKG Correlation Inequalities and Overload Bin Counts -/

private lemma isLogSupermodular_pi_prod {K : ℕ} {μ₁ : Fin 3 → ℝ} (hμ₁ : ∀ r, 0 ≤ μ₁ r) :
    IsLogSupermodular (fun z : Fin K → Fin 3 ↦ ∏ t : Fin K, μ₁ (z t)) := by
  have hlin := isLogSupermodular_of_linearOrder hμ₁; suffices ∀ S : Finset (Fin K),
      IsLogSupermodular (fun z : Fin K → Fin 3 ↦ ∏ t ∈ S, μ₁ (z t)) from this univ
  intro S; refine Finset.induction_on S (isLogSupermodular_const zero_le_one) fun a s ha ih ↦ ?_
  exact (funext fun _ ↦ prod_insert ha :
    (fun z : Fin K → Fin 3 ↦ ∏ t ∈ insert a s, μ₁ (z t)) = _) ▸
    IsLogSupermodular.mul ⟨fun z ↦ hμ₁ (z a), fun x y ↦ hlin.2 (x a) (y a)⟩ ih
private noncomputable def chainWeight {n : ℕ} (q : ℝ) (m : ℕ) : Fin 3 → ℝ
  | 0 => q / (n : ℝ) | 1 => 1 - ((m + 1 : ℕ) : ℝ) * (q / (n : ℝ)) | 2 => (m : ℝ) * (q / (n : ℝ))
private lemma chainWeight_nonneg {n m : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hmn : m + 1 ≤ n) (r : Fin 3) : 0 ≤ chainWeight (n := n) q m r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); fin_cases r
  · exact div_nonneg hq.1 hn_pos.le
  · exact sub_nonneg.mpr ((mul_le_mul (Nat.cast_le.mpr hmn)
      (div_le_div_of_nonneg_right hq.2 hn_pos.le) (div_nonneg hq.1 hn_pos.le) hn_pos.le).trans_eq
      (mul_one_div_cancel hn_pos.ne'))
  · exact mul_nonneg (Nat.cast_nonneg m) (div_nonneg hq.1 hn_pos.le)
private lemma sum_pi_chainWeight {K n : ℕ} (q : ℝ) (m : ℕ) :
    ∑ z : Fin K → Fin 3, (∏ t : Fin K, chainWeight (n := n) q m (z t)) = 1 := by
  rw [← Fintype.prod_sum, show ∑ r : Fin 3, chainWeight (n := n) q m r = 1 by
    rw [Fin.sum_univ_three]; dsimp [chainWeight]; push_cast; ring, prod_const_one]
private def chainDecode {n : ℕ} (i₀ s : Fin n) : Fin 3 → Option (Fin n)
  | 0 => some i₀ | 1 => none | 2 => some s
private lemma sum_thinnedBinProb_eq_chainWeight {n : ℕ} (hn : 0 < n) (q : ℝ) {i₀ : Fin n}
    {S : Finset (Fin n)} (hi₀ : i₀ ∉ S) (hS : S.Nonempty) (φ : Option (Fin n) → ℝ)
    (hφ : ∀ o, o ≠ some i₀ → (∀ i ∈ S, o ≠ some i) → φ o = φ none) :
    ∑ o : Option (Fin n), thinnedBinProb q o * φ o = (S.card : ℝ)⁻¹ * ∑ s : S, ∑ r : Fin 3,
      chainWeight (n := n) q S.card r * φ (chainDecode i₀ s.1 r) := by
  classical have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  let insSet : Finset (Option (Fin n)) := insert (some i₀) (S.map ⟨some, Option.some_injective _⟩)
  have hi₀_not_map : some i₀ ∉ S.map ⟨some, Option.some_injective _⟩ := by simp [hi₀]
  have hfilt_in : univ.filter (· ∈ insSet) = insSet := by ext o; simp
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Option (Fin n))) (· ∈ insSet)
    (fun o ↦ thinnedBinProb q o * φ o); rw [hfilt_in, sum_insert hi₀_not_map, sum_map] at hsplit
  simp only [Function.Embedding.coeFn_mk, thinnedBinProb_some] at hsplit
  have hout_prob : ∑ o ∈ univ.filter (· ∉ insSet), thinnedBinProb q o =
      1 - ((S.card + 1 : ℕ) : ℝ) * (q / (n : ℝ)) := by
    have htot := sum_filter_add_sum_filter_not (univ : Finset (Option (Fin n))) (· ∈ insSet)
      (thinnedBinProb q)
    rw [hfilt_in, sum_insert hi₀_not_map, sum_map, sum_thinnedBinProb hn q] at htot
    simp only [Function.Embedding.coeFn_mk, thinnedBinProb_some, sum_const, nsmul_eq_mul] at htot
    push_cast; linarith
  have hout_sum : ∑ o ∈ univ.filter (· ∉ insSet), thinnedBinProb q o * φ o =
      (1 - ((S.card + 1 : ℕ) : ℝ) * (q / (n : ℝ))) * φ none := by
    rw [← hout_prob, sum_mul]; refine sum_congr rfl fun o ho ↦ ?_
    rw [mem_filter] at ho; rw [hφ o (fun h ↦ ho.2 (by simp [insSet, h]))
      (fun i hi h ↦ ho.2 (by simp [insSet, hi, h]))]
  have hrhs : (S.card : ℝ)⁻¹ * ∑ s : S, ∑ r : Fin 3,
      chainWeight (n := n) q S.card r * φ (chainDecode i₀ s.1 r) =
      (q / (n : ℝ)) * φ (some i₀) + (1 - ((S.card + 1 : ℕ) : ℝ) * (q / (n : ℝ))) * φ none +
        ∑ i ∈ S, (q / (n : ℝ)) * φ (some i) := by
    simp_rw [Fin.sum_univ_three]; dsimp [chainWeight, chainDecode]
    rw [sum_add_distrib, sum_add_distrib]; simp only [sum_const, card_attach, nsmul_eq_mul]
    rw [show ∑ x ∈ S.attach, (S.card : ℝ) * (q / (n : ℝ)) * φ (some x.1) =
        (S.card : ℝ) * ∑ i ∈ S, (q / (n : ℝ)) * φ (some i) by
      rw [mul_sum, ← sum_attach S (fun i ↦ (S.card : ℝ) * ((q / (n : ℝ)) * φ (some i)))]
      exact sum_congr rfl fun _ _ ↦ by ring]; field_simp [hScard_pos.ne']
  linarith [hsplit, hout_sum, hrhs]
private def cleanOption {n : ℕ} (i₀ : Fin n) (S : Finset (Fin n)) : Option (Fin n) → Option (Fin n)
  | none => none | some j => if j = i₀ ∨ j ∈ S then some j else none
private lemma configBinCount_cleanOption {K n : ℕ} (i₀ : Fin n) (S : Finset (Fin n))
    (y : Fin K → Option (Fin n)) {j : Fin n} (hj : j = i₀ ∨ j ∈ S) :
    configBinCount (fun t ↦ cleanOption i₀ S (y t)) j = configBinCount y j := by
  simp only [configBinCount_def]; congr 1; ext t; simp only [mem_filter, mem_univ, true_and]
  cases y t with
  | none => simp [cleanOption]
  | some m => simp only [cleanOption]; by_cases hm : m = i₀ ∨ m ∈ S; · rw [ite_eq_left hm]
              · rw [ite_eq_right hm]; simp only [reduceCtorEq, Option.some.injEq, false_iff]
                rintro rfl; exact hm hj
private lemma sum_prod_clean_eq_chain {K n : ℕ} (hn : 0 < n) (q : ℝ) {i₀ : Fin n}
    {S : Finset (Fin n)} (hi₀ : i₀ ∉ S) (hS : S.Nonempty) (Φ : (Fin K → Option (Fin n)) → ℝ) :
    ∑ y : Fin K → Option (Fin n),
      (∏ t : Fin K, thinnedBinProb q (y t)) * Φ (fun t ↦ cleanOption i₀ S (y t)) =
      ((S.card : ℝ) ^ K)⁻¹ * ∑ u : Fin K → S, ∑ z : Fin K → Fin 3,
        (∏ t : Fin K, chainWeight (n := n) q S.card (z t)) *
          Φ (fun t ↦ chainDecode i₀ (u t).1 (z t)) := by
  induction K with
  | zero =>
    have : Nonempty S := hS.to_subtype; rw [Fintype.sum_unique, Fintype.sum_unique]
    rw [Fintype.sum_unique]; simp only [univ_eq_empty, prod_empty, one_mul, pow_zero, inv_one]
    exact congrArg Φ (Subsingleton.elim _ _)
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Option (Fin n)))]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply]
    have hcc : ∀ (o : Option (Fin n)) (y' : Fin k → Option (Fin n)),
        (fun t ↦ cleanOption i₀ S (@Fin.cons k (fun _ ↦ Option (Fin n)) o y' t)) =
          Fin.cons (cleanOption i₀ S o) (fun t ↦ cleanOption i₀ S (y' t)) := fun o y' ↦ by
      ext t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨_, rfl⟩ <;> rfl
    let ψ : Option (Fin n) → ℝ := fun o ↦ ∑ u' : Fin k → S, ∑ z' : Fin k → Fin 3,
      (∏ t : Fin k, chainWeight (n := n) q S.card (z' t)) *
        Φ (Fin.cons (cleanOption i₀ S o) (fun t ↦ chainDecode i₀ (u' t).1 (z' t)))
    simp_rw [show ∀ o : Option (Fin n), ∑ y' : Fin k → Option (Fin n),
        (∏ t : Fin (k + 1), thinnedBinProb q (@Fin.cons k (fun _ ↦ Option (Fin n)) o y' t)) *
          Φ (fun t ↦ cleanOption i₀ S (@Fin.cons k (fun _ ↦ Option (Fin n)) o y' t)) =
          ((S.card : ℝ) ^ k)⁻¹ * (thinnedBinProb q o * ψ o) from fun o ↦ by
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hcc, mul_assoc, ← mul_sum]
      rw [ih (fun w ↦ Φ (Fin.cons (cleanOption i₀ S o) w))]; dsimp only [ψ]; ring]
    have hψ : ∀ o, o ≠ some i₀ → (∀ i ∈ S, o ≠ some i) → ψ o = ψ none := fun o h1 h2 ↦ by
      have hco : cleanOption i₀ S o = none := by
        cases o with
        | none => rfl
        | some j =>
          exact ite_eq_right fun hc ↦
            hc.elim (fun hj ↦ h1 (congrArg some hj)) (fun hS ↦ h2 j hS rfl)
      dsimp only [ψ]; rw [hco]; rfl
    rw [← mul_sum, sum_thinnedBinProb_eq_chainWeight hn q hi₀ hS ψ hψ]
    have hcd : ∀ (s : S) (r : Fin 3),
        cleanOption i₀ S (chainDecode i₀ s.1 r) = chainDecode i₀ s.1 r := fun s r ↦ by
      fin_cases r; · simp [chainDecode, cleanOption]
      · rfl
      · simp only [chainDecode, cleanOption]; exact ite_eq_left (Or.inr s.2)
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) ↦ S))]
    simp_rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 3))]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, pow_succ, mul_inv, mul_assoc]; congr 2
    refine sum_congr rfl fun s _ ↦ ?_; dsimp only [ψ]; simp_rw [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun u' _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun z' _ ↦ ?_
    rw [hcd s r, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    rw [show (fun t : Fin (k + 1) ↦ chainDecode i₀ (@Fin.cons k (fun _ ↦ S) s u' t).1
        (@Fin.cons k (fun _ ↦ Fin 3) r z' t)) =
        Fin.cons (chainDecode i₀ s.1 r) (fun t ↦ chainDecode i₀ (u' t).1 (z' t)) by
      ext t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨_, rfl⟩ <;> rfl]; ring

private lemma sum_filter_eq_sum_mul_ite {α : Type*} [Fintype α] (w : α → ℝ)
    (P_pred : α → Prop) [DecidablePred P_pred] :
    (∑ y with P_pred y, w y) = ∑ y, w y * (if P_pred y then 1 else 0) := by
  rw [sum_filter]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
private lemma monotone_boole_of_imp {α : Type*} [Preorder α] {P_pred : α → Prop}
    [DecidablePred P_pred] (himp : ∀ x y, x ≤ y → P_pred x → P_pred y) :
    Monotone (fun x : α ↦ if P_pred x then (1 : ℝ) else 0) := fun x y hxy ↦ by
  dsimp only; by_cases hx : P_pred x; · rw [ite_eq_left hx, ite_eq_left (himp x y hxy hx)]
  · rw [ite_eq_right hx]; split_ifs <;> norm_num
private lemma antitone_boole_of_imp {α : Type*} [Preorder α] {P_pred : α → Prop}
    [DecidablePred P_pred] (himp : ∀ x y, x ≤ y → P_pred y → P_pred x) :
    Antitone (fun x : α ↦ if P_pred x then (1 : ℝ) else 0) := fun x y hxy ↦ by
  dsimp only; by_cases hy : P_pred y; · rw [ite_eq_left hy, ite_eq_left (himp x y hxy hy)]
  · rw [ite_eq_right hy]; split_ifs <;> norm_num
private lemma measureReal_event_eq_chain {K n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {q : ℝ} {Y : Fin K → Ω → Option (Fin n)}
    (hY : IsThinnedMultinomial P q Y) {i₀ : Fin n} {S : Finset (Fin n)} (hi₀ : i₀ ∉ S)
    (hS : S.Nonempty) (P_pred : (Fin K → Option (Fin n)) → Prop) [DecidablePred P_pred]
    (hclean : ∀ y, P_pred (fun t ↦ cleanOption i₀ S (y t)) ↔ P_pred y)
    (ψ : (Fin K → S) → (Fin K → Fin 3) → ℝ)
    (hdec : ∀ u z, (if P_pred (fun t ↦ chainDecode i₀ (u t).1 (z t)) then (1 : ℝ) else 0) = ψ u z) :
    P.real {ω | P_pred (fun t ↦ Y t ω)} = ((S.card : ℝ) ^ K)⁻¹ * ∑ u : Fin K → S,
      ∑ z : Fin K → Fin 3, (∏ t : Fin K, chainWeight (n := n) q S.card (z t)) * ψ u z := by
  rw [hY.measureReal_event P_pred, sum_filter_eq_sum_mul_ite]
  let Φ : (Fin K → Option (Fin n)) → ℝ := fun y ↦ if P_pred y then 1 else 0
  simp_rw [show ∀ y, (if P_pred y then (1 : ℝ) else 0) = Φ (fun t ↦ cleanOption i₀ S (y t)) from
    fun y ↦ if_congr (hclean y).symm rfl rfl, sum_prod_clean_eq_chain hY.1 q hi₀ hS Φ, Φ, hdec]
private lemma filter_chainDecode_i₀ {K n : ℕ} {i₀ : Fin n} {S : Finset (Fin n)} (hi₀ : i₀ ∉ S)
    (u : Fin K → S) (z : Fin K → Fin 3) :
    configBinCount (fun t ↦ chainDecode i₀ (u t).1 (z t)) i₀ =
      (univ.filter fun t : Fin K ↦ z t = 0).card := by
  rw [configBinCount_def]; congr 1; ext t; simp only [mem_filter, mem_univ, true_and]
  have hne : (u t).1 ≠ i₀ := fun h ↦ hi₀ (h ▸ (u t).2); generalize z t = r
  fin_cases r <;> simp [chainDecode, hne]
private lemma filter_chainDecode_mem {K n : ℕ} {i₀ : Fin n} {S : Finset (Fin n)} (hi₀ : i₀ ∉ S)
    (u : Fin K → S) (z : Fin K → Fin 3) {i : Fin n} (hi : i ∈ S) :
    configBinCount (fun t ↦ chainDecode i₀ (u t).1 (z t)) i =
      (univ.filter fun t : Fin K ↦ z t = 2 ∧ (u t).1 = i).card := by
  rw [configBinCount_def]; congr 1; ext t; simp only [mem_filter, mem_univ, true_and]
  have hne : i₀ ≠ i := fun h ↦ hi₀ (h ▸ hi); generalize z t = r
  fin_cases r <;> simp [chainDecode, hne]
private lemma card_succ_le_of_notMem {n : ℕ} {i₀ : Fin n} {S : Finset (Fin n)} (hi₀ : i₀ ∉ S) :
    S.card + 1 ≤ n := by
  have hc : (insert i₀ S).card ≤ (univ : Finset (Fin n)).card := card_le_univ _
  rwa [card_insert_of_notMem hi₀, card_univ, Fintype.card_fin] at hc

/-- **Joint upper-survival negative association** for thinned multinomial bin counts:
$\mathbb{P}(\forall i \in S,\, B_i < T) \le \prod_{i \in S} \mathbb{P}(B_i < T)$. -/
theorem IsThinnedMultinomial.measureReal_forall_binCount_lt_le {K n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ}
    {Y : Fin K → Ω → Option (Fin n)} (hY : IsThinnedMultinomial P q Y) (S : Finset (Fin n))
    (T : ℕ) :
    P.real {ω | ∀ i ∈ S, binCount Y i ω < T} ≤ ∏ i ∈ S, P.real {ω | binCount Y i ω < T} := by
  classical refine Finset.induction_on S (by simp [probReal_univ]) fun i₀ S hi₀ ih ↦ ?_
  by_cases hS : S.Nonempty
  · have hpow_pos : (0 : ℝ) < (S.card : ℝ) ^ K := pow_pos (Nat.cast_pos.mpr hS.card_pos) K
    let μ : (Fin K → Fin 3) → ℝ := fun z ↦ ∏ t : Fin K, chainWeight (n := n) q S.card (z t)
    have hμ : IsLogSupermodular μ :=
      isLogSupermodular_pi_prod (chainWeight_nonneg hY.2.1 (card_succ_le_of_notMem hi₀))
    let f₀ : (Fin K → Fin 3) → ℝ := fun z ↦ if (univ.filter (z · = 0)).card < T then 1 else 0
    let g_u : (Fin K → S) → (Fin K → Fin 3) → ℝ :=
      fun u z ↦ if ∀ i ∈ S, (univ.filter fun t ↦ z t = 2 ∧ (u t).1 = i).card < T then 1 else 0
    have hf₀_mono : Monotone f₀ := monotone_boole_of_imp fun _ _ hz h₁ ↦ lt_of_le_of_lt
      (card_le_card fun t ht ↦ mem_filter.mpr
        ⟨mem_univ t, le_antisymm ((hz t).trans_eq (mem_filter.mp ht).2) (Fin.zero_le _)⟩) h₁
    have hg_anti : ∀ u : Fin K → S, Antitone (g_u u) := fun u ↦
      antitone_boole_of_imp fun _ _ hz h₂ i hi ↦ lt_of_le_of_lt (card_le_card fun t ht ↦
        mem_filter.mpr ⟨mem_univ t, le_antisymm (Fin.le_last _)
          ((mem_filter.mp ht).2.1.symm.le.trans (hz t)), (mem_filter.mp ht).2.2⟩) (h₂ i hi)
    have hfkg_u : ∀ u, ∑ z, μ z * (f₀ z * g_u u z) ≤ (∑ z, μ z * f₀ z) * (∑ z, μ z * g_u u z) :=
      fun u ↦ by have h := fkg_sum_monotone hμ hf₀_mono (hg_anti u).neg
                 rw [show ∑ z, μ z = 1 from sum_pi_chainWeight q S.card, one_mul] at h
                 simp only [mul_neg, sum_neg_distrib] at h; linarith
    have heq₁ : P.real {ω | binCount Y i₀ ω < T} = ∑ z, μ z * f₀ z := by
      change P.real {ω | configBinCount (fun t ↦ Y t ω) i₀ < T} = _
      rw [measureReal_event_eq_chain hY hi₀ hS (fun y ↦ configBinCount y i₀ < T)
        (fun y ↦ by rw [configBinCount_cleanOption i₀ S y (Or.inl rfl)]) (fun _ z ↦ f₀ z)
        (fun u z ↦ by dsimp only [f₀]; rw [filter_chainDecode_i₀ hi₀ u z]),
        sum_const, card_univ, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]; dsimp only [μ]; field_simp [hpow_pos.ne']
    have heq₂ : P.real {ω | ∀ i ∈ S, binCount Y i ω < T} =
        ((S.card : ℝ) ^ K)⁻¹ * ∑ u : Fin K → S, ∑ z, μ z * g_u u z :=
      measureReal_event_eq_chain hY hi₀ hS (fun y ↦ ∀ i ∈ S, configBinCount y i < T)
        (fun y ↦ forall₂_congr fun i hi ↦ by rw [configBinCount_cleanOption i₀ S y (Or.inr hi)])
        g_u (fun u z ↦ if_congr (forall₂_congr fun i hi ↦ by
          rw [filter_chainDecode_mem hi₀ u z hi]) rfl rfl)
    have heq₁₂ : P.real {ω | ∀ i ∈ insert i₀ S, binCount Y i ω < T} =
        ((S.card : ℝ) ^ K)⁻¹ * ∑ u : Fin K → S, ∑ z, μ z * (f₀ z * g_u u z) := by
      refine measureReal_event_eq_chain hY hi₀ hS
        (fun y ↦ ∀ i ∈ insert i₀ S, configBinCount y i < T) (fun y ↦ forall₂_congr fun i hi ↦ by
          rw [configBinCount_cleanOption i₀ S y (mem_insert.mp hi)])
        (fun u z ↦ f₀ z * g_u u z) fun u z ↦ ?_
      have hiff : (∀ i ∈ insert i₀ S, configBinCount (fun t ↦ chainDecode i₀ (u t).1 (z t)) i < T) ↔
          (univ.filter (z · = 0)).card < T ∧
            ∀ i ∈ S, (univ.filter fun t ↦ z t = 2 ∧ (u t).1 = i).card < T := by
        rw [forall_mem_insert, filter_chainDecode_i₀ hi₀ u z]
        exact and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ by
          rw [filter_chainDecode_mem hi₀ u z hi]
      rw [if_congr hiff rfl rfl]; dsimp only [f₀, g_u]; split_ifs <;> simp_all
    have hstep : P.real {ω | ∀ i ∈ insert i₀ S, binCount Y i ω < T} ≤
        P.real {ω | binCount Y i₀ ω < T} * P.real {ω | ∀ i ∈ S, binCount Y i ω < T} := by
      rw [heq₁₂, heq₁, heq₂]; have hsum_le : ∑ u : Fin K → S, ∑ z, μ z * (f₀ z * g_u u z) ≤
          (∑ z, μ z * f₀ z) * ∑ u : Fin K → S, ∑ z, μ z * g_u u z := by
        rw [mul_sum]; exact sum_le_sum fun u _ ↦ hfkg_u u
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpow_pos.le)
      linarith [show ((S.card : ℝ) ^ K)⁻¹ * ((∑ z, μ z * f₀ z) *
        ∑ u : Fin K → S, ∑ z, μ z * g_u u z) =
        (∑ z, μ z * f₀ z) * (((S.card : ℝ) ^ K)⁻¹ * ∑ u : Fin K → S, ∑ z, μ z * g_u u z) by ring]
    rw [prod_insert hi₀]; exact hstep.trans (mul_le_mul_of_nonneg_left ih measureReal_nonneg)
  · rw [not_nonempty_iff_eq_empty.mp hS]; simp
/-- Global max-load survival exponential bound:
$\mathbb{P}(\forall i,\, B_i < T) \le \exp(-n \cdot \mathrm{binomTailProb}(K, q / n, T))$. -/
theorem IsThinnedMultinomial.measureReal_forall_binCount_lt_le_exp {K n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ}
    {Y : Fin K → Ω → Option (Fin n)} (hY : IsThinnedMultinomial P q Y) (T : ℕ) :
    P.real {ω | ∀ i : Fin n, binCount Y i ω < T} ≤
      Real.exp (-(n : ℝ) * binomTailProb K (q / (n : ℝ)) T) := by
  rw [show ({ω | ∀ i : Fin n, binCount Y i ω < T} : Set Ω) =
    {ω | ∀ i ∈ (univ : Finset (Fin n)), binCount Y i ω < T} by ext ω; simp]
  have hprod := hY.measureReal_forall_binCount_lt_le univ T
  simp_rw [hY.measureReal_binCount_lt _ T] at hprod
  rw [prod_const, card_univ, Fintype.card_fin] at hprod; let p_T := binomTailProb K (q / (n : ℝ)) T
  have hp_nn : 0 ≤ 1 - p_T := (hY.measureReal_binCount_lt ⟨0, hY.1⟩ T) ▸ measureReal_nonneg
  calc P.real {ω | ∀ i ∈ (univ : Finset (Fin n)), binCount Y i ω < T} ≤ (1 - p_T) ^ n := hprod
    _ ≤ (Real.exp (-p_T)) ^ n := pow_le_pow_left₀ hp_nn (by linarith [Real.add_one_le_exp (-p_T)]) n
    _ = Real.exp (-(n : ℝ) * p_T) := by rw [← Real.exp_nat_mul]; congr 1; ring
/-- **Pairwise negative correlation of overload indicators** ($i \ne j$):
$\mathbb{P}(B_i \ge T \wedge B_j \ge T) \le \mathbb{P}(B_i \ge T) \mathbb{P}(B_j \ge T)$. -/
theorem IsThinnedMultinomial.measureReal_le_binCount_inter_le {K n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ}
    {Y : Fin K → Ω → Option (Fin n)} (hY : IsThinnedMultinomial P q Y) {i j : Fin n}
    (hij : i ≠ j) (T : ℕ) : P.real {ω | T ≤ binCount Y i ω ∧ T ≤ binCount Y j ω} ≤
      P.real {ω | T ≤ binCount Y i ω} * P.real {ω | T ≤ binCount Y j ω} := by
  classical let S : Finset (Fin n) := {j}; have hS : S.Nonempty := singleton_nonempty j
  have hiS : i ∉ S := by simp [S, hij]
  let μ : (Fin K → Fin 3) → ℝ := fun z ↦ ∏ t : Fin K, chainWeight (n := n) q S.card (z t)
  have hμ : IsLogSupermodular μ :=
    isLogSupermodular_pi_prod (chainWeight_nonneg hY.2.1 (card_succ_le_of_notMem hiS))
  let f₁ : (Fin K → Fin 3) → ℝ := fun z ↦ if T ≤ (univ.filter (z · = 0)).card then 1 else 0
  let g₁ : (Fin K → Fin 3) → ℝ := fun z ↦ if T ≤ (univ.filter (z · = 2)).card then 1 else 0
  have hf₁_anti : Antitone f₁ := antitone_boole_of_imp fun _ _ hz h₂ ↦ h₂.trans (card_le_card
    fun t ht ↦ mem_filter.mpr
      ⟨mem_univ t, le_antisymm ((hz t).trans_eq (mem_filter.mp ht).2) (Fin.zero_le _)⟩)
  have hg₁_mono : Monotone g₁ := monotone_boole_of_imp fun _ _ hz h₁ ↦ h₁.trans (card_le_card
    fun t ht ↦ mem_filter.mpr
      ⟨mem_univ t, le_antisymm (Fin.le_last _) ((mem_filter.mp ht).2.symm.le.trans (hz t))⟩)
  have hfkg : ∑ z, μ z * (f₁ z * g₁ z) ≤ (∑ z, μ z * f₁ z) * (∑ z, μ z * g₁ z) := by
    have h := fkg_sum_monotone hμ hf₁_anti.neg hg₁_mono
    rw [show ∑ z, μ z = 1 from sum_pi_chainWeight q S.card, one_mul] at h
    simp only [neg_mul, mul_neg, sum_neg_distrib] at h; linarith
  have hcu : (univ : Finset (Fin K → S)).card = 1 := by rw [card_univ, Fintype.card_pi]; simp [S]
  have hj_dec : ∀ (u : Fin K → S) (z : Fin K → Fin 3),
      configBinCount (fun t ↦ chainDecode i (u t).1 (z t)) j = (univ.filter (z · = 2)).card :=
    fun u z ↦ by rw [filter_chainDecode_mem hiS u z (mem_singleton_self j)]
                 congr 1; ext t; simp [mem_singleton.mp (u t).2]
  have heq₁ : P.real {ω | T ≤ binCount Y i ω} = ∑ z, μ z * f₁ z := by
    change P.real {ω | T ≤ configBinCount (fun t ↦ Y t ω) i} = _
    rw [measureReal_event_eq_chain hY hiS hS (fun y ↦ T ≤ configBinCount y i)
      (fun y ↦ by rw [configBinCount_cleanOption i S y (Or.inl rfl)]) (fun _ z ↦ f₁ z)
      (fun u z ↦ by dsimp only [f₁]; rw [filter_chainDecode_i₀ hiS u z])]
    dsimp only [μ]; rw [sum_const, hcu]; simp [S]
  have heq₂ : P.real {ω | T ≤ binCount Y j ω} = ∑ z, μ z * g₁ z := by
    change P.real {ω | T ≤ configBinCount (fun t ↦ Y t ω) j} = _
    rw [measureReal_event_eq_chain hY hiS hS (fun y ↦ T ≤ configBinCount y j)
      (fun y ↦ by rw [configBinCount_cleanOption i S y (Or.inr (mem_singleton_self j))])
      (fun _ z ↦ g₁ z) (fun u z ↦ by dsimp only [g₁]; rw [hj_dec u z])]
    dsimp only [μ]; rw [sum_const, hcu]; simp [S]
  change P.real {ω | T ≤ configBinCount (fun t ↦ Y t ω) i ∧
    T ≤ configBinCount (fun t ↦ Y t ω) j} ≤ _
  rw [measureReal_event_eq_chain hY hiS hS
    (fun y ↦ T ≤ configBinCount y i ∧ T ≤ configBinCount y j) (fun y ↦ by
      rw [configBinCount_cleanOption i S y (Or.inl rfl),
        configBinCount_cleanOption i S y (Or.inr (mem_singleton_self j))])
    (fun _ z ↦ f₁ z * g₁ z) (fun u z ↦ by
      rw [if_congr (by rw [filter_chainDecode_i₀ hiS u z, hj_dec u z]) rfl rfl]
      dsimp only [f₁, g₁]; split_ifs <;> simp_all)]
  rw [sum_const, hcu]; simp only [S, card_singleton, Nat.cast_one, one_pow, inv_one, one_smul,
    one_mul, heq₁, heq₂]; exact hfkg
/-- Number of bins `i : Fin n` receiving at least `T` hits in `Y`. -/
def overloadBinCount {K n : ℕ} {Ω : Type*} (Y : Fin K → Ω → Option (Fin n)) (T : ℕ) (ω : Ω) : ℕ :=
  (univ.filter fun i : Fin n ↦ T ≤ binCount Y i ω).card
lemma overloadBinCount_def {K n : ℕ} {Ω : Type*} (Y : Fin K → Ω → Option (Fin n)) (T : ℕ) (ω : Ω) :
    overloadBinCount Y T ω = (univ.filter fun i : Fin n ↦ T ≤ binCount Y i ω).card := by rfl
/-- Exact mean of `overloadBinCount Y T` under `IsThinnedMultinomial`. -/
theorem IsThinnedMultinomial.integral_overloadBinCount {K n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ}
    {Y : Fin K → Ω → Option (Fin n)} (hY : IsThinnedMultinomial P q Y) (T : ℕ) :
    ∫ ω, (overloadBinCount Y T ω : ℝ) ∂P = (n : ℝ) * binomTailProb K (q / (n : ℝ)) T := by
  classical let F : (Fin K → Option (Fin n)) → ℝ :=
    fun y ↦ ((univ.filter (T ≤ configBinCount y ·)).card : ℝ)
  simp_rw [show ∀ ω, (overloadBinCount Y T ω : ℝ) = F (fun t ↦ Y t ω) from fun _ ↦ rfl]
  rw [hY.integral_comp F]; simp_rw [show ∀ y, F y = ∑ i : Fin n,
    (if T ≤ configBinCount y i then (1 : ℝ) else 0) from fun y ↦ by dsimp [F]; rw [sum_boole],
    mul_sum]; rw [sum_comm]; simp_rw [show ∀ i : Fin n, (∑ y : Fin K → Option (Fin n),
      (∏ t : Fin K, thinnedBinProb q (y t)) * (if T ≤ configBinCount y i then 1 else 0)) =
      binomTailProb K (q / (n : ℝ)) T from fun i ↦ by
    rw [← sum_filter_eq_sum_mul_ite, ← hY.measureReal_event (fun y ↦ T ≤ configBinCount y i)]
    exact hY.measureReal_le_binCount i T]; simp
/-- Centered second-moment upper bound $\mathbb{E}[(N_T - n p_T)^2] \le n p_T$. -/
theorem IsThinnedMultinomial.integral_sq_overloadBinCount_sub_le {K n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ}
    {Y : Fin K → Ω → Option (Fin n)} (hY : IsThinnedMultinomial P q Y) (T : ℕ) :
    ∫ ω, ((overloadBinCount Y T ω : ℝ) - (n : ℝ) * binomTailProb K (q / (n : ℝ)) T) ^ 2 ∂P ≤
      (n : ℝ) * binomTailProb K (q / (n : ℝ)) T := by
  classical let p_T := binomTailProb K (q / (n : ℝ)) T
  let w : (Fin K → Option (Fin n)) → ℝ := fun y ↦ ∏ t : Fin K, thinnedBinProb q (y t)
  let ind : Fin n → (Fin K → Option (Fin n)) → ℝ :=
    fun i y ↦ if T ≤ configBinCount y i then 1 else 0
  let F : (Fin K → Option (Fin n)) → ℝ := fun y ↦ ((univ.filter (T ≤ configBinCount y ·)).card : ℝ)
  have hF : ∀ y, F y = ∑ i : Fin n, ind i y := fun y ↦ by dsimp [F, ind]; rw [sum_boole]
  change ∫ ω, (F (fun t ↦ Y t ω) - (n : ℝ) * p_T) ^ 2 ∂P ≤ (n : ℝ) * p_T
  rw [hY.integral_comp (fun y ↦ (F y - (n : ℝ) * p_T) ^ 2)]
  change ∑ y, w y * (F y - (n : ℝ) * p_T) ^ 2 ≤ (n : ℝ) * p_T
  have hmean : ∑ y, w y * F y = (n : ℝ) * p_T :=
    (hY.integral_comp F).symm.trans (hY.integral_overloadBinCount T)
  have hpair : ∀ i j : Fin n, ∑ y, w y * (ind i y * ind j y) ≤ if i = j then p_T else p_T ^ 2 := by
    intro i j; by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; simp_rw [show ∀ y, ind i y * ind i y = ind i y from
        fun _ ↦ by dsimp [ind]; split_ifs <;> ring]
      dsimp only [w, ind]; rw [← sum_filter_eq_sum_mul_ite,
        ← hY.measureReal_event (fun y ↦ T ≤ configBinCount y i)]
      exact (hY.measureReal_le_binCount i T).le
    · rw [ite_eq_right hij]; simp_rw [show ∀ y, ind i y * ind j y =
          if T ≤ configBinCount y i ∧ T ≤ configBinCount y j then 1 else 0 from fun _ ↦ by
        dsimp [ind]; split_ifs <;> simp_all]
      dsimp only [w]; rw [← sum_filter_eq_sum_mul_ite,
        ← hY.measureReal_event (fun y ↦ T ≤ configBinCount y i ∧ T ≤ configBinCount y j)]
      exact (hY.measureReal_le_binCount_inter_le hij T).trans_eq (by
        rw [hY.measureReal_le_binCount i T, hY.measureReal_le_binCount j T]; dsimp [p_T]; ring)
  have hsq_sum : ∑ y, w y * F y ^ 2 ≤ (n : ℝ) * p_T + (n : ℝ) ^ 2 * p_T ^ 2 := by
    simp_rw [show ∀ y, w y * F y ^ 2 = ∑ i : Fin n, ∑ j : Fin n, w y * (ind i y * ind j y) from
      fun y ↦ by rw [hF y, sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _]
    rw [sum_comm]; calc ∑ i : Fin n, ∑ y, ∑ j : Fin n, w y * (ind i y * ind j y)
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ y, w y * (ind i y * ind j y) :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (if i = j then p_T else p_T ^ 2) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hpair i j
      _ ≤ ∑ _i : Fin n, (p_T + (n : ℝ) * p_T ^ 2) := sum_le_sum fun i _ ↦ by
          rw [← add_sum_erase univ _ (mem_univ i), ite_eq_left rfl,
            sum_congr rfl fun j hj ↦ ite_eq_right (Ne.symm (mem_erase.mp hj).1)]
          have hle : ∑ _j ∈ univ.erase i, p_T ^ 2 ≤ ∑ _j : Fin n, p_T ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg p_T
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle ⊢; linarith
      _ = (n : ℝ) * p_T + (n : ℝ) ^ 2 * p_T ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hid : ∑ y, w y * (F y - (n : ℝ) * p_T) ^ 2 = (∑ y, w y * F y ^ 2) -
      2 * ((n : ℝ) * p_T) * (∑ y, w y * F y) + ((n : ℝ) * p_T) ^ 2 * ∑ y, w y := by
    simp_rw [show ∀ y, w y * (F y - (n : ℝ) * p_T) ^ 2 =
      w y * F y ^ 2 - (2 * ((n : ℝ) * p_T)) * (w y * F y) + ((n : ℝ) * p_T) ^ 2 * w y from
      fun _ ↦ by ring, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hid, hmean, show ∑ y, w y = 1 from sum_prod_thinnedBinProb hY.1 q]; linarith
/-- Chebyshev lower-tail bound $\mathbb{P}(N_T \le n p_T / 2) \le 4 / (n p_T)$ when $p_T > 0$. -/
theorem IsThinnedMultinomial.measureReal_overloadBinCount_le_half_le {K n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ}
    {Y : Fin K → Ω → Option (Fin n)} (hY : IsThinnedMultinomial P q Y) {T : ℕ}
    (hpT : 0 < binomTailProb K (q / (n : ℝ)) T) :
    P.real {ω | (overloadBinCount Y T ω : ℝ) ≤ (n : ℝ) * binomTailProb K (q / (n : ℝ)) T / 2} ≤
      4 / ((n : ℝ) * binomTailProb K (q / (n : ℝ)) T) := by
  classical let p_T := binomTailProb K (q / (n : ℝ)) T
  have hnp_pos : 0 < (n : ℝ) * p_T := mul_pos (Nat.cast_pos.mpr hY.1) hpT
  let Z : Ω → ℝ := fun ω ↦ ((overloadBinCount Y T ω : ℝ) - (n : ℝ) * p_T) ^ 2
  have hZ_int : Integrable Z P := integrable_comp_config hY.2.2.1 fun y ↦
    (((univ.filter (T ≤ configBinCount y ·)).card : ℝ) - (n : ℝ) * p_T) ^ 2
  have hsub : {ω : Ω | (overloadBinCount Y T ω : ℝ) ≤ (n : ℝ) * p_T / 2} ⊆
      {ω : Ω | ((n : ℝ) * p_T / 2) ^ 2 ≤ Z ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢; dsimp [Z]; nlinarith
  have hmarkov : ((n : ℝ) * p_T / 2) ^ 2 *
      P.real {ω | (overloadBinCount Y T ω : ℝ) ≤ (n : ℝ) * p_T / 2} ≤ (n : ℝ) * p_T :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)).trans
      ((mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hZ_int _).trans (hY.integral_sq_overloadBinCount_sub_le T))
  rw [le_div_iff₀ hnp_pos]; nlinarith

/-! ### 3. Filtration Characterization and Adapted Thinning Domination -/

/-- **Martingale/filtration characterization of `IsThinnedMultinomial`**. -/
theorem isThinnedMultinomial_of_condExp {K n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (hn : 0 < n) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {Y : Fin K → Ω → Option (Fin n)}
    (hY_adap : ∀ t : Fin K, Measurable[ℱ (t.1 + 1)] (Y t))
    (hcond : ∀ (t : Fin K) (o : Option (Fin n)),
      P[Set.indicator {ω | Y t ω = o} (1 : Ω → ℝ) | ℱ t.1] =ᵐ[P] fun _ ↦ thinnedBinProb q o) :
    IsThinnedMultinomial P q Y := by
  rw [isThinnedMultinomial_def]; refine ⟨hn, hq, fun t ↦ (hY_adap t).mono (ℱ.le _) le_rfl, ?_⟩
  induction K with
  | zero => intro y₀; rw [show ({ω : Ω | ∀ t : Fin 0, Y t ω = y₀ t} : Set Ω) = Set.univ by
              ext ω; simp, probReal_univ]; simp
  | succ k ih =>
    intro y₀; let A : Set Ω := {ω | ∀ s : Fin k, Y s.castSucc ω = y₀ s.castSucc}
    let B : Set Ω := {ω | Y (Fin.last k) ω = y₀ (Fin.last k)}
    have hAB : ({ω : Ω | ∀ t : Fin (k + 1), Y t ω = y₀ t} : Set Ω) = B ∩ A := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A, B]; rw [Fin.forall_fin_succ',
        and_comm]
    have hA_fk : MeasurableSet[ℱ k] A := by
      rw [show A = {ω | (fun s : Fin k ↦ Y s.castSucc ω) ∈ ({fun s ↦ y₀ s.castSucc} : Set _)} by
        ext ω; simp [A, funext_iff]]; exact measurableSet_preimage_config
        (fun s ↦ (hY_adap s.castSucc).mono (ℱ.mono (by omega : s.1 + 1 ≤ k)) le_rfl) _
    have hB_m : MeasurableSet B :=
      ((hY_adap (Fin.last k)).mono (ℱ.le _) le_rfl) (measurableSet_singleton_optionFin _)
    have hint : P.real (B ∩ A) = ∫ ω in A, Set.indicator B (fun _ : Ω ↦ (1 : ℝ)) ω ∂P := by
      rw [setIntegral_indicator hB_m, integral_const, Measure.real, Measure.real,
        Measure.restrict_apply_univ, Set.inter_comm, smul_eq_mul, mul_one]
    have hce := setIntegral_condExp (μ := P) (ℱ.le k) ((integrable_const (1 : ℝ)).indicator hB_m)
      hA_fk
    have hcond_k : P[B.indicator (fun _ : Ω ↦ (1 : ℝ)) | ℱ k] =ᵐ[P]
        fun _ ↦ thinnedBinProb q (y₀ (Fin.last k)) := by
      simpa only [B, Pi.one_def, Fin.val_last] using hcond (Fin.last k) (y₀ (Fin.last k))
    have hstep : ∫ ω in A, Set.indicator B (fun _ : Ω ↦ (1 : ℝ)) ω ∂P =
        P.real A * thinnedBinProb q (y₀ (Fin.last k)) := by
      rw [← hce, integral_congr_ae (ae_restrict_of_ae hcond_k), integral_const, Measure.real,
        Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    rw [hAB, hint, hstep, ih (fun s ↦ hY_adap s.castSucc) (fun s o ↦ hcond s.castSucc o) _,
      Fin.prod_univ_castSucc]
/-- **Adapted expectation domination via thinning**: if `B` hits each `some i` with conditional
probability at least $q / n$ given `ℱ t` and `G` is non-decreasing under replacing `some i` by
`none`, then $\mathbb{E}[G(B)] \le \sum_y (\prod_t \mathrm{thinnedBinProb}_q(y_t)) G(y)$. -/
theorem integral_le_sum_thinnedBinProb_of_condExp_ge {K n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (hn : 0 < n) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {B : Fin K → Ω → Option (Fin n)}
    (hB_adap : ∀ t : Fin K, Measurable[ℱ (t.1 + 1)] (B t))
    (hcond_ge : ∀ (t : Fin K) (i : Fin n), (fun _ : Ω ↦ q / (n : ℝ)) ≤ᵐ[P]
      P[Set.indicator {ω | B t ω = some i} (1 : Ω → ℝ) | ℱ t.1])
    {G : (Fin K → Option (Fin n)) → ℝ} (hG : ∀ (y : Fin K → Option (Fin n)) (t : Fin K)
      (i : Fin n), G (Function.update y t (some i)) ≤ G (Function.update y t none)) :
    ∫ ω, G (fun t ↦ B t ω) ∂P ≤
      ∑ y : Fin K → Option (Fin n), (∏ t : Fin K, thinnedBinProb q (y t)) * G y := by
  induction K with
  | zero => rw [show (fun ω ↦ G (fun t ↦ B t ω)) = fun _ ↦ G default from
              funext fun _ ↦ congrArg G (Subsingleton.elim _ _), integral_const, probReal_univ,
              one_smul, Fintype.sum_unique]; simp [congrArg G (Subsingleton.elim _ default)]
  | succ k ih =>
    let G' : (Fin k → Option (Fin n)) → ℝ :=
      fun y' ↦ ∑ o : Option (Fin n), thinnedBinProb q o * G (Fin.snoc y' o)
    have hsnoc_upd : ∀ (y' : Fin k → Option (Fin n)) (s : Fin k) (v o : Option (Fin n)),
        Fin.snoc (α := fun _ ↦ Option (Fin n)) (Function.update y' s v) o =
          Function.update (Fin.snoc (α := fun _ ↦ Option (Fin n)) y' o) s.castSucc v :=
      fun y' s v o ↦ by
        ext t; refine Fin.lastCases (by simp [Function.update_of_ne (Fin.castSucc_ne_last s).symm])
          (fun r ↦ ?_) t; by_cases hrs : r = s; · subst hrs; simp
        · simp [hrs, Fin.castSucc_inj.not.mpr hrs]
    have hG' : ∀ (y' : Fin k → Option (Fin n)) (s : Fin k) (i : Fin n),
        G' (Function.update y' s (some i)) ≤ G' (Function.update y' s none) := fun y' s i ↦
      sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left
        (by rw [hsnoc_upd, hsnoc_upd]; exact hG (Fin.snoc y' o) s.castSucc i)
        (thinnedBinProb_nonneg hq o)
    have hlast_le : ∀ (y' : Fin k → Option (Fin n)) (i : Fin n),
        0 ≤ G (Fin.snoc y' none) - G (Fin.snoc y' (some i)) := fun y' i ↦ by
      have h := hG (Fin.snoc y' none) (Fin.last k) i
      have hupd : ∀ v : Option (Fin n), Fin.snoc (α := fun _ ↦ Option (Fin n)) y' v =
          Function.update (Fin.snoc (α := fun _ ↦ Option (Fin n)) y' none) (Fin.last k) v :=
        fun _ ↦ by ext t; exact Fin.lastCases (by simp) (fun _ ↦ by simp) t
      rw [← hupd (some i), ← hupd none] at h; linarith
    have hB'_fk : ∀ s : Fin k, Measurable[ℱ k] (B s.castSucc) := fun s ↦
      (hB_adap s.castSucc).mono (ℱ.mono (by omega : s.1 + 1 ≤ k)) le_rfl
    have hB_m : ∀ t : Fin (k + 1), Measurable (B t) := fun t ↦ (hB_adap t).mono (ℱ.le _) le_rfl
    have hB'_m : ∀ s : Fin k, Measurable (B s.castSucc) := fun s ↦ hB_m s.castSucc
    let Y' : Ω → Fin k → Option (Fin n) := fun ω s ↦ B s.castSucc ω
    let g₀ : Ω → ℝ := fun ω ↦ G (Fin.snoc (Y' ω) none)
    let c : Fin n → Ω → ℝ := fun i ω ↦ G (Fin.snoc (Y' ω) none) - G (Fin.snoc (Y' ω) (some i))
    let indB : Fin n → Ω → ℝ := fun i ↦ Set.indicator {ω | B (Fin.last k) ω = some i} 1
    have hpt : ∀ ω, G (fun t ↦ B t ω) = g₀ ω - ∑ i : Fin n, c i ω * indB i ω := fun ω ↦ by
      rw [show (fun t ↦ B t ω) = Fin.snoc (Y' ω) (B (Fin.last k) ω) by
        ext t; exact Fin.lastCases (by simp) (fun r ↦ by simp [Y']) t]
      cases hBk : B (Fin.last k) ω with
      | none => simp [g₀, show ∀ i, indB i ω = 0 from fun _ ↦
                  Set.indicator_of_notMem (by simp [hBk]) 1]
      | some j =>
        simp_rw [show ∀ i : Fin n, c i ω * indB i ω = if i = j then c j ω else 0 from fun i ↦ by
          dsimp only [indB]; by_cases h : i = j
          · subst h; rw [ite_eq_left rfl, Set.indicator_of_mem (by simp [hBk]), Pi.one_apply,
              mul_one]
          · rw [ite_eq_right h, Set.indicator_of_notMem (by simp [hBk, Ne.symm h]), mul_zero]]
        simp [g₀, c]
    have hci_ge : ∀ i : Fin n, ∫ ω, c i ω * (q / (n : ℝ)) ∂P ≤ ∫ ω, c i ω * indB i ω ∂P :=
      fun i ↦ by
        let F_c : (Fin k → Option (Fin n)) → ℝ :=
          fun y' ↦ G (Fin.snoc y' none) - G (Fin.snoc y' (some i))
        let M_i : ℝ := univ.sup' ⟨fun _ ↦ none, mem_univ _⟩ fun y' ↦ ‖F_c y'‖
        have hc_m : Measurable[ℱ k] (c i) :=
          fun s _ ↦ measurableSet_preimage_config hB'_fk (F_c ⁻¹' s)
        have hind_int : Integrable (indB i) P := (integrable_const (1 : ℝ)).indicator
          (hB_m (Fin.last k) (measurableSet_singleton_optionFin (some i)))
        have hae : (fun ω ↦ c i ω * (q / (n : ℝ))) ≤ᵐ[P] P[c i * indB i | ℱ k] := by
          filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) hc_m.stronglyMeasurable
            hind_int M_i (Filter.Eventually.of_forall fun ω ↦
              le_sup' (fun y' ↦ ‖F_c y'‖) (mem_univ (Y' ω))), hcond_ge (Fin.last k) i] with ω hp hg
          rw [hp, Pi.mul_apply]; exact mul_le_mul_of_nonneg_left hg (hlast_le (Y' ω) i)
        exact (integral_mono_ae ((integrable_comp_config hB'_m F_c).mul_const _)
          integrable_condExp hae).trans_eq (integral_condExp (ℱ.le k))
    have hstep_int : ∫ ω, G (fun t ↦ B t ω) ∂P ≤ ∫ ω, G' (Y' ω) ∂P := by
      simp_rw [hpt]; have hg₀_int : Integrable g₀ P :=
        integrable_comp_config hB'_m (fun y' ↦ G (Fin.snoc y' none))
      have hite_eq : ∀ (i : Fin n) (ω : Ω), c i ω * indB i ω =
          (G (Fin.snoc (fun s ↦ B s.castSucc ω) none) -
            G (Fin.snoc (fun s ↦ B s.castSucc ω) (some i))) *
              if B (Fin.last k) ω = some i then 1 else 0 := fun i ω ↦ by
        dsimp only [c, Y', indB]; by_cases h : B (Fin.last k) ω = some i
        · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]
        · rw [ite_eq_right h, Set.indicator_of_notMem h]
      have hci_ind_int : ∀ i : Fin n, Integrable (fun ω ↦ c i ω * indB i ω) P := fun i ↦ by
        simp_rw [hite_eq i]; exact integrable_comp_config hB_m fun y ↦
          (G (Fin.snoc (y ·.castSucc) none) - G (Fin.snoc (y ·.castSucc) (some i))) *
            if y (Fin.last k) = some i then 1 else 0
      have hsum_ind_int : Integrable (fun ω ↦ ∑ i : Fin n, c i ω * indB i ω) P := by
        simp_rw [hite_eq]; exact integrable_comp_config hB_m fun y ↦ ∑ i : Fin n,
          (G (Fin.snoc (y ·.castSucc) none) - G (Fin.snoc (y ·.castSucc) (some i))) *
            if y (Fin.last k) = some i then 1 else 0
      rw [integral_sub hg₀_int hsum_ind_int, integral_finsetSum univ fun i _ ↦ hci_ind_int i]
      have hG'_eq : ∀ y', G (Fin.snoc y' none) - ∑ i : Fin n,
          (G (Fin.snoc y' none) - G (Fin.snoc y' (some i))) * (q / (n : ℝ)) = G' y' := fun y' ↦ by
        dsimp only [G']; rw [Fintype.sum_option]; simp only [thinnedBinProb_none,
          thinnedBinProb_some]; simp_rw [sub_mul]
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          show ∑ x : Fin n, G (Fin.snoc y' (some x)) * (q / (n : ℝ)) =
            ∑ x : Fin n, q / (n : ℝ) * G (Fin.snoc y' (some x)) from
            sum_congr rfl fun _ _ ↦ mul_comm _ _]; field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
      have hrhs_eq : ∫ ω, G' (Y' ω) ∂P =
          ∫ ω, g₀ ω ∂P - ∑ i : Fin n, ∫ ω, c i ω * (q / (n : ℝ)) ∂P := by
        simp_rw [← hG'_eq]; rw [integral_sub hg₀_int (integrable_comp_config hB'_m fun y' ↦
            ∑ i : Fin n, (G (Fin.snoc y' none) - G (Fin.snoc y' (some i))) * (q / (n : ℝ))),
          integral_finsetSum univ (f := fun i ω ↦ c i ω * (q / (n : ℝ))) fun i _ ↦
            (integrable_comp_config hB'_m fun y' ↦
              G (Fin.snoc y' none) - G (Fin.snoc y' (some i))).mul_const _]
      linarith [sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) ↦ hci_ge i]
    refine hstep_int.trans ((ih (fun s ↦ hB_adap s.castSucc) (fun s i ↦ hcond_ge s.castSucc i)
      hG').trans_eq ?_)
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Option (Fin n)))]
    simp only [Fintype.sum_prod_type, Fin.snocEquiv_apply]; rw [sum_comm]
    refine sum_congr rfl fun y' _ ↦ ?_; dsimp only [G']; rw [mul_sum]
    refine sum_congr rfl fun o _ ↦ ?_; rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring
end Papers.arxiv_2308_11083
