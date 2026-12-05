module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Hamilton, Nicholas Tawn (Nick Tawn),
   and David Firth, "The many routes to the ubiquitous Bradley-Terry model", arXiv:2312.13619v2
   (2025-08-07 revision), https://arxiv.org/abs/2312.13619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.KolmogorovCycle
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_13619.Basic
public import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Axiomatic Motivations for the Bradley–Terry Model

Formalization of Section 2 (§§2.1–2.4) of Ian Hamilton, Nicholas Tawn, and David Firth,
*The many routes to the ubiquitous Bradley-Terry model* (`arXiv:2312.13619v2`, 2025-08-07):
transitivity of odds and the product rule (Good, Luce–Suppes, Jech, cocycle separation),
Luce's Choice Axiom, Block–Marschak reciprocity and Markov-chain reversibility (Kolmogorov's
cycle criterion), and sufficiency of win totals for the pairwise likelihood (Bühlmann–Huber).

## Main declarations

- **§2.1**: `SatisfiesOddsTransitivity`, `SatisfiesProductRule`,
  `satisfiesOddsTransitivity_iff_satisfiesProductRule`, `prob_lt_of_oddsTransitivity`,
  `jech_indirect_odds`, `jech_indirect_odds_eq`, `log_odds_add_of_oddsTransitivity`,
  `cocycle_self`, `cocycle_antisymm`, `cocycle_eq_sub`, `cocycle_hasDerivAt_iff`,
  `cocycle_deriv_eq`, `cocycle_strictMono`, `btProb_satisfiesProductRule`,
  `btProb_satisfiesOddsTransitivity`, `exists_btLogProb_of_satisfiesProductRule`,
  `exists_btProb_of_satisfiesProductRule`.
- **§2.2**: `IsCompleteChoiceSystem`, `SatisfiesLuceChoiceAxiom`,
  `satisfiesLuceChoiceAxiom_iff_exists_strength`, `luce_strength_unique_scale`,
  `luce_pair_eq_btProb`.
- **§2.3**: `SatisfiesReciprocity`, `satisfiesReciprocity_tfae`,
  `satisfiesReciprocity_iff_isReversibleMeasure_inv`,
  `isReversibleMeasure_iff_satisfiesProductRule`,
  `satisfiesKolmogorovCycle_toKernel_iff_satisfiesProductRule`,
  `isReversible_toKernel_iff_satisfiesProductRule`, `reversible_stochasticMatrix_tfae`.
- **§2.4**: `btPairwiseLikelihood`, `btPairwiseBinomFactor`, `btPairwiseKernel`,
  `btPairwiseLikelihood_eq_mul_kernel`, `btPairwiseLogLikelihood`, `log_btPairwiseLikelihood`,
  `btPairwiseLogLikelihood_btProb_congr`, `btPairwiseLikelihood_btProb_fisherNeyman`,
  `cycleSwapMatrix`, `btPairwiseLogLikelihood_sub_cycleSwapMatrix`,
  `exists_btProb_of_wins_sufficient`, `wins_sufficient_iff_exists_btProb`,
  `exists_btProb_of_likelihood_wins_sufficient`, `likelihood_wins_sufficient_iff_exists_btProb`,
  `btPairwiseLikelihood_cycleSwap_ne_counterexample`.

## Source correspondence

Corresponds to `Bradley-Terry.tex` (`arXiv:2312.13619v2`, 2025-08-07), §2 (§§2.1–2.4).
In §2.4, Fisher–Neyman sufficiency of `(M, w)` equates the parameter-dependent
likelihood kernel `btPairwiseKernel` (equivalently `btPairwiseLogLikelihood`, dropping the
parameter-free factor `btPairwiseBinomFactor`); see `README.md#formalization-notes` and
`btPairwiseLikelihood_cycleSwap_ne_counterexample`.
-/

public section

namespace Papers.arxiv_2312_13619

open Matrix ProbabilityTheory MeasureTheory
open scoped Matrix NNReal ENNReal

/-! ### §2.1 Transitivity of odds -/

section OddsTransitivity

variable {ι : Type*}

/-- Good's transitivity of odds: `(p i j / p j i) * (p j k / p k j) = p i k / p k i`. -/
def SatisfiesOddsTransitivity (p : ι → ι → ℝ) : Prop :=
  ∀ i j k, (p i j / p j i) * (p j k / p k j) = p i k / p k i

/-- Definitional equality for `SatisfiesOddsTransitivity`. -/
theorem satisfiesOddsTransitivity_def (p : ι → ι → ℝ) :
    SatisfiesOddsTransitivity p =
      (∀ i j k, (p i j / p j i) * (p j k / p k j) = p i k / p k i) := by rfl

@[simp, grind =]
theorem satisfiesOddsTransitivity_iff (p : ι → ι → ℝ) :
    SatisfiesOddsTransitivity p ↔
      ∀ i j k, (p i j / p j i) * (p j k / p k j) = p i k / p k i := by exact Iff.rfl

/-- The Luce–Suppes product rule: `p i j * p j k * p k i = p i k * p k j * p j i`. -/
def SatisfiesProductRule (p : ι → ι → ℝ) : Prop :=
  ∀ i j k, p i j * p j k * p k i = p i k * p k j * p j i

/-- Definitional equality for `SatisfiesProductRule`. -/
theorem satisfiesProductRule_def (p : ι → ι → ℝ) :
    SatisfiesProductRule p = (∀ i j k, p i j * p j k * p k i = p i k * p k j * p j i) := by rfl

@[simp, grind =]
theorem satisfiesProductRule_iff (p : ι → ι → ℝ) :
    SatisfiesProductRule p ↔ ∀ i j k, p i j * p j k * p k i = p i k * p k j * p j i := by
  exact Iff.rfl

/-- Under strictly positive entries, transitivity of odds is equivalent to the product rule. -/
theorem satisfiesOddsTransitivity_iff_satisfiesProductRule {p : ι → ι → ℝ}
    (hp : ∀ i j, 0 < p i j) : SatisfiesOddsTransitivity p ↔ SatisfiesProductRule p := by
  simp only [satisfiesOddsTransitivity_iff, satisfiesProductRule_iff]
  refine forall₃_congr fun i j k ↦ ?_
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (hp j i).ne' (hp k j).ne') (hp k i).ne',
    mul_comm (p j i) (p k j), ← mul_assoc (p i k)]

/-- Good's monotonicity: under transitivity of odds, `p j l < p j k` implies `p i l < p i k`. -/
theorem prob_lt_of_oddsTransitivity {p : ι → ι → ℝ}
    (hodd : SatisfiesOddsTransitivity p) (hp_mem : ∀ a b, p a b ∈ Set.Ioo 0 1)
    (hp_sum : ∀ a b, p a b + p b a = 1) {i j k l : ι} (hjk : p j l < p j k) :
    p i l < p i k := by
  have h_lt_odds : ∀ a b c, p a b < p a c ↔ p a b / p b a < p a c / p c a := by
    intro a b c
    have hba : p b a = 1 - p a b := by linarith [hp_sum a b]
    have hca : p c a = 1 - p a c := by linarith [hp_sum a c]
    rw [hba, hca, div_lt_div_iff₀ (sub_pos.mpr (hp_mem a b).2) (sub_pos.mpr (hp_mem a c).2)]
    have hl : p a b * (1 - p a c) = p a b - p a b * p a c := by ring
    have hr : p a c * (1 - p a b) = p a c - p a b * p a c := by ring
    rw [hl, hr]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmul : (p i j / p j i) * (p j l / p l j) < (p i j / p j i) * (p j k / p k j) :=
    mul_lt_mul_of_pos_left ((h_lt_odds j l k).mp hjk) (div_pos (hp_mem i j).1 (hp_mem j i).1)
  rw [hodd i j l, hodd i j k] at hmul
  exact (h_lt_odds i l k).mpr hmul

/-- Jech's indirect-comparison odds identity. -/
theorem jech_indirect_odds (p : ι → ι → ℝ) (i j k : ι) :
    (p i j * p j k) / (p j i * p k j) = (p i j / p j i) * (p j k / p k j) := by
  rw [div_mul_div_comm]

/-- Under transitivity of odds, Jech's indirect odds equal `p i k / p k i`. -/
theorem jech_indirect_odds_eq {p : ι → ι → ℝ} (hodd : SatisfiesOddsTransitivity p) (i j k : ι) :
    (p i j * p j k) / (p j i * p k j) = p i k / p k i := by
  rw [jech_indirect_odds, hodd i j k]

/-- Logarithmic form of odds transitivity: log-odds satisfy the additive cocycle equation. -/
theorem log_odds_add_of_oddsTransitivity {p : ι → ι → ℝ} (hp : ∀ a b, 0 < p a b)
    (hodd : SatisfiesOddsTransitivity p) (i j k : ι) :
    Real.log (p i j / p j i) + Real.log (p j k / p k j) = Real.log (p i k / p k i) := by
  rw [← Real.log_mul (div_pos (hp i j) (hp j i)).ne' (div_pos (hp j k) (hp k j)).ne',
    hodd i j k]

/-- Diagonal vanishing for an additive cocycle `τ x y + τ y z = τ x z`. -/
theorem cocycle_self {τ : ℝ → ℝ → ℝ} (hτ : ∀ x y z, τ x y + τ y z = τ x z) (x : ℝ) :
    τ x x = 0 := by linarith [hτ x x x]

/-- Antisymmetry for an additive cocycle `τ x y + τ y z = τ x z`. -/
theorem cocycle_antisymm {τ : ℝ → ℝ → ℝ} (hτ : ∀ x y z, τ x y + τ y z = τ x z) (x y : ℝ) :
    τ x y = -τ y x := by linarith [hτ x y x, cocycle_self hτ x]

/-- Separation of an additive cocycle as `τ x y = t x - t y` with `t x = τ x x₀`. -/
theorem cocycle_eq_sub {τ : ℝ → ℝ → ℝ} (hτ : ∀ x y z, τ x y + τ y z = τ x z) (x₀ x y : ℝ) :
    τ x y = τ x x₀ - τ y x₀ := by linarith [hτ x x₀ y, cocycle_antisymm hτ x₀ y]

/-- `HasDerivAt` of `fun z ↦ τ z y` is independent of the second coordinate `y`. -/
theorem cocycle_hasDerivAt_iff {τ : ℝ → ℝ → ℝ} (hτ : ∀ x y z, τ x y + τ y z = τ x z)
    (x₀ y d x : ℝ) : HasDerivAt (fun z ↦ τ z y) d x ↔ HasDerivAt (fun z ↦ τ z x₀) d x := by
  have hfun : (fun z ↦ τ z y) = fun z ↦ τ z x₀ - τ y x₀ :=
    funext fun z ↦ cocycle_eq_sub hτ x₀ z y
  rw [hfun]
  exact ⟨fun h ↦ by simpa using h.add_const (τ y x₀), fun h ↦ h.sub_const (τ y x₀)⟩

/-- `deriv (fun z ↦ τ z y) x` is independent of the second coordinate `y`. -/
theorem cocycle_deriv_eq {τ : ℝ → ℝ → ℝ} (hτ : ∀ x y z, τ x y + τ y z = τ x z) (x₀ y x : ℝ) :
    deriv (fun z ↦ τ z y) x = deriv (fun z ↦ τ z x₀) x := by
  have hfun : (fun z ↦ τ z y) = fun z ↦ τ z x₀ - τ y x₀ :=
    funext fun z ↦ cocycle_eq_sub hτ x₀ z y
  rw [hfun, deriv_sub_const]

/-- Strict monotonicity of `τ · y` transfers to `fun x ↦ τ x x₀`. -/
theorem cocycle_strictMono {τ : ℝ → ℝ → ℝ} (hτ : ∀ x y z, τ x y + τ y z = τ x z)
    (x₀ y : ℝ) (hmono : StrictMono (fun x ↦ τ x y)) : StrictMono (fun x ↦ τ x x₀) := by
  intro x₁ x₂ hx
  have hlt : τ x₁ y < τ x₂ y := hmono hx
  rw [cocycle_eq_sub hτ x₀ x₁ y, cocycle_eq_sub hτ x₀ x₂ y] at hlt
  exact (sub_lt_sub_iff_right (τ y x₀)).mp hlt

/-- Positive Bradley–Terry probabilities `btProb π` satisfy the product rule. -/
theorem btProb_satisfiesProductRule {π : ι → ℝ} (hπ : ∀ i, 0 < π i) :
    SatisfiesProductRule (btProb π) := by
  intro i j k; simp only [btProb_def]
  have hij : π i + π j ≠ 0 := (add_pos (hπ i) (hπ j)).ne'
  have hjk : π j + π k ≠ 0 := (add_pos (hπ j) (hπ k)).ne'
  have hki : π k + π i ≠ 0 := (add_pos (hπ k) (hπ i)).ne'
  have hji : π j + π i ≠ 0 := (add_pos (hπ j) (hπ i)).ne'
  have hkj : π k + π j ≠ 0 := (add_pos (hπ k) (hπ j)).ne'
  have hik : π i + π k ≠ 0 := (add_pos (hπ i) (hπ k)).ne'
  field_simp; ring

/-- Positive Bradley–Terry probabilities `btProb π` satisfy transitivity of odds. -/
theorem btProb_satisfiesOddsTransitivity {π : ι → ℝ} (hπ : ∀ i, 0 < π i) :
    SatisfiesOddsTransitivity (btProb π) :=
  (satisfiesOddsTransitivity_iff_satisfiesProductRule
    fun i j ↦ btProb_pos (hπ i) (hπ j).le).mpr (btProb_satisfiesProductRule hπ)

/-- Log-strength Bradley–Terry probabilities `btLogProb lam` satisfy the product rule. -/
theorem btLogProb_satisfiesProductRule (lam : ι → ℝ) : SatisfiesProductRule (btLogProb lam) := by
  intro i j k; simp only [btLogProb_eq_btProb_exp]
  exact btProb_satisfiesProductRule (fun m ↦ Real.exp_pos (lam m)) i j k

/-- Log-strength Bradley–Terry probabilities `btLogProb lam` satisfy transitivity of odds. -/
theorem btLogProb_satisfiesOddsTransitivity (lam : ι → ℝ) :
    SatisfiesOddsTransitivity (btLogProb lam) :=
  (satisfiesOddsTransitivity_iff_satisfiesProductRule (btLogProb_pos lam)).mpr
    (btLogProb_satisfiesProductRule lam)

/-- On a nonempty index type, strictly positive complementary probabilities satisfying the product
rule admit a log-strength Bradley–Terry parameterization `btLogProb lam`. -/
theorem exists_btLogProb_of_satisfiesProductRule [Nonempty ι] {p : ι → ι → ℝ}
    (hp_pos : ∀ i j, 0 < p i j) (hp_sum : ∀ i j, p i j + p j i = 1)
    (hprod : SatisfiesProductRule p) : ∃ lam : ι → ℝ, ∀ i j, p i j = btLogProb lam i j := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hodd : SatisfiesOddsTransitivity p :=
    (satisfiesOddsTransitivity_iff_satisfiesProductRule hp_pos).mpr hprod
  refine ⟨fun i ↦ Real.log (p i i₀ / p i₀ i), fun i j ↦ ?_⟩
  have hij_lt : p i j < 1 := by linarith [hp_pos j i, hp_sum i j]
  have hsub : 1 - p i j = p j i := by linarith [hp_sum i j]
  have hexp : Real.log (p i i₀ / p i₀ i) - Real.log (p j i₀ / p i₀ j) =
      Real.log (p i j / (1 - p i j)) := by
    rw [← Real.log_div (div_pos (hp_pos i i₀) (hp_pos i₀ i)).ne'
      (div_pos (hp_pos j i₀) (hp_pos i₀ j)).ne', div_eq_mul_inv, inv_div, hodd i i₀ j, hsub]
  rw [btLogProb_eq_sigmoid, hexp, Real.sigmoid_log_div_one_sub (hp_pos i j) hij_lt]

/-- On a nonempty index type, strictly positive complementary probabilities satisfying the product
rule admit a positive multiplicative Bradley–Terry strength vector `btProb π`. -/
theorem exists_btProb_of_satisfiesProductRule [Nonempty ι] {p : ι → ι → ℝ}
    (hp_pos : ∀ i j, 0 < p i j) (hp_sum : ∀ i j, p i j + p j i = 1)
    (hprod : SatisfiesProductRule p) :
    ∃ π : ι → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, p i j = btProb π i j := by
  obtain ⟨lam, hlam⟩ := exists_btLogProb_of_satisfiesProductRule hp_pos hp_sum hprod
  refine ⟨fun i ↦ Real.exp (lam i), fun i ↦ Real.exp_pos (lam i), fun i j ↦ ?_⟩
  rw [hlam i j, btLogProb_eq_btProb_exp]

/-- Equivalence between the product rule and Bradley–Terry representability. -/
theorem satisfiesProductRule_iff_exists_btProb [Nonempty ι] {p : ι → ι → ℝ}
    (hp_pos : ∀ i j, 0 < p i j) (hp_sum : ∀ i j, p i j + p j i = 1) :
    SatisfiesProductRule p ↔ ∃ π : ι → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, p i j = btProb π i j :=
  ⟨exists_btProb_of_satisfiesProductRule hp_pos hp_sum,
    fun ⟨π, hπ, hp⟩ ↦ (funext₂ hp : p = btProb π) ▸ btProb_satisfiesProductRule hπ⟩

end OddsTransitivity

/-! ### §2.2 Luce's Choice Axiom -/

section LuceChoiceAxiom

variable {ι : Type*}

/-- A complete system of choice probabilities `p S i` assigns positive probabilities summing to `1`
on every nonempty finite subset `S`. -/
def IsCompleteChoiceSystem (p : Finset ι → ι → ℝ) : Prop :=
  (∀ S i, i ∈ S → 0 < p S i) ∧ ∀ S, S.Nonempty → ∑ k ∈ S, p S k = 1

/-- Definitional equality for `IsCompleteChoiceSystem`. -/
theorem isCompleteChoiceSystem_def (p : Finset ι → ι → ℝ) :
    IsCompleteChoiceSystem p =
      ((∀ S i, i ∈ S → 0 < p S i) ∧ ∀ S, S.Nonempty → ∑ k ∈ S, p S k = 1) := by rfl

@[simp, grind =]
theorem isCompleteChoiceSystem_iff (p : Finset ι → ι → ℝ) :
    IsCompleteChoiceSystem p ↔
      (∀ S i, i ∈ S → 0 < p S i) ∧ ∀ S, S.Nonempty → ∑ k ∈ S, p S k = 1 := by exact Iff.rfl

/-- Strict positivity of choice probabilities within `S` for a complete choice system. -/
theorem IsCompleteChoiceSystem.pos {p : Finset ι → ι → ℝ} (hp : IsCompleteChoiceSystem p)
    {S : Finset ι} {i : ι} (hi : i ∈ S) : 0 < p S i := hp.1 S i hi

/-- Normalization of choice probabilities on nonempty subsets `S` for a complete choice system. -/
theorem IsCompleteChoiceSystem.sum_eq_one {p : Finset ι → ι → ℝ} (hp : IsCompleteChoiceSystem p)
    {S : Finset ι} (hS : S.Nonempty) : ∑ k ∈ S, p S k = 1 := hp.2 S hS

/-- Luce's Choice Axiom: `p S i = p Finset.univ i / ∑ k ∈ S, p Finset.univ k` for `i ∈ S`. -/
def SatisfiesLuceChoiceAxiom [Fintype ι] (p : Finset ι → ι → ℝ) : Prop :=
  ∀ S : Finset ι, ∀ i ∈ S, p S i = p Finset.univ i / ∑ k ∈ S, p Finset.univ k

/-- Definitional equality for `SatisfiesLuceChoiceAxiom`. -/
theorem satisfiesLuceChoiceAxiom_def [Fintype ι] (p : Finset ι → ι → ℝ) :
    SatisfiesLuceChoiceAxiom p =
      (∀ S : Finset ι, ∀ i ∈ S, p S i = p Finset.univ i / ∑ k ∈ S, p Finset.univ k) := by rfl

@[simp, grind =]
theorem satisfiesLuceChoiceAxiom_iff [Fintype ι] (p : Finset ι → ι → ℝ) :
    SatisfiesLuceChoiceAxiom p ↔
      ∀ S : Finset ι, ∀ i ∈ S, p S i = p Finset.univ i / ∑ k ∈ S, p Finset.univ k := by
  exact Iff.rfl

/-- Explicit Luce strength construction `π i = κ * p Finset.univ i` for any `κ > 0`. -/
theorem exists_strength_scale_of_luceChoiceAxiom [Fintype ι] {p : Finset ι → ι → ℝ}
    (hp : IsCompleteChoiceSystem p) (hl : SatisfiesLuceChoiceAxiom p) {κ : ℝ} (hκ : 0 < κ) :
    let π : ι → ℝ := fun i ↦ κ * p Finset.univ i
    (∀ i, 0 < π i) ∧ ∀ S : Finset ι, ∀ i ∈ S, p S i = π i / ∑ k ∈ S, π k := by
  refine ⟨fun i ↦ mul_pos hκ (hp.pos (Finset.mem_univ i)), fun S i hi ↦ ?_⟩
  rw [hl S i hi, ← Finset.mul_sum, mul_div_mul_left _ _ hκ.ne']

/-- Characterization of Luce's Choice Axiom by normalized positive item strengths `π`. -/
theorem satisfiesLuceChoiceAxiom_iff_exists_strength [Fintype ι] [Nonempty ι]
    {p : Finset ι → ι → ℝ} (hp : IsCompleteChoiceSystem p) :
    SatisfiesLuceChoiceAxiom p ↔
      ∃ π : ι → ℝ, (∀ i, 0 < π i) ∧ ∀ S : Finset ι, ∀ i ∈ S, p S i = π i / ∑ k ∈ S, π k := by
  constructor
  · intro hl
    exact ⟨fun i ↦ 1 * p Finset.univ i, exists_strength_scale_of_luceChoiceAxiom hp hl one_pos⟩
  · rintro ⟨π, hπ, hp_eq⟩ S i hi
    have hZ_pos : 0 < ∑ k : ι, π k := Finset.sum_pos (fun k _ ↦ hπ k) Finset.univ_nonempty
    have hsum : ∑ k ∈ S, p Finset.univ k = (∑ k ∈ S, π k) / ∑ k : ι, π k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ hp_eq Finset.univ k (Finset.mem_univ k)
    rw [hp_eq S i hi, hp_eq Finset.univ i (Finset.mem_univ i), hsum,
      div_div_div_cancel_right₀ hZ_pos.ne']

/-- Strength parameters realizing Luce's Choice Axiom are unique up to a positive scale factor. -/
theorem luce_strength_unique_scale [Nonempty ι] {p : Finset ι → ι → ℝ}
    {π π' : ι → ℝ} (hπ : ∀ i, 0 < π i) (hπ' : ∀ i, 0 < π' i)
    (hp : ∀ S : Finset ι, ∀ i ∈ S, p S i = π i / ∑ k ∈ S, π k)
    (hp' : ∀ S : Finset ι, ∀ i ∈ S, p S i = π' i / ∑ k ∈ S, π' k) :
    ∃ κ' > 0, ∀ i, π i = κ' * π' i := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨π i₀ / π' i₀, div_pos (hπ i₀) (hπ' i₀), fun i ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi; field_simp [(hπ' i).ne']
  · have heq : π i₀ / (π i₀ + π i) = π' i₀ / (π' i₀ + π' i) := by
      have h1 := hp {i₀, i} i₀ (Finset.mem_insert_self i₀ {i})
      have h2 := hp' {i₀, i} i₀ (Finset.mem_insert_self i₀ {i})
      rw [Finset.sum_pair (Ne.symm hi)] at h1 h2; exact h1.symm.trans h2
    have h1 : π i₀ + π i ≠ 0 := (add_pos (hπ i₀) (hπ i)).ne'
    have h2 : π' i₀ + π' i ≠ 0 := (add_pos (hπ' i₀) (hπ' i)).ne'
    field_simp [h1, h2, (hπ' i₀).ne'] at heq ⊢; linarith

/-- Restricting a Luce choice system to `{i, j}` (`i ≠ j`) yields `btProb π i j`. -/
theorem luce_pair_eq_btProb [DecidableEq ι] {p : Finset ι → ι → ℝ} {π : ι → ℝ} {i j : ι}
    (hij : i ≠ j) (hp : ∀ S : Finset ι, ∀ a ∈ S, p S a = π a / ∑ k ∈ S, π k) :
    p {i, j} i = btProb π i j := by
  rw [hp {i, j} i (Finset.mem_insert_self i {j}), Finset.sum_pair hij, btProb_def]

/-- Restricting a system satisfying Luce's Choice Axiom to `{i, j}` yields
`btProb (p Finset.univ) i j`. -/
theorem SatisfiesLuceChoiceAxiom.pair_eq_btProb [Fintype ι] [DecidableEq ι]
    {p : Finset ι → ι → ℝ} (hl : SatisfiesLuceChoiceAxiom p) {i j : ι} (hij : i ≠ j) :
    p {i, j} i = btProb (p Finset.univ) i j := luce_pair_eq_btProb hij hl

end LuceChoiceAxiom

/-! ### §2.3 Reciprocity and Markov chain reversibility -/

section ReciprocityAndReversibility

variable {ι : Type*}

/-- Block–Marschak reciprocity: pairwise odds `p i j / p j i` equal `π i / π j`. -/
def SatisfiesReciprocity (p : ι → ι → ℝ) (π : ι → ℝ) : Prop :=
  ∀ i j, p i j / p j i = π i / π j

/-- Definitional equality for `SatisfiesReciprocity`. -/
theorem satisfiesReciprocity_def (p : ι → ι → ℝ) (π : ι → ℝ) :
    SatisfiesReciprocity p π = (∀ i j, p i j / p j i = π i / π j) := by rfl

@[simp, grind =]
theorem satisfiesReciprocity_iff (p : ι → ι → ℝ) (π : ι → ℝ) :
    SatisfiesReciprocity p π ↔ ∀ i j, p i j / p j i = π i / π j := by exact Iff.rfl

/-- Equivalence of Block–Marschak reciprocity, detailed balance `p i j * π j = p j i * π i`, and
the Bradley–Terry parameterization `p i j = btProb π i j`. -/
theorem satisfiesReciprocity_tfae {p : ι → ι → ℝ} {π : ι → ℝ}
    (hp_pos : ∀ i j, 0 < p i j) (hp_sum : ∀ i j, p i j + p j i = 1)
    (hπ_pos : ∀ i, 0 < π i) :
    List.TFAE [
      SatisfiesReciprocity p π,
      ∀ i j, p i j * π j = p j i * π i,
      ∀ i j, p i j = btProb π i j
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [satisfiesReciprocity_iff]; refine forall₂_congr fun i j ↦ ?_
    rw [div_eq_div_iff (hp_pos j i).ne' (hπ_pos j).ne', mul_comm (π i) (p j i)]
  tfae_have 2 ↔ 3 := by
    refine forall₂_congr fun i j ↦ ?_
    have hij : π i + π j ≠ 0 := (add_pos (hπ_pos i) (hπ_pos j)).ne'
    have hsum := hp_sum i j; rw [btProb_def]
    refine ⟨fun h ↦ (eq_div_iff hij).mpr ?_, fun h ↦ ?_⟩
    · have h1 : p i j * (π i + π j) = π i * (p i j + p j i) := by linarith
      rwa [hsum, mul_one] at h1
    · have h1 : p i j * (π i + π j) = π i := (eq_div_iff hij).mp h
      have h2 : p j i = 1 - p i j := by linarith
      rw [h2]; linarith
  tfae_finish

/-- Block–Marschak reciprocity for `π` is equivalent to `IsReversibleMeasure` with `i ↦ (π i)⁻¹`. -/
theorem satisfiesReciprocity_iff_isReversibleMeasure_inv {p : ι → ι → ℝ} {π : ι → ℝ}
    (hp_pos : ∀ i j, 0 < p i j) (hπ_pos : ∀ i, 0 < π i) :
    SatisfiesReciprocity p π ↔ IsReversibleMeasure (Matrix.of p) (fun i ↦ (π i)⁻¹) := by
  rw [satisfiesReciprocity_iff, isReversibleMeasure_iff]
  refine forall₂_congr fun i j ↦ ?_
  have hpji : p j i ≠ 0 := (hp_pos j i).ne'
  have hpi : π i ≠ 0 := (hπ_pos i).ne'
  have hpj : π j ≠ 0 := (hπ_pos j).ne'
  rw [div_eq_div_iff hpji hpj]; simp only [Matrix.of_apply]
  constructor <;> intro h <;> field_simp [hpi, hpj] at h ⊢ <;> linarith

/-- A strictly positive matrix on a nonempty index type admits a strictly positive reversible
measure `π` if and only if it satisfies the product rule. -/
theorem isReversibleMeasure_iff_satisfiesProductRule [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP_pos : ∀ i j, 0 < P i j) :
    (∃ π : ι → ℝ, (∀ i, 0 < π i) ∧ IsReversibleMeasure P π) ↔ SatisfiesProductRule P := by
  constructor
  · rintro ⟨π, hπ, hrev⟩ i j k
    rw [isReversibleMeasure_iff] at hrev
    have hmul : (π i * π j * π k) * (P i j * P j k * P k i) =
        (π i * π j * π k) * (P i k * P k j * P j i) := by
      calc (π i * π j * π k) * (P i j * P j k * P k i)
          = (π i * P i j) * (π j * P j k) * (π k * P k i) := by ring
        _ = (π j * P j i) * (π k * P k j) * (π i * P i k) := by rw [hrev i j, hrev j k, hrev k i]
        _ = (π i * π j * π k) * (P i k * P k j * P j i) := by ring
    exact mul_left_cancel₀ (mul_pos (mul_pos (hπ i) (hπ j)) (hπ k)).ne' hmul
  · intro hprod; obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨fun i ↦ P i₀ i / P i i₀, fun i ↦ div_pos (hP_pos i₀ i) (hP_pos i i₀), ?_⟩
    rw [isReversibleMeasure_iff]; intro i j
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (hP_pos i i₀).ne' (hP_pos j i₀).ne']
    exact hprod i₀ i j

/-- Normalization to a strictly positive reversible probability distribution on a finite space. -/
theorem exists_isProbDist_isReversibleMeasure_iff_satisfiesProductRule [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP_pos : ∀ i j, 0 < P i j) :
    (∃ π : ι → ℝ, IsProbDist π ∧ (∀ i, 0 < π i) ∧ IsReversibleMeasure P π) ↔
      SatisfiesProductRule P := by
  refine ⟨fun ⟨π, _, hπ_pos, hrev⟩ ↦
      (isReversibleMeasure_iff_satisfiesProductRule hP_pos).mp ⟨π, hπ_pos, hrev⟩, fun hprod ↦ ?_⟩
  obtain ⟨π, hπ_pos, hrev⟩ := (isReversibleMeasure_iff_satisfiesProductRule hP_pos).mpr hprod
  have hZ_pos : 0 < ∑ k : ι, π k := Finset.sum_pos (fun k _ ↦ hπ_pos k) Finset.univ_nonempty
  refine ⟨fun i ↦ π i / ∑ k : ι, π k, isProbDist_iff.mpr ⟨fun i ↦ (div_pos (hπ_pos i) hZ_pos).le,
    by rw [← Finset.sum_div, div_self hZ_pos.ne']⟩, fun i ↦ div_pos (hπ_pos i) hZ_pos, ?_⟩
  rw [isReversibleMeasure_iff] at hrev ⊢
  intro i j; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hrev i j]

/-- An entrywise strictly positive finite matrix is primitive. -/
theorem isPrimitive_of_pos [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP_pos : ∀ i j, 0 < P i j) : P.IsPrimitive :=
  ⟨fun i j ↦ (hP_pos i j).le, 1, one_pos, fun i j ↦ by rw [pow_one]; exact hP_pos i j⟩

/-- An entrywise strictly positive matrix is irreducible. -/
theorem isIrreducible_of_pos {P : Matrix ι ι ℝ} (hP_pos : ∀ i j, 0 < P i j) :
    P.IsIrreducible :=
  let _ : Quiver ι := P.toQuiver
  ⟨fun i j ↦ (hP_pos i j).le, fun i j ↦ ⟨Quiver.Path.nil.cons ⟨hP_pos i j⟩, Nat.zero_lt_succ 0⟩⟩

/-- An entrywise strictly positive finite matrix is aperiodic. -/
theorem isAperiodic_of_pos [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP_pos : ∀ i j, 0 < P i j) : P.IsAperiodic :=
  ((isPrimitive_iff_isIrreducible_and_isAperiodic P).mp (isPrimitive_of_pos hP_pos)).2

/-- The Markov kernel `M.toKernel` of a strictly positive row-stochastic matrix is irreducible. -/
theorem isIrreducible_count_toKernel_of_pos [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {M : Matrix.rowStochastic ℝ≥0 ι} (hM_pos : ∀ i j, 0 < M.val i j) :
    Kernel.IsIrreducible Measure.count (Matrix.rowStochastic.toKernel M) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  refine fun x y ↦ (Kernel.reaches_def x y).mpr ⟨1, ?_⟩
  rw [pow_one, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos]
  exact hM_pos x y

private lemma finite_measure_univ_eq_sum [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure ι) : μ Set.univ = ∑ x : ι, μ {x} := by
  have huniv : (Set.univ : Set ι) = ⋃ x ∈ (Finset.univ : Finset ι), {x} := by ext y; simp
  rw [huniv, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a)]

private lemma satisfiesProductRule_of_toKernel_isReversible [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {M : Matrix.rowStochastic ℝ≥0 ι}
    (hM_pos : ∀ i j, 0 < M.val i j) {μ : Measure ι} [IsFiniteMeasure μ] (hμ : ∀ x : ι, 0 < μ {x})
    (hrev : (Matrix.rowStochastic.toKernel M).IsReversible μ) :
    SatisfiesProductRule (fun i j ↦ (M.val i j : ℝ)) := by
  have hP_pos : ∀ i j, 0 < (M.val i j : ℝ) := fun i j ↦ NNReal.coe_pos.mpr (hM_pos i j)
  have hrev_M := (isReversible_toKernel_iff_isReversibleMeasure M μ).mp hrev
  rw [isReversibleMeasure_iff] at hrev_M
  refine (isReversibleMeasure_iff_satisfiesProductRule (P := Matrix.of fun i j ↦ (M.val i j : ℝ))
    hP_pos).mp ⟨fun x ↦ ((μ {x}).toNNReal : ℝ),
      fun x ↦ NNReal.coe_pos.mpr (ENNReal.toNNReal_pos (hμ x).ne' (measure_ne_top μ {x})), ?_⟩
  rw [isReversibleMeasure_iff]
  exact fun i j ↦ by simpa [NNReal.coe_mul] using congrArg NNReal.toReal (hrev_M i j)

private lemma exists_probMeasure_isReversible_of_satisfiesProductRule [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {M : Matrix.rowStochastic ℝ≥0 ι} (hM_pos : ∀ i j, 0 < M.val i j)
    (hprod : SatisfiesProductRule (fun i j ↦ (M.val i j : ℝ))) :
    ∃ μ : Measure ι, IsProbabilityMeasure μ ∧ (∀ x : ι, 0 < μ {x} ∧ μ {x} < ∞) ∧
      (Matrix.rowStochastic.toKernel M).IsReversible μ := by
  have hP_pos : ∀ i j, 0 < (M.val i j : ℝ) := fun i j ↦ NNReal.coe_pos.mpr (hM_pos i j)
  obtain ⟨π, hπ_prob, hπ_pos, hrev_P⟩ :=
    (exists_isProbDist_isReversibleMeasure_iff_satisfiesProductRule
      (P := Matrix.of fun i j ↦ (M.val i j : ℝ)) hP_pos).mpr hprod
  let μ : Measure ι := hπ_prob.toPMF.toMeasure
  have hμ_sing (x : ι) : μ {x} = ENNReal.ofReal (π x) := by
    simp [μ, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), IsProbDist.toPMF_apply]
  refine ⟨μ, inferInstance, fun x ↦ hμ_sing x ▸
    ⟨ENNReal.ofReal_pos.mpr (hπ_pos x), ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [isReversible_toKernel_iff_isReversibleMeasure M μ, isReversibleMeasure_iff]
  intro i j; apply NNReal.coe_injective
  rw [isReversibleMeasure_iff] at hrev_P
  have hcoe (x : ι) : (((μ {x}).toNNReal : ℝ≥0) : ℝ) = π x := by
    rw [hμ_sing x, ← ENNReal.coe_toReal, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hπ_pos x).le]
  simpa [NNReal.coe_mul, hcoe] using hrev_P i j

/-- Kolmogorov's cycle criterion for `M.toKernel` is equivalent to the product rule on `M`. -/
theorem satisfiesKolmogorovCycle_toKernel_iff_satisfiesProductRule [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {M : Matrix.rowStochastic ℝ≥0 ι} (hM_pos : ∀ i j, 0 < M.val i j) :
    (Matrix.rowStochastic.toKernel M).SatisfiesKolmogorovCycle ↔
      SatisfiesProductRule (fun i j ↦ (M.val i j : ℝ)) := by
  let κ := Matrix.rowStochastic.toKernel M
  have hIrr : Kernel.IsIrreducible Measure.count κ := isIrreducible_count_toKernel_of_pos hM_pos
  rw [← Kernel.exists_pos_lt_top_isReversible_iff_satisfiesKolmogorovCycle κ]
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨fun _ i ↦ isEmptyElim i, fun _ ↦ ⟨0, fun x ↦ isEmptyElim x, fun _ _ _ _ ↦ by simp⟩⟩
  · refine ⟨fun ⟨μ, hμ, hrev⟩ ↦ ?_, fun hprod ↦ ?_⟩
    · have hfin : IsFiniteMeasure μ :=
        ⟨by rw [finite_measure_univ_eq_sum μ]; exact ENNReal.sum_lt_top.mpr fun x _ ↦ (hμ x).2⟩
      exact satisfiesProductRule_of_toKernel_isReversible hM_pos (fun x ↦ (hμ x).1) hrev
    · obtain ⟨μ, _, hμ, hrev⟩ :=
        exists_probMeasure_isReversible_of_satisfiesProductRule hM_pos hprod
      exact ⟨μ, hμ, hrev⟩

/-- Existence of a reversible probability measure for `M.toKernel` is equivalent to the product
rule on `M`. -/
theorem isReversible_toKernel_iff_satisfiesProductRule [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {M : Matrix.rowStochastic ℝ≥0 ι} (hM_pos : ∀ i j, 0 < M.val i j) :
    (∃ μ : Measure ι, IsProbabilityMeasure μ ∧ (Matrix.rowStochastic.toKernel M).IsReversible μ) ↔
      SatisfiesProductRule (fun i j ↦ (M.val i j : ℝ)) := by
  refine ⟨fun ⟨μ, hprob, hrev⟩ ↦ ?_, fun hprod ↦ ?_⟩
  · have hrev_M := (isReversible_toKernel_iff_isReversibleMeasure M μ).mp hrev
    rw [isReversibleMeasure_iff] at hrev_M
    have hsum : ∑ y : ι, μ {y} = 1 := by rw [← finite_measure_univ_eq_sum μ, measure_univ]
    have hex : ∃ y : ι, 0 < μ {y} := by
      by_contra hnone; push Not at hnone
      simp [fun y ↦ nonpos_iff_eq_zero.mp (hnone y)] at hsum
    obtain ⟨y, hy⟩ := hex
    have hy_pos : 0 < (μ {y}).toNNReal := ENNReal.toNNReal_pos hy.ne' (measure_ne_top μ {y})
    have hμ_pos : ∀ x : ι, 0 < μ {x} := fun x ↦ by
      have hrhs : 0 < (μ {y}).toNNReal * M.val y x := mul_pos hy_pos (hM_pos y x)
      rw [← hrev_M x y] at hrhs
      exact (ENNReal.toNNReal_pos_iff.mp (pos_of_mul_pos_left hrhs zero_le)).1
    exact satisfiesProductRule_of_toKernel_isReversible hM_pos hμ_pos hrev
  · obtain ⟨μ, hprob, _, hrev⟩ :=
      exists_probMeasure_isReversible_of_satisfiesProductRule hM_pos hprod
    exact ⟨μ, hprob, hrev⟩

/-- Five-way equivalence for a strictly positive finite stochastic matrix `P`: reversible
probability distribution, Kolmogorov's cycle criterion on `M.toKernel`, reversible probability
measure for `M.toKernel`, the product rule, and transitivity of odds. -/
theorem reversible_stochasticMatrix_tfae [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P) (hP_pos : ∀ i j, 0 < P i j) :
    List.TFAE [
      ∃ π : ι → ℝ, IsProbDist π ∧ (∀ i, 0 < π i) ∧ IsReversibleMeasure P π,
      ∃ M : Matrix.rowStochastic ℝ≥0 ι, (∀ i j, (M.val i j : ℝ) = P i j) ∧
        (Matrix.rowStochastic.toKernel M).SatisfiesKolmogorovCycle,
      ∃ M : Matrix.rowStochastic ℝ≥0 ι, (∀ i j, (M.val i j : ℝ) = P i j) ∧
        ∃ μ : Measure ι, IsProbabilityMeasure μ ∧ (Matrix.rowStochastic.toKernel M).IsReversible μ,
      SatisfiesProductRule P,
      SatisfiesOddsTransitivity P
    ] := by
  have hM_mem : (Matrix.of fun i j ↦ Real.toNNReal (P i j)) ∈ Matrix.rowStochastic ℝ≥0 ι := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun i ↦ NNReal.coe_injective ?_⟩
    simp_rw [NNReal.coe_sum, NNReal.coe_one, Matrix.of_apply,
      Real.coe_toNNReal _ (hP_pos i _).le]
    exact hP.row_sum i
  let M₀ : Matrix.rowStochastic ℝ≥0 ι := ⟨Matrix.of fun i j ↦ Real.toNNReal (P i j), hM_mem⟩
  have hM₀_eq : ∀ i j, (M₀.val i j : ℝ) = P i j :=
    fun i j ↦ Real.coe_toNNReal _ (hP_pos i j).le
  have hM₀_pos : ∀ i j, 0 < M₀.val i j :=
    fun i j ↦ NNReal.coe_pos.mp (by rw [hM₀_eq i j]; exact hP_pos i j)
  tfae_have 1 ↔ 4 := exists_isProbDist_isReversibleMeasure_iff_satisfiesProductRule hP_pos
  tfae_have 4 ↔ 5 := (satisfiesOddsTransitivity_iff_satisfiesProductRule hP_pos).symm
  tfae_have 2 ↔ 4 := ⟨
    fun ⟨M, hMeq, hK⟩ ↦ by
      have hM_pos : ∀ i j, 0 < M.val i j :=
        fun i j ↦ NNReal.coe_pos.mp (by rw [hMeq i j]; exact hP_pos i j)
      simpa [funext₂ hMeq] using
        (satisfiesKolmogorovCycle_toKernel_iff_satisfiesProductRule hM_pos).mp hK,
    fun hprod ↦ ⟨M₀, hM₀_eq, by
      rw [satisfiesKolmogorovCycle_toKernel_iff_satisfiesProductRule hM₀_pos]
      simpa [funext₂ hM₀_eq] using hprod⟩⟩
  tfae_have 3 ↔ 4 := ⟨
    fun ⟨M, hMeq, hrev⟩ ↦ by
      have hM_pos : ∀ i j, 0 < M.val i j :=
        fun i j ↦ NNReal.coe_pos.mp (by rw [hMeq i j]; exact hP_pos i j)
      simpa [funext₂ hMeq] using (isReversible_toKernel_iff_satisfiesProductRule hM_pos).mp hrev,
    fun hprod ↦ ⟨M₀, hM₀_eq, by
      rw [isReversible_toKernel_iff_satisfiesProductRule hM₀_pos]
      simpa [funext₂ hM₀_eq] using hprod⟩⟩
  tfae_finish

end ReciprocityAndReversibility

/-! ### §2.4 Wins as a sufficient statistic -/

section SufficientStatistic

/-- Binomial pairwise likelihood
`∏_{i < j} choose (c_{ij} + c_{ji}) c_{ij} * p_{ij}^{c_{ij}} * (1 - p_{ij})^{c_{ji}}`. -/
noncomputable def btPairwiseLikelihood {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    (p : Fin n → Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j),
    ((Nat.choose (C i j + C j i) (C i j) : ℝ) * p i j ^ C i j * (1 - p i j) ^ C j i)

/-- Definitional unfolding of `btPairwiseLikelihood`. -/
theorem btPairwiseLikelihood_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    (p : Fin n → Fin n → ℝ) :
    btPairwiseLikelihood C p =
      ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j),
        ((Nat.choose (C i j + C j i) (C i j) : ℝ) * p i j ^ C i j * (1 - p i j) ^ C j i) := by
  rfl

/-- Parameter-free binomial multiplicity factor
`∏_{i < j} choose (c_{ij} + c_{ji}) c_{ij}` in the pairwise table likelihood. -/
noncomputable def btPairwiseBinomFactor {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) : ℝ :=
  ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j),
    (Nat.choose (C i j + C j i) (C i j) : ℝ)

/-- Definitional unfolding of `btPairwiseBinomFactor`. -/
theorem btPairwiseBinomFactor_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    btPairwiseBinomFactor C =
      ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j),
        (Nat.choose (C i j + C j i) (C i j) : ℝ) := by
  rfl

/-- Strict positivity of the binomial multiplicity factor `btPairwiseBinomFactor C`. -/
theorem btPairwiseBinomFactor_pos {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    0 < btPairwiseBinomFactor C :=
  Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right (C i j) (C j i)))

/-- Parameter-dependent Fisher–Neyman pairwise likelihood kernel
`∏_{i < j} p_{ij}^{c_{ij}} * (1 - p_{ij})^{c_{ji}}`. -/
noncomputable def btPairwiseKernel {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    (p : Fin n → Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j),
    (p i j ^ C i j * (1 - p i j) ^ C j i)

/-- Definitional unfolding of `btPairwiseKernel`. -/
theorem btPairwiseKernel_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    (p : Fin n → Fin n → ℝ) :
    btPairwiseKernel C p =
      ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (· < j),
        (p i j ^ C i j * (1 - p i j) ^ C j i) := by
  rfl

/-- Strict positivity of `btPairwiseKernel C p` when `p i j ∈ (0, 1)`. -/
theorem btPairwiseKernel_pos {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Ioo 0 1) :
    0 < btPairwiseKernel C p :=
  Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦
    mul_pos (pow_pos (hp i j).1 _) (pow_pos (sub_pos.mpr (hp i j).2) _)

/-- Fisher–Neyman decomposition of `btPairwiseLikelihood C p` into the parameter-free factor
`btPairwiseBinomFactor C` times the parameter-dependent kernel `btPairwiseKernel C p`. -/
theorem btPairwiseLikelihood_eq_mul_kernel {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    (p : Fin n → Fin n → ℝ) :
    btPairwiseLikelihood C p = btPairwiseBinomFactor C * btPairwiseKernel C p := by
  rw [btPairwiseLikelihood_def, btPairwiseBinomFactor_def, btPairwiseKernel_def,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ mul_assoc _ _ _

/-- Dividing `btPairwiseLikelihood C p` by `btPairwiseBinomFactor C` recovers
`btPairwiseKernel C p`. -/
@[simp]
theorem btPairwiseLikelihood_div_binomFactor {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    (p : Fin n → Fin n → ℝ) :
    btPairwiseLikelihood C p / btPairwiseBinomFactor C = btPairwiseKernel C p := by
  rw [btPairwiseLikelihood_eq_mul_kernel, mul_div_cancel_left₀ _ (btPairwiseBinomFactor_pos C).ne']

/-- Pairwise log-likelihood up to an additive constant independent of `p`. -/
noncomputable def btPairwiseLogLikelihood {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
    (C i j * Real.log (p i j / (1 - p i j)) + matchMatrix C i j * Real.log (1 - p i j))

/-- Definitional unfolding of `btPairwiseLogLikelihood`. -/
theorem btPairwiseLogLikelihood_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → Fin n → ℝ) :
    btPairwiseLogLikelihood C p =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
        (C i j * Real.log (p i j / (1 - p i j)) + matchMatrix C i j * Real.log (1 - p i j)) := by
  rfl

/-- Logarithm of `btPairwiseKernel C p` equals `btPairwiseLogLikelihood (C.map Nat.cast) p`. -/
theorem log_btPairwiseKernel {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Ioo 0 1) :
    Real.log (btPairwiseKernel C p) = btPairwiseLogLikelihood (C.map Nat.cast) p := by
  have hterm_pos : ∀ i j, 0 < p i j ^ C i j * (1 - p i j) ^ C j i :=
    fun i j ↦ mul_pos (pow_pos (hp i j).1 _) (pow_pos (sub_pos.mpr (hp i j).2) _)
  rw [btPairwiseKernel_def, btPairwiseLogLikelihood_def,
    Real.log_prod fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hterm_pos i j).ne']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_prod fun i _ ↦ (hterm_pos i j).ne']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp1 : 0 < p i j := (hp i j).1
  have hsub1 : 0 < 1 - p i j := sub_pos.mpr (hp i j).2
  rw [Real.log_mul (pow_pos hp1 _).ne' (pow_pos hsub1 _).ne', Real.log_pow, Real.log_pow,
    Real.log_div hp1.ne' hsub1.ne', matchMatrix_apply, Matrix.map_apply, Matrix.map_apply]
  ring

/-- Logarithm of `btPairwiseLikelihood C p` decomposes into the binomial constant term plus
`btPairwiseLogLikelihood (C.map Nat.cast) p`. -/
theorem log_btPairwiseLikelihood {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Ioo 0 1) :
    Real.log (btPairwiseLikelihood C p) =
      (∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
        Real.log (Nat.choose (C i j + C j i) (C i j) : ℝ)) +
      btPairwiseLogLikelihood (C.map Nat.cast) p := by
  have hch : ∀ i j, (Nat.choose (C i j + C j i) (C i j) : ℝ) ≠ 0 :=
    fun i j ↦ (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))).ne'
  have hlog_bf : Real.log (btPairwiseBinomFactor C) =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
        Real.log (Nat.choose (C i j + C j i) (C i j) : ℝ) := by
    rw [btPairwiseBinomFactor_def,
      Real.log_prod fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hch i j]
    exact Finset.sum_congr rfl fun j _ ↦ Real.log_prod fun i _ ↦ hch i j
  rw [btPairwiseLikelihood_eq_mul_kernel,
    Real.log_mul (btPairwiseBinomFactor_pos C).ne' (btPairwiseKernel_pos C hp).ne',
    hlog_bf, log_btPairwiseKernel C hp]

/-- Ordered sum representation of `btPairwiseLogLikelihood` when `p i j + p j i = 1`. -/
theorem btPairwiseLogLikelihood_eq_ordered {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Ioo 0 1)
    (hp_sum : ∀ i j, p i j + p j i = 1) :
    btPairwiseLogLikelihood C p =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
        (C i j * Real.log (p i j) + C j i * Real.log (p j i)) := by
  rw [btPairwiseLogLikelihood_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : 1 - p i j = p j i := by linarith [hp_sum i j]
  rw [hsub, matchMatrix_apply, Real.log_div (hp i j).1.ne' (hp j i).1.ne']; ring

/-- Full double-sum representation of `btPairwiseLogLikelihood` via `sum_fin_lt_add_swap`. -/
theorem btPairwiseLogLikelihood_eq_sum {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Ioo 0 1)
    (hp_sum : ∀ i j, p i j + p j i = 1) :
    btPairwiseLogLikelihood C p =
      (∑ i : Fin n, ∑ j : Fin n, C i j * Real.log (p i j)) -
        ∑ i : Fin n, C i i * Real.log (p i i) :=
  (btPairwiseLogLikelihood_eq_ordered C hp hp_sum).trans
    (sum_fin_lt_add_swap fun i j ↦ C i j * Real.log (p i j))

/-- For any zero-diagonal matrix `C` and positive Bradley–Terry strengths `π`, the pairwise
log-likelihood `btPairwiseLogLikelihood C (btProb π)` depends on `C` solely through `rowWins C`
and `matchMatrix C`. -/
theorem btPairwiseLogLikelihood_btProb_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, C i i = 0) {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) :
    btPairwiseLogLikelihood C (btProb π) =
      (∑ i : Fin n, rowWins C i * Real.log (π i)) -
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, matchMatrix C i j * Real.log (π i + π j) := by
  have hp : ∀ i j, btProb π i j ∈ Set.Ioo 0 1 := fun i j ↦ btProb_mem_Ioo (hπ i) (hπ j)
  have hp_sum : ∀ i j, btProb π i j + btProb π j i = 1 :=
    fun i j ↦ btProb_add_swap (add_pos (hπ i) (hπ j)).ne'
  rw [btPairwiseLogLikelihood_eq_sum C hp hp_sum]
  have hdiag_sum : (∑ i : Fin n, C i i * Real.log (btProb π i i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hdiag i, zero_mul]
  rw [hdiag_sum, sub_zero]
  have hexpand :
      (∑ i : Fin n, ∑ j : Fin n, C i j * Real.log (btProb π i j)) =
        (∑ i : Fin n, rowWins C i * Real.log (π i)) -
          ∑ i : Fin n, ∑ j : Fin n, C i j * Real.log (π i + π j) := by
    have hstep : ∀ i j : Fin n,
        C i j * Real.log (btProb π i j) =
          C i j * Real.log (π i) - C i j * Real.log (π i + π j) := fun i j ↦ by
      rw [btProb_def, Real.log_div (hπ i).ne' (add_pos (hπ i) (hπ j)).ne', mul_sub]
    simp_rw [hstep, Finset.sum_sub_distrib, rowWins_def, Finset.sum_mul]
  have hsymm :
      (∑ i : Fin n, ∑ j : Fin n, C i j * Real.log (π i + π j)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, matchMatrix C i j * Real.log (π i + π j) := by
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, C j i * Real.log (π i + π j)) =
          ∑ i : Fin n, ∑ j : Fin n, C i j * Real.log (π i + π j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [add_comm (π j)]
    have hmatch :
        (∑ i : Fin n, ∑ j : Fin n, matchMatrix C i j * Real.log (π i + π j)) =
          (∑ i : Fin n, ∑ j : Fin n, C i j * Real.log (π i + π j)) +
            ∑ i : Fin n, ∑ j : Fin n, C j i * Real.log (π i + π j) := by
      simp_rw [matchMatrix_apply, add_mul, Finset.sum_add_distrib]
    linarith
  rw [hexpand, hsymm]

/-- Any two zero-diagonal matrices with identical `matchMatrix` and `rowWins` have identical
Bradley–Terry pairwise log-likelihood `btPairwiseLogLikelihood`. -/
theorem btPairwiseLogLikelihood_btProb_congr {n : ℕ} {C C' : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i, C i i = 0) (hC' : ∀ i, C' i i = 0)
    (hM : matchMatrix C = matchMatrix C') (hw : rowWins C = rowWins C')
    {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) :
    btPairwiseLogLikelihood C (btProb π) = btPairwiseLogLikelihood C' (btProb π) := by
  rw [btPairwiseLogLikelihood_btProb_eq hC hπ, btPairwiseLogLikelihood_btProb_eq hC' hπ, hM, hw]

/-- Any two zero-diagonal `ℕ`-valued competition matrices sharing `matchMatrix` and `rowWins`
have identical Fisher–Neyman likelihood kernel `btPairwiseKernel _ (btProb π)`. -/
theorem btPairwiseKernel_btProb_congr {n : ℕ} {C C' : Matrix (Fin n) (Fin n) ℕ}
    (hC : ∀ i, C i i = 0) (hC' : ∀ i, C' i i = 0)
    (hM : matchMatrix (C.map Nat.cast) = matchMatrix (C'.map Nat.cast))
    (hw : rowWins (C.map Nat.cast) = rowWins (C'.map Nat.cast))
    {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) :
    btPairwiseKernel C (btProb π) = btPairwiseKernel C' (btProb π) := by
  have hp : ∀ i j, btProb π i j ∈ Set.Ioo 0 1 := fun i j ↦ btProb_mem_Ioo (hπ i) (hπ j)
  have hlog : Real.log (btPairwiseKernel C (btProb π)) =
      Real.log (btPairwiseKernel C' (btProb π)) := by
    rw [log_btPairwiseKernel C hp, log_btPairwiseKernel C' hp]
    exact btPairwiseLogLikelihood_btProb_congr
      (fun i ↦ by simp [hC i]) (fun i ↦ by simp [hC' i]) hM hw hπ
  exact Real.log_injOn_pos (btPairwiseKernel_pos C hp) (btPairwiseKernel_pos C' hp) hlog

/-- Fisher–Neyman factorization of the binomial pairwise likelihood `btPairwiseLikelihood` under
`btProb π` into `btPairwiseBinomFactor C` times an explicit function of `(matchMatrix, rowWins)`. -/
theorem btPairwiseLikelihood_btProb_fisherNeyman {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) :
    ∃ g : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ,
      ∀ C : Matrix (Fin n) (Fin n) ℕ, (∀ i, C i i = 0) →
        btPairwiseLikelihood C (btProb π) =
          btPairwiseBinomFactor C *
            g (matchMatrix (C.map Nat.cast)) (rowWins (C.map Nat.cast)) := by
  refine ⟨fun M w ↦ Real.exp ((∑ i : Fin n, w i * Real.log (π i)) -
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, M i j * Real.log (π i + π j)), fun C hC ↦ ?_⟩
  dsimp only
  have hp : ∀ i j, btProb π i j ∈ Set.Ioo 0 1 := fun i j ↦ btProb_mem_Ioo (hπ i) (hπ j)
  rw [btPairwiseLikelihood_eq_mul_kernel, ← btPairwiseLogLikelihood_btProb_eq
    (C := C.map Nat.cast) (fun i ↦ by simp [hC i]) hπ, ← log_btPairwiseKernel C hp,
    Real.exp_log (btPairwiseKernel_pos C hp)]

/-- The Bühlmann–Huber 3-cycle swap matrix reversing one win along `(k, l), (l, m), (m, k)` into
`(l, k), (m, l), (k, m)` while preserving match counts and row win totals. -/
noncomputable def cycleSwapMatrix {ι : Type*} [DecidableEq ι]
    (C : Matrix ι ι ℝ) (k l m : ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    C i j - (if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = m then 1 else 0) -
      (if i = m ∧ j = k then 1 else 0) + (if i = l ∧ j = k then 1 else 0) +
      (if i = m ∧ j = l then 1 else 0) + (if i = k ∧ j = m then 1 else 0)

/-- Definitional equality for `cycleSwapMatrix`. -/
theorem cycleSwapMatrix_def {ι : Type*} [DecidableEq ι] (C : Matrix ι ι ℝ) (k l m : ι) :
    cycleSwapMatrix C k l m =
      Matrix.of fun i j ↦
        C i j - (if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = m then 1 else 0) -
          (if i = m ∧ j = k then 1 else 0) + (if i = l ∧ j = k then 1 else 0) +
          (if i = m ∧ j = l then 1 else 0) + (if i = k ∧ j = m then 1 else 0) := by rfl

@[simp, grind =]
theorem cycleSwapMatrix_apply {ι : Type*} [DecidableEq ι]
    (C : Matrix ι ι ℝ) (k l m i j : ι) :
    cycleSwapMatrix C k l m i j =
      C i j - (if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = m then 1 else 0) -
        (if i = m ∧ j = k then 1 else 0) + (if i = l ∧ j = k then 1 else 0) +
        (if i = m ∧ j = l then 1 else 0) + (if i = k ∧ j = m then 1 else 0) := by rfl

/-- For pairwise distinct `k, l, m` and `1 ≤ C k l, C l m, C m k`, `cycleSwapMatrix C k l m`
remains a competition matrix. -/
theorem isCompetitionMatrix_cycleSwapMatrix {ι : Type*} [DecidableEq ι]
    {C : Matrix ι ι ℝ} {k l m : ι} (hC : IsCompetitionMatrix C)
    (hkl : k ≠ l) (hlm : l ≠ m) (hmk : m ≠ k)
    (h1 : 1 ≤ C k l) (h2 : 1 ≤ C l m) (h3 : 1 ≤ C m k) :
    IsCompetitionMatrix (cycleSwapMatrix C k l m) := by
  rw [isCompetitionMatrix_iff]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [cycleSwapMatrix_apply]
    have hsub : (if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = m then 1 else 0) +
          (if i = m ∧ j = k then 1 else 0) ≤ C i j := by
      by_cases h_kl : i = k ∧ j = l
      · rcases h_kl with ⟨rfl, rfl⟩; simp [hkl, hmk.symm, h1]
      · by_cases h_lm : i = l ∧ j = m
        · rcases h_lm with ⟨rfl, rfl⟩; simp [hkl.symm, hlm, h2]
        · by_cases h_mk : i = m ∧ j = k
          · rcases h_mk with ⟨rfl, rfl⟩; simp [hmk, hlm.symm, h3]
          · simp [h_kl, h_lm, h_mk, hC.nonneg i j]
    have hp1 : (0 : ℝ) ≤ if i = l ∧ j = k then 1 else 0 := by split_ifs <;> norm_num
    have hp2 : (0 : ℝ) ≤ if i = m ∧ j = l then 1 else 0 := by split_ifs <;> norm_num
    have hp3 : (0 : ℝ) ≤ if i = k ∧ j = m then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · rw [cycleSwapMatrix_apply]
    have hneq : ∀ {a b : ι}, a ≠ b → ¬(i = a ∧ i = b) := fun hab ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
    simp [hneq hkl, hneq hlm, hneq hmk, hneq hkl.symm, hneq hlm.symm, hneq hmk.symm, hC.diag_zero i]

/-- `cycleSwapMatrix` preserves the symmetric match-count matrix `matchMatrix C`. -/
@[simp]
theorem matchMatrix_cycleSwapMatrix {ι : Type*} [DecidableEq ι]
    (C : Matrix ι ι ℝ) (k l m : ι) :
    matchMatrix (cycleSwapMatrix C k l m) = matchMatrix C := by
  ext i j; simp only [matchMatrix_apply, cycleSwapMatrix_apply]
  have h1 : (j = k ∧ i = l) ↔ (i = l ∧ j = k) := and_comm
  have h2 : (j = l ∧ i = m) ↔ (i = m ∧ j = l) := and_comm
  have h3 : (j = m ∧ i = k) ↔ (i = k ∧ j = m) := and_comm
  have h4 : (j = l ∧ i = k) ↔ (i = k ∧ j = l) := and_comm
  have h5 : (j = m ∧ i = l) ↔ (i = l ∧ j = m) := and_comm
  have h6 : (j = k ∧ i = m) ↔ (i = m ∧ j = k) := and_comm
  simp only [h1, h2, h3, h4, h5, h6]; ring

/-- `cycleSwapMatrix` preserves every competitor's row win total `rowWins C`. -/
@[simp]
theorem rowWins_cycleSwapMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (k l m : ι) :
    rowWins (cycleSwapMatrix C k l m) = rowWins C := by
  ext i
  have hsum : ∀ a b : ι,
      (∑ j : ι, if i = a ∧ j = b then (1 : ℝ) else 0) = if i = a then 1 else 0 :=
    fun a b ↦ by by_cases ha : i = a <;> simp [ha]
  simp only [rowWins_def, cycleSwapMatrix_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hsum]
  ring

/-- The log-likelihood change under a 3-cycle swap `(k, l, m)` equals the cyclic sum of
log-odds `log (p k l / p l k) + log (p l m / p m l) + log (p m k / p k m)`. -/
theorem btPairwiseLogLikelihood_sub_cycleSwapMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Ioo 0 1)
    (hp_sum : ∀ i j, p i j + p j i = 1) {k l m : Fin n}
    (hkl : k ≠ l) (hlm : l ≠ m) (hmk : m ≠ k) :
    btPairwiseLogLikelihood C p - btPairwiseLogLikelihood (cycleSwapMatrix C k l m) p =
      Real.log (p k l / p l k) + Real.log (p l m / p m l) + Real.log (p m k / p k m) := by
  rw [btPairwiseLogLikelihood_eq_sum C hp hp_sum,
    btPairwiseLogLikelihood_eq_sum (cycleSwapMatrix C k l m) hp hp_sum]
  have hdiag : ∀ i : Fin n, cycleSwapMatrix C k l m i i = C i i := fun i ↦ by
    have hneq : ∀ {a b : Fin n}, a ≠ b → ¬(i = a ∧ i = b) :=
      fun hab ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
    rw [cycleSwapMatrix_apply]
    simp [hneq hkl, hneq hlm, hneq hmk, hneq hkl.symm, hneq hlm.symm, hneq hmk.symm]
  simp_rw [hdiag]
  have hpt : ∀ a b : Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        (if i = a ∧ j = b then (1 : ℝ) else 0) * Real.log (p i j)) = Real.log (p a b) := by
    intro a b
    rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [hia]) (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb]) (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp
  have hdiff_sum :
      (∑ i : Fin n, ∑ j : Fin n, C i j * Real.log (p i j)) -
          (∑ i : Fin n, ∑ j : Fin n, cycleSwapMatrix C k l m i j * Real.log (p i j)) =
        Real.log (p k l) + Real.log (p l m) + Real.log (p m k) -
          Real.log (p l k) - Real.log (p m l) - Real.log (p k m) := by
    rw [← Finset.sum_sub_distrib]
    have hsub_inner :
        (∑ i : Fin n, ((∑ j : Fin n, C i j * Real.log (p i j)) -
            ∑ j : Fin n, cycleSwapMatrix C k l m i j * Real.log (p i j))) =
          ∑ i : Fin n, ∑ j : Fin n,
            ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = m then 1 else 0) +
              (if i = m ∧ j = k then 1 else 0) - (if i = l ∧ j = k then 1 else 0) -
              (if i = m ∧ j = l then 1 else 0) - (if i = k ∧ j = m then 1 else 0)) *
              Real.log (p i j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cycleSwapMatrix_apply]; ring
    rw [hsub_inner]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hpt]
  rw [Real.log_div (hp k l).1.ne' (hp l k).1.ne', Real.log_div (hp l m).1.ne' (hp m l).1.ne',
    Real.log_div (hp m k).1.ne' (hp k m).1.ne']
  linarith

private noncomputable def cycleMatrix {n : ℕ} (k l m : Fin n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if (i = k ∧ j = l) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = k) then 1 else 0

private lemma cycleMatrix_diag_zero {n : ℕ} {k l m : Fin n}
    (hkl : k ≠ l) (hlm : l ≠ m) (hmk : m ≠ k) (i : Fin n) :
    cycleMatrix k l m i i = 0 := by
  have h0 : ¬((i = k ∧ i = l) ∨ (i = l ∧ i = m) ∨ (i = m ∧ i = k)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hkl rfl
    · exact hlm rfl
    · exact hmk rfl
  simp [cycleMatrix, h0]

private lemma cycleMatrix_swap_eq {n : ℕ} {k l m : Fin n}
    (hkl : k ≠ l) (hlm : l ≠ m) (hmk : m ≠ k) :
    cycleSwapMatrix ((cycleMatrix k l m).map (Nat.cast : ℕ → ℝ)) k l m =
      (cycleMatrix l k m).map (Nat.cast : ℕ → ℝ) := by
  ext i j
  rw [cycleSwapMatrix_apply, Matrix.map_apply, Matrix.map_apply]
  dsimp only [cycleMatrix, Matrix.of_apply]
  have hcast : ∀ p : Prop, [Decidable p] →
      ((if p then (1 : ℕ) else 0 : ℕ) : ℝ) = if p then 1 else 0 := by
    intro p _; split_ifs <;> simp
  rw [hcast, hcast]
  have h1 : (if (i = k ∧ j = l) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = k) then (1 : ℝ) else 0) -
      (if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = m then 1 else 0) -
      (if i = m ∧ j = k then 1 else 0) = 0 := by
    by_cases h_kl : i = k ∧ j = l
    · rcases h_kl with ⟨rfl, rfl⟩; simp [hkl, hmk.symm]
    · by_cases h_lm : i = l ∧ j = m
      · rcases h_lm with ⟨rfl, rfl⟩; simp [hkl.symm, hlm]
      · by_cases h_mk : i = m ∧ j = k
        · rcases h_mk with ⟨rfl, rfl⟩; simp [hmk, hlm.symm]
        · simp [h_kl, h_lm, h_mk]
  have h2 : (if i = l ∧ j = k then (1 : ℝ) else 0) + (if i = m ∧ j = l then 1 else 0) +
      (if i = k ∧ j = m then 1 else 0) =
      if (i = l ∧ j = k) ∨ (i = k ∧ j = m) ∨ (i = m ∧ j = l) then 1 else 0 := by
    by_cases h_lk : i = l ∧ j = k
    · rcases h_lk with ⟨rfl, rfl⟩; simp [hkl.symm, hlm]
    · by_cases h_km : i = k ∧ j = m
      · rcases h_km with ⟨rfl, rfl⟩; simp [hkl, hmk.symm]
      · by_cases h_ml : i = m ∧ j = l
        · rcases h_ml with ⟨rfl, rfl⟩; simp [hlm.symm, hmk]
        · simp [h_lk, h_km, h_ml]
  linarith

private lemma prodRule_triple_of_log_eq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Ioo 0 1)
    (hp_sum : ∀ i j, p i j + p j i = 1) {k l m : Fin n}
    (hkl : k ≠ l) (hlm : l ≠ m) (hmk : m ≠ k)
    (heq : btPairwiseLogLikelihood C p = btPairwiseLogLikelihood (cycleSwapMatrix C k l m) p) :
    p k l * p l m * p m k = p k m * p m l * p l k := by
  have hsub := btPairwiseLogLikelihood_sub_cycleSwapMatrix C hp hp_sum hkl hlm hmk
  have hlog0 : Real.log (p k l / p l k) + Real.log (p l m / p m l) +
      Real.log (p m k / p k m) = 0 := by linarith
  have hpos1 : 0 < p k l / p l k := div_pos (hp k l).1 (hp l k).1
  have hpos2 : 0 < p l m / p m l := div_pos (hp l m).1 (hp m l).1
  have hpos3 : 0 < p m k / p k m := div_pos (hp m k).1 (hp k m).1
  rw [← Real.log_mul hpos1.ne' hpos2.ne',
    ← Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne'] at hlog0
  have hexp := congrArg Real.exp hlog0
  rw [Real.exp_log (mul_pos (mul_pos hpos1 hpos2) hpos3), Real.exp_zero] at hexp
  have hlk : p l k ≠ 0 := (hp l k).1.ne'
  have hml : p m l ≠ 0 := (hp m l).1.ne'
  have hkm : p k m ≠ 0 := (hp k m).1.ne'
  field_simp at hexp; linarith

/-- Sufficiency of row wins (together with match counts) for the pairwise log-likelihood implies
the product rule. -/
theorem satisfiesProductRule_of_wins_sufficient {n : ℕ} {p : Fin n → Fin n → ℝ}
    (hp : ∀ i j, p i j ∈ Set.Ioo 0 1) (hp_sum : ∀ i j, p i j + p j i = 1)
    (hsuff : ∀ C C' : Matrix (Fin n) (Fin n) ℝ,
      IsCompetitionMatrix C → IsCompetitionMatrix C' →
      (∀ i j, ∃ c : ℕ, C i j = c) → (∀ i j, ∃ c : ℕ, C' i j = c) →
      matchMatrix C = matchMatrix C' → rowWins C = rowWins C' →
      btPairwiseLogLikelihood C p = btPairwiseLogLikelihood C' p) :
    SatisfiesProductRule p := by
  intro k l m
  by_cases hkl : k = l; · subst hkl; ring
  by_cases hlm : l = m; · subst hlm; ring
  by_cases hmk : m = k; · subst hmk; ring
  let C : Matrix (Fin n) (Fin n) ℝ := (cycleMatrix k l m).map Nat.cast
  have hC_comp : IsCompetitionMatrix C := (isCompetitionMatrix_iff C).mpr
    ⟨fun i j ↦ Nat.cast_nonneg _, fun i ↦ by
      simp [C, cycleMatrix_diag_zero hkl hlm hmk i]⟩
  have hC'_comp := isCompetitionMatrix_cycleSwapMatrix hC_comp hkl hlm hmk
    (by simp [C, cycleMatrix]) (by simp [C, cycleMatrix]) (by simp [C, cycleMatrix])
  have hC'_nat : ∀ i j, ∃ c : ℕ, cycleSwapMatrix C k l m i j = c := fun i j ↦ by
    rw [cycleMatrix_swap_eq hkl hlm hmk]; exact ⟨cycleMatrix l k m i j, rfl⟩
  exact prodRule_triple_of_log_eq C hp hp_sum hkl hlm hmk
    (hsuff C (cycleSwapMatrix C k l m) hC_comp hC'_comp (fun i j ↦ ⟨cycleMatrix k l m i j, rfl⟩)
      hC'_nat (matchMatrix_cycleSwapMatrix C k l m).symm (rowWins_cycleSwapMatrix C k l m).symm)

/-- Bühlmann–Huber theorem: if row wins (together with match counts) are a sufficient statistic
for the pairwise log-likelihood across nonnegative integer competition matrices, then `p` is a
Bradley–Terry model `btProb π`. -/
theorem exists_btProb_of_wins_sufficient {n : ℕ} (hn : 0 < n) {p : Fin n → Fin n → ℝ}
    (hp : ∀ i j, p i j ∈ Set.Ioo 0 1) (hp_sum : ∀ i j, p i j + p j i = 1)
    (hsuff : ∀ C C' : Matrix (Fin n) (Fin n) ℝ,
      IsCompetitionMatrix C → IsCompetitionMatrix C' →
      (∀ i j, ∃ c : ℕ, C i j = c) → (∀ i j, ∃ c : ℕ, C' i j = c) →
      matchMatrix C = matchMatrix C' → rowWins C = rowWins C' →
      btPairwiseLogLikelihood C p = btPairwiseLogLikelihood C' p) :
    ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, p i j = btProb π i j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact exists_btProb_of_satisfiesProductRule (fun i j ↦ (hp i j).1) hp_sum
    (satisfiesProductRule_of_wins_sufficient hp hp_sum hsuff)

/-- Full Bühlmann–Huber characterization: `btPairwiseLogLikelihood` depends on integer competition
matrices solely through `(matchMatrix, rowWins)` if and only if `p = btProb π` for positive `π`. -/
theorem wins_sufficient_iff_exists_btProb {n : ℕ} (hn : 0 < n) {p : Fin n → Fin n → ℝ}
    (hp : ∀ i j, p i j ∈ Set.Ioo 0 1) (hp_sum : ∀ i j, p i j + p j i = 1) :
    (∀ C C' : Matrix (Fin n) (Fin n) ℝ,
      IsCompetitionMatrix C → IsCompetitionMatrix C' →
      (∀ i j, ∃ c : ℕ, C i j = c) → (∀ i j, ∃ c : ℕ, C' i j = c) →
      matchMatrix C = matchMatrix C' → rowWins C = rowWins C' →
      btPairwiseLogLikelihood C p = btPairwiseLogLikelihood C' p) ↔
      ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, p i j = btProb π i j := by
  refine ⟨exists_btProb_of_wins_sufficient hn hp hp_sum, ?_⟩
  rintro ⟨π, hπ, hp_eq⟩ C C' hC hC' _ _ hM hw
  have hp_fun : p = btProb π := funext fun i ↦ funext fun j ↦ hp_eq i j
  rw [hp_fun]
  exact btPairwiseLogLikelihood_btProb_congr hC.diag_zero hC'.diag_zero hM hw hπ

/-- Fisher–Neyman likelihood formulation of the Bühlmann–Huber theorem: if the parameter-dependent
likelihood factor `btPairwiseLikelihood C p / btPairwiseBinomFactor C` agrees for all zero-diagonal
`ℕ`-valued competition matrices sharing `matchMatrix` and `rowWins`, then `p` is a Bradley–Terry
model `btProb π`. -/
theorem exists_btProb_of_likelihood_wins_sufficient {n : ℕ} (hn : 0 < n) {p : Fin n → Fin n → ℝ}
    (hp : ∀ i j, p i j ∈ Set.Ioo 0 1) (hp_sum : ∀ i j, p i j + p j i = 1)
    (hsuff : ∀ C C' : Matrix (Fin n) (Fin n) ℕ,
      (∀ i, C i i = 0) → (∀ i, C' i i = 0) →
      matchMatrix (C.map Nat.cast) = matchMatrix (C'.map Nat.cast) →
      rowWins (C.map Nat.cast) = rowWins (C'.map Nat.cast) →
      btPairwiseLikelihood C p / btPairwiseBinomFactor C =
        btPairwiseLikelihood C' p / btPairwiseBinomFactor C') :
    ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, p i j = btProb π i j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine exists_btProb_of_satisfiesProductRule (fun i j ↦ (hp i j).1) hp_sum fun k l m ↦ ?_
  by_cases hkl : k = l; · subst hkl; ring
  by_cases hlm : l = m; · subst hlm; ring
  by_cases hmk : m = k; · subst hmk; ring
  have hker := hsuff (cycleMatrix k l m) (cycleMatrix l k m)
    (cycleMatrix_diag_zero hkl hlm hmk)
    (cycleMatrix_diag_zero (Ne.symm hkl) (Ne.symm hmk) (Ne.symm hlm))
    (by rw [← cycleMatrix_swap_eq hkl hlm hmk, matchMatrix_cycleSwapMatrix])
    (by rw [← cycleMatrix_swap_eq hkl hlm hmk, rowWins_cycleSwapMatrix])
  rw [btPairwiseLikelihood_div_binomFactor, btPairwiseLikelihood_div_binomFactor] at hker
  have hlik := congrArg Real.log hker
  rw [log_btPairwiseKernel _ hp, log_btPairwiseKernel _ hp,
    ← cycleMatrix_swap_eq hkl hlm hmk] at hlik
  exact prodRule_triple_of_log_eq _ hp hp_sum hkl hlm hmk hlik

/-- Full Fisher–Neyman likelihood characterization: the parameter-dependent factor
`btPairwiseLikelihood C p / btPairwiseBinomFactor C` depends on zero-diagonal `ℕ`-valued
competition matrices solely through `(matchMatrix, rowWins)` iff `p = btProb π` for positive `π`. -/
theorem likelihood_wins_sufficient_iff_exists_btProb {n : ℕ} (hn : 0 < n) {p : Fin n → Fin n → ℝ}
    (hp : ∀ i j, p i j ∈ Set.Ioo 0 1) (hp_sum : ∀ i j, p i j + p j i = 1) :
    (∀ C C' : Matrix (Fin n) (Fin n) ℕ,
      (∀ i, C i i = 0) → (∀ i, C' i i = 0) →
      matchMatrix (C.map Nat.cast) = matchMatrix (C'.map Nat.cast) →
      rowWins (C.map Nat.cast) = rowWins (C'.map Nat.cast) →
      btPairwiseLikelihood C p / btPairwiseBinomFactor C =
        btPairwiseLikelihood C' p / btPairwiseBinomFactor C') ↔
      ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, p i j = btProb π i j := by
  refine ⟨exists_btProb_of_likelihood_wins_sufficient hn hp hp_sum, ?_⟩
  rintro ⟨π, hπ, hp_eq⟩ C C' hC hC' hM hw
  have hp_fun : p = btProb π := funext fun i ↦ funext fun j ↦ hp_eq i j
  rw [hp_fun, btPairwiseLikelihood_div_binomFactor, btPairwiseLikelihood_div_binomFactor]
  exact btPairwiseKernel_btProb_congr hC hC' hM hw hπ

/-- Three-team double-cycle competition matrix (`c_{01} = c_{12} = c_{20} = 2`, zero elsewhere). -/
def binomCycleCounterexample : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2 else 0

/-- Three-team balanced competition matrix (`c_{ij} = 1` for `i ≠ j`, zero on diagonal), obtained
by applying `cycleSwapMatrix` to `binomCycleCounterexample`. -/
def binomBalancedCounterexample : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

/-- **Section 2.4 Fisher–Neyman base-factor witness (`Bradley-Terry.tex:185–192`)**:
`binomBalancedCounterexample` is the 3-cycle swap of `binomCycleCounterexample`, sharing zero
diagonals, `matchMatrix`, `rowWins`, and equal Fisher–Neyman kernel `btPairwiseKernel _ (btProb π)`,
whereas the full binomial table likelihood `btPairwiseLikelihood` differs by a factor of `8` due to
the parameter-free multiplicity `btPairwiseBinomFactor` (`1` vs `2^3 = 8`). -/
theorem btPairwiseLikelihood_cycleSwap_ne_counterexample {π : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i) :
    (∀ i, binomCycleCounterexample i i = 0) ∧
      (∀ i, binomBalancedCounterexample i i = 0) ∧
      cycleSwapMatrix (binomCycleCounterexample.map (Nat.cast : ℕ → ℝ)) 0 1 2 =
        binomBalancedCounterexample.map (Nat.cast : ℕ → ℝ) ∧
      matchMatrix (binomCycleCounterexample.map (Nat.cast : ℕ → ℝ)) =
        matchMatrix (binomBalancedCounterexample.map (Nat.cast : ℕ → ℝ)) ∧
      rowWins (binomCycleCounterexample.map (Nat.cast : ℕ → ℝ)) =
        rowWins (binomBalancedCounterexample.map (Nat.cast : ℕ → ℝ)) ∧
      btPairwiseKernel binomCycleCounterexample (btProb π) =
        btPairwiseKernel binomBalancedCounterexample (btProb π) ∧
      btPairwiseLikelihood binomBalancedCounterexample (btProb π) =
        8 * btPairwiseLikelihood binomCycleCounterexample (btProb π) ∧
      btPairwiseLikelihood binomCycleCounterexample (btProb π) ≠
        btPairwiseLikelihood binomBalancedCounterexample (btProb π) := by
  have hd1 : ∀ i : Fin 3, binomCycleCounterexample i i = 0 := fun i ↦ by
    fin_cases i <;> decide
  have hd2 : ∀ i : Fin 3, binomBalancedCounterexample i i = 0 := fun i ↦ by
    fin_cases i <;> decide
  have hswap : cycleSwapMatrix (binomCycleCounterexample.map (Nat.cast : ℕ → ℝ)) 0 1 2 =
      binomBalancedCounterexample.map (Nat.cast : ℕ → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [binomCycleCounterexample, binomBalancedCounterexample, cycleSwapMatrix_apply] <;>
      norm_num
  have hM : matchMatrix (binomCycleCounterexample.map (Nat.cast : ℕ → ℝ)) =
      matchMatrix (binomBalancedCounterexample.map (Nat.cast : ℕ → ℝ)) := by
    rw [← hswap, matchMatrix_cycleSwapMatrix]
  have hw : rowWins (binomCycleCounterexample.map (Nat.cast : ℕ → ℝ)) =
      rowWins (binomBalancedCounterexample.map (Nat.cast : ℕ → ℝ)) := by
    rw [← hswap, rowWins_cycleSwapMatrix]
  have hker : btPairwiseKernel binomCycleCounterexample (btProb π) =
      btPairwiseKernel binomBalancedCounterexample (btProb π) :=
    btPairwiseKernel_btProb_congr hd1 hd2 hM hw hπ
  have hbf1 : btPairwiseBinomFactor binomCycleCounterexample = 1 := by
    rw [btPairwiseBinomFactor_def, Fin.prod_univ_three]
    have h0 : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by decide
    have h1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    have h2 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
    rw [h0, h1, h2]
    simp [binomCycleCounterexample]
  have hbf2 : btPairwiseBinomFactor binomBalancedCounterexample = 8 := by
    rw [btPairwiseBinomFactor_def, Fin.prod_univ_three]
    have h0 : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by decide
    have h1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    have h2 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
    rw [h0, h1, h2]
    simp [binomBalancedCounterexample]
    norm_num
  have hp : ∀ i j, btProb π i j ∈ Set.Ioo 0 1 := fun i j ↦ btProb_mem_Ioo (hπ i) (hπ j)
  have hpos : 0 < btPairwiseKernel binomCycleCounterexample (btProb π) :=
    btPairwiseKernel_pos binomCycleCounterexample hp
  have hmul : btPairwiseLikelihood binomBalancedCounterexample (btProb π) =
      8 * btPairwiseLikelihood binomCycleCounterexample (btProb π) := by
    rw [btPairwiseLikelihood_eq_mul_kernel, btPairwiseLikelihood_eq_mul_kernel, hbf1, hbf2, ← hker]
    ring
  have hpos1 : 0 < btPairwiseLikelihood binomCycleCounterexample (btProb π) := by
    rw [btPairwiseLikelihood_eq_mul_kernel, hbf1, one_mul]
    exact hpos
  refine ⟨hd1, hd2, hswap, hM, hw, hker, hmul, ?_⟩
  linarith

end SufficientStatistic

end Papers.arxiv_2312_13619
