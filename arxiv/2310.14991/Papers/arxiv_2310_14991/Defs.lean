module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cembrano, Svenja M. Griesbach,
   Maximilian J. Stahlberg, "Deterministic Impartial Selection with Weights", arXiv:2310.14991,
   https://arxiv.org/abs/2310.14991, DOI: https://doi.org/10.1145/3677177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Deterministic Impartial Selection and Assignment with Weights

This module formalizes the foundational definitions from Sections 2 and 5 of
*Deterministic Impartial Selection with Weights* (Cembrano, Griesbach, and Stahlberg,
`arXiv:2310.14991`), including weight matrices `WeightMatrix n` (`\mathcal{A}_n`),
restricted and total scores `scoreRestricted` and `score` (`\sigma_R`, `\sigma`),
optimal selection scores `optScore`, deterministic `(n, k)`-selection mechanisms
`SelectionMechanism n k`, feasible assignments `FeasibleAssignment n m k` (`\mathcal{X}_k`),
optimal assignment scores `optAssignScore`, and deterministic `(n, m, k)`-assignment mechanisms
`AssignmentMechanism n m k`, together with impartiality, `\alpha`-optimality, and the subset
averaging lemma used in mechanism extensions.

## Main definitions

- `WeightMatrix`: non-negative `n × n` real matrices with zero diagonal (`\mathcal{A}_n`).
- `AgreesExcept`: agreement of two weight matrices outside row `i` (`A_{-i} = A'_{-i}`).
- `scoreRestricted`, `score`, `agentScoreRestricted`, `agentScore`: score functionals.
- `optScore`, `optSet`: maximum score and an attaining subset of size `k`.
- `SelectionMechanism`, `SelectionMechanism.IsImpartial`, `SelectionMechanism.IsAlphaOptimal`.
- `FeasibleAssignment`, `assignScore`, `optAssignScore`, `optAssign`.
- `AssignmentMechanism`, `AssignmentMechanism.IsImpartial`, `AssignmentMechanism.IsAlphaOptimal`.

## Main results

- `scoreRestricted_nonneg`, `score_nonneg`, `score_eq_sum_agentScore`: basic score properties.
- `isAlphaOptimal_iff_div`: equivalence of multiplicative and ratio forms on positive-opt instances.
- `exists_subset_card_mul_sum_ge`: double-counting subset averaging lemma (`k̃ * ∑ S ≤ k * ∑ T`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2310_14991

/-! ### Weight matrices and scores -/

/-- A non-negative `n × n` real weight matrix with zero diagonal (`\mathcal{A}_n` in Section 2).
Entry `entry i j` is the weight of the vote cast by agent `i` for agent `j`. -/
@[ext]
structure WeightMatrix (n : ℕ) where
  /-- The underlying `n × n` real matrix of vote weights. -/
  entry : Matrix (Fin n) (Fin n) ℝ
  /-- All vote weights are non-negative. -/
  nonneg : ∀ i j : Fin n, 0 ≤ entry i j
  /-- No agent votes for itself (zero diagonal). -/
  diag_zero : ∀ i : Fin n, entry i i = 0

/-- The all-zero weight matrix on `n` agents. -/
def WeightMatrix.zero (n : ℕ) : WeightMatrix n where
  entry := 0
  nonneg _ _ := le_rfl
  diag_zero _ := rfl

/-- Every entry of `WeightMatrix.zero n` is `0`. -/
@[simp]
theorem WeightMatrix.zero_entry (n : ℕ) (i j : Fin n) : (WeightMatrix.zero n).entry i j = 0 := by
  rfl

instance (n : ℕ) : Inhabited (WeightMatrix n) := ⟨WeightMatrix.zero n⟩

/-- Two weight matrices `A` and `A'` agree outside row `i` (`A_{-i} = A'_{-i}` in Section 2). -/
def AgreesExcept {n : ℕ} (A A' : WeightMatrix n) (i : Fin n) : Prop :=
  ∀ r : Fin n, r ≠ i → ∀ c : Fin n, A.entry r c = A'.entry r c

/-- Characterization of `AgreesExcept A A' i`. -/
theorem agreesExcept_iff {n : ℕ} {A A' : WeightMatrix n} {i : Fin n} :
    AgreesExcept A A' i ↔ ∀ r : Fin n, r ≠ i → ∀ c : Fin n, A.entry r c = A'.entry r c :=
  Iff.rfl

/-- `AgreesExcept` is reflexive. -/
theorem AgreesExcept.refl {n : ℕ} (A : WeightMatrix n) (i : Fin n) : AgreesExcept A A i :=
  fun _ _ _ ↦ rfl

/-- `AgreesExcept` is symmetric. -/
theorem AgreesExcept.symm {n : ℕ} {A A' : WeightMatrix n} {i : Fin n}
    (h : AgreesExcept A A' i) : AgreesExcept A' A i :=
  fun r hr c ↦ (h r hr c).symm

/-- The score of candidate set `S` restricted to voters `R` (`\sigma_R(S; A)` in Section 2). -/
def scoreRestricted {n : ℕ} (A : WeightMatrix n) (R S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ R, ∑ j ∈ S, A.entry i j

/-- The total score of candidate set `S` (`\sigma(S; A) = \sigma_{[n]}(S; A)` in Section 2). -/
def score {n : ℕ} (A : WeightMatrix n) (S : Finset (Fin n)) : ℝ :=
  scoreRestricted A Finset.univ S

/-- The score of a single agent `j` restricted to voters `R` (`\sigma_R(j; A)` in Section 2). -/
def agentScoreRestricted {n : ℕ} (A : WeightMatrix n) (R : Finset (Fin n)) (j : Fin n) : ℝ :=
  ∑ i ∈ R, A.entry i j

/-- The total score of a single agent `j` (`\sigma(j; A)` in Section 2). -/
def agentScore {n : ℕ} (A : WeightMatrix n) (j : Fin n) : ℝ :=
  agentScoreRestricted A Finset.univ j

/-- Sum formula for `agentScoreRestricted`. -/
theorem agentScoreRestricted_eq_sum {n : ℕ} (A : WeightMatrix n) (R : Finset (Fin n)) (j : Fin n) :
    agentScoreRestricted A R j = ∑ i ∈ R, A.entry i j := by
  rfl

/-- Sum formula for `agentScore`. -/
theorem agentScore_eq_sum {n : ℕ} (A : WeightMatrix n) (j : Fin n) :
    agentScore A j = ∑ i : Fin n, A.entry i j := by
  rfl

/-- Restricted score of a singleton equals `agentScoreRestricted`. -/
@[simp]
theorem scoreRestricted_singleton {n : ℕ} (A : WeightMatrix n) (R : Finset (Fin n)) (j : Fin n) :
    scoreRestricted A R {j} = agentScoreRestricted A R j := by
  simp [scoreRestricted, agentScoreRestricted]

/-- Total score of a singleton equals `agentScore`. -/
@[simp]
theorem score_singleton {n : ℕ} (A : WeightMatrix n) (j : Fin n) :
    score A {j} = agentScore A j :=
  scoreRestricted_singleton A Finset.univ j

/-- The restricted score of a set is the sum of its agents' restricted scores. -/
theorem scoreRestricted_eq_sum {n : ℕ} (A : WeightMatrix n) (R S : Finset (Fin n)) :
    scoreRestricted A R S = ∑ j ∈ S, agentScoreRestricted A R j := by
  unfold scoreRestricted agentScoreRestricted
  exact Finset.sum_comm

/-- The total score of a set is the sum of its agents' total scores. -/
theorem score_eq_sum_agentScore {n : ℕ} (A : WeightMatrix n) (S : Finset (Fin n)) :
    score A S = ∑ j ∈ S, agentScore A j :=
  scoreRestricted_eq_sum A Finset.univ S

/-- Restricted scores are non-negative. -/
theorem agentScoreRestricted_nonneg {n : ℕ} (A : WeightMatrix n) (R : Finset (Fin n)) (j : Fin n) :
    0 ≤ agentScoreRestricted A R j :=
  Finset.sum_nonneg fun i _ ↦ A.nonneg i j

/-- Single-agent total scores are non-negative. -/
theorem agentScore_nonneg {n : ℕ} (A : WeightMatrix n) (j : Fin n) : 0 ≤ agentScore A j :=
  agentScoreRestricted_nonneg A Finset.univ j

/-- Restricted set scores are non-negative. -/
theorem scoreRestricted_nonneg {n : ℕ} (A : WeightMatrix n) (R S : Finset (Fin n)) :
    0 ≤ scoreRestricted A R S :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ A.nonneg i j

/-- Total set scores are non-negative. -/
theorem score_nonneg {n : ℕ} (A : WeightMatrix n) (S : Finset (Fin n)) : 0 ≤ score A S :=
  scoreRestricted_nonneg A Finset.univ S

/-- The score of the empty set is zero. -/
@[simp]
theorem score_empty {n : ℕ} (A : WeightMatrix n) : score A ∅ = 0 := by
  simp [score, scoreRestricted]

/-- Restricted score is additive over disjoint voter sets. -/
theorem agentScoreRestricted_union_disjoint {n : ℕ} (A : WeightMatrix n)
    {R₁ R₂ : Finset (Fin n)} (hdisj : Disjoint R₁ R₂) (j : Fin n) :
    agentScoreRestricted A (R₁ ∪ R₂) j =
      agentScoreRestricted A R₁ j + agentScoreRestricted A R₂ j :=
  Finset.sum_union hdisj

/-- Splitting a union of two voter sets into `R₁` and `R₂ \ R₁` avoids double counting. -/
theorem agentScoreRestricted_add_sdiff {n : ℕ} (A : WeightMatrix n)
    (R₁ R₂ : Finset (Fin n)) (j : Fin n) :
    agentScoreRestricted A R₁ j + agentScoreRestricted A (R₂ \ R₁) j =
      agentScoreRestricted A (R₁ ∪ R₂) j := by
  rw [← agentScoreRestricted_union_disjoint A disjoint_sdiff_self_right,
    Finset.union_sdiff_self_eq_union]

/-- Because `A` has zero diagonal, removing `j` from the voter set does not change `j`'s score. -/
theorem agentScoreRestricted_erase_self {n : ℕ} (A : WeightMatrix n) (j : Fin n) :
    agentScoreRestricted A (Finset.univ.erase j) j = agentScore A j := by
  unfold agentScore agentScoreRestricted
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ A.entry i j) (Finset.mem_univ j),
    A.diag_zero j, zero_add]

/-- Restricted score over `R` is monotone in the voter set `R`. -/
@[gcongr]
theorem agentScoreRestricted_mono {n : ℕ} (A : WeightMatrix n) {R₁ R₂ : Finset (Fin n)}
    (hsub : R₁ ⊆ R₂) (j : Fin n) :
    agentScoreRestricted A R₁ j ≤ agentScoreRestricted A R₂ j :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ A.nonneg i j

/-- Restricted score over any voter set `R` is at most the total agent score. -/
theorem agentScoreRestricted_le_agentScore {n : ℕ} (A : WeightMatrix n) (R : Finset (Fin n))
    (j : Fin n) : agentScoreRestricted A R j ≤ agentScore A j :=
  agentScoreRestricted_mono A (Finset.subset_univ R) j

/-- Set score is monotone in the candidate set `S`. -/
@[gcongr]
theorem score_mono {n : ℕ} (A : WeightMatrix n) {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) :
    score A S₁ ≤ score A S₂ := by
  rw [score_eq_sum_agentScore, score_eq_sum_agentScore]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ agentScore_nonneg A j

/-- If `A` and `A'` agree outside row `k` and `k ∉ R`, then every agent's restricted score over
`R` is identical under `A` and `A'`. -/
theorem agentScoreRestricted_congr_of_agreesExcept {n : ℕ} {A A' : WeightMatrix n} {k : Fin n}
    (h : AgreesExcept A A' k) {R : Finset (Fin n)} (hk : k ∉ R) (j : Fin n) :
    agentScoreRestricted A R j = agentScoreRestricted A' R j := by
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  exact h r (fun hrk ↦ hk (hrk ▸ hr)) j

/-- If `A` and `A'` agree outside row `j`, then `j`'s total score is unchanged (zero diagonal). -/
theorem agentScore_eq_of_agreesExcept {n : ℕ} {A A' : WeightMatrix n} {j : Fin n}
    (h : AgreesExcept A A' j) : agentScore A j = agentScore A' j := by
  rw [← agentScoreRestricted_erase_self A j, ← agentScoreRestricted_erase_self A' j]
  exact agentScoreRestricted_congr_of_agreesExcept h (Finset.notMem_erase j _) j

/-! ### Optimal selection score and selection mechanisms -/

/-- The maximum score `\sigma(\mathrm{Opt}_k(A); A)` achievable by a subset of `k` agents,
when `k ≤ n` (defaulting to `0` if `k > n`). -/
noncomputable def optScore {n : ℕ} (k : ℕ) (A : WeightMatrix n) : ℝ :=
  if h : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).Nonempty then
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))).sup' h (fun S ↦ score A S)
  else
    0

/-- When `k ≤ n`, the family of `k`-element subsets of `Fin n` is nonempty. -/
theorem powersetCard_univ_nonempty {n k : ℕ} (hkn : k ≤ n) :
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))).Nonempty := by
  obtain ⟨S, -, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using hkn)
  exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩⟩

/-- Every `k`-element subset has score at most `optScore k A`. -/
theorem score_le_optScore {n k : ℕ} (A : WeightMatrix n) {S : Finset (Fin n)}
    (hcard : S.card = k) : score A S ≤ optScore k A := by
  have hmem : S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩
  have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).Nonempty := ⟨S, hmem⟩
  unfold optScore
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun T ↦ score A T) hmem

/-- When `k ≤ n`, there exists an optimal `k`-element subset `S` attaining `optScore k A`. -/
theorem exists_optSet {n k : ℕ} (hkn : k ≤ n) (A : WeightMatrix n) :
    ∃ S : Finset (Fin n), S.card = k ∧ score A S = optScore k A := by
  have hne := powersetCard_univ_nonempty hkn
  obtain ⟨S, hSmem, hSmax⟩ :=
    Finset.exists_max_image _ (fun T ↦ score A T) hne
  refine ⟨S, (Finset.mem_powersetCard.mp hSmem).2, le_antisymm (score_le_optScore A
    (Finset.mem_powersetCard.mp hSmem).2) ?_⟩
  unfold optScore
  simp only [hne, ↓reduceDIte]
  exact Finset.sup'_le hne _ fun T hT ↦ hSmax T hT

/-- `optScore k A` is non-negative. -/
theorem optScore_nonneg {n k : ℕ} (A : WeightMatrix n) : 0 ≤ optScore k A := by
  unfold optScore
  split_ifs with h
  · obtain ⟨S, hS⟩ := h
    exact (score_nonneg A S).trans (Finset.le_sup' (f := fun T ↦ score A T) hS)
  · exact le_rfl

/-- An arbitrary optimal `k`-element subset `\mathrm{Opt}_k(A)` when `k ≤ n`. -/
noncomputable def optSet {n k : ℕ} (hkn : k ≤ n) (A : WeightMatrix n) : Finset (Fin n) :=
  (exists_optSet hkn A).choose

/-- `optSet hkn A` has cardinality `k`. -/
theorem card_optSet {n k : ℕ} (hkn : k ≤ n) (A : WeightMatrix n) :
    (optSet hkn A).card = k :=
  (exists_optSet hkn A).choose_spec.1

/-- The score of `optSet hkn A` equals `optScore k A`. -/
theorem score_optSet {n k : ℕ} (hkn : k ≤ n) (A : WeightMatrix n) :
    score A (optSet hkn A) = optScore k A :=
  (exists_optSet hkn A).choose_spec.2

/-- A deterministic `(n, k)`-selection mechanism `f : \mathcal{A}_n \to 2^{[n]}` selecting at most
`k` agents on every instance (Section 2). -/
@[ext]
structure SelectionMechanism (n k : ℕ) where
  /-- The set of selected agents on weight matrix `A`. -/
  select : WeightMatrix n → Finset (Fin n)
  /-- At most `k` agents are selected on every instance. -/
  card_le : ∀ A : WeightMatrix n, (select A).card ≤ k

namespace SelectionMechanism

/-- A selection mechanism `f` is *impartial* if no agent can influence whether it is selected
by changing its outgoing vote row: whenever `A_{-i} = A'_{-i}`, `i ∈ f(A) ↔ i ∈ f(A')`
(equivalently `f(A) ∩ {i} = f(A') ∩ {i}`). -/
def IsImpartial {n k : ℕ} (f : SelectionMechanism n k) : Prop :=
  ∀ A A' : WeightMatrix n, ∀ i : Fin n,
    AgreesExcept A A' i → (i ∈ f.select A ↔ i ∈ f.select A')

/-- Characterization of `SelectionMechanism.IsImpartial`. -/
theorem isImpartial_iff {n k : ℕ} (f : SelectionMechanism n k) :
    f.IsImpartial ↔ ∀ A A' : WeightMatrix n, ∀ i : Fin n,
      AgreesExcept A A' i → (i ∈ f.select A ↔ i ∈ f.select A') :=
  Iff.rfl

/-- Equivalence between membership impartiality and the intersection form
`f(A) ∩ {i} = f(A') ∩ {i}` stated in Section 2. -/
theorem isImpartial_iff_inter_singleton {n k : ℕ} (f : SelectionMechanism n k) :
    f.IsImpartial ↔ ∀ A A' : WeightMatrix n, ∀ i : Fin n,
      AgreesExcept A A' i → f.select A ∩ {i} = f.select A' ∩ {i} := by
  constructor
  · intro h A A' i hA
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hxi⟩ ↦ ⟨(h A A' i hA).mp (hxi ▸ hx) |> fun hi ↦ hxi.symm ▸ hi, hxi⟩,
      fun ⟨hx, hxi⟩ ↦ ⟨(h A A' i hA).mpr (hxi ▸ hx) |> fun hi ↦ hxi.symm ▸ hi, hxi⟩⟩
  · intro h A A' i hA
    have heq := h A A' i hA
    constructor
    · intro hi
      have hmem : i ∈ f.select A' ∩ {i} :=
        heq ▸ Finset.mem_inter.mpr ⟨hi, Finset.mem_singleton_self i⟩
      exact (Finset.mem_inter.mp hmem).1
    · intro hi
      have hmem : i ∈ f.select A ∩ {i} :=
        heq.symm ▸ Finset.mem_inter.mpr ⟨hi, Finset.mem_singleton_self i⟩
      exact (Finset.mem_inter.mp hmem).1

/-- A selection mechanism `f` is *`\alpha`-optimal* if
`\sigma(f(A); A) ≥ \alpha * \sigma(\mathrm{Opt}_k(A); A)` for all weight matrices
`A ∈ \mathcal{A}_n`. This multiplicative form agrees with the ratio inequality
`\sigma(f(A); A) / \sigma(\mathrm{Opt}_k(A); A) ≥ \alpha` when `\sigma(\mathrm{Opt}_k(A); A) > 0`
and avoids division by zero on all-zero instances. -/
def IsAlphaOptimal {n k : ℕ} (f : SelectionMechanism n k) (α : ℝ) : Prop :=
  ∀ A : WeightMatrix n, α * optScore k A ≤ score A (f.select A)

/-- Characterization of `SelectionMechanism.IsAlphaOptimal`. -/
theorem isAlphaOptimal_iff {n k : ℕ} (f : SelectionMechanism n k) (α : ℝ) :
    f.IsAlphaOptimal α ↔ ∀ A : WeightMatrix n, α * optScore k A ≤ score A (f.select A) :=
  Iff.rfl

/-- For `0 ≤ α`, `\alpha`-optimality is equivalent to the ratio form
`\sigma(f(A); A) / \sigma(\mathrm{Opt}_k(A); A) ≥ \alpha` on all instances with positive
optimal score. -/
theorem isAlphaOptimal_iff_div {n k : ℕ} (f : SelectionMechanism n k) {α : ℝ} :
    f.IsAlphaOptimal α ↔
      ∀ A : WeightMatrix n, 0 < optScore k A → α ≤ score A (f.select A) / optScore k A := by
  constructor
  · intro h A hpos
    exact (le_div_iff₀ hpos).mpr (h A)
  · intro h A
    rcases (optScore_nonneg (k := k) A).eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact score_nonneg A (f.select A)
    · exact (le_div_iff₀ hpos).mp (h A hpos)

end SelectionMechanism

/-! ### Subset averaging lemma -/

/-- Double-counting subset averaging lemma: for any non-negative weights `w : α → ℝ` and any
finite set `S` with `0 < k' ≤ #S`, there exists a subset `T ⊆ S` of cardinality `k'` whose
average weight is at least the average weight of `S`, i.e.,
`k' * ∑ x ∈ S, w x ≤ #S * ∑ x ∈ T, w x`. -/
theorem exists_subset_card_mul_sum_ge {α : Type*} {S : Finset α}
    {k' : ℕ} (hk' : 0 < k') (hk'S : k' ≤ S.card) (w : α → ℝ) :
    ∃ T ⊆ S, T.card = k' ∧ (k' : ℝ) * ∑ x ∈ S, w x ≤ (S.card : ℝ) * ∑ x ∈ T, w x := by
  classical
  let P := S.powersetCard k'
  have hPne : P.Nonempty := by
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hk'S
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTS, hTcard⟩⟩
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image P (fun U ↦ ∑ x ∈ U, w x) hPne
  have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hTmem).1
  have hTcard : T.card = k' := (Finset.mem_powersetCard.mp hTmem).2
  refine ⟨T, hTS, hTcard, ?_⟩
  -- Sum ∑_{U ∈ P} ∑_{x ∈ U} w x = (S.card - 1).choose (k' - 1) * ∑_{x ∈ S} w x
  have hdouble :
      ∑ U ∈ P, ∑ x ∈ U, w x = (((S.card - 1).choose (k' - 1) : ℕ) : ℝ) * ∑ x ∈ S, w x := by
    have hswap :
        ∑ U ∈ P, ∑ x ∈ U, w x = ∑ x ∈ S, ∑ U ∈ P.filter (fun U ↦ x ∈ U), w x := by
      calc
        ∑ U ∈ P, ∑ x ∈ U, w x
            = ∑ U ∈ P, ∑ x ∈ S, if x ∈ U then w x else 0 := by
                refine Finset.sum_congr rfl fun U hU ↦ ?_
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hU).1]
        _ = ∑ x ∈ S, ∑ U ∈ P, if x ∈ U then w x else 0 := Finset.sum_comm
        _ = ∑ x ∈ S, ∑ U ∈ P.filter (fun U ↦ x ∈ U), w x := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.sum_filter]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count subsets U ⊆ S of size k' containing x via powersetCard (k' - 1) (S.erase x)
    have hbij :
        (P.filter (fun U ↦ x ∈ U)).card =
          ((S.erase x).powersetCard (k' - 1)).card := by
      refine Finset.card_bij (fun U _ ↦ U.erase x) ?_ ?_ ?_
      · intro U hU
        rcases Finset.mem_filter.mp hU with ⟨hUP, hxU⟩
        rcases Finset.mem_powersetCard.mp hUP with ⟨hUS, hUcard⟩
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x hUS, ?_⟩
        rw [Finset.card_erase_of_mem hxU, hUcard]
      · intro U₁ hU₁ U₂ hU₂ heq
        have hx₁ := (Finset.mem_filter.mp hU₁).2
        have hx₂ := (Finset.mem_filter.mp hU₂).2
        rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, heq]
      · intro V hV
        rcases Finset.mem_powersetCard.mp hV with ⟨hVS, hVcard⟩
        have hxV : x ∉ V := fun h ↦ (Finset.notMem_erase x S) (hVS h)
        refine ⟨insert x V, ?_, Finset.erase_insert hxV⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
          Finset.mem_insert_self x V⟩
        · exact Finset.insert_subset_iff.mpr ⟨hx, hVS.trans (Finset.erase_subset x S)⟩
        · rw [Finset.card_insert_of_notMem hxV, hVcard]
          omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]
  have hsum_le : ∑ U ∈ P, ∑ x ∈ U, w x ≤ (P.card : ℝ) * ∑ x ∈ T, w x := by
    calc
      ∑ U ∈ P, ∑ x ∈ U, w x ≤ ∑ _U ∈ P, ∑ x ∈ T, w x :=
        Finset.sum_le_sum fun U hU ↦ hTmax U hU
      _ = (P.card : ℝ) * ∑ x ∈ T, w x := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hdouble] at hsum_le
  have hPcard : P.card = S.card.choose k' := Finset.card_powersetCard k' S
  rw [hPcard] at hsum_le
  -- Use k' * C(S.card, k') = S.card * C(S.card - 1, k' - 1)
  have hid_nat : k' * S.card.choose k' = S.card * (S.card - 1).choose (k' - 1) := by
    cases hS : S.card with
    | zero => omega
    | succ m =>
      cases hk : k' with
      | zero => omega
      | succ j =>
        simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq m j).symm
  have hid : (k' : ℝ) * (S.card.choose k' : ℝ) =
      (S.card : ℝ) * ((S.card - 1).choose (k' - 1) : ℝ) := by
    exact_mod_cast hid_nat
  have hpos_choose : (0 : ℝ) < (S.card.choose k' : ℝ) := by
    exact_mod_cast Nat.choose_pos hk'S
  have hmul :
      (S.card.choose k' : ℝ) * ((k' : ℝ) * ∑ x ∈ S, w x) ≤
        (S.card.choose k' : ℝ) * ((S.card : ℝ) * ∑ x ∈ T, w x) := by
    calc
      (S.card.choose k' : ℝ) * ((k' : ℝ) * ∑ x ∈ S, w x)
          = ((k' : ℝ) * (S.card.choose k' : ℝ)) * ∑ x ∈ S, w x := by ring
      _ = (S.card : ℝ) * (((S.card - 1).choose (k' - 1) : ℝ) * ∑ x ∈ S, w x) := by
            rw [hid]; ring
      _ ≤ (S.card : ℝ) * ((S.card.choose k' : ℝ) * ∑ x ∈ T, w x) := by
            gcongr
      _ = (S.card.choose k' : ℝ) * ((S.card : ℝ) * ∑ x ∈ T, w x) := by ring
  exact le_of_mul_le_mul_left hmul hpos_choose

/-! ### Feasible assignments and assignment mechanisms (Section 5) -/

/-- A feasible assignment of `n` agents to `m` jobs with capacity `k` per job (`\mathcal{X}_k` in
Section 5): `m` pairwise disjoint subsets of `Fin n`, each of size at most `k`. -/
@[ext]
structure FeasibleAssignment (n m k : ℕ) where
  /-- The subset of agents assigned to job `l`. -/
  sets : Fin m → Finset (Fin n)
  /-- Each job receives at most `k` agents. -/
  card_le : ∀ l : Fin m, (sets l).card ≤ k
  /-- Distinct jobs receive disjoint sets of agents. -/
  pairwiseDisjoint : Pairwise (fun l₁ l₂ ↦ Disjoint (sets l₁) (sets l₂))

/-- The empty feasible assignment assigning no agents to any job. -/
def FeasibleAssignment.empty (n m k : ℕ) : FeasibleAssignment n m k where
  sets _ := ∅
  card_le _ := Nat.zero_le k
  pairwiseDisjoint _ _ _ := Finset.disjoint_empty_left ∅

/-- Every job set in `FeasibleAssignment.empty` is empty. -/
@[simp]
theorem FeasibleAssignment.empty_sets (n m k : ℕ) (l : Fin m) :
    (FeasibleAssignment.empty n m k).sets l = ∅ := by
  rfl

instance (n m k : ℕ) : Inhabited (FeasibleAssignment n m k) :=
  ⟨FeasibleAssignment.empty n m k⟩

instance (n m k : ℕ) : Finite (FeasibleAssignment n m k) := by
  refine Finite.of_injective (fun X : FeasibleAssignment n m k ↦ X.sets) ?_
  intro X Y h
  exact FeasibleAssignment.ext h

/-- The total score `\sigma(\mathbf{X}; \mathbf{A}) = \sum_{\ell \in [m]} \sigma(X_\ell; A_\ell)`
of a feasible assignment `X` under job weight matrices `A` (Section 5). -/
def assignScore {n m k : ℕ} (A : Fin m → WeightMatrix n) (X : FeasibleAssignment n m k) : ℝ :=
  ∑ l : Fin m, score (A l) (X.sets l)

/-- Sum formula for `assignScore`. -/
theorem assignScore_eq_sum {n m k : ℕ} (A : Fin m → WeightMatrix n)
    (X : FeasibleAssignment n m k) :
    assignScore A X = ∑ l : Fin m, score (A l) (X.sets l) := by
  rfl

/-- Assignment scores are non-negative. -/
theorem assignScore_nonneg {n m k : ℕ} (A : Fin m → WeightMatrix n)
    (X : FeasibleAssignment n m k) : 0 ≤ assignScore A X :=
  Finset.sum_nonneg fun l _ ↦ score_nonneg (A l) (X.sets l)

/-- The optimal assignment score `\sigma(\mathrm{Opt}_k(\mathbf{A}); \mathbf{A})` over all
feasible assignments `X ∈ \mathcal{X}_k`. -/
noncomputable def optAssignScore {n m : ℕ} (k : ℕ) (A : Fin m → WeightMatrix n) : ℝ :=
  let _ : Fintype (FeasibleAssignment n m k) := Fintype.ofFinite _
  (Finset.univ : Finset (FeasibleAssignment n m k)).sup'
    ⟨FeasibleAssignment.empty n m k, Finset.mem_univ _⟩ (fun X ↦ assignScore A X)

/-- Every feasible assignment has score at most `optAssignScore k A`. -/
theorem assignScore_le_optAssignScore {n m k : ℕ} (A : Fin m → WeightMatrix n)
    (X : FeasibleAssignment n m k) : assignScore A X ≤ optAssignScore k A := by
  unfold optAssignScore
  let _ : Fintype (FeasibleAssignment n m k) := Fintype.ofFinite _
  exact Finset.le_sup' (f := fun Y ↦ assignScore A Y) (Finset.mem_univ X)

/-- There always exists an optimal feasible assignment attaining `optAssignScore k A`. -/
theorem exists_optAssign {n m : ℕ} (k : ℕ) (A : Fin m → WeightMatrix n) :
    ∃ X : FeasibleAssignment n m k, assignScore A X = optAssignScore k A := by
  let _ : Fintype (FeasibleAssignment n m k) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (FeasibleAssignment n m k)).Nonempty :=
    ⟨FeasibleAssignment.empty n m k, Finset.mem_univ _⟩
  obtain ⟨X, -, hXmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (FeasibleAssignment n m k))
      (fun Y ↦ assignScore A Y) hne
  refine ⟨X, le_antisymm (assignScore_le_optAssignScore A X) ?_⟩
  unfold optAssignScore
  exact Finset.sup'_le _ _ fun Y hY ↦ hXmax Y hY

/-- `optAssignScore k A` is non-negative. -/
theorem optAssignScore_nonneg {n m : ℕ} (k : ℕ) (A : Fin m → WeightMatrix n) :
    0 ≤ optAssignScore k A :=
  (assignScore_nonneg A (FeasibleAssignment.empty n m k)).trans
    (assignScore_le_optAssignScore A _)

/-- An arbitrary optimal feasible assignment `\mathrm{Opt}_k(\mathbf{A})`. -/
noncomputable def optAssign {n m : ℕ} (k : ℕ) (A : Fin m → WeightMatrix n) :
    FeasibleAssignment n m k :=
  (exists_optAssign k A).choose

/-- The score of `optAssign k A` equals `optAssignScore k A`. -/
theorem assignScore_optAssign {n m : ℕ} (k : ℕ) (A : Fin m → WeightMatrix n) :
    assignScore A (optAssign k A) = optAssignScore k A :=
  (exists_optAssign k A).choose_spec

/-- A deterministic `(n, m, k)`-assignment mechanism mapping tuples of `m` weight matrices on `n`
agents to feasible assignments in `\mathcal{X}_k` (Section 5). -/
@[ext]
structure AssignmentMechanism (n m k : ℕ) where
  /-- The feasible assignment returned on input `A`. -/
  assign : (Fin m → WeightMatrix n) → FeasibleAssignment n m k

namespace AssignmentMechanism

/-- An assignment mechanism `f` is *impartial* if for all `A, A'` and all agents `i` such that
`(A_\ell)_{-i} = (A'_\ell)_{-i}` for every job `\ell`, agent `i` is assigned to the same job(s)
under `A` and `A'`: `i ∈ (f(A))_\ell ↔ i ∈ (f(A'))_\ell` for every `\ell`. -/
def IsImpartial {n m k : ℕ} (f : AssignmentMechanism n m k) : Prop :=
  ∀ A A' : Fin m → WeightMatrix n, ∀ i : Fin n,
    (∀ l : Fin m, AgreesExcept (A l) (A' l) i) →
      ∀ l : Fin m, (i ∈ (f.assign A).sets l ↔ i ∈ (f.assign A').sets l)

/-- Characterization of `AssignmentMechanism.IsImpartial`. -/
theorem isImpartial_iff {n m k : ℕ} (f : AssignmentMechanism n m k) :
    f.IsImpartial ↔ ∀ A A' : Fin m → WeightMatrix n, ∀ i : Fin n,
      (∀ l : Fin m, AgreesExcept (A l) (A' l) i) →
        ∀ l : Fin m, (i ∈ (f.assign A).sets l ↔ i ∈ (f.assign A').sets l) :=
  Iff.rfl

/-- Equivalence between membership impartiality and the intersection form
`(f(A))_\ell ∩ {i} = (f(A'))_\ell ∩ {i}` stated in Section 5. -/
theorem isImpartial_iff_inter_singleton {n m k : ℕ} (f : AssignmentMechanism n m k) :
    f.IsImpartial ↔ ∀ A A' : Fin m → WeightMatrix n, ∀ i : Fin n,
      (∀ l : Fin m, AgreesExcept (A l) (A' l) i) →
        ∀ l : Fin m, (f.assign A).sets l ∩ {i} = (f.assign A').sets l ∩ {i} := by
  constructor
  · intro h A A' i hA l
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hxi⟩ ↦ ⟨(h A A' i hA l).mp (hxi ▸ hx) |> fun hi ↦ hxi.symm ▸ hi, hxi⟩,
      fun ⟨hx, hxi⟩ ↦ ⟨(h A A' i hA l).mpr (hxi ▸ hx) |> fun hi ↦ hxi.symm ▸ hi, hxi⟩⟩
  · intro h A A' i hA l
    have heq := h A A' i hA l
    constructor
    · intro hi
      have hmem : i ∈ (f.assign A').sets l ∩ {i} :=
        heq ▸ Finset.mem_inter.mpr ⟨hi, Finset.mem_singleton_self i⟩
      exact (Finset.mem_inter.mp hmem).1
    · intro hi
      have hmem : i ∈ (f.assign A).sets l ∩ {i} :=
        heq.symm ▸ Finset.mem_inter.mpr ⟨hi, Finset.mem_singleton_self i⟩
      exact (Finset.mem_inter.mp hmem).1

/-- An assignment mechanism `f` is *`\alpha`-optimal* if
`\sigma(f(\mathbf{A}); \mathbf{A}) ≥ \alpha * \sigma(\mathrm{Opt}_k(\mathbf{A}); \mathbf{A})`
for all `\mathbf{A} ∈ \mathcal{A}_n^m`. -/
def IsAlphaOptimal {n m k : ℕ} (f : AssignmentMechanism n m k) (α : ℝ) : Prop :=
  ∀ A : Fin m → WeightMatrix n, α * optAssignScore k A ≤ assignScore A (f.assign A)

/-- Characterization of `AssignmentMechanism.IsAlphaOptimal`. -/
theorem isAlphaOptimal_iff {n m k : ℕ} (f : AssignmentMechanism n m k) (α : ℝ) :
    f.IsAlphaOptimal α ↔
      ∀ A : Fin m → WeightMatrix n, α * optAssignScore k A ≤ assignScore A (f.assign A) :=
  Iff.rfl

/-- Equivalence of multiplicative and ratio forms of `\alpha`-optimality on instances with
positive optimal assignment score. -/
theorem isAlphaOptimal_iff_div {n m k : ℕ} (f : AssignmentMechanism n m k) {α : ℝ} :
    f.IsAlphaOptimal α ↔
      ∀ A : Fin m → WeightMatrix n, 0 < optAssignScore k A →
        α ≤ assignScore A (f.assign A) / optAssignScore k A := by
  constructor
  · intro h A hpos
    exact (le_div_iff₀ hpos).mpr (h A)
  · intro h A
    rcases (optAssignScore_nonneg (k := k) A).eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact assignScore_nonneg A (f.assign A)
    · exact (le_div_iff₀ hpos).mp (h A hpos)

end AssignmentMechanism

end Papers.arxiv_2310_14991
