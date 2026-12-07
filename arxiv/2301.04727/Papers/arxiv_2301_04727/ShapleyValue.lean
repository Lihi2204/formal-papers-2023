module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Burge, Michel Barbeau, Joaquin
   Garcia-Alfaro, "A Quantum Algorithm for Shapley Value Estimation", arXiv:2301.04727 (v4),
   https://arxiv.org/abs/2301.04727v4, DOI: https://doi.org/10.1109/QCE57702.2023.00024. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Cooperative
public import PaperLib.Optimization.GameTheory.CooperativeGame
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coalitional Games, Shapley Values, Monotonic Games, and Weighted Voting Games

Formalization of Sections III and IV of Iain Burge, Michel Barbeau, and Joaquin Garcia-Alfaro,
*Quantum Algorithms for Shapley Value Calculation* (`arXiv:2301.04727v4`).

Coalitional games and payoff vectors are represented using the canonical shared type
`GameTheory.CooperativeGame` and payoff maps `α → ℝ`, and the Shapley axioms, Harsanyi
unanimity basis (`GameTheory.CooperativeGame.unanimityGame`, `GameTheory.harsanyiDividend`), and
uniqueness theorem are connected directly to `PaperLib.Optimization.GameTheory`.

## Main declarations

- `Papers.arxiv_2301_04727.shapleyWeight`: the Shapley combinatorial weight
  $\gamma(n, m) = \frac{1}{\binom{n}{m}(n+1)} = \frac{m!(n-m)!}{(n+1)!}$, equated with
  `GameTheory.shapleyWeight (n + 1) m` (`shapleyWeight_eq_gameTheory`).
- `Papers.arxiv_2301_04727.marginalContribution`: the marginal contribution
  $W(S) = V(S \cup \{i\}) - V(S)$ of player $i$ to coalition $S$.
- `Papers.arxiv_2301_04727.shapleyValue`: player $i$'s Shapley value $\Phi_i(G)$, equated with
  `GameTheory.shapleyValue` (`shapleyValue_eq_gameTheory`).
- `Papers.arxiv_2301_04727.sum_shapleyValue_eq_grandCoalition`,
  `Papers.arxiv_2301_04727.shapleyValue_eq_of_isSymmetricPlayers`,
  `Papers.arxiv_2301_04727.shapleyValue_eq_zero_of_isNullPlayer`,
  `Papers.arxiv_2301_04727.shapleyValue_add`,
  `Papers.arxiv_2301_04727.shapleyValue_unique`,
  `Papers.arxiv_2301_04727.shapleyValue_eq_of_linear_axioms`: verification of the four Shapley
  axioms (Efficiency, Equal Treatment, Null Player, Additivity) and Shapley's uniqueness theorem
  both directly from Additivity on `GameTheory.CooperativeGame` and via
  `GameTheory.eq_shapleyValue_of_axioms`.
- `Papers.arxiv_2301_04727.IsMonotonic`: monotonic coalitional games.
- `Papers.arxiv_2301_04727.weightedVotingGame`: weighted voting games
  and their monotonicity.
- `Papers.arxiv_2301_04727.chineseFoodGame`: the three-player weighted voting game of Alice,
  Bob, and Charley with weights $(3, 2, 1)$ and threshold $q = 4$, together with exact coalition
  values and Shapley values $\Phi_0 = 2/3$, $\Phi_1 = 1/6$, and $\Phi_2 = 1/6$.
- `Papers.arxiv_2301_04727.not_efficiency_sum_from_one`: formal refutation of the Section III
  source erratum (`main.tex:193`) omitting player $i = 0$ from the efficiency sum.

## Source correspondence

- `main.tex`, Section III:
  - Definition 1 (Coalitional game, lines 170–174): `GameTheory.CooperativeGame`
  - Definition 2 (Payoff vector, lines 175–180): `α → ℝ` (`Fin (n + 1) → ℝ`)
  - Shapley axioms and uniqueness (lines 189–208): `IsEfficientPayoff`, `IsSymmetricPlayers`,
    `HasEqualTreatment`, `IsNullPlayer`, `HasNullPlayerProperty`, `IsAdditivePayoff`,
    `sum_shapleyValue_eq_grandCoalition`, `shapleyValue_eq_of_isSymmetricPlayers`,
    `shapleyValue_eq_zero_of_isNullPlayer`, `shapleyValue_add`, `shapleyValue_unique`,
    `shapleyValue_eq_of_linear_axioms`
  - Definition 3 (`\label{def:shapleyvalue}`, lines 216–226):
    `shapleyWeight`, `shapleyWeight_eq_factorial`, `shapleyWeight_eq_gameTheory`, `shapleyValue`,
    `shapleyValue_eq_gameTheory`
  - Definition 4 (`\label{def:monotonic}`, lines 229–233): `IsMonotonic`,
    `isMonotonic_shapleySummand_nonneg`, `isMonotonic_shapleyValue_nonneg`
- `main.tex`, Section IV:
  - Equation `\eqref{eq:voteGameV}` (lines 268–285): `weightedVotingGame`,
    `isMonotonic_weightedVotingGame`, `marginalContribution_weightedVotingGame_eq_one_iff`
  - Guiding 3-player example (lines 263–313): `chineseFoodWeights`, `chineseFoodThreshold`,
    `chineseFoodGame`, `shapleyValue_chineseFoodGame_zero`,
    `shapleyValue_chineseFoodGame_one`, `shapleyValue_chineseFoodGame_two`

## Formalization Notes

- Section III (lines 192–194): the Efficiency axiom is written as
  $\sum_{i=1}^n \Phi(G)_i = V(F)$ for $F = \{0, 1, \dots, n\}$, omitting player $i = 0$
  (`chineseFoodGame_sum_from_one_ne_grandCoalition`, `not_efficiency_sum_from_one`).
-/

public section

namespace Papers.arxiv_2301_04727

/-! ### Symmetry, null players, and monotonicity on `GameTheory.CooperativeGame` -/

section GamePredicates

variable {α : Type*}

/-- Two players $i$ and $j$ are symmetric in a coalitional game $G$ if for every coalition $S$
containing neither $i$ nor $j$, adding $i$ yields the same coalition value as adding $j$:
$V(S \cup \{i\}) = V(S \cup \{j\})$. -/
def IsSymmetricPlayers [DecidableEq α] (G : GameTheory.CooperativeGame α) (i j : α) : Prop :=
  ∀ S : Finset α, i ∉ S → j ∉ S → G (insert i S) = G (insert j S)

lemma isSymmetricPlayers_def [DecidableEq α] (G : GameTheory.CooperativeGame α) (i j : α) :
    IsSymmetricPlayers G i j =
      (∀ S : Finset α, i ∉ S → j ∉ S → G (insert i S) = G (insert j S)) := by
  rfl

@[simp]
lemma isSymmetricPlayers_iff [DecidableEq α] {G : GameTheory.CooperativeGame α} {i j : α} :
    IsSymmetricPlayers G i j ↔
      ∀ S : Finset α, i ∉ S → j ∉ S → G (insert i S) = G (insert j S) :=
  Iff.rfl

/-- A player $i$ is a null player in $G$ if for every coalition $S$ not containing $i$,
$V(S) = V(S \cup \{i\})$. -/
def IsNullPlayer [DecidableEq α] (G : GameTheory.CooperativeGame α) (i : α) : Prop :=
  ∀ S : Finset α, i ∉ S → G S = G (insert i S)

lemma isNullPlayer_def [DecidableEq α] (G : GameTheory.CooperativeGame α) (i : α) :
    IsNullPlayer G i = (∀ S : Finset α, i ∉ S → G S = G (insert i S)) := by
  rfl

@[simp]
lemma isNullPlayer_iff [DecidableEq α] {G : GameTheory.CooperativeGame α} {i : α} :
    IsNullPlayer G i ↔ ∀ S : Finset α, i ∉ S → G S = G (insert i S) :=
  Iff.rfl

/-- A coalitional game $G$ is monotonic if $V(S) \le V(S \cup H)$ for all coalitions $S, H$
(`\label{def:monotonic}`, lines 229–232). -/
def IsMonotonic (G : GameTheory.CooperativeGame α) [DecidableEq α] : Prop :=
  ∀ S H : Finset α, G S ≤ G (S ∪ H)

lemma isMonotonic_def [DecidableEq α] (G : GameTheory.CooperativeGame α) :
    IsMonotonic G = (∀ S H : Finset α, G S ≤ G (S ∪ H)) := by
  rfl

/-- Union monotonicity $V(S) \le V(S \cup H)$ is equivalent to subset monotonicity
$S \subseteq T \implies V(S) \le V(T)$. -/
@[simp]
lemma isMonotonic_iff_monotone [DecidableEq α] (G : GameTheory.CooperativeGame α) :
    IsMonotonic G ↔ Monotone (⇑G : Finset α → ℝ) := by
  constructor
  · intro h S T hST
    have hEq : S ∪ T = T := Finset.union_eq_right.mpr hST
    simpa [hEq] using h S T
  · intro h S H
    exact h Finset.subset_union_left

lemma isMonotonic_le_of_subset [DecidableEq α] {G : GameTheory.CooperativeGame α}
    (hG : IsMonotonic G) {S T : Finset α} (hST : S ⊆ T) : G S ≤ G T :=
  (isMonotonic_iff_monotone G).mp hG hST

lemma isMonotonic_le_insert [DecidableEq α] {G : GameTheory.CooperativeGame α}
    (hG : IsMonotonic G) (i : α) (S : Finset α) : G S ≤ G (insert i S) :=
  isMonotonic_le_of_subset hG (Finset.subset_insert i S)

lemma isMonotonic_nonneg [DecidableEq α] {G : GameTheory.CooperativeGame α}
    (hG : IsMonotonic G) (S : Finset α) : 0 ≤ G S := by
  have := isMonotonic_le_of_subset hG (Finset.empty_subset S)
  simpa using this

/-- Non-vacuity witness: there exists a coalitional game failing `IsMonotonic`. -/
theorem exists_not_isMonotonic :
    ∃ G : GameTheory.CooperativeGame (Fin 1), ¬ IsMonotonic G := by
  classical
  let G : GameTheory.CooperativeGame (Fin 1) :=
    ⟨fun S ↦ if (0 : Fin 1) ∈ S then -1 else 0, by simp⟩
  refine ⟨G, fun h ↦ ?_⟩
  have hle : G ∅ ≤ G {0} := isMonotonic_le_of_subset h (Finset.empty_subset _)
  simp [G] at hle
  norm_num at hle

end GamePredicates

/-! ### Shapley combinatorial weights $\gamma(n, m)$ -/

/-- The Shapley weight function
$\gamma(n, m) = \frac{1}{\binom{n}{m}(n+1)}$ for a coalition of size $m$ among $n$ remaining
players. -/
noncomputable def shapleyWeight (n m : ℕ) : ℝ :=
  1 / ((Nat.choose n m : ℝ) * ((n : ℝ) + 1))

lemma shapleyWeight_def (n m : ℕ) :
    shapleyWeight n m = 1 / ((Nat.choose n m : ℝ) * ((n : ℝ) + 1)) := by rfl

@[simp]
lemma shapleyWeight_zero_right (n : ℕ) :
    shapleyWeight n 0 = 1 / ((n : ℝ) + 1) := by
  simp [shapleyWeight_def]

@[simp]
lemma shapleyWeight_self (n : ℕ) :
    shapleyWeight n n = 1 / ((n : ℝ) + 1) := by
  simp [shapleyWeight_def]

/-- For $0 \le m \le n$, the Shapley weight satisfies the factorial formula
$\gamma(n, m) = \frac{m!(n-m)!}{(n+1)!}$. -/
theorem shapleyWeight_eq_factorial {n m : ℕ} (hmn : m ≤ n) :
    shapleyWeight n m =
      ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ)) /
        (Nat.factorial (n + 1) : ℝ) := by
  rw [shapleyWeight_def]
  have hchoose_nat :
      Nat.choose n m * (Nat.factorial m * Nat.factorial (n - m)) = Nat.factorial n := by
    rw [← Nat.mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hmn
  have hchoose :
      (Nat.choose n m : ℝ) * ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ)) =
        (Nat.factorial n : ℝ) := by
    exact_mod_cast hchoose_nat
  have hfact_succ : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hfnm : (Nat.factorial (n - m) : ℝ) ≠ 0 := by positivity
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcnm : (Nat.choose n m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hmn).ne'
  rw [hfact_succ, ← hchoose]
  field_simp

/-- Identification of `shapleyWeight n m` (indexed by $n = |F \setminus \{i\}|$ remaining
players) with `GameTheory.shapleyWeight (n + 1) m` (indexed by $n + 1 = |F|$ total players). -/
theorem shapleyWeight_eq_gameTheory {n m : ℕ} (hmn : m ≤ n) :
    shapleyWeight n m = GameTheory.shapleyWeight (n + 1) m := by
  rw [shapleyWeight_eq_factorial hmn, GameTheory.shapleyWeight_def]
  have hsub : n + 1 - m - 1 = n - m := by omega
  rw [hsub]
  push_cast
  rfl

/-- The Shapley weight $\gamma(n, m)$ is strictly positive for $m \le n$. -/
lemma shapleyWeight_pos {n m : ℕ} (hmn : m ≤ n) : 0 < shapleyWeight n m := by
  rw [shapleyWeight_def]
  have hchoose : 0 < (Nat.choose n m : ℝ) := by
    exact_mod_cast Nat.choose_pos hmn
  positivity

/-- The Shapley weight $\gamma(n, m)$ is always non-negative. -/
lemma shapleyWeight_nonneg (n m : ℕ) : 0 ≤ shapleyWeight n m := by
  rw [shapleyWeight_def]
  positivity

/-- For $m \le n$, the Shapley weight satisfies $\gamma(n, m) \le 1$. -/
lemma shapleyWeight_le_one {n m : ℕ} (hmn : m ≤ n) : shapleyWeight n m ≤ 1 := by
  rw [shapleyWeight_def]
  have hchoose : (1 : ℝ) ≤ (Nat.choose n m : ℝ) := by
    exact_mod_cast Nat.choose_pos hmn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hdenom : (1 : ℝ) ≤ (Nat.choose n m : ℝ) * ((n : ℝ) + 1) := by
    nlinarith
  exact div_le_one_of_le₀ hdenom (by positivity)

/-- Symmetry of the Shapley weight: $\gamma(n, n - m) = \gamma(n, m)$ for $m \le n$. -/
lemma shapleyWeight_sub {n m : ℕ} (hmn : m ≤ n) :
    shapleyWeight n (n - m) = shapleyWeight n m := by
  simp [shapleyWeight_def, Nat.choose_symm hmn]

/-- Recurrence relation for the Shapley weight:
$\gamma(n, k + 1) = \frac{k + 1}{n - k} \gamma(n, k)$ for $k < n$. -/
lemma shapleyWeight_succ {n k : ℕ} (hk : k < n) :
    shapleyWeight n (k + 1) =
      (((k : ℝ) + 1) / ((n : ℝ) - (k : ℝ))) * shapleyWeight n k := by
  have hk_le : k ≤ n := Nat.le_of_lt hk
  have hk1_le : k + 1 ≤ n := hk
  rw [shapleyWeight_eq_factorial hk1_le, shapleyWeight_eq_factorial hk_le]
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hfact_k : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hfact_sub :
      (Nat.factorial (n - k) : ℝ) =
        ((n : ℝ) - (k : ℝ)) * (Nat.factorial (n - (k + 1)) : ℝ) := by
    have hnat : Nat.factorial (n - k) = (n - k) * Nat.factorial (n - (k + 1)) := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
    calc
      (Nat.factorial (n - k) : ℝ) =
          ((n - k : ℕ) : ℝ) * (Nat.factorial (n - (k + 1)) : ℝ) := by
        exact_mod_cast hnat
      _ = ((n : ℝ) - (k : ℝ)) * (Nat.factorial (n - (k + 1)) : ℝ) := by rw [hcast]
  have hsub_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  have hfn1 : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by positivity
  rw [hfact_k, hfact_sub]
  field_simp

/-- The binomial-weighted sum of Shapley weights over $m \in \{0, \dots, n\}$ is $1$:
$\sum_{m=0}^n \binom{n}{m} \gamma(n, m) = 1$. -/
lemma sum_choose_mul_shapleyWeight (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℝ) * shapleyWeight n m = 1 := by
  have hterm :
      ∀ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * shapleyWeight n m = 1 / ((n : ℝ) + 1) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcnm : (Nat.choose n m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hmn).ne'
    rw [shapleyWeight_def]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  exact mul_one_div_cancel hn1

/-! ### Marginal contributions and the Shapley value -/

/-- The marginal contribution $W(S) = V(S \cup \{i\}) - V(S)$ of player $i$ to coalition $S$. -/
def marginalContribution {α : Type*} [DecidableEq α] (G : GameTheory.CooperativeGame α)
    (i : α) (S : Finset α) : ℝ :=
  G (insert i S) - G S

lemma marginalContribution_def {α : Type*} [DecidableEq α] (G : GameTheory.CooperativeGame α)
    (i : α) (S : Finset α) :
    marginalContribution G i S = G (insert i S) - G S := by rfl

@[simp]
lemma marginalContribution_add {α : Type*} [DecidableEq α] (G G' : GameTheory.CooperativeGame α)
    (i : α) (S : Finset α) :
    marginalContribution (G + G') i S =
      marginalContribution G i S + marginalContribution G' i S := by
  simp only [marginalContribution_def, GameTheory.CooperativeGame.add_apply]
  ring

lemma isMonotonic_marginalContribution_nonneg {α : Type*} [DecidableEq α]
    {G : GameTheory.CooperativeGame α} (hG : IsMonotonic G) (i : α) (S : Finset α) :
    0 ≤ marginalContribution G i S :=
  sub_nonneg.mpr (isMonotonic_le_insert hG i S)

/-- Player $i$'s Shapley value $\Phi_i(G)$ in a coalitional game $G = (F, V)$:
$$\Phi_i = \sum_{S \subseteq F \setminus \{i\}}
  \gamma(|F \setminus \{i\}|, |S|) \cdot (V(S \cup \{i\}) - V(S)).$$ -/
noncomputable def shapleyValue {α : Type*} [Fintype α] [DecidableEq α]
    (G : GameTheory.CooperativeGame α) (i : α) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    shapleyWeight (Finset.univ.erase i).card S.card * (G (insert i S) - G S)

lemma shapleyValue_def {α : Type*} [Fintype α] [DecidableEq α]
    (G : GameTheory.CooperativeGame α) (i : α) :
    shapleyValue G i =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Finset.univ.erase i).card S.card * (G (insert i S) - G S) := by rfl

lemma shapleyValue_eq_sum_marginalContribution {α : Type*} [Fintype α] [DecidableEq α]
    (G : GameTheory.CooperativeGame α) (i : α) :
    shapleyValue G i =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Finset.univ.erase i).card S.card * marginalContribution G i S := by rfl

/-- Exact identification of `shapleyValue G i` with `PaperLib`'s `GameTheory.shapleyValue`. -/
theorem shapleyValue_eq_gameTheory {α : Type*} [Fintype α] [DecidableEq α]
    (G : GameTheory.CooperativeGame α) (i : α) :
    shapleyValue G i = GameTheory.shapleyValue (⇑G) i := by
  rw [shapleyValue_def, GameTheory.shapleyValue_def]
  have hcard : (Finset.univ.erase i).card + 1 = Fintype.card α := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_le : S.card ≤ (Finset.univ.erase i).card :=
    Finset.card_le_card (Finset.mem_powerset.mp hS)
  rw [shapleyWeight_eq_gameTheory hS_le, hcard]

/-- In a monotonic coalitional game, every summand in the Shapley value equation is non-negative
(Section III, line 233). -/
theorem isMonotonic_shapleySummand_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {G : GameTheory.CooperativeGame α} (hG : IsMonotonic G) (i : α) (S : Finset α) :
    0 ≤ shapleyWeight (Finset.univ.erase i).card S.card * (G (insert i S) - G S) :=
  mul_nonneg (shapleyWeight_nonneg _ _) (isMonotonic_marginalContribution_nonneg hG i S)

/-- In a monotonic coalitional game, every player's Shapley value is non-negative. -/
theorem isMonotonic_shapleyValue_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {G : GameTheory.CooperativeGame α} (hG : IsMonotonic G) (i : α) :
    0 ≤ shapleyValue G i :=
  Finset.sum_nonneg fun S _ ↦ isMonotonic_shapleySummand_nonneg hG i S

/-! ### The four Shapley axioms and Shapley uniqueness -/

/-- A payoff rule $\Phi$ satisfies Efficiency if the sum of all players' payoffs equals the
value of the grand coalition $V(F)$. -/
def IsEfficientPayoff {α : Type*} [Fintype α]
    (Φ : GameTheory.CooperativeGame α → α → ℝ) : Prop :=
  ∀ G : GameTheory.CooperativeGame α, ∑ i : α, Φ G i = G Finset.univ

/-- A payoff rule $\Phi$ satisfies Equal Treatment if symmetric players receive equal payoffs. -/
def HasEqualTreatment {α : Type*} [DecidableEq α]
    (Φ : GameTheory.CooperativeGame α → α → ℝ) : Prop :=
  ∀ (G : GameTheory.CooperativeGame α) (i j : α), IsSymmetricPlayers G i j → Φ G i = Φ G j

/-- A payoff rule $\Phi$ satisfies the Null Player axiom if every null player receives payoff
zero. -/
def HasNullPlayerProperty {α : Type*} [DecidableEq α]
    (Φ : GameTheory.CooperativeGame α → α → ℝ) : Prop :=
  ∀ (G : GameTheory.CooperativeGame α) (i : α), IsNullPlayer G i → Φ G i = 0

/-- A payoff rule $\Phi$ satisfies Additivity if $\Phi(G + G')_i = \Phi(G)_i + \Phi(G')_i$
for all games $G, G'$ and players $i$. -/
def IsAdditivePayoff {α : Type*}
    (Φ : GameTheory.CooperativeGame α → α → ℝ) : Prop :=
  ∀ (G G' : GameTheory.CooperativeGame α) (i : α), Φ (G + G') i = Φ G i + Φ G' i

/-- **Additivity Axiom for the Shapley value**:
$\Phi(G + G')_i = \Phi(G)_i + \Phi(G')_i$. -/
@[simp]
theorem shapleyValue_add {α : Type*} [Fintype α] [DecidableEq α]
    (G G' : GameTheory.CooperativeGame α) (i : α) :
    shapleyValue (G + G') i = shapleyValue G i + shapleyValue G' i := by
  simp only [shapleyValue_eq_gameTheory]
  have hcoe : (⇑(G + G') : Finset α → ℝ) = fun S ↦ G S + G' S :=
    funext (GameTheory.CooperativeGame.add_apply G G')
  rw [hcoe]
  exact GameTheory.shapleyValue_add (⇑G) (⇑G') i

/-- Scalar homogeneity of `shapleyValue`: $\Phi(\alpha G)_i = \alpha \Phi(G)_i$. -/
@[simp]
theorem shapleyValue_smul {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℝ) (G : GameTheory.CooperativeGame α) (i : α) :
    shapleyValue (c • G) i = c * shapleyValue G i := by
  simp only [shapleyValue_eq_gameTheory]
  have hcoe : (⇑(c • G) : Finset α → ℝ) = fun S ↦ c * G S :=
    funext (GameTheory.CooperativeGame.smul_apply c G)
  rw [hcoe]
  exact GameTheory.shapleyValue_smul c (⇑G) i

/-- **Null Player Axiom for the Shapley value**:
If $i$ is a null player in $G$, then $\Phi_i(G) = 0$. -/
theorem shapleyValue_eq_zero_of_isNullPlayer {α : Type*} [Fintype α] [DecidableEq α]
    {G : GameTheory.CooperativeGame α} {i : α} (hi : IsNullPlayer G i) :
    shapleyValue G i = 0 := by
  rw [shapleyValue_eq_gameTheory]
  have hDum := GameTheory.isDummyAllocation_shapleyValue (⇑G)
  rw [GameTheory.isDummyAllocation_iff] at hDum
  exact hDum i fun S hiS ↦ (hi S hiS).symm

/-- **Equal Treatment Axiom for the Shapley value**:
If players $i$ and $j$ are symmetric in $G$, then $\Phi_i(G) = \Phi_j(G)$. -/
theorem shapleyValue_eq_of_isSymmetricPlayers {α : Type*} [Fintype α] [DecidableEq α]
    {G : GameTheory.CooperativeGame α} {i j : α} (hij : IsSymmetricPlayers G i j) :
    shapleyValue G i = shapleyValue G j := by
  rw [shapleyValue_eq_gameTheory, shapleyValue_eq_gameTheory]
  have hSym := GameTheory.isSymmetricAllocation_shapleyValue (⇑G)
  rw [GameTheory.isSymmetricAllocation_iff] at hSym
  exact hSym i j hij

/-- **Efficiency Axiom for the Shapley value**:
The sum of all players' Shapley values equals the value of the grand coalition:
$\sum_{i \in F} \Phi_i(G) = V(F)$. -/
theorem sum_shapleyValue_eq_grandCoalition {α : Type*} [Fintype α] [DecidableEq α]
    (G : GameTheory.CooperativeGame α) :
    ∑ i : α, shapleyValue G i = G Finset.univ := by
  simp_rw [shapleyValue_eq_gameTheory]
  have hEff := GameTheory.isEfficientAllocation_shapleyValue (⇑G)
  rw [GameTheory.isEfficientAllocation_iff, G.apply_empty, sub_zero] at hEff
  exact hEff

theorem isEfficientPayoff_shapleyValue {α : Type*} [Fintype α] [DecidableEq α] :
    IsEfficientPayoff (shapleyValue (α := α)) :=
  sum_shapleyValue_eq_grandCoalition

theorem hasEqualTreatment_shapleyValue {α : Type*} [Fintype α] [DecidableEq α] :
    HasEqualTreatment (shapleyValue (α := α)) :=
  fun _ _ _ h ↦ shapleyValue_eq_of_isSymmetricPlayers h

theorem hasNullPlayerProperty_shapleyValue {α : Type*} [Fintype α] [DecidableEq α] :
    HasNullPlayerProperty (shapleyValue (α := α)) :=
  fun _ _ h ↦ shapleyValue_eq_zero_of_isNullPlayer h

theorem isAdditivePayoff_shapleyValue {α : Type*} [Fintype α] [DecidableEq α] :
    IsAdditivePayoff (shapleyValue (α := α)) :=
  shapleyValue_add

private def finsetGameSum {α κ : Type*} (s : Finset κ)
    (f : κ → GameTheory.CooperativeGame α) : GameTheory.CooperativeGame α where
  val S := ∑ x ∈ s, f x S
  val_empty := by simp

private lemma additive_map_zero {α : Type*} {Φ : GameTheory.CooperativeGame α → α → ℝ}
    (hAdd : IsAdditivePayoff Φ) (i : α) : Φ 0 i = 0 := by
  have hzero : (0 : GameTheory.CooperativeGame α) + 0 = 0 := by
    ext S
    simp
  have h := hAdd 0 0 i
  rw [hzero] at h
  linarith

private lemma additive_finsetGameSum {α κ : Type*}
    {Φ : GameTheory.CooperativeGame α → α → ℝ} (hAdd : IsAdditivePayoff Φ)
    (s : Finset κ) (f : κ → GameTheory.CooperativeGame α) (i : α) :
    Φ (finsetGameSum s f) i = ∑ x ∈ s, Φ (f x) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : finsetGameSum (∅ : Finset κ) f = (0 : GameTheory.CooperativeGame α) := by
      ext S
      simp [finsetGameSum]
    rw [h0, Finset.sum_empty, additive_map_zero hAdd i]
  | @insert a s ha ih =>
    have hadd : finsetGameSum (insert a s) f = f a + finsetGameSum s f := by
      ext S
      simp [finsetGameSum, Finset.sum_insert ha]
    rw [hadd, hAdd, ih, Finset.sum_insert ha]

private noncomputable def harsanyiTerm {α : Type*}
    (G : GameTheory.CooperativeGame α) (T : Finset α) : GameTheory.CooperativeGame α :=
  if hT : T.Nonempty then
    GameTheory.harsanyiDividend (⇑G) T • GameTheory.CooperativeGame.unanimityGame T hT
  else 0

private lemma payoff_harsanyiTerm_eq {α : Type*} [Fintype α] [DecidableEq α]
    {Φ : GameTheory.CooperativeGame α → α → ℝ}
    (hEff : IsEfficientPayoff Φ) (hSym : HasEqualTreatment Φ)
    (hNull : HasNullPlayerProperty Φ) (hAdd : IsAdditivePayoff Φ)
    (G : GameTheory.CooperativeGame α) (T : Finset α) (i : α) :
    Φ (harsanyiTerm G T) i =
      if i ∈ T then GameTheory.harsanyiDividend (⇑G) T / (T.card : ℝ) else 0 := by
  by_cases hT : T.Nonempty
  · have hdef : harsanyiTerm G T =
        GameTheory.harsanyiDividend (⇑G) T •
          GameTheory.CooperativeGame.unanimityGame T hT := by simp [harsanyiTerm, hT]
    rw [hdef]
    set U := GameTheory.harsanyiDividend (⇑G) T •
      GameTheory.CooperativeGame.unanimityGame T hT
    have hnull_out : ∀ k : α, k ∉ T → Φ U k = 0 := by
      intro k hkT
      refine hNull U k fun S hkS ↦ ?_
      by_cases hTS : T ⊆ S
      · have hTins : T ⊆ insert k S := hTS.trans (Finset.subset_insert k S)
        simp [U, hTS, hTins]
      · have hTins : ¬ T ⊆ insert k S := fun hsub ↦
          hTS fun x hxT ↦ (Finset.mem_insert.mp (hsub hxT)).resolve_left fun hxk ↦ hkT (hxk ▸ hxT)
        simp [U, hTS, hTins]
    by_cases hiT : i ∈ T
    · simp only [hiT, ↓reduceIte]
      have hsym_in : ∀ j ∈ T, Φ U j = Φ U i := by
        intro j hjT
        refine hSym U j i fun S hjS hiS ↦ ?_
        by_cases hji : j = i
        · subst hji; rfl
        · have hnj : ¬ T ⊆ insert j S := fun hsub ↦
            (Finset.mem_insert.mp (hsub hiT)).elim (fun hij ↦ hji hij.symm) hiS
          have hni : ¬ T ⊆ insert i S := fun hsub ↦
            (Finset.mem_insert.mp (hsub hjT)).elim hji hjS
          simp [U, hnj, hni]
      have heff_sum : ∑ k : α, Φ U k = GameTheory.harsanyiDividend (⇑G) T := by
        rw [hEff U]
        simp [U, Finset.subset_univ T]
      have hsplit : (∑ k : α, Φ U k) = (T.card : ℝ) * Φ U i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : α ↦ k ∈ T)]
        have h1 : Finset.univ.filter (fun k : α ↦ k ∈ T) = T := by
          ext k; simp
        have h2 : (∑ k ∈ Finset.univ.filter (fun k : α ↦ k ∉ T), Φ U k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ hnull_out k (Finset.mem_filter.mp hk).2
        rw [h1, h2, add_zero, Finset.sum_congr rfl hsym_in, Finset.sum_const, nsmul_eq_mul]
      have hcard_ne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
      rw [hsplit] at heff_sum
      exact eq_div_of_mul_eq hcard_ne (mul_comm (Φ U i) (T.card : ℝ) ▸ heff_sum)
    · simp only [hiT, ↓reduceIte]
      exact hnull_out i hiT
  · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst hTe
    have h0 : harsanyiTerm G ∅ = 0 := by simp [harsanyiTerm]
    rw [h0, additive_map_zero hAdd i]
    simp

private lemma eq_finsetGameSum_harsanyiTerm {α : Type*} [Fintype α]
    (G : GameTheory.CooperativeGame α) :
    G = finsetGameSum (Finset.univ : Finset α).powerset (harsanyiTerm G) := by
  classical
  ext S
  rw [finsetGameSum]
  change G S = ∑ T ∈ Finset.univ.powerset, harsanyiTerm G T S
  have hterm : ∀ T ∈ Finset.univ.powerset,
      harsanyiTerm G T S = if T ⊆ S then GameTheory.harsanyiDividend (⇑G) T else 0 := by
    intro T _
    by_cases hT : T.Nonempty
    · have h1 : harsanyiTerm G T =
          GameTheory.harsanyiDividend (⇑G) T •
            GameTheory.CooperativeGame.unanimityGame T hT := by simp [harsanyiTerm, hT]
      rw [h1, GameTheory.CooperativeGame.smul_apply]
      by_cases hTS : T ⊆ S
      · simp [hTS]
      · simp [hTS]
    · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hTe
      have h0 : harsanyiTerm G ∅ = 0 := by simp [harsanyiTerm]
      rw [h0, GameTheory.CooperativeGame.zero_apply]
      simp [GameTheory.harsanyiDividend_empty, G.apply_empty]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : Finset.univ.powerset.filter (· ⊆ S) = S.powerset := by
    ext T; simp
  rw [hfilt]
  simp_rw [GameTheory.harsanyiDividend_def]
  have hpow_sub : ∀ T ∈ S.powerset,
      (∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * G R) =
      ∑ R ∈ S.powerset, if R ⊆ T then (-1 : ℝ) ^ (T.card - R.card) * G R else 0 := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    rw [← Finset.sum_filter]
    congr 1; ext R
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hRT ↦ ⟨hRT.trans hT, hRT⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl hpow_sub, Finset.sum_comm]
  simp_rw [← Finset.sum_filter]
  have hinner : ∀ R ∈ S.powerset,
      (∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card) * G R) =
      if R = S then G S else 0 := by
    intro R hR
    rw [Finset.mem_powerset] at hR
    rw [← Finset.sum_mul]
    have hbij :
        (∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card)) =
        ∑ D ∈ (S \ R).powerset, (-1 : ℝ) ^ D.card := by
      refine Finset.sum_bij (fun T _ ↦ T \ R) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact Finset.sdiff_subset_sdiff hT.1 Finset.Subset.rfl
      · intro T₁ hT₁ T₂ hT₂ h12
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
        have h := congrArg (R ∪ ·) h12
        simpa [Finset.union_sdiff_of_subset hT₁.2, Finset.union_sdiff_of_subset hT₂.2] using h
      · intro D hD
        rw [Finset.mem_powerset] at hD
        refine ⟨R ∪ D, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset hR (hD.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · exact Finset.union_sdiff_cancel_left
            (Finset.disjoint_of_subset_right hD disjoint_sdiff_self_right)
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.card_sdiff_of_subset hT.2]
    have hpow_real :
        (∑ D ∈ (S \ R).powerset, (-1 : ℝ) ^ D.card) = if S \ R = ∅ then 1 else 0 := by
      exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := S \ R))
    rw [hbij, hpow_real]
    by_cases hRS : R = S
    · subst hRS; simp
    · have hne : S \ R ≠ ∅ := by
        intro h0
        rw [Finset.sdiff_eq_empty_iff_subset] at h0
        exact hRS (Finset.Subset.antisymm hR h0)
      simp [hne, hRS]
  rw [Finset.sum_congr rfl hinner]
  simp

/-- **Shapley Uniqueness** (Section III, lines 189–208): `shapleyValue` is the unique payoff
rule on `GameTheory.CooperativeGame α` satisfying the four axioms of Efficiency
(`IsEfficientPayoff`), Equal Treatment (`HasEqualTreatment`), Null Player
(`HasNullPlayerProperty`), and Additivity (`IsAdditivePayoff`), proved directly by decomposing
$G$ into Harsanyi-dividend unanimity games. -/
theorem shapleyValue_unique {α : Type*} [Fintype α] [DecidableEq α]
    (Φ : GameTheory.CooperativeGame α → α → ℝ)
    (hEff : IsEfficientPayoff Φ)
    (hSym : HasEqualTreatment Φ)
    (hNull : HasNullPlayerProperty Φ)
    (hAdd : IsAdditivePayoff Φ)
    (G : GameTheory.CooperativeGame α) (i : α) :
    Φ G i = shapleyValue G i := by
  have hdec := eq_finsetGameSum_harsanyiTerm G
  conv_lhs => rw [hdec, additive_finsetGameSum hAdd]
  conv_rhs => rw [hdec, additive_finsetGameSum isAdditivePayoff_shapleyValue]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [payoff_harsanyiTerm_eq hEff hSym hNull hAdd G T i,
    payoff_harsanyiTerm_eq isEfficientPayoff_shapleyValue hasEqualTreatment_shapleyValue
      hasNullPlayerProperty_shapleyValue isAdditivePayoff_shapleyValue G T i]

/-- Linear-allocation bridge connecting `shapleyValue` to `GameTheory.eq_shapleyValue_of_axioms`
in `PaperLib.Optimization.GameTheory.CooperativeGame`. -/
theorem shapleyValue_eq_of_linear_axioms {α : Type*} [Fintype α] [DecidableEq α]
    (Φ : (Finset α → ℝ) → (α → ℝ))
    (hSym : ∀ U, GameTheory.IsSymmetricAllocation U (Φ U))
    (hEff : ∀ U, GameTheory.IsEfficientAllocation U (Φ U))
    (hDum : ∀ U, GameTheory.IsDummyAllocation U (Φ U))
    (hLin : GameTheory.IsLinearAllocation Φ)
    (G : GameTheory.CooperativeGame α) (i : α) :
    Φ (⇑G) i = shapleyValue G i := by
  rw [shapleyValue_eq_gameTheory]
  exact GameTheory.eq_shapleyValue_of_axioms Φ hSym hEff hDum hLin (⇑G) i

/-! ### Section IV: Weighted voting games and the Alice–Bob–Charley example -/

/-- The weighted voting game with player voting weights
$w : \alpha \to \mathbb{R}$ and positive vote threshold $q > 0$, where $V(S) = 1$ if
$\sum_{j \in S} w_j \ge q$ and $0$ otherwise. -/
noncomputable def weightedVotingGame {α : Type*} (w : α → ℝ) (q : ℝ) (hq : 0 < q) :
    GameTheory.CooperativeGame α where
  val S := if q ≤ ∑ j ∈ S, w j then 1 else 0
  val_empty := by
    rw [Finset.sum_empty, ite_eq_right_iff]
    intro hle
    exact False.elim ((not_le.mpr hq) hle)

@[simp]
lemma weightedVotingGame_apply {α : Type*} (w : α → ℝ) (q : ℝ) (hq : 0 < q) (S : Finset α) :
    weightedVotingGame w q hq S = if q ≤ ∑ j ∈ S, w j then 1 else 0 := by rfl

/-- Every weighted voting game with non-negative player weights is monotonic
(Section IV, line 280). -/
theorem isMonotonic_weightedVotingGame {α : Type*} [DecidableEq α] (w : α → ℝ) (q : ℝ)
    (hq : 0 < q) (hw : ∀ j : α, 0 ≤ w j) :
    IsMonotonic (weightedVotingGame w q hq) := by
  rw [isMonotonic_iff_monotone]
  intro S T hST
  simp only [weightedVotingGame_apply]
  split_ifs with hS hT hT
  · exact le_rfl
  · exfalso
    have hle : ∑ j ∈ S, w j ≤ ∑ j ∈ T, w j :=
      Finset.sum_le_sum_of_subset_of_nonneg hST (fun j _ _ ↦ hw j)
    linarith
  · norm_num
  · exact le_rfl

/-- In a weighted voting game, player $i$ has a deciding vote for coalition
$S \subseteq F \setminus \{i\}$ ($V(S \cup \{i\}) - V(S) = 1$) if and only if
$q - w_i \le \sum_{j \in S} w_j < q$. -/
theorem marginalContribution_weightedVotingGame_eq_one_iff {α : Type*} [DecidableEq α]
    (w : α → ℝ) (q : ℝ) (hq : 0 < q) {i : α} {S : Finset α} (hiS : i ∉ S) :
    marginalContribution (weightedVotingGame w q hq) i S = 1 ↔
      q - w i ≤ ∑ j ∈ S, w j ∧ ∑ j ∈ S, w j < q := by
  simp only [marginalContribution_def, weightedVotingGame_apply, Finset.sum_insert hiS]
  split_ifs with h1 h2 h2
  · constructor
    · intro h
      norm_num at h
    · rintro ⟨_, hlt⟩
      exact False.elim ((not_lt.mpr h2) hlt)
  · simp only [sub_zero, true_iff]
    exact ⟨by linarith, lt_of_not_ge h2⟩
  · constructor
    · intro h
      norm_num at h
    · rintro ⟨_, hlt⟩
      exact False.elim ((not_lt.mpr h2) hlt)
  · constructor
    · intro h
      norm_num at h
    · rintro ⟨hle, _⟩
      exact False.elim (h1 (by linarith))

/-- The voting weights $(w_0, w_1, w_2) = (3, 2, 1)$ for Alice ($0$), Bob ($1$), and
Charley ($2$) in the guiding example of Section IV. -/
def chineseFoodWeights : Fin 3 → ℝ
  | 0 => 3
  | 1 => 2
  | 2 => 1

/-- The voting threshold $q = 4$ in the guiding example of Section IV. -/
def chineseFoodThreshold : ℝ := 4

@[simp]
lemma chineseFoodWeights_zero : chineseFoodWeights 0 = 3 := by rfl

@[simp]
lemma chineseFoodWeights_one : chineseFoodWeights 1 = 2 := by rfl

@[simp]
lemma chineseFoodWeights_two : chineseFoodWeights 2 = 1 := by rfl

@[simp]
lemma chineseFoodThreshold_def : chineseFoodThreshold = 4 := by rfl

lemma chineseFoodThreshold_pos : 0 < chineseFoodThreshold := by
  norm_num [chineseFoodThreshold]

lemma chineseFoodWeights_nonneg (j : Fin 3) : 0 ≤ chineseFoodWeights j := by
  fin_cases j <;> norm_num [chineseFoodWeights]

/-- The three-player weighted voting game of Alice ($0$), Bob ($1$), and Charley ($2$)
from Section IV. -/
noncomputable def chineseFoodGame : GameTheory.CooperativeGame (Fin 3) :=
  weightedVotingGame chineseFoodWeights chineseFoodThreshold chineseFoodThreshold_pos

theorem isMonotonic_chineseFoodGame : IsMonotonic chineseFoodGame :=
  isMonotonic_weightedVotingGame chineseFoodWeights chineseFoodThreshold
    chineseFoodThreshold_pos chineseFoodWeights_nonneg

lemma chineseFoodGame_empty : chineseFoodGame ∅ = 0 :=
  chineseFoodGame.apply_empty

@[simp]
lemma chineseFoodGame_singleton_zero : chineseFoodGame {0} = 0 := by
  norm_num [chineseFoodGame]

@[simp]
lemma chineseFoodGame_singleton_one : chineseFoodGame {1} = 0 := by
  norm_num [chineseFoodGame]

@[simp]
lemma chineseFoodGame_singleton_two : chineseFoodGame {2} = 0 := by
  norm_num [chineseFoodGame]

@[simp]
lemma chineseFoodGame_pair_zero_one : chineseFoodGame {0, 1} = 1 := by
  have hne : (0 : Fin 3) ≠ 1 := by decide
  norm_num [chineseFoodGame, hne]

@[simp]
lemma chineseFoodGame_pair_zero_two : chineseFoodGame {0, 2} = 1 := by
  have hne : (0 : Fin 3) ≠ 2 := by decide
  norm_num [chineseFoodGame, hne]

@[simp]
lemma chineseFoodGame_pair_one_two : chineseFoodGame {1, 2} = 0 := by
  have hne : (1 : Fin 3) ≠ 2 := by decide
  norm_num [chineseFoodGame, hne]

@[simp]
lemma chineseFoodGame_univ : chineseFoodGame Finset.univ = 1 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]
  have h012 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [chineseFoodGame, h012, h12]

/-- Alice's ($i = 0$) Shapley value in the three-player voting game is $\Phi_0 = \frac{2}{3}$
(Section IV, line 305). -/
theorem shapleyValue_chineseFoodGame_zero :
    shapleyValue chineseFoodGame 0 = 2 / 3 := by
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have hpow :
      ({1, 2} : Finset (Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
  have hcard : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  rw [shapleyValue_def, herase, hcard, hpow]
  have h1 : (∅ : Finset (Fin 3)) ∉ ({ {1}, {2}, {1, 2} } : Finset (Finset (Fin 3))) := by decide
  have h2 : ({1} : Finset (Fin 3)) ∉ ({ {2}, {1, 2} } : Finset (Finset (Fin 3))) := by decide
  have h3 : ({2} : Finset (Fin 3)) ∉ ({ {1, 2} } : Finset (Finset (Fin 3))) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  have hins12 : (insert (0 : Fin 3) ({1, 2} : Finset (Fin 3))) = Finset.univ := by decide
  have hcard1 : ({1} : Finset (Fin 3)).card = 1 := by decide
  have hcard2 : ({2} : Finset (Fin 3)).card = 1 := by decide
  rw [Finset.card_empty, hcard1, hcard2, hcard, hins12]
  simp only [Finset.insert_empty, chineseFoodGame_singleton_zero, chineseFoodGame_empty,
    chineseFoodGame_pair_zero_one, chineseFoodGame_singleton_one, chineseFoodGame_pair_zero_two,
    chineseFoodGame_singleton_two, chineseFoodGame_univ, chineseFoodGame_pair_one_two]
  norm_num [shapleyWeight_def]

/-- Bob ($i = 1$) and Charley ($i = 2$) are symmetric players in `chineseFoodGame`
(Section IV, lines 256–257). -/
lemma isSymmetricPlayers_chineseFoodGame_one_two :
    IsSymmetricPlayers chineseFoodGame 1 2 := by
  intro S h1 h2
  have hsub : S ⊆ ({0} : Finset (Fin 3)) := by
    intro x hx
    fin_cases x
    · simp
    · exact False.elim (h1 hx)
    · exact False.elim (h2 hx)
  rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
  · simp
  · have h10 : (insert (1 : Fin 3) ({0} : Finset (Fin 3))) = {0, 1} := by decide
    have h20 : (insert (2 : Fin 3) ({0} : Finset (Fin 3))) = {0, 2} := by decide
    rw [h10, h20, chineseFoodGame_pair_zero_one, chineseFoodGame_pair_zero_two]

/-- Bob's ($i = 1$) Shapley value in the three-player voting game is $\Phi_1 = \frac{1}{6}$
(Section IV, line 311). -/
theorem shapleyValue_chineseFoodGame_one :
    shapleyValue chineseFoodGame 1 = 1 / 6 := by
  have hsum := sum_shapleyValue_eq_grandCoalition chineseFoodGame
  have huniv :
      (∑ i : Fin 3, shapleyValue chineseFoodGame i) =
        shapleyValue chineseFoodGame 0 + shapleyValue chineseFoodGame 1 +
          shapleyValue chineseFoodGame 2 := by
    rw [Fin.sum_univ_three]
  have hsymm :=
    shapleyValue_eq_of_isSymmetricPlayers isSymmetricPlayers_chineseFoodGame_one_two
  rw [huniv, shapleyValue_chineseFoodGame_zero, ← hsymm, chineseFoodGame_univ] at hsum
  linarith

/-- Charley's ($i = 2$) Shapley value in the three-player voting game is $\Phi_2 = \frac{1}{6}$
(Section IV, line 311). -/
theorem shapleyValue_chineseFoodGame_two :
    shapleyValue chineseFoodGame 2 = 1 / 6 := by
  rw [← shapleyValue_eq_of_isSymmetricPlayers isSymmetricPlayers_chineseFoodGame_one_two,
    shapleyValue_chineseFoodGame_one]

/-- Exact match witness confirming `chineseFoodGame` reproduces `GameTheory.gloveGameFinThree`
in `PaperLib` (`PaperLib.Optimization.GameTheory.CooperativeGame`). -/
theorem chineseFoodGame_eq_gloveGameFinThree (S : Finset (Fin 3)) :
    chineseFoodGame S = GameTheory.gloveGameFinThree S := by
  rw [GameTheory.gloveGameFinThree_apply]
  simp only [chineseFoodGame, weightedVotingGame_apply, chineseFoodThreshold_def]
  have hpow : S ∈ (Finset.univ : Finset (Fin 3)).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ S)
  have hlist :
      (Finset.univ : Finset (Fin 3)).powerset =
        {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [hlist] at hpow
  rcases Finset.mem_insert.mp hpow with rfl | hpow
  · norm_num
  rcases Finset.mem_insert.mp hpow with rfl | hpow
  · norm_num
  rcases Finset.mem_insert.mp hpow with rfl | hpow
  · norm_num
  rcases Finset.mem_insert.mp hpow with rfl | hpow
  · norm_num
  rcases Finset.mem_insert.mp hpow with rfl | hpow
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp [h01]; norm_num
  rcases Finset.mem_insert.mp hpow with rfl | hpow
  · have h02 : (0 : Fin 3) ≠ 2 := by decide
    simp [h02]; norm_num
  rcases Finset.mem_insert.mp hpow with rfl | hpow
  · have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp [h12]; norm_num
  · rw [Finset.mem_singleton] at hpow; subst hpow
    have h012 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp [h012, h12]; norm_num

/-! ### Section III source erratum (`main.tex:193`) -/

/-- Counterexample to the literal Section III efficiency sum $\sum_{i=1}^n \Phi(G)_i = V(F)$
(`main.tex:193`), which omits player $i = 0$ from $F = \{0, 1, \dots, n\}$: for
`chineseFoodGame`, summing over $i \in \{1, 2\}$ gives $1/3 \ne 1 = V(F)$. -/
theorem chineseFoodGame_sum_from_one_ne_grandCoalition :
    (∑ j : Fin 2, shapleyValue chineseFoodGame j.succ) = 1 / 3 ∧
      chineseFoodGame Finset.univ = 1 ∧
      ∑ j : Fin 2, shapleyValue chineseFoodGame j.succ ≠ chineseFoodGame Finset.univ := by
  have hsum : (∑ j : Fin 2, shapleyValue chineseFoodGame j.succ) = 1 / 3 := by
    rw [Fin.sum_univ_two]
    change shapleyValue chineseFoodGame 1 + shapleyValue chineseFoodGame 2 = 1 / 3
    rw [shapleyValue_chineseFoodGame_one, shapleyValue_chineseFoodGame_two]
    norm_num
  refine ⟨hsum, chineseFoodGame_univ, ?_⟩
  rw [hsum, chineseFoodGame_univ]
  norm_num

/-- Refutation of the universal claim $\sum_{i=1}^n \Phi(G)_i = V(F)$ from `main.tex:193`
(repaired in `sum_shapleyValue_eq_grandCoalition` by summing over all $i \in F$, including
$i = 0$). -/
theorem not_efficiency_sum_from_one :
    ¬ (∀ (n : ℕ) (G : GameTheory.CooperativeGame (Fin (n + 1))),
        ∑ j : Fin n, shapleyValue G j.succ = G Finset.univ) := by
  intro h
  exact chineseFoodGame_sum_from_one_ne_grandCoalition.2.2 (h 2 chineseFoodGame)

end Papers.arxiv_2301_04727
