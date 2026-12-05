module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián C. Cano, Carlos A. Di Prisco,
   "Topological games in Ramsey spaces", arXiv:2305.09611 (v2),
   https://arxiv.org/abs/2305.09611v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.StrictFinitization

/-!
# Abstract Kastanas Game on Axiomatized Topological Ramsey Spaces

Formalizes the abstract Kastanas game on axiomatized topological Ramsey spaces and proves the
characterization of winning strategies for Player I under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_09611.absLastApprox`, `absLastObj`, `IsLegalAbsHistory`,
  `IsLegalAbsStrategyI`, `IsLegalAbsStrategyII`, `IsLegalAbsRun`, `absPrefix`,
  `isGenFusionSeq_of_isLegalAbsRun`, `absOutcome`, `absOutcome_mem_matSet`,
  `absOutcome_mem_matSet_zero`, `absOutcome_mem_cyl`, `absOutcome_eq_of_forall_approx`,
  `iInter_cyl_absOutcome`
- `Papers.arxiv_2305_09611.RunFollowsAbsStrategyI`, `RunFollowsAbsStrategyII`,
  `PlayerIHasWinningStrategyAbs`, `PlayerIIHasWinningStrategyAbs`, `IsDeterminedAbs`,
  `exists_absRun_of_strategies`, `not_both_winning_abs`, `strategy_I`

## Source correspondence

- `Topological_games_in_Ramsey_spaces__final_version_.tex`
  (`arXiv:2305.09611v2`), Section 5.1 (Definition 5.1 & Proposition 5.2, lines 782–954).
-/

public section

namespace Papers.arxiv_2305_09611

open Descriptive PaperLib.SetTheory.Ramsey PaperLib.SetTheory.Ramsey.TopologicalRamseySpace Set

universe u v

variable {R : Type u} {AR : Type v}

/-! ### Abstract Kastanas Game -/

/-- Most recent finite approximation in a reverse-chronological history, defaulting to `a₀`. -/
def absLastApprox (a₀ : AR) : List (R × AR × R) → AR
  | [] => a₀
  | (_, a, _) :: _ => a

/-- Simplification of `absLastApprox` on the empty history. -/
@[simp, grind =] lemma absLastApprox_nil (a₀ : AR) :
    absLastApprox a₀ ([] : List (R × AR × R)) = a₀ := by rfl

/-- Simplification of `absLastApprox` on a non-empty history. -/
@[simp, grind =] lemma absLastApprox_cons (a₀ : AR) (A : R) (a : AR) (B : R)
    (h : List (R × AR × R)) : absLastApprox a₀ ((A, a, B) :: h) = a := by rfl

/-- Projection form of `absLastApprox` on a cons history. -/
lemma absLastApprox_cons_prod (a₀ : AR) (p : R × AR × R) (h : List (R × AR × R)) :
    absLastApprox a₀ (p :: h) = p.2.1 := by rcases p with ⟨_, _, _⟩; rfl

/-- Most recent object in a reverse-chronological history, defaulting to `B₀`. -/
def absLastObj (B₀ : R) : List (R × AR × R) → R
  | [] => B₀
  | (_, _, B) :: _ => B

/-- Simplification of `absLastObj` on the empty history. -/
@[simp, grind =] lemma absLastObj_nil (B₀ : R) :
    absLastObj B₀ ([] : List (R × AR × R)) = B₀ := by rfl

/-- Simplification of `absLastObj` on a non-empty history. -/
@[simp, grind =] lemma absLastObj_cons (B₀ : R) (A : R) (a : AR) (B : R)
    (h : List (R × AR × R)) : absLastObj B₀ ((A, a, B) :: h) = B := by rfl

/-- Projection form of `absLastObj` on a cons history. -/
lemma absLastObj_cons_prod (B₀ : R) (p : R × AR × R) (h : List (R × AR × R)) :
    absLastObj B₀ (p :: h) = p.2.2 := by rcases p with ⟨_, _, _⟩; rfl

/-- Finite reverse-chronological prefix of the first `k` rounds of `(A, a, B)`. -/
def absPrefix (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R) : ℕ → List (R × AR × R)
  | 0 => []
  | k + 1 => (A (k + 1), a (k + 1), B (k + 1)) :: absPrefix A a B k

/-- The `0`-round prefix is empty. -/
@[simp, grind =] lemma absPrefix_zero (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R) :
    absPrefix A a B 0 = [] := by rfl

/-- Recursive unfolding of `absPrefix` at `k + 1`. -/
@[simp, grind =] lemma absPrefix_succ (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R) (k : ℕ) :
    absPrefix A a B (k + 1) = (A (k + 1), a (k + 1), B (k + 1)) :: absPrefix A a B k := by rfl

/-- The last approximation recorded in `absPrefix A a B k` is `a k` when `a 0 = a₀`. -/
@[simp, grind =] lemma absLastApprox_absPrefix {a₀ : AR} {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R}
    (ha0 : a 0 = a₀) (k : ℕ) : absLastApprox a₀ (absPrefix A a B k) = a k := by
  cases k with | zero => simp [ha0] | succ k => simp

/-- The last object recorded in `absPrefix A a B k` is `B k` when `B 0 = B₀`. -/
@[simp, grind =] lemma absLastObj_absPrefix {B₀ : R} {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R}
    (hB0 : B 0 = B₀) (k : ℕ) : absLastObj B₀ (absPrefix A a B k) = B k := by
  cases k with | zero => simp [hB0] | succ k => simp

/-- The length of `absPrefix A a B k` is `k`. -/
@[simp, grind =] lemma absPrefix_length (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R) (k : ℕ) :
    (absPrefix A a B k).length = k := by
  induction k with | zero => simp | succ k ih => simp [ih]

/-- Predicate expressing that run `(A, a, B)` follows Player I strategy `σ`. -/
def RunFollowsAbsStrategyI (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R)
    (σ : List (R × AR × R) → R) : Prop :=
  ∀ k : ℕ, A (k + 1) = σ (absPrefix A a B k)

/-- Definitional unfolding of `RunFollowsAbsStrategyI`. -/
lemma runFollowsAbsStrategyI_def (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R)
    (σ : List (R × AR × R) → R) : RunFollowsAbsStrategyI A a B σ =
      (∀ k : ℕ, A (k + 1) = σ (absPrefix A a B k)) := by rfl

/-- Characterization of `RunFollowsAbsStrategyI`. -/
@[simp, grind =] lemma runFollowsAbsStrategyI_iff {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R}
    {σ : List (R × AR × R) → R} : RunFollowsAbsStrategyI A a B σ ↔
      ∀ k : ℕ, A (k + 1) = σ (absPrefix A a B k) := by rfl

/-- Predicate expressing that run `(A, a, B)` follows Player II strategy `τ`. -/
def RunFollowsAbsStrategyII (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R)
    (τ : List (R × AR × R) → R → AR × R) : Prop :=
  ∀ k : ℕ, (a (k + 1), B (k + 1)) = τ (absPrefix A a B k) (A (k + 1))

/-- Definitional unfolding of `RunFollowsAbsStrategyII`. -/
lemma runFollowsAbsStrategyII_def (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R)
    (τ : List (R × AR × R) → R → AR × R) : RunFollowsAbsStrategyII A a B τ =
      (∀ k : ℕ, (a (k + 1), B (k + 1)) = τ (absPrefix A a B k) (A (k + 1))) := by rfl

/-- Characterization of `RunFollowsAbsStrategyII`. -/
@[simp, grind =] lemma runFollowsAbsStrategyII_iff {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R}
    {τ : List (R × AR × R) → R → AR × R} : RunFollowsAbsStrategyII A a B τ ↔
      ∀ k : ℕ, (a (k + 1), B (k + 1)) = τ (absPrefix A a B k) (A (k + 1)) := by rfl

section Game

variable [Preorder R] [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR]

/-- Legality predicate for finite reverse-chronological histories starting at `[a₀, B₀]`. -/
def IsLegalAbsHistory (a₀ : AR) (B₀ : R) : List (R × AR × R) → Prop
  | [] => True
  | (A, a, B) :: h => IsLegalAbsHistory a₀ B₀ h ∧
      A ∈ matSet (absLastApprox a₀ h) (absLastObj B₀ h) ∧
      IsStrictInitSegAR R (absLastApprox a₀ h) a ∧
      lengthAR R a = lengthAR R (absLastApprox a₀ h) + 1 ∧ B ∈ matSet a A

/-- The empty history is always legal in the abstract Kastanas game. -/
@[simp, grind .] lemma isLegalAbsHistory_nil (a₀ : AR) (B₀ : R) :
    IsLegalAbsHistory a₀ B₀ ([] : List (R × AR × R)) := by trivial

/-- Characterization of legality for a non-empty reverse-chronological history. -/
@[simp, grind =] lemma isLegalAbsHistory_cons (a₀ : AR) (B₀ : R)
    (A : R) (a : AR) (B : R) (h : List (R × AR × R)) : IsLegalAbsHistory a₀ B₀
      ((A, a, B) :: h) ↔ IsLegalAbsHistory a₀ B₀ h ∧ A ∈ matSet (absLastApprox a₀ h)
      (absLastObj B₀ h) ∧ IsStrictInitSegAR R (absLastApprox a₀ h) a ∧
      lengthAR R a = lengthAR R (absLastApprox a₀ h) + 1 ∧ B ∈ matSet a A := by rfl

/-- Projection form of `isLegalAbsHistory_cons`. -/
lemma isLegalAbsHistory_cons_prod (a₀ : AR) (B₀ : R)
    (p : R × AR × R) (h : List (R × AR × R)) : IsLegalAbsHistory a₀ B₀ (p :: h) ↔
      IsLegalAbsHistory a₀ B₀ h ∧ p.1 ∈ matSet (absLastApprox a₀ h) (absLastObj B₀ h) ∧
      IsStrictInitSegAR R (absLastApprox a₀ h) p.2.1 ∧
      lengthAR R p.2.1 = lengthAR R (absLastApprox a₀ h) + 1 ∧ p.2.2 ∈ matSet p.2.1 p.1 := by
  rcases p with ⟨A, a, B⟩; exact isLegalAbsHistory_cons a₀ B₀ A a B h

/-- Legality of a Player I strategy `σ` in the abstract Kastanas game on `[a₀, B₀]`. -/
def IsLegalAbsStrategyI (a₀ : AR) (B₀ : R) (σ : List (R × AR × R) → R) : Prop :=
  ∀ h, IsLegalAbsHistory a₀ B₀ h → σ h ∈ matSet (absLastApprox a₀ h) (absLastObj B₀ h)

/-- Definitional unfolding of `IsLegalAbsStrategyI`. -/
lemma isLegalAbsStrategyI_def (a₀ : AR) (B₀ : R) (σ : List (R × AR × R) → R) :
    IsLegalAbsStrategyI a₀ B₀ σ =
      (∀ h, IsLegalAbsHistory a₀ B₀ h →
        σ h ∈ matSet (absLastApprox a₀ h) (absLastObj B₀ h)) := by rfl

/-- Characterization of `IsLegalAbsStrategyI`. -/
@[simp, grind =] lemma isLegalAbsStrategyI_iff {a₀ : AR} {B₀ : R}
    {σ : List (R × AR × R) → R} : IsLegalAbsStrategyI a₀ B₀ σ ↔
      ∀ h, IsLegalAbsHistory a₀ B₀ h →
        σ h ∈ matSet (absLastApprox a₀ h) (absLastObj B₀ h) := by rfl

/-- Legality of a Player II strategy `τ` in the abstract Kastanas game on `[a₀, B₀]`. -/
def IsLegalAbsStrategyII (a₀ : AR) (B₀ : R)
    (τ : List (R × AR × R) → R → AR × R) : Prop :=
  ∀ h A, IsLegalAbsHistory a₀ B₀ h → A ∈ matSet (absLastApprox a₀ h) (absLastObj B₀ h) →
    IsStrictInitSegAR R (absLastApprox a₀ h) (τ h A).1 ∧
      lengthAR R (τ h A).1 = lengthAR R (absLastApprox a₀ h) + 1 ∧
      (τ h A).2 ∈ matSet (τ h A).1 A

/-- Definitional unfolding of `IsLegalAbsStrategyII`. -/
lemma isLegalAbsStrategyII_def (a₀ : AR) (B₀ : R)
    (τ : List (R × AR × R) → R → AR × R) : IsLegalAbsStrategyII a₀ B₀ τ = (∀ h A,
      IsLegalAbsHistory a₀ B₀ h → A ∈ matSet (absLastApprox a₀ h) (absLastObj B₀ h) →
      IsStrictInitSegAR R (absLastApprox a₀ h) (τ h A).1 ∧ lengthAR R (τ h A).1 =
        lengthAR R (absLastApprox a₀ h) + 1 ∧ (τ h A).2 ∈ matSet (τ h A).1 A) := by rfl

/-- Characterization of `IsLegalAbsStrategyII`. -/
@[simp, grind =] lemma isLegalAbsStrategyII_iff {a₀ : AR} {B₀ : R}
    {τ : List (R × AR × R) → R → AR × R} : IsLegalAbsStrategyII a₀ B₀ τ ↔ ∀ h A,
      IsLegalAbsHistory a₀ B₀ h → A ∈ matSet (absLastApprox a₀ h) (absLastObj B₀ h) →
      IsStrictInitSegAR R (absLastApprox a₀ h) (τ h A).1 ∧ lengthAR R (τ h A).1 =
        lengthAR R (absLastApprox a₀ h) + 1 ∧ (τ h A).2 ∈ matSet (τ h A).1 A := by rfl

/-- Legality predicate for an infinite run `(A, a, B)` of the abstract Kastanas game on
`[a₀, B₀]`. -/
def IsLegalAbsRun (a₀ : AR) (B₀ : R) (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R) : Prop :=
  a 0 = a₀ ∧ B 0 = B₀ ∧ ∀ k, A (k + 1) ∈ matSet (a k) (B k) ∧
    IsStrictInitSegAR R (a k) (a (k + 1)) ∧ lengthAR R (a (k + 1)) = lengthAR R (a k) + 1 ∧
    B (k + 1) ∈ matSet (a (k + 1)) (A (k + 1))

/-- Definitional unfolding of `IsLegalAbsRun`. -/
lemma isLegalAbsRun_def (a₀ : AR) (B₀ : R) (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R) :
    IsLegalAbsRun a₀ B₀ A a B =
      (a 0 = a₀ ∧ B 0 = B₀ ∧ ∀ k, A (k + 1) ∈ matSet (a k) (B k) ∧
        IsStrictInitSegAR R (a k) (a (k + 1)) ∧ lengthAR R (a (k + 1)) = lengthAR R (a k) + 1 ∧
        B (k + 1) ∈ matSet (a (k + 1)) (A (k + 1))) := by rfl

/-- Characterization of `IsLegalAbsRun`. -/
@[simp, grind =] lemma isLegalAbsRun_iff {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} : IsLegalAbsRun a₀ B₀ A a B ↔
      a 0 = a₀ ∧ B 0 = B₀ ∧ ∀ k, A (k + 1) ∈ matSet (a k) (B k) ∧
        IsStrictInitSegAR R (a k) (a (k + 1)) ∧ lengthAR R (a (k + 1)) = lengthAR R (a k) + 1 ∧
        B (k + 1) ∈ matSet (a (k + 1)) (A (k + 1)) := by rfl

/-- Every finite prefix of a legal run is a legal history. -/
@[grind .] lemma absPrefix_legal {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} (hrun : IsLegalAbsRun a₀ B₀ A a B) (k : ℕ) :
    IsLegalAbsHistory a₀ B₀ (absPrefix A a B k) := by
  obtain ⟨ha0, hB0, hstep⟩ := isLegalAbsRun_iff.mp hrun
  induction k with | zero => trivial | succ k ih =>
  rw [absPrefix_succ, isLegalAbsHistory_cons, absLastApprox_absPrefix ha0 k,
    absLastObj_absPrefix hB0 k]
  exact ⟨ih, hstep k⟩

/-- A run whose `k + 1`-prefixes are all legal histories is a legal run. -/
lemma isLegalAbsRun_of_absPrefix_legal {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} (ha0 : a 0 = a₀) (hB0 : B 0 = B₀)
    (hpref : ∀ k : ℕ, IsLegalAbsHistory a₀ B₀ (absPrefix A a B (k + 1))) :
    IsLegalAbsRun a₀ B₀ A a B := isLegalAbsRun_iff.mpr ⟨ha0, hB0, fun k ↦ by
  have hk := (isLegalAbsHistory_cons a₀ B₀ _ _ _ _).mp (absPrefix_succ A a B k ▸ hpref k)
  simpa [absLastApprox_absPrefix ha0 k, absLastObj_absPrefix hB0 k] using hk.2⟩

/-- A legal run induces a general fusion sequence `{[|a_{k+1}|, B_{k+1}]}`. -/
theorem isGenFusionSeq_of_isLegalAbsRun {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} (hrun : IsLegalAbsRun a₀ B₀ A a B) :
    IsGenFusionSeq (fun k ↦ lengthAR R (a (k + 1))) (fun k ↦ B (k + 1)) := by
  obtain ⟨_, _, hstep⟩ := isLegalAbsRun_iff.mp hrun
  refine isGenFusionSeq_iff.mpr ⟨strictMono_nat_of_lt_succ fun k ↦
    ((hstep (k + 1)).2.2.1).symm ▸ Nat.lt_succ_self _, fun k ↦ ?_⟩
  obtain ⟨hA2, hseg2, -, hB2⟩ := hstep (k + 1)
  obtain ⟨-, -, -, hB1⟩ := hstep k
  have hB2' := mem_matSet_iff_le_and_approx_lengthAR.mp hB2
  have hB1' := mem_matSet_iff_le_and_approx_lengthAR.mp hB1
  exact mem_approxSet_iff.mpr ⟨le_trans hB2'.1 (mem_matSet_iff_le_and_approx_lengthAR.mp hA2).1,
    ((isInitSegAR_iff_forall.mp hseg2.isInitSegAR).2 (B (k + 2)) hB2'.2).trans hB1'.2.symm⟩

/-- Canonical outcome of a legal run, defined as the fusion limit of `{[|a_{k+1}|, B_{k+1}]}`. -/
noncomputable def absOutcome {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} (hrun : IsLegalAbsRun a₀ B₀ A a B) : R :=
  (isGenFusionSeq_of_isLegalAbsRun hrun).limit

/-- Definitional unfolding of `absOutcome`. -/
lemma absOutcome_def {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} (hrun : IsLegalAbsRun a₀ B₀ A a B) :
    absOutcome hrun = (isGenFusionSeq_of_isLegalAbsRun hrun).limit := by rfl

/-- The outcome of a legal run lies in `[a k, B k]` for every `k`. -/
theorem absOutcome_mem_matSet {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} (hrun : IsLegalAbsRun a₀ B₀ A a B) (k : ℕ) :
    absOutcome hrun ∈ matSet (a k) (B k) := by
  obtain ⟨_, _, hstep⟩ := isLegalAbsRun_iff.mp hrun
  have hmem_succ (m : ℕ) : absOutcome hrun ∈ matSet (a (m + 1)) (B (m + 1)) := by
    have ham := (mem_matSet_iff_le_and_approx_lengthAR.mp (hstep m).2.2.2).2
    simpa only [absOutcome_def, approxSet_def, ham] using
      (isGenFusionSeq_of_isLegalAbsRun hrun).limit_mem m
  cases k with
  | succ k => exact hmem_succ k
  | zero =>
    obtain ⟨hA1, hseg1, -, hB1⟩ := hstep 0
    exact matSet_subset_matSet_of_isInitSegAR hseg1.isInitSegAR
      (le_trans (mem_matSet_iff_le_and_approx_lengthAR.mp hB1).1
        (mem_matSet_iff_le_and_approx_lengthAR.mp hA1).1)
      (hmem_succ 0)

/-- The outcome of a legal run lies in the initial basic open set `[a₀, B₀]`. -/
theorem absOutcome_mem_matSet_zero {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} (hrun : IsLegalAbsRun a₀ B₀ A a B) :
    absOutcome hrun ∈ matSet a₀ B₀ :=
  (isLegalAbsRun_iff.mp hrun).1 ▸ (isLegalAbsRun_iff.mp hrun).2.1 ▸
    absOutcome_mem_matSet hrun 0

/-- The outcome of a legal run lies in the cylinder `{X : R | approx (lengthAR R (a k)) X = a k}`
for every `k`. -/
theorem absOutcome_mem_cyl {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} (hrun : IsLegalAbsRun a₀ B₀ A a B) (k : ℕ) :
    absOutcome hrun ∈ {X : R | approx (lengthAR R (a k)) X = a k} :=
  (mem_matSet_iff_le_and_approx_lengthAR.mp (absOutcome_mem_matSet hrun k)).2

/-- Any element matching every approximation `a k` along a legal run equals `absOutcome hrun`. -/
theorem absOutcome_eq_of_forall_approx {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} (hrun : IsLegalAbsRun a₀ B₀ A a B)
    {X : R} (hX : ∀ k : ℕ, approx (lengthAR R (a k)) X = a k) :
    X = absOutcome hrun := by
  have hlen : ∀ k : ℕ, k ≤ lengthAR R (a k) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [((isLegalAbsRun_iff.mp hrun).2.2 k).2.2.1]
      exact Nat.succ_le_succ ih
  refine eq_of_forall_approx_eq fun n ↦ ?_
  have hEq : approx (lengthAR R (a n)) X = approx (lengthAR R (a n)) (absOutcome hrun) :=
    (hX n).trans (mem_matSet_iff_le_and_approx_lengthAR.mp (absOutcome_mem_matSet hrun n)).2.symm
  exact approx_eq_of_approx_eq_of_le hEq (hlen n)

/-- The intersection of all cylinders `{X : R | approx (lengthAR R (a k)) X = a k}` along a legal
run is `{absOutcome hrun}`. -/
theorem iInter_cyl_absOutcome {a₀ : AR} {B₀ : R}
    {A : ℕ → R} {a : ℕ → AR} {B : ℕ → R} (hrun : IsLegalAbsRun a₀ B₀ A a B) :
    (⋂ k : ℕ, {X : R | approx (lengthAR R (a k)) X = a k}) = {absOutcome hrun} := by
  ext X
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨absOutcome_eq_of_forall_approx hrun, fun h k ↦ h ▸ absOutcome_mem_cyl hrun k⟩

/-- Player I has a winning strategy in the abstract Kastanas game on `[a₀, B₀]` for `X`. -/
def PlayerIHasWinningStrategyAbs (a₀ : AR) (B₀ : R) (X : Set R) : Prop :=
  ∃ σ : List (R × AR × R) → R, IsLegalAbsStrategyI a₀ B₀ σ ∧ ∀ A a B
    (hrun : IsLegalAbsRun a₀ B₀ A a B), RunFollowsAbsStrategyI A a B σ → absOutcome hrun ∈ X

/-- Definitional unfolding of `PlayerIHasWinningStrategyAbs`. -/
lemma playerIHasWinningStrategyAbs_def (a₀ : AR) (B₀ : R) (X : Set R) :
    PlayerIHasWinningStrategyAbs a₀ B₀ X = (∃ σ : List (R × AR × R) → R,
      IsLegalAbsStrategyI a₀ B₀ σ ∧ ∀ A a B (hrun : IsLegalAbsRun a₀ B₀ A a B),
        RunFollowsAbsStrategyI A a B σ → absOutcome hrun ∈ X) := by rfl

/-- Characterization of `PlayerIHasWinningStrategyAbs`. -/
@[simp, grind =] lemma playerIHasWinningStrategyAbs_iff {a₀ : AR} {B₀ : R} {X : Set R} :
    PlayerIHasWinningStrategyAbs a₀ B₀ X ↔ ∃ σ,
      IsLegalAbsStrategyI a₀ B₀ σ ∧ ∀ A a B (hrun : IsLegalAbsRun a₀ B₀ A a B),
        RunFollowsAbsStrategyI A a B σ → absOutcome hrun ∈ X := by rfl

/-- Player II has a winning strategy in the abstract Kastanas game on `[a₀, B₀]` for `X`. -/
def PlayerIIHasWinningStrategyAbs (a₀ : AR) (B₀ : R) (X : Set R) : Prop :=
  ∃ τ : List (R × AR × R) → R → AR × R, IsLegalAbsStrategyII a₀ B₀ τ ∧ ∀ A a B
    (hrun : IsLegalAbsRun a₀ B₀ A a B), RunFollowsAbsStrategyII A a B τ → absOutcome hrun ∉ X

/-- Definitional unfolding of `PlayerIIHasWinningStrategyAbs`. -/
lemma playerIIHasWinningStrategyAbs_def (a₀ : AR) (B₀ : R) (X : Set R) :
    PlayerIIHasWinningStrategyAbs a₀ B₀ X = (∃ τ : List (R × AR × R) → R → AR × R,
      IsLegalAbsStrategyII a₀ B₀ τ ∧ ∀ A a B (hrun : IsLegalAbsRun a₀ B₀ A a B),
        RunFollowsAbsStrategyII A a B τ → absOutcome hrun ∉ X) := by rfl

/-- Characterization of `PlayerIIHasWinningStrategyAbs`. -/
@[simp, grind =] lemma playerIIHasWinningStrategyAbs_iff {a₀ : AR} {B₀ : R} {X : Set R} :
    PlayerIIHasWinningStrategyAbs a₀ B₀ X ↔ ∃ τ,
      IsLegalAbsStrategyII a₀ B₀ τ ∧ ∀ A a B (hrun : IsLegalAbsRun a₀ B₀ A a B),
        RunFollowsAbsStrategyII A a B τ → absOutcome hrun ∉ X := by rfl

/-- Determinacy of the abstract Kastanas game on `[a₀, B₀]` for target set `X`. -/
def IsDeterminedAbs (a₀ : AR) (B₀ : R) (X : Set R) : Prop :=
  PlayerIHasWinningStrategyAbs a₀ B₀ X ∨ PlayerIIHasWinningStrategyAbs a₀ B₀ X

/-- Definitional unfolding of `IsDeterminedAbs`. -/
lemma isDeterminedAbs_def (a₀ : AR) (B₀ : R) (X : Set R) :
    IsDeterminedAbs a₀ B₀ X = (PlayerIHasWinningStrategyAbs a₀ B₀ X ∨
      PlayerIIHasWinningStrategyAbs a₀ B₀ X) := by rfl

/-- Characterization of `IsDeterminedAbs`. -/
@[simp, grind =] lemma isDeterminedAbs_iff {a₀ : AR} {B₀ : R} {X : Set R} :
    IsDeterminedAbs a₀ B₀ X ↔ PlayerIHasWinningStrategyAbs a₀ B₀ X ∨
      PlayerIIHasWinningStrategyAbs a₀ B₀ X := by rfl

/-- Any pair of legal strategies `(σ, τ)` generates a legal run following both. -/
theorem exists_absRun_of_strategies {a₀ : AR} {B₀ : R}
    {σ : List (R × AR × R) → R} {τ : List (R × AR × R) → R → AR × R}
    (hσ : IsLegalAbsStrategyI a₀ B₀ σ) (hτ : IsLegalAbsStrategyII a₀ B₀ τ) :
    ∃ (A : ℕ → R) (a : ℕ → AR) (B : ℕ → R), IsLegalAbsRun a₀ B₀ A a B ∧
      RunFollowsAbsStrategyI A a B σ ∧ RunFollowsAbsStrategyII A a B τ := by
  let hist : ℕ → List (R × AR × R) :=
    Nat.rec [] fun _ h ↦ (σ h, (τ h (σ h)).1, (τ h (σ h)).2) :: h
  have hist_leg (k : ℕ) : IsLegalAbsHistory a₀ B₀ (hist k) := by
    induction k with | zero => trivial | succ k ih =>
    have hA := (isLegalAbsStrategyI_iff.mp hσ) (hist k) ih
    exact (isLegalAbsHistory_cons a₀ B₀ _ _ _ _).mpr
      ⟨ih, hA, (isLegalAbsStrategyII_iff.mp hτ) (hist k) (σ (hist k)) ih hA⟩
  let A : ℕ → R | 0 => B₀ | k + 1 => σ (hist k)
  let a : ℕ → AR | 0 => a₀ | k + 1 => (τ (hist k) (σ (hist k))).1
  let B : ℕ → R | 0 => B₀ | k + 1 => (τ (hist k) (σ (hist k))).2
  have hpref (k : ℕ) : absPrefix A a B k = hist k := by
    induction k with | zero => rfl | succ k ih => rw [absPrefix_succ, ih]
  exact ⟨A, a, B,
    isLegalAbsRun_of_absPrefix_legal rfl rfl (fun k ↦ hpref (k + 1) ▸ hist_leg (k + 1)),
    runFollowsAbsStrategyI_iff.mpr fun k ↦ by rw [hpref],
    runFollowsAbsStrategyII_iff.mpr fun k ↦ by rw [hpref]⟩

/-- Player I and Player II cannot both have winning strategies in the same game. -/
theorem not_both_winning_abs {a₀ : AR} {B₀ : R} {X : Set R} :
    ¬ (PlayerIHasWinningStrategyAbs a₀ B₀ X ∧ PlayerIIHasWinningStrategyAbs a₀ B₀ X) := by
  rintro ⟨hI, hII⟩
  obtain ⟨σ, hσ, h1⟩ := playerIHasWinningStrategyAbs_iff.mp hI
  obtain ⟨τ, hτ, h2⟩ := playerIIHasWinningStrategyAbs_iff.mp hII
  obtain ⟨A, a, B, hr, hf1, hf2⟩ := exists_absRun_of_strategies hσ hτ
  exact h2 A a B hr hf2 (h1 A a B hr hf1)

end Game

/-! ### Characterization of Player I Winning Strategies -/

private noncomputable def finiteEnumLast {α : Type*} (T : Set α) (hfin : T.Finite) (x : α)
    (hx : x ∈ T) :
    { pb : ℕ × (ℕ → α) // 1 ≤ pb.1 ∧ pb.2 0 = x ∧ pb.2 pb.1 = x ∧
      (∀ m₁ m₂, 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ pb.1 → pb.2 m₁ ≠ pb.2 m₂) ∧
      (∀ y, y ∈ T ↔ ∃ m, 1 ≤ m ∧ m ≤ pb.1 ∧ pb.2 m = y) } := by
  classical
  let L : List α := (hfin.toFinset.erase x).toList
  have hL y : y ∈ L ↔ y ∈ T ∧ y ≠ x := by
    simp only [L, Finset.mem_toList, Finset.mem_erase, Set.Finite.mem_toFinset]; exact and_comm
  let b (m : ℕ) : α := if h : 1 ≤ m ∧ m ≤ L.length then L[m - 1] else x
  have hlast : b (L.length + 1) = x := by simp [b]
  refine ⟨⟨L.length + 1, b⟩, Nat.succ_pos _, by simp [b], hlast, fun m₁ m₂ h1 h12 h2 ↦ ?_,
    fun y ↦ ⟨fun hy ↦ ?_, fun ⟨m, h1, h2, hm⟩ ↦ ?_⟩⟩
  · have h1m : 1 ≤ m₁ ∧ m₁ ≤ L.length := ⟨h1, by omega⟩
    rcases lt_or_eq_of_le h2 with hm2 | rfl
    · have h2m : 1 ≤ m₂ ∧ m₂ ≤ L.length := ⟨by omega, by omega⟩
      intro heq; simp only [b, h1m, h2m] at heq
      exact absurd ((Finset.nodup_toList _).getElem_inj_iff.mp heq) (by omega)
    · simp only [b, h1m, hlast]; exact ((hL _).mp (List.getElem_mem (by omega))).2
  · by_cases hyx : y = x
    · exact ⟨L.length + 1, Nat.succ_pos _, le_rfl, hyx ▸ hlast⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hL y).mpr ⟨hy, hyx⟩)
      exact ⟨i + 1, by omega, by omega, by simp [b, hi]⟩
  · rcases lt_or_eq_of_le h2 with hm_lt | rfl
    · have hm1 : 1 ≤ m ∧ m ≤ L.length := ⟨h1, by omega⟩; simp only [b, hm1] at hm
      exact hm ▸ ((hL _).mp (List.getElem_mem (by omega))).1
    · simp only [hlast] at hm; exact hm ▸ hx

private structure InnerStep (R : Type u) (AR : Type v) where
  objC : R
  objB : R
  objA : R
  hist : List (R × AR × R)

private structure StageData (R : Type u) (AR : Type v) where
  objANext : R
  bound : ℕ
  b : ℕ → AR
  inner : ℕ → InnerStep R AR

section StrategyIHelpers

variable [Preorder R] [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR]

private lemma exists_pred_approx {a b : AR} (hab : IsStrictInitSegAR R a b) :
    ∃ d : AR, IsInitSegAR R a d ∧ IsStrictInitSegAR R d b ∧
      lengthAR R d = lengthAR R b - 1 := by
  obtain ⟨E, hE⟩ := exists_approx_lengthAR R b
  have hlt := hab.lengthAR_lt
  have hEa := (isInitSegAR_iff_forall.mp hab.isInitSegAR).2 E hE
  exact ⟨approx (lengthAR R b - 1) E,
    isInitSegAR_iff.mpr ⟨lengthAR R a, lengthAR R b - 1, E, Nat.le_pred_of_lt hlt, hEa, rfl⟩,
    isStrictInitSegAR_iff_exists_lt.mpr
      ⟨lengthAR R b - 1, lengthAR R b, E, Nat.sub_lt (by omega) Nat.one_pos, rfl, hE⟩,
    lengthAR_approx (lengthAR R b - 1) E⟩

private lemma pred_approx_unique {d₁ d₂ b : AR}
    (hd1 : IsStrictInitSegAR R d₁ b) (hd2 : IsStrictInitSegAR R d₂ b)
    (h1 : lengthAR R d₁ = lengthAR R b - 1) (h2 : lengthAR R d₂ = lengthAR R b - 1) :
    d₁ = d₂ := by
  obtain ⟨E, hE⟩ := exists_approx_lengthAR R b
  have e1 := (isInitSegAR_iff_forall.mp hd1.isInitSegAR).2 E hE
  have e2 := (isInitSegAR_iff_forall.mp hd2.isInitSegAR).2 E hE
  rw [← e1, ← e2, h1, h2]

private noncomputable def aAt (a : AR) (f : ℕ → StageData R AR) : ℕ → AR
  | 0 => a
  | j + 1 => approx (lengthAR R a + (j + 1)) (f j).objANext

private lemma length_aAt (a : AR) (f : ℕ → StageData R AR) (j : ℕ) :
    lengthAR R (aAt a f j) = lengthAR R a + j := by
  cases j with | zero => simp [aAt] | succ j => exact lengthAR_approx _ _

private def AAt (A : R) (f : ℕ → StageData R AR) : ℕ → R
  | 0 => A
  | j + 1 => (f j).objANext

private def InnerCoding (a : AR) (A : R) (f : ℕ → StageData R AR) (j : ℕ) (b : AR)
    (t : InnerStep R AR) : Prop :=
  ∀ d, IsInitSegAR R a d → IsStrictInitSegAR R d b → lengthAR R d = lengthAR R b - 1 →
    ∀ j_d < j, d ≤ aAt a f j_d → (∀ j' < j_d, ¬ d ≤ aAt a f j') →
    (j_d = 0 → t.hist = [(AAt A f 1, b, t.objB)]) ∧
    (1 ≤ j_d → ∃ i_d, 1 ≤ i_d ∧ i_d ≤ (f j_d).bound ∧ (f j_d).b i_d = d ∧
      t.hist = (((f j_d).inner i_d).objA, b, t.objB) :: ((f j_d).inner i_d).hist)

private lemma innerCoding_congr {a : AR} {A : R}
    {f g : ℕ → StageData R AR} {j : ℕ} {b : AR} {t : InnerStep R AR}
    (hfg : ∀ i < j, f i = g i) (hc : InnerCoding a A f j b t) :
    InnerCoding a A g j b t := by
  intro d h1 h2 h3 j_d hjd hle hmin
  have ha (i : ℕ) (hi : i ≤ j_d) : aAt a f i = aAt a g i := by
    cases i with | zero => rfl | succ i => simp only [aAt, hfg i (by omega)]
  have hres := hc d h1 h2 h3 j_d hjd (ha j_d le_rfl ▸ hle) fun j' hj' ↦
    (ha j' hj'.le).symm ▸ hmin j' hj'
  have h0 : AAt A f 1 = AAt A g 1 := congrArg StageData.objANext (hfg 0 (by omega))
  exact ⟨fun hj0 ↦ h0 ▸ hres.1 hj0, fun hj1 ↦ let ⟨i, h1, h2, h3, h4⟩ := hres.2 hj1
    ⟨i, h1, hfg j_d hjd ▸ h2, hfg j_d hjd ▸ h3, hfg j_d hjd ▸ h4⟩⟩

private structure StageSuccValid (a : AR) (A : R)
    (σ : List (R × AR × R) → R) (f : ℕ → StageData R AR) (j : ℕ) : Prop where
  bound_pos : 1 ≤ (f j).bound
  b_inj : ∀ m₁ m₂, 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ (f j).bound → (f j).b m₁ ≠ (f j).b m₂
  b_spec : ∀ d,
    (IsStrictInitSegAR R a d ∧ depth (AAt A f j) d = ((lengthAR R a + j : ℕ) : ℕ∞)) ↔
    ∃ m, 1 ≤ m ∧ m ≤ (f j).bound ∧ (f j).b m = d
  inner_sub : ∀ m < (f j).bound, matSet ((f j).b m) ((f j).inner (m + 1)).objC ⊆
    matSet ((f j).b m) ((f j).inner m).objA
  inner_hist : ∀ m, 1 ≤ m → m ≤ (f j).bound →
    IsLegalAbsHistory a A ((f j).inner m).hist ∧
      absLastApprox a ((f j).inner m).hist = (f j).b m ∧
      absLastObj A ((f j).inner m).hist = ((f j).inner m).objB ∧
      ((f j).inner m).objA = σ ((f j).inner m).hist ∧
      ((f j).inner m).objA ∈ matSet ((f j).b m) ((f j).inner m).objB
  inner_coding : ∀ m, 1 ≤ m → m ≤ (f j).bound →
    InnerCoding a A f j ((f j).b m) ((f j).inner m)
  next_A : (f j).objANext = ((f j).inner (f j).bound).objA
  next_le_C : ∀ m < (f j).bound, (f j).objANext ≤ ((f j).inner (m + 1)).objC
  next_mem : (f j).objANext ∈ approxSet (lengthAR R a + j) (AAt A f j)

private def PrefixValid (a : AR) (A : R)
    (σ : List (R × AR × R) → R) (f : ℕ → StageData R AR) (k : ℕ) : Prop :=
  ((f 0).objANext = σ [] ∧ (f 0).objANext ∈ matSet a A) ∧
    ∀ j, 1 ≤ j → j ≤ k → StageSuccValid a A σ f j

section PrefixLemmas

variable {a : AR} {A : R} {σ : List (R × AR × R) → R}

private lemma prefixValid_congr {f g : ℕ → StageData R AR} {k : ℕ}
    (hf : PrefixValid a A σ f k) (hfg : ∀ i ≤ k, f i = g i) : PrefixValid a A σ g k := by
  refine ⟨hfg 0 (Nat.zero_le k) ▸ hf.1, fun j hj1 hj2 ↦ ?_⟩
  have h := hf.2 j hj1 hj2; have hfgj : g j = f j := (hfg j hj2).symm
  have hAj : AAt A g j = AAt A f j := by
    cases j with | zero => omega | succ j => simp only [AAt, hfg j (by omega)]
  refine ⟨hfgj ▸ h.bound_pos, hfgj ▸ h.b_inj, fun d ↦ by rw [hfgj, hAj]; exact h.b_spec d,
    hfgj ▸ h.inner_sub, hfgj ▸ h.inner_hist, fun m hm1 hm2 ↦ hfgj.symm ▸ innerCoding_congr
      (fun i hi ↦ hfg i (by omega)) (h.inner_coding m hm1 (hfgj ▸ hm2)), hfgj ▸ h.next_A,
    hfgj ▸ h.next_le_C, by rw [hfgj, hAj]; exact h.next_mem⟩

private lemma approx_AAt_self {f : ℕ → StageData R AR} {j : ℕ} (hj1 : 1 ≤ j) :
    approx (lengthAR R a + j) (AAt A f j) = aAt a f j := by
  cases j with | zero => omega | succ j => rfl

private lemma approx_AAt_base {f : ℕ → StageData R AR} {k j : ℕ}
    (hf : PrefixValid a A σ f k) (hj1 : 1 ≤ j) (hj2 : j ≤ k + 1) :
    approx (lengthAR R a) (AAt A f j) = a := by
  induction j with | zero => omega | succ j ih =>
  rcases j with _ | j
  · exact (mem_matSet_iff_le_and_approx_lengthAR.mp hf.1.2).2
  · have hm := mem_approxSet_iff.mp (hf.2 (j + 1) (by omega) (by omega)).next_mem
    exact (approx_eq_of_approx_eq_of_le hm.2 (Nat.le_add_right _ _)).trans
      (ih (by omega) (by omega))

private lemma AAt_mem_approxSet {f : ℕ → StageData R AR} {k i j : ℕ}
    (hf : PrefixValid a A σ f k) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ k + 1) :
    AAt A f j ∈ approxSet (lengthAR R a + i) (AAt A f i) := by
  induction j with | zero => omega | succ j ih =>
  rcases Nat.le_succ_iff.mp hij with hle | rfl
  · obtain ⟨h1le, h1eq⟩ := mem_approxSet_iff.mp (ih hle (Nat.le_of_succ_le hj))
    obtain ⟨h2le, h2eq⟩ := mem_approxSet_iff.mp (hf.2 j (hi.trans hle) (by omega)).next_mem
    exact mem_approxSet_iff.mpr ⟨le_trans h2le h1le,
      (approx_eq_of_approx_eq_of_le h2eq (Nat.add_le_add_left hle _)).trans h1eq⟩
  · exact self_mem_approxSet _ _

private lemma AAt_le {f : ℕ → StageData R AR} {k i j : ℕ}
    (hf : PrefixValid a A σ f k) (hij : i ≤ j) (hj : j ≤ k + 1) :
    AAt A f j ≤ AAt A f i := by
  cases i with
  | zero =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      exact le_trans
        (mem_approxSet_iff.mp (AAt_mem_approxSet hf (le_refl 1)
          (Nat.succ_le_succ (Nat.zero_le j)) hj)).1
        (mem_matSet_iff_le_and_approx_lengthAR.mp hf.1.2).1
  | succ i =>
    exact (mem_approxSet_iff.mp (AAt_mem_approxSet hf (Nat.succ_pos i) hij hj)).1

private lemma approx_AAt_eq {f : ℕ → StageData R AR} {k i j : ℕ}
    (hf : PrefixValid a A σ f k) (hij : i ≤ j) (hj1 : 1 ≤ j) (hj2 : j ≤ k + 1) :
    approx (lengthAR R a + i) (AAt A f j) = aAt a f i := by
  cases i with
  | zero => exact approx_AAt_base hf hj1 hj2
  | succ i =>
    exact (mem_approxSet_iff.mp (AAt_mem_approxSet hf (Nat.succ_pos i) hij hj2)).2.trans
      (approx_AAt_self (Nat.succ_pos i))

private noncomputable def build_prefix0 (hσ : IsLegalAbsStrategyI a A σ) :
    { f : ℕ → StageData R AR // PrefixValid a A σ f 0 } :=
  ⟨fun _ ↦ ⟨σ [], 0, fun _ ↦ a, fun _ ↦ ⟨A, A, A, []⟩⟩, ⟨⟨rfl, (isLegalAbsStrategyI_iff.mp hσ)
    [] (isLegalAbsHistory_nil a A)⟩, fun _ hj1 hj2 ↦ absurd (hj1.trans hj2) (by omega)⟩⟩

section WithStrict

variable [HasStrictFinitization R AR]

private lemma leFin_aAt_of_strictInitSeg_leFin {f : ℕ → StageData R AR} {k j : ℕ}
    (hf : PrefixValid a A σ f k) (hj1 : 1 ≤ j) (hj2 : j ≤ k + 1) {d b : AR}
    (hda : IsInitSegAR R a d) (hdb : IsStrictInitSegAR R d b) (hb : b ≤ aAt a f j) :
    ∃ j' < j, d ≤ aAt a f j' := by
  have hb' : b ≤ approx (lengthAR R a + j) (AAt A f j) :=
    (approx_AAt_self (A := A) hj1).symm ▸ hb
  obtain ⟨p', hpq', hd'_le⟩ := exists_lt_le_approx_of_isStrictInitSegAR hdb hb'
  have hlen : lengthAR R a ≤ p' := hda.lengthAR_le.trans (lengthAR_le_of_le_approx hd'_le)
  have hp' := approx_AAt_eq hf (show p' - lengthAR R a ≤ j by omega) hj1 hj2
  rw [show lengthAR R a + (p' - lengthAR R a) = p' by omega] at hp'
  exact ⟨p' - lengthAR R a, by omega, hp' ▸ hd'_le⟩

private lemma depth_AAt_of_min_leFin {f : ℕ → StageData R AR} {k j : ℕ}
    (hf : PrefixValid a A σ f k) (hj1 : 1 ≤ j) (hj2 : j ≤ k + 1) {d : AR}
    (hda : IsInitSegAR R a d) (hle : d ≤ aAt a f j)
    (hmin : ∀ j' < j, ¬ d ≤ aAt a f j') :
    IsStrictInitSegAR R a d ∧ depth (AAt A f j) d = ((lengthAR R a + j : ℕ) : ℕ∞) := by
  refine ⟨isStrictInitSegAR_iff.mpr ⟨hda, fun hda' ↦ hmin 0 hj1 (hda' ▸ le_rfl)⟩,
    depth_eq_coe_iff.mpr ⟨by rwa [approx_AAt_self hj1], fun q hq hq_le ↦ ?_⟩⟩
  have hlen := hda.lengthAR_le.trans (lengthAR_le_of_le_approx hq_le)
  rw [show q = lengthAR R a + (q - lengthAR R a) by omega,
    approx_AAt_eq hf (by omega) hj1 hj2] at hq_le
  exact hmin (q - lengthAR R a) (by omega) hq_le

private noncomputable def build_prefixStep (hσ : IsLegalAbsStrategyI a A σ)
    (k : ℕ) (p : { f : ℕ → StageData R AR // PrefixValid a A σ f k }) :
    { f : ℕ → StageData R AR // PrefixValid a A σ f (k + 1) } := by
  classical
  obtain ⟨f, hf⟩ := p; let j := k + 1; let Aj := AAt A f j; let aj := aAt a f j
  let nj := lengthAR R a + j; have hAj_aj : approx nj Aj = aj := approx_AAt_self (by omega)
  let F : Set AR := { d : AR | IsStrictInitSegAR R a d ∧ depth Aj d = (nj : ℕ∞) }
  have hF_sub : F ⊆ { d | d ≤ aj } := fun _ h ↦ hAj_aj ▸ (depth_eq_coe_iff.mp h.2).1
  have haj_mem : aj ∈ F := ⟨isStrictInitSegAR_iff_exists_lt.mpr
    ⟨lengthAR R a, nj, Aj, by omega, approx_AAt_base hf (by omega) le_rfl, hAj_aj⟩,
    hAj_aj ▸ depth_approx_self nj Aj⟩
  obtain ⟨⟨bound, bFn⟩, hbound, hb0, hb_bound, hb_inj, hb_spec⟩ :=
    finiteEnumLast F ((finite_le_fin (R := R) aj).subset hF_sub) aj haj_mem
  dsimp only at hbound hb0 hb_bound hb_inj hb_spec
  have hb_depth : ∀ m ≤ bound, depth Aj (bFn m) = (nj : ℕ∞)
    | 0, _ => by rw [hb0, ← hAj_aj]; exact depth_approx_self nj Aj
    | m + 1, hm => ((hb_spec _).mpr ⟨m + 1, by omega, hm, rfl⟩).2
  let StepOk (m : ℕ) (t : InnerStep R AR) : Prop :=
    t.objA ≤ t.objB ∧ t.objB ≤ t.objC ∧ t.objC ≤ Aj ∧
      approx nj t.objC = aj ∧ t.objB ∈ matSet (bFn m) t.objC ∧
      t.objA ∈ matSet (bFn m) t.objB
  have step0_ok : StepOk 0 ⟨Aj, Aj, Aj, []⟩ :=
    have hm : Aj ∈ matSet (bFn 0) Aj := mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_rfl,
      by rw [hb0, length_aAt a f j]; exact hAj_aj⟩
    ⟨le_rfl, le_rfl, le_rfl, hAj_aj, hm, hm⟩
  let StepDone (m : ℕ) (t : InnerStep R AR) : Prop :=
    IsLegalAbsHistory a A t.hist ∧ absLastApprox a t.hist = bFn m ∧
      absLastObj A t.hist = t.objB ∧ t.objA = σ t.hist ∧ InnerCoding a A f j (bFn m) t
  have next_exists : ∀ (m : ℕ) (_ : m < bound) (t : InnerStep R AR) (_ : StepOk m t),
      ∃ t' : InnerStep R AR, t'.objC ∈ approxSet nj t.objC ∧
        matSet (bFn m) t'.objC ⊆ matSet (bFn m) t.objA ∧
        StepOk (m + 1) t' ∧ StepDone (m + 1) t' := by
    intro m hm t ⟨htAB, htBC, htCAj, htC_ap, _, htA_mem⟩
    have hC_d : depth t.objC (bFn m) = (nj : ℕ∞) := (depth_eq_of_approx_eq_of_depth_le
      (hAj_aj.trans htC_ap.symm) (hb_depth m hm.le).le).trans (hb_depth m hm.le)
    have hA_ne : (matSet (bFn m) t.objA).Nonempty :=
      ⟨t.objA, mem_matSet_iff_le_and_approx_lengthAR.mpr
        ⟨le_rfl, (mem_matSet_iff_le_and_approx_lengthAR.mp htA_mem).2⟩⟩
    obtain ⟨C', hC'_mem, -, hC'_sub⟩ :=
      exists_mem_approxSet_matSet_subset (le_trans htAB htBC) hA_ne hC_d
    obtain ⟨hC'_C, hC'_eq⟩ := mem_approxSet_iff.mp hC'_mem
    have hC'_Aj := le_trans hC'_C htCAj; have hC'_ap := hC'_eq.trans htC_ap
    have hm1_F : bFn (m + 1) ∈ F := (hb_spec _).mpr ⟨m + 1, by omega, hm, rfl⟩
    have hm1_d : depth C' (bFn (m + 1)) = (nj : ℕ∞) := (depth_eq_of_approx_eq_of_depth_le
      (hAj_aj.trans hC'_ap.symm) hm1_F.2.le).trans hm1_F.2
    obtain ⟨B', hB'_mem⟩ := matSet_nonempty_of_depth_le hm1_d.le (self_mem_approxSet nj C')
    obtain ⟨d₀, hd₀_a, hd₀_b, hd₀_len⟩ := exists_pred_approx hm1_F.1
    obtain ⟨jw, hjw_lt, hjw_le⟩ :=
      leFin_aAt_of_strictInitSeg_leFin hf (by omega) le_rfl hd₀_a hd₀_b (hF_sub hm1_F)
    have hex_j : ∃ j_d, d₀ ≤ aAt a f j_d := ⟨jw, hjw_le⟩
    let j_d := Nat.find hex_j; have hjd_le : d₀ ≤ aAt a f j_d := Nat.find_spec hex_j
    have hjd_lt : j_d < j := (Nat.find_le hjw_le).trans_lt hjw_lt
    obtain ⟨hB'_C', hB'_ap⟩ := mem_matSet_iff_le_and_approx_lengthAR.mp hB'_mem
    have hlen_b : lengthAR R (bFn (m + 1)) = lengthAR R d₀ + 1 := by
      have := hm1_F.1.lengthAR_lt; omega
    have hprev : ∃ Ap hp, IsLegalAbsHistory a A hp ∧
        absLastApprox a hp = d₀ ∧ Ap ∈ matSet d₀ (absLastObj A hp) ∧ B' ≤ Ap ∧
        (j_d = 0 → Ap = AAt A f 1 ∧ hp = []) ∧ (1 ≤ j_d → ∃ i_d, 1 ≤ i_d ∧
          i_d ≤ (f j_d).bound ∧ (f j_d).b i_d = d₀ ∧ Ap = ((f j_d).inner i_d).objA ∧
          hp = ((f j_d).inner i_d).hist) := by
      by_cases hj0 : j_d = 0
      · have h2 := lengthAR_le_of_le_approx (by rw [hj0, aAt,
          ← approx_AAt_base hf (le_refl 1) (by omega)] at hjd_le; exact hjd_le)
        have ha_eq : d₀ = a := (hd₀_a.eq_of_lengthAR_eq (le_antisymm hd₀_a.lengthAR_le h2)).symm
        exact ⟨AAt A f 1, [], isLegalAbsHistory_nil a A, ha_eq.symm ▸ rfl, ha_eq.symm ▸ hf.1.2,
          le_trans hB'_C' (le_trans hC'_Aj (AAt_le hf (by omega) le_rfl)),
          fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ by omega⟩
      · have hj1 : 1 ≤ j_d := Nat.pos_of_ne_zero hj0; have hjd_s := hf.2 j_d hj1 (by omega)
        obtain ⟨i_d, hi1, hi2, hi_b⟩ := (hjd_s.b_spec d₀).mp (depth_AAt_of_min_leFin hf hj1
          (by omega) hd₀_a hjd_le fun _ ↦ Nat.find_min hex_j)
        have hi_h := hjd_s.inner_hist i_d hi1 hi2
        have hB'_Aj := le_trans hB'_C'
          (le_trans hC'_Aj (AAt_le hf (Nat.succ_le_of_lt hjd_lt) le_rfl))
        refine ⟨_, _, hi_h.1, hi_h.2.1.trans hi_b, hi_b ▸ hi_h.2.2.1 ▸ hi_h.2.2.2.2, ?_,
          fun _ ↦ by omega, fun _ ↦ ⟨i_d, hi1, hi2, hi_b, rfl, rfl⟩⟩
        rcases eq_or_lt_of_le hi2 with rfl | hi_lt
        · exact hjd_s.next_A ▸ hB'_Aj
        · exact (mem_matSet_iff_le_and_approx_lengthAR.mp ((hi_b ▸ hjd_s.inner_sub i_d hi_lt)
            (mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_trans hB'_Aj (hjd_s.next_le_C i_d hi_lt),
              (isInitSegAR_iff_forall.mp hd₀_b.isInitSegAR).2 B' hB'_ap⟩))).1
    obtain ⟨Aprev, histPrev, hleg, hlast, hAp_mem, hB'le, h0, h1⟩ := hprev
    let hist' := (Aprev, bFn (m + 1), B') :: histPrev
    have hhist'_leg : IsLegalAbsHistory a A hist' :=
      (isLegalAbsHistory_cons a A _ _ _ _).mpr ⟨hleg, hlast ▸ hAp_mem,
        hlast ▸ hd₀_b, hlast ▸ hlen_b, mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨hB'le, hB'_ap⟩⟩
    have hA'_mem : σ hist' ∈ matSet (bFn (m + 1)) B' :=
      (isLegalAbsStrategyI_iff.mp hσ) hist' hhist'_leg
    refine ⟨⟨C', B', σ hist', hist'⟩, hC'_mem, hC'_sub,
      ⟨(mem_matSet_iff_le_and_approx_lengthAR.mp hA'_mem).1,
        hB'_C', hC'_Aj, hC'_ap, hB'_mem, hA'_mem⟩, hhist'_leg, rfl, rfl, rfl,
      fun d _ hd2 hd3 j_d' _ hjd'_le hjd'_min ↦ ?_⟩
    obtain rfl : d = d₀ := pred_approx_unique hd2 hd₀_b hd3 hd₀_len
    obtain rfl : j_d' = j_d := le_antisymm (not_lt.mp fun h ↦ hjd'_min j_d h hjd_le)
      (not_lt.mp fun h ↦ Nat.find_min hex_j h hjd'_le)
    exact ⟨fun hj0 ↦ by obtain ⟨rfl, rfl⟩ := h0 hj0; rfl, fun hj1 ↦ by
      obtain ⟨i_d, hi1, hi2, hi3, rfl, rfl⟩ := h1 hj1; exact ⟨i_d, hi1, hi2, hi3, rfl⟩⟩
  let PStep (m : ℕ) (t : InnerStep R AR) : InnerStep R AR :=
    if h : m < bound ∧ StepOk m t then Classical.choose (next_exists m h.1 t h.2) else t
  let innerSeq : ℕ → InnerStep R AR := Nat.rec ⟨Aj, Aj, Aj, []⟩ PStep
  have hPS (m : ℕ) (hm : m < bound) (hok : StepOk m (innerSeq m)) :
      innerSeq (m + 1) = Classical.choose (next_exists m hm (innerSeq m) hok) := by
    change PStep m (innerSeq m) = _; simp only [PStep, hm, hok, and_self, ↓reduceDIte]
  have inner_ok : ∀ m ≤ bound, StepOk m (innerSeq m) := fun m hm ↦ by
    induction m with
    | zero => exact step0_ok
    | succ m ih => exact (hPS m hm (ih (Nat.le_of_succ_le hm))).symm ▸
        (Classical.choose_spec (next_exists m hm _ (ih (Nat.le_of_succ_le hm)))).2.2.1
  have inner_spec (m : ℕ) (hm : m < bound) := (hPS m hm (inner_ok m hm.le)).symm ▸
    Classical.choose_spec (next_exists m hm (innerSeq m) (inner_ok m hm.le))
  let s : StageData R AR := ⟨(innerSeq bound).objA, bound, bFn, innerSeq⟩
  let f' : ℕ → StageData R AR := fun i ↦ if i ≤ k then f i else s
  have hf'_le (i : ℕ) (hi : i ≤ k) : f' i = f i := ite_eq_left_iff.mpr fun h ↦ absurd hi h
  have hf'_succ : f' j = s := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hf'_prev := prefixValid_congr hf fun i hi ↦ (hf'_le i hi).symm
  have hA_eq' : AAt A f' j = Aj := congrArg StageData.objANext (hf'_le k (le_refl k))
  refine ⟨f', hf'_prev.1, fun i hi1 hi2 ↦ ?_⟩
  rcases Nat.le_succ_iff.mp hi2 with hi_le | rfl
  · exact hf'_prev.2 i hi1 hi_le
  · have hokb := inner_ok bound le_rfl
    have hC_mono {i m} (him : i ≤ m) (hm : m ≤ bound) :
        (innerSeq m).objC ≤ (innerSeq i).objC := by
      induction m with | zero => exact (Nat.le_zero.mp him) ▸ le_rfl | succ m ih =>
      exact (Nat.le_succ_iff.mp him).elim (fun hlt ↦ le_trans (mem_approxSet_iff.mp
        (inner_spec m hm).1).1 (ih hlt (by omega))) (· ▸ le_rfl)
    have hANext_mem : s.objANext ∈ approxSet nj Aj := by
      have h1 := (mem_matSet_iff_le_and_approx_lengthAR.mp hokb.2.2.2.2.2).2
      rw [hb_bound, length_aAt a f j] at h1
      exact mem_approxSet_iff.mpr
        ⟨le_trans hokb.1 (le_trans hokb.2.1 hokb.2.2.1), h1.trans hAj_aj.symm⟩
    refine ⟨by rw [hf'_succ]; exact hbound, by rw [hf'_succ]; exact hb_inj,
      fun d ↦ by rw [hf'_succ, hA_eq']; exact hb_spec d,
      fun m hm ↦ by rw [hf'_succ] at hm ⊢; exact (inner_spec m hm).2.1,
      fun m hm1 hm2 ↦ ?_, fun m hm1 hm2 ↦ ?_, by rw [hf'_succ], fun m hm ↦ by
        rw [hf'_succ] at hm ⊢; exact le_trans hokb.1 (le_trans hokb.2.1 (hC_mono hm le_rfl)),
      by rw [hf'_succ, hA_eq']; exact hANext_mem⟩
    · rw [hf'_succ] at hm2 ⊢; dsimp only [s] at hm2 ⊢
      obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hm1
      have hd := (inner_spec i' (by omega)).2.2.2
      exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, (inner_ok (i' + 1) hm2).2.2.2.2.2⟩
    · rw [hf'_succ] at hm2 ⊢; dsimp only [s] at hm2 ⊢
      obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hm1
      exact innerCoding_congr (fun l hl ↦ (hf'_le l (Nat.le_of_lt_succ hl)).symm)
        (inner_spec i' (by omega)).2.2.2.2.2.2.2

private lemma build_prefixStep_eq_of_le (hσ : IsLegalAbsStrategyI a A σ)
    (k : ℕ) (p : { f : ℕ → StageData R AR // PrefixValid a A σ f k })
    {i : ℕ} (hi : i ≤ k) : (build_prefixStep hσ k p).1 i = p.1 i := by
  dsimp only [build_prefixStep]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

end WithStrict

end PrefixLemmas

end StrategyIHelpers

/-- Characterization of when Player I has a winning strategy in the abstract Kastanas game for
axiomatized topological Ramsey spaces with strict finitization. -/
theorem strategy_I [Preorder R] [TopologicalSpace R] [Preorder AR]
    [TopologicalRamseySpace R AR] [HasStrictFinitization R AR]
    {X : Set R} {a : AR} {A : R} :
    PlayerIHasWinningStrategyAbs a A X ↔ ∃ H ∈ matSet a A, matSet a H ⊆ X := by
  classical
  refine ⟨fun hwin ↦ ?_, fun ⟨H, hH_mem, hHX⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ, hσ_win⟩ := playerIHasWinningStrategyAbs_iff.mp hwin
    let seqPrefix : (k : ℕ) → { f : ℕ → StageData R AR // PrefixValid a A σ f k } :=
      Nat.rec (build_prefix0 hσ) (build_prefixStep hσ)
    have hstab (k m i : ℕ) (hi : i ≤ k) : (seqPrefix (k + m)).1 i = (seqPrefix k).1 i := by
      induction m with | zero => rfl | succ m ih =>
      exact (build_prefixStep_eq_of_le hσ (k + m) _ (hi.trans (by omega))).trans ih
    let fFinal : ℕ → StageData R AR := fun k ↦ (seqPrefix k).1 k
    have hfFinal (k : ℕ) : PrefixValid a A σ fFinal k := prefixValid_congr (seqPrefix k).2
      fun i hi ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi; exact hstab i m i le_rfl
    have hFus : IsGenFusionSeq (fun k ↦ lengthAR R a + (k + 1))
        (fun k ↦ AAt A fFinal (k + 1)) :=
      isGenFusionSeq_iff.mpr ⟨strictMono_nat_of_lt_succ fun _ ↦ Nat.add_lt_add_left (by omega) _,
        fun k ↦ AAt_mem_approxSet (hfFinal (k + 1)) (by omega) (by omega) le_rfl⟩
    let H : R := hFus.limit
    have hH_mem : H ∈ matSet a A :=
      have h0 := mem_approxSet_iff.mp (hFus.limit_mem 0)
      have hY0 := mem_matSet_iff_le_and_approx_lengthAR.mp (hfFinal 0).1.2
      mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_trans h0.1 hY0.1,
        (approx_eq_of_approx_eq_of_le h0.2 (Nat.le_add_right _ 1)).trans hY0.2⟩
    refine ⟨H, hH_mem, fun B hB ↦ ?_⟩
    obtain ⟨hBH, hBa⟩ := mem_matSet_iff_le_and_approx_lengthAR.mp hB
    have hH_approx : ∀ j, approx (lengthAR R a + j) H = aAt a fFinal j
      | 0 => (mem_matSet_iff_le_and_approx_lengthAR.mp hH_mem).2
      | j + 1 => (mem_approxSet_iff.mp (hFus.limit_mem j)).2.trans (approx_AAt_self (by omega))
    let c (m : ℕ) : AR := approx (lengthAR R a + m) B
    have hc_seg (m : ℕ) (hm : 1 ≤ m) : IsStrictInitSegAR R a (c m) :=
      isStrictInitSegAR_iff_exists_lt.mpr ⟨lengthAR R a, lengthAR R a + m, B,
        Nat.lt_add_of_pos_right hm, hBa, rfl⟩
    have hc_ex (m : ℕ) : ∃ j, c m ≤ aAt a fFinal j := by
      obtain ⟨q, hq⟩ := (le_iff_forall_exists_approx_le.mp hBH) (lengthAR R a + m)
      have h := lengthAR_le_of_le_approx hq; rw [lengthAR_approx] at h
      rw [show q = lengthAR R a + (q - lengthAR R a) by omega, hH_approx] at hq; exact ⟨_, hq⟩
    let jOf (m : ℕ) : ℕ := Nat.find (hc_ex m)
    have hjOf_le (m : ℕ) : c m ≤ aAt a fFinal (jOf m) := Nat.find_spec (hc_ex m)
    have hjOf_pos (m : ℕ) : 1 ≤ jOf (m + 1) := Classical.byContradiction fun h0 ↦ by
      have h0' := hjOf_le (m + 1)
      rw [show jOf (m + 1) = 0 by omega, aAt, ← hBa] at h0'
      have hlen := lengthAR_le_of_le_approx h0'; rw [lengthAR_approx] at hlen; omega
    have hc_in_F (m : ℕ) : ∃ i, 1 ≤ i ∧ i ≤ (fFinal (jOf (m + 1))).bound ∧
        (fFinal (jOf (m + 1))).b i = c (m + 1) := ((hfFinal _).2 _ (hjOf_pos m) le_rfl).b_spec
      (c (m + 1)) |>.mp (depth_AAt_of_min_leFin (hfFinal _) (hjOf_pos m) (Nat.le_succ _)
        (hc_seg (m + 1) (by omega)).isInitSegAR (hjOf_le _) fun _ ↦ Nat.find_min (hc_ex _))
    let iOf (m : ℕ) : ℕ := Classical.choose (hc_in_F m)
    have hiOf_spec (m : ℕ) := Classical.choose_spec (hc_in_F m)
    let aseq : ℕ → AR | 0 => a | m + 1 => c (m + 1)
    let Bseq : ℕ → R | 0 => A | m + 1 => ((fFinal (jOf (m + 1))).inner (iOf m)).objB
    let Aseq : ℕ → R
      | 0 => A | 1 => AAt A fFinal 1 | m + 2 => ((fFinal (jOf (m + 1))).inner (iOf m)).objA
    have hpref_hist (m : ℕ) : absPrefix Aseq aseq Bseq (m + 1) =
        ((fFinal (jOf (m + 1))).inner (iOf m)).hist := by
      induction m with
      | zero =>
        have hi1 := hiOf_spec 0; have hj1 := hjOf_pos 0
        have hcode := ((hfFinal _).2 _ hj1 le_rfl).inner_coding (iOf 0) hi1.1 hi1.2.1 a
          (isInitSegAR_refl R a) (hi1.2.2 ▸ hc_seg 1 (le_refl 1))
          (by rw [hi1.2.2]; simp [c])
          0 hj1 le_rfl (fun _ h ↦ absurd h (by omega))
        rw [absPrefix_succ, absPrefix_zero, hcode.1 rfl, hi1.2.2]
      | succ m ih =>
        have hi1 := hiOf_spec m; have hi2 := hiOf_spec (m + 1)
        have hj1 := hjOf_pos m; have hj2 := hjOf_pos (m + 1)
        have hcm_seg := isStrictInitSegAR_iff_exists_lt.mpr
          ⟨lengthAR R a + (m + 1), lengthAR R a + (m + 2), B, by omega, rfl, rfl⟩
        obtain ⟨j', hj'_lt, hj'_le⟩ := leFin_aAt_of_strictInitSeg_leFin (hfFinal _) hj2
          (Nat.le_succ _) (hc_seg (m + 1) (by omega)).isInitSegAR hcm_seg (hjOf_le _)
        have hcode := ((hfFinal _).2 _ hj2 le_rfl).inner_coding (iOf (m + 1)) hi2.1 hi2.2.1
          (c (m + 1)) (hc_seg (m + 1) (by omega)).isInitSegAR (hi2.2.2 ▸ hcm_seg)
          (by rw [hi2.2.2]; simp [c]) (jOf (m + 1)) ((Nat.find_le hj'_le).trans_lt hj'_lt)
          (hjOf_le _) fun _ ↦ Nat.find_min (hc_ex (m + 1))
        obtain ⟨i_d, hid1, hid2, hid_b, hhist2⟩ := hcode.2 hj1
        have hs1 := (hfFinal _).2 _ hj1 le_rfl
        rcases lt_trichotomy i_d (iOf m) with hlt | rfl | hgt
        · exact absurd (hid_b.trans hi1.2.2.symm) (hs1.b_inj _ _ hid1 hlt hi1.2.1)
        · rw [absPrefix_succ, ih, hhist2, hi2.2.2]
        · exact absurd (hi1.2.2.trans hid_b.symm) (hs1.b_inj _ _ hi1.1 hgt hid2)
    have hinner m := ((hfFinal _).2 _ (hjOf_pos m) le_rfl).inner_hist (iOf m)
      (hiOf_spec m).1 (hiOf_spec m).2.1
    have hrun : IsLegalAbsRun a A Aseq aseq Bseq :=
      isLegalAbsRun_of_absPrefix_legal rfl rfl fun m ↦ (hpref_hist m).symm ▸ (hinner m).1
    exact (absOutcome_eq_of_forall_approx hrun fun m ↦ by
      cases m with
      | zero => exact hBa
      | succ m => simp [aseq, c]) ▸
      hσ_win Aseq aseq Bseq hrun (runFollowsAbsStrategyI_iff.mpr fun m ↦ by
        cases m with
        | zero => exact (hfFinal 0).1.1
        | succ m => exact (hpref_hist m).symm ▸ (hinner m).2.2.2.1)
  · let σ : List (R × AR × R) → R | [] => H | (_, _, B) :: _ => B
    refine playerIHasWinningStrategyAbs_iff.mpr ⟨σ, isLegalAbsStrategyI_iff.mpr fun h hh ↦ ?_,
        fun Aseq _ _ hrun hfollow ↦ ?_⟩
    · cases h with
      | nil => exact hH_mem
      | cons p h =>
        exact mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_rfl,
          (mem_matSet_iff_le_and_approx_lengthAR.mp
            ((isLegalAbsHistory_cons_prod a A p h).mp hh).2.2.2.2).2⟩
    · obtain ⟨ha0, _, hstep⟩ := isLegalAbsRun_iff.mp hrun
      obtain ⟨-, hseg1, -, hB1⟩ := hstep 0
      rw [ha0] at hseg1; rw [(runFollowsAbsStrategyI_iff.mp hfollow) 0] at hB1
      exact hHX (matSet_subset_matSet_of_isInitSegAR hseg1.isInitSegAR
        (mem_matSet_iff_le_and_approx_lengthAR.mp hB1).1 (absOutcome_mem_matSet hrun 1))

end Papers.arxiv_2305_09611
