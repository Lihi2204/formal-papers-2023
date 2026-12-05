module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennesaret Tjusila, Mathieu Besançon, Mark
   Turner, Thorsten Koch, "How Many Clues To Give? A Bilevel Formulation For The Minimum Sudoku
   Clue Problem", arXiv:2305.01697, https://arxiv.org/abs/2305.01697v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01697.Defs
public import Papers.arxiv_2305_01697.UnavoidableSets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterative Unavoidable-Set Cut Generation for the Minimum Sudoku Clue Problem

Formalization of Section 4.4 of Tjusila, Besançon, Turner, and Koch (`arXiv:2305.01697`),
verified under standard Lean axioms:

1. **The $m$-parameterized cut-generation ILP `(D1)` and no-good cut `(N2)`**:
   `IsCutGenILPFeasible`, `diffCellsOfILPVar`, `diffCellsOfILPVar_properties`, and the equivalent
   minimization formulation (`IsCutGenMinILPFeasible`, `cutGenMinObj`,
   `isCutGenILPFeasible_iff_isCutGenMinILPFeasible_and_obj`,
   `isCutGenILPFeasible_least_m_iff_isMinOn`).
2. **Stage-level Proposition 3(i)–(ii)**:
   `proposition_cutGen_minimal`, `proposition_cutGen_complete`, and
   `proposition_cutGen_eventually_all_minimal`.
3. **Sequential iterative cut-generation procedure**:
   State machine `CutGenState`, transition relation `CutGenStep`, reachability `CutGenReachable`,
   and loop invariant `CutGenInvariant`, together with run-level Proposition 3(i)
   (`proposition_cutGen_run_minimal`), run-level completeness (`proposition_cutGen_run_complete`),
   and constructive finite termination from `(m = 1, 𝒰 = ∅)` (`exists_complete_cutGen_run`).
-/

public section

namespace Papers.arxiv_2305_01697

open scoped BigOperators

/-! ### 1. Cut-Generation ILP `(D1)`, No-Good Cut `(N2)`, and Minimization Formulation -/

/-- Feasibility of the $m$-parameterized cut-generation ILP (`(G0)–(G3)`, `(D1)`, and no-good
cuts `(N2)` for every previously generated unavoidable set $U \in \mathcal{U}$). -/
def IsCutGenILPFeasible {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (m : ℕ) (𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2))))
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) : Prop :=
  IsSudokuILPFeasible x ∧
    (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), x i j (G i j) = ((s ^ 4 : ℕ) : ℝ) - (m : ℝ)) ∧
    ∀ U ∈ 𝒰, (1 : ℝ) ≤ ∑ p ∈ U, x p.1 p.2 (G p.1 p.2)

@[simp] theorem isCutGenILPFeasible_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {m : ℕ} {𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} :
    IsCutGenILPFeasible G m 𝒰 x ↔
      IsSudokuILPFeasible x ∧
        (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), x i j (G i j) = ((s ^ 4 : ℕ) : ℝ) - (m : ℝ)) ∧
        ∀ U ∈ 𝒰, (1 : ℝ) ≤ ∑ p ∈ U, x p.1 p.2 (G p.1 p.2) :=
  Iff.rfl

theorem isCutGenILPFeasible_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (m : ℕ) (𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2))))
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) :
    IsCutGenILPFeasible G m 𝒰 x =
      (IsSudokuILPFeasible x ∧
        (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), x i j (G i j) = ((s ^ 4 : ℕ) : ℝ) - (m : ℝ)) ∧
        ∀ U ∈ 𝒰, (1 : ℝ) ≤ ∑ p ∈ U, x p.1 p.2 (G p.1 p.2)) :=
  propext isCutGenILPFeasible_iff

/-- The set of cells where the Sudoku grid represented by `x` differs from `G`. -/
noncomputable def diffCellsOfILPVar {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) :
    Finset (Fin (s ^ 2) × Fin (s ^ 2)) :=
  Finset.univ.filter fun p ↦ x p.1 p.2 (G p.1 p.2) = 0

@[simp] theorem mem_diffCellsOfILPVar_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ}
    {p : Fin (s ^ 2) × Fin (s ^ 2)} :
    p ∈ diffCellsOfILPVar G x ↔ x p.1 p.2 (G p.1 p.2) = 0 := by
  simp [diffCellsOfILPVar]

theorem diffCellsOfILPVar_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) :
    diffCellsOfILPVar G x =
      Finset.univ.filter fun p ↦ x p.1 p.2 (G p.1 p.2) = 0 := by
  ext p
  simp

private theorem diffCellsOfILPVar_gridIndicatorVar {s : ℕ}
    (G G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    diffCellsOfILPVar G (gridIndicatorVar G') =
      Finset.univ.filter fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ G' p.1 p.2 ≠ G p.1 p.2 := by
  ext p
  simp [gridIndicatorVar_apply]

private theorem sum_diag_gridIndicatorVar_eq_sub_card {s : ℕ}
    (G G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), gridIndicatorVar G' i j (G i j)) =
      ((s ^ 4 : ℕ) : ℝ) - ((diffCellsOfILPVar G (gridIndicatorVar G')).card : ℝ) := by
  rw [sum_gridIndicatorVar_diag_eq_card_eq, diffCellsOfILPVar_gridIndicatorVar]
  have heq_set :
      (Finset.univ.filter fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ G' p.1 p.2 = G p.1 p.2) =
        Finset.univ \
          (Finset.univ.filter fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ G' p.1 p.2 ≠ G p.1 p.2) := by
    ext p
    simp
  have hcomp :
      (Finset.univ.filter fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ G' p.1 p.2 = G p.1 p.2).card +
        (Finset.univ.filter fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ G' p.1 p.2 ≠ G p.1 p.2).card =
        s ^ 4 := by
    rw [heq_set, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    ring
  have hcast :
      (((Finset.univ.filter
          fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ G' p.1 p.2 = G p.1 p.2).card +
        (Finset.univ.filter
          fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ G' p.1 p.2 ≠ G p.1 p.2).card : ℕ) : ℝ) =
        ((s ^ 4 : ℕ) : ℝ) :=
    congrArg Nat.cast hcomp
  push_cast at hcast ⊢
  linarith

private theorem nogood_cut_iff_not_subset {s : ℕ}
    (G G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (V : Finset (Fin (s ^ 2) × Fin (s ^ 2))) :
    ((1 : ℝ) ≤ ∑ p ∈ V, gridIndicatorVar G' p.1 p.2 (G p.1 p.2)) ↔
      ¬ (V ⊆ diffCellsOfILPVar G (gridIndicatorVar G')) := by
  have hsum :
      (∑ p ∈ V, gridIndicatorVar G' p.1 p.2 (G p.1 p.2)) =
        ((V.filter fun p ↦ G' p.1 p.2 = G p.1 p.2).card : ℝ) := by
    simp only [gridIndicatorVar_apply, Finset.sum_boole]
  rw [hsum, Nat.one_le_cast, Nat.succ_le_iff, Finset.card_pos, Finset.filter_nonempty_iff]
  simp only [diffCellsOfILPVar_gridIndicatorVar, Finset.subset_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  push Not
  rfl

/-- Every feasible solution `x` to `IsCutGenILPFeasible G m 𝒰 x` with `1 ≤ m` induces an
unavoidable set `U = diffCellsOfILPVar G x` of exact size `m` whose subsets avoid `𝒰` (so each
iteration strictly advances). -/
theorem diffCellsOfILPVar_properties {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {m : ℕ} {𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ}
    (hm : 1 ≤ m) (hx : IsCutGenILPFeasible G m 𝒰 x) :
    (diffCellsOfILPVar G x).card = m ∧
      IsUnavoidableSet G (diffCellsOfILPVar G x : Set (Fin (s ^ 2) × Fin (s ^ 2))) ∧
      ∀ V ∈ 𝒰, ¬ (V ⊆ diffCellsOfILPVar G x) := by
  rcases isCutGenILPFeasible_iff.mp hx with ⟨hxILP, hD1, hN2⟩
  rcases isSudokuILPFeasible_iff_exists_grid.mp hxILP with ⟨G', hG', rfl⟩
  have hcard : (diffCellsOfILPVar G (gridIndicatorVar G')).card = m := by
    rw [sum_diag_gridIndicatorVar_eq_sub_card] at hD1
    have hreal : ((diffCellsOfILPVar G (gridIndicatorVar G')).card : ℝ) = (m : ℝ) := by
      linarith
    exact Nat.cast_injective hreal
  have hne : G' ≠ G := by
    intro heq
    have hempty : diffCellsOfILPVar G (gridIndicatorVar G') = ∅ := by
      ext p
      simp [diffCellsOfILPVar_gridIndicatorVar, heq]
    rw [hempty, Finset.card_empty] at hcard
    omega
  have hunav :
      IsUnavoidableSet G
        (diffCellsOfILPVar G (gridIndicatorVar G') : Set (Fin (s ^ 2) × Fin (s ^ 2))) := by
    rw [diffCellsOfILPVar_gridIndicatorVar]
    exact isUnavoidableSet_iff.mpr ⟨G', hG', hne, fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      exact hp⟩
  refine ⟨hcard, hunav, fun V hV ↦ ?_⟩
  exact (nogood_cut_iff_not_subset G G' V).mp (hN2 V hV)

/-- Feasibility of the equivalent minimization formulation: `x` satisfies `(G0)–(G3)`, differs from
`G` in at least one cell (`1 ≤ (diffCellsOfILPVar G x).card`, ruling out `G' = G`), and satisfies
all no-good cuts `(N2)` for `U ∈ 𝒰`. -/
noncomputable def IsCutGenMinILPFeasible {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2))))
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) : Prop :=
  IsSudokuILPFeasible x ∧
    1 ≤ (diffCellsOfILPVar G x).card ∧
    ∀ U ∈ 𝒰, (1 : ℝ) ≤ ∑ p ∈ U, x p.1 p.2 (G p.1 p.2)

@[simp] theorem isCutGenMinILPFeasible_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} :
    IsCutGenMinILPFeasible G 𝒰 x ↔
      IsSudokuILPFeasible x ∧
        1 ≤ (diffCellsOfILPVar G x).card ∧
        ∀ U ∈ 𝒰, (1 : ℝ) ≤ ∑ p ∈ U, x p.1 p.2 (G p.1 p.2) :=
  Iff.rfl

theorem isCutGenMinILPFeasible_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2))))
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) :
    IsCutGenMinILPFeasible G 𝒰 x =
      (IsSudokuILPFeasible x ∧
        1 ≤ (diffCellsOfILPVar G x).card ∧
        ∀ U ∈ 𝒰, (1 : ℝ) ≤ ∑ p ∈ U, x p.1 p.2 (G p.1 p.2)) :=
  propext isCutGenMinILPFeasible_iff

/-- Objective function of the equivalent minimization formulation: the number of cells where `x`
disagrees with `G`. -/
noncomputable def cutGenMinObj {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) : ℕ :=
  (diffCellsOfILPVar G x).card

theorem cutGenMinObj_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) :
    cutGenMinObj G x = (diffCellsOfILPVar G x).card := by
  simp [cutGenMinObj]

/-- Exact equivalence between the `m`-parameterized cut-generation ILP (`IsCutGenILPFeasible`)
and the level sets of the minimization formulation (`IsCutGenMinILPFeasible` with objective `m`) for
all `1 ≤ m`. -/
theorem isCutGenILPFeasible_iff_isCutGenMinILPFeasible_and_obj {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {m : ℕ} {𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ}
    (hm : 1 ≤ m) :
    IsCutGenILPFeasible G m 𝒰 x ↔
      IsCutGenMinILPFeasible G 𝒰 x ∧ (diffCellsOfILPVar G x).card = m := by
  constructor
  · intro hx
    rcases diffCellsOfILPVar_properties hm hx with ⟨hcard, _, _⟩
    rcases isCutGenILPFeasible_iff.mp hx with ⟨hxILP, _, hN2⟩
    refine ⟨isCutGenMinILPFeasible_iff.mpr ⟨hxILP, hcard ▸ hm, hN2⟩, hcard⟩
  · rintro ⟨hmin, hcard⟩
    rcases isCutGenMinILPFeasible_iff.mp hmin with ⟨hxILP, _, hN2⟩
    rcases isSudokuILPFeasible_iff_exists_grid.mp hxILP with ⟨G', _, rfl⟩
    refine isCutGenILPFeasible_iff.mpr ⟨isSudokuILPFeasible_gridIndicatorVar ‹_›, ?_, hN2⟩
    rw [sum_diag_gridIndicatorVar_eq_sub_card, hcard]

/-- Equivalence at the smallest active stage: when every smaller stage `1 ≤ m' < m` is infeasible
for `𝒰`, any feasible point `x` of stage `m` (`1 ≤ m`) is a global minimizer (`IsMinOn`) of
`cutGenMinObj G` over `IsCutGenMinILPFeasible G 𝒰`, and conversely any global minimizer achieves
the smallest feasible stage `m = cutGenMinObj G x ≥ 1`. -/
theorem isCutGenILPFeasible_least_m_iff_isMinOn {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} :
    (1 ≤ cutGenMinObj G x ∧
      IsCutGenILPFeasible G (cutGenMinObj G x) 𝒰 x ∧
      ∀ m' : ℕ, 1 ≤ m' → m' < cutGenMinObj G x →
        ∀ x', ¬ IsCutGenILPFeasible G m' 𝒰 x') ↔
    (IsCutGenMinILPFeasible G 𝒰 x ∧
      IsMinOn (cutGenMinObj G) {x' | IsCutGenMinILPFeasible G 𝒰 x'} x) := by
  constructor
  · rintro ⟨hm, hx, hleast⟩
    have hmin : IsCutGenMinILPFeasible G 𝒰 x :=
      ((isCutGenILPFeasible_iff_isCutGenMinILPFeasible_and_obj hm).mp hx).1
    refine ⟨hmin, fun x' hx' ↦ ?_⟩
    by_contra hlt
    have hlt' : cutGenMinObj G x' < cutGenMinObj G x := Nat.lt_of_not_ge hlt
    have hm' : 1 ≤ cutGenMinObj G x' := (isCutGenMinILPFeasible_iff.mp hx').2.1
    have hx'_stage : IsCutGenILPFeasible G (cutGenMinObj G x') 𝒰 x' :=
      (isCutGenILPFeasible_iff_isCutGenMinILPFeasible_and_obj hm').mpr ⟨hx', rfl⟩
    exact hleast (cutGenMinObj G x') hm' hlt' x' hx'_stage
  · rintro ⟨hmin, hopt⟩
    have hm : 1 ≤ cutGenMinObj G x := (isCutGenMinILPFeasible_iff.mp hmin).2.1
    have hx : IsCutGenILPFeasible G (cutGenMinObj G x) 𝒰 x :=
      (isCutGenILPFeasible_iff_isCutGenMinILPFeasible_and_obj hm).mpr ⟨hmin, rfl⟩
    refine ⟨hm, hx, fun m' hm' hlt x' hx' ↦ ?_⟩
    rcases (isCutGenILPFeasible_iff_isCutGenMinILPFeasible_and_obj hm').mp hx' with
      ⟨_, hcard'⟩
    have hle : cutGenMinObj G x ≤ cutGenMinObj G x' := hopt ‹_›
    rw [cutGenMinObj_def, cutGenMinObj_def, hcard'] at hle
    rw [cutGenMinObj_def] at hlt
    omega

/-! ### 2. Stage-Level Iterative Cut-Generation Properties -/

/-- Whenever `1 ≤ m` and `𝒰` already contains all minimal unavoidable sets of cardinality
strictly less than `m`, any feasible solution `x` to the `m`-parameterized cut-generation ILP
yields a minimally unavoidable set `diffCellsOfILPVar G x`. -/
theorem proposition_cutGen_minimal {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {m : ℕ} {𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ}
    (hm : 1 ≤ m)
    (hprev : ∀ V : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
      V.card < m → IsMinimalUnavoidableSet G (V : Set (Fin (s ^ 2) × Fin (s ^ 2))) → V ∈ 𝒰)
    (hx : IsCutGenILPFeasible G m 𝒰 x) :
    IsMinimalUnavoidableSet G (diffCellsOfILPVar G x : Set (Fin (s ^ 2) × Fin (s ^ 2))) := by
  classical
  rcases diffCellsOfILPVar_properties hm hx with ⟨hcard, hunav, hnot_sub⟩
  rw [isMinimalUnavoidableSet_iff_ssubset]
  refine ⟨hunav, fun W hWU hW ↦ ?_⟩
  rcases exists_isMinimalUnavoidableSet_subset hW with ⟨W₀, hW₀W, hW₀min⟩
  let V : Finset (Fin (s ^ 2) × Fin (s ^ 2)) := W₀.toFinset
  have hV_coe : (V : Set (Fin (s ^ 2) × Fin (s ^ 2))) = W₀ := Set.coe_toFinset W₀
  have hVU : V ⊂ diffCellsOfILPVar G x := by
    rw [← Finset.coe_ssubset, hV_coe]
    exact lt_of_le_of_lt hW₀W hWU
  have hVcard : V.card < m := by
    rw [← hcard]
    exact Finset.card_lt_card hVU
  have hV_in : V ∈ 𝒰 := hprev V hVcard (by rwa [hV_coe])
  exact hnot_sub V hV_in hVU.subset

/-- Stage completeness: suppose every set in `𝒰` is unavoidable, `𝒰` already contains all minimal
unavoidable sets of cardinality `< m`, and stage `m` has been exhausted
(`∀ x, ¬ IsCutGenILPFeasible G m 𝒰 x`). Then `𝒰` contains all minimal unavoidable sets of
cardinality `≤ m`. -/
theorem proposition_cutGen_complete {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {m : ℕ} {𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))}
    (hvalid𝒰 : ∀ V ∈ 𝒰, IsUnavoidableSet G (V : Set (Fin (s ^ 2) × Fin (s ^ 2))))
    (hprev : ∀ V : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
      V.card < m → IsMinimalUnavoidableSet G (V : Set (Fin (s ^ 2) × Fin (s ^ 2))) → V ∈ 𝒰)
    (hexhausted : ∀ x, ¬ IsCutGenILPFeasible G m 𝒰 x) :
    ∀ U : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
      U.card ≤ m → IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) → U ∈ 𝒰 := by
  intro U hcard hUmin
  rcases Nat.lt_or_eq_of_le hcard with hlt | heq
  · exact hprev U hlt hUmin
  · by_contra hU_not_in
    rcases isUnavoidableSet_iff.mp hUmin.isUnavoidableSet with ⟨G', hG', hne, hagree⟩
    let U' : Finset (Fin (s ^ 2) × Fin (s ^ 2)) :=
      diffCellsOfILPVar G (gridIndicatorVar G')
    have hU'_sub : (U' : Set (Fin (s ^ 2) × Fin (s ^ 2))) ⊆ (U : Set _) := by
      intro p hp
      simp only [U', Finset.mem_coe, diffCellsOfILPVar_gridIndicatorVar, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp
      by_contra hpU
      exact hp (hagree p hpU)
    have hU'_unav : IsUnavoidableSet G (U' : Set (Fin (s ^ 2) × Fin (s ^ 2))) := by
      simp only [U', diffCellsOfILPVar_gridIndicatorVar]
      exact isUnavoidableSet_iff.mpr ⟨G', hG', hne, fun p hp ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
        exact hp⟩
    have hU'_eq_U : U' = U := by
      rw [← Finset.coe_inj]
      exact ((isMinimalUnavoidableSet_iff.mp hUmin).eq_of_superset hU'_unav hU'_sub).symm
    have hfeas : IsCutGenILPFeasible G m 𝒰 (gridIndicatorVar G') := by
      refine isCutGenILPFeasible_iff.mpr ⟨isSudokuILPFeasible_gridIndicatorVar hG', ?_, ?_⟩
      · rw [sum_diag_gridIndicatorVar_eq_sub_card]
        change ((s ^ 4 : ℕ) : ℝ) - (U'.card : ℝ) = ((s ^ 4 : ℕ) : ℝ) - (m : ℝ)
        rw [hU'_eq_U, heq]
      · intro V hV
        rw [nogood_cut_iff_not_subset]
        change ¬ (V ⊆ U')
        rw [hU'_eq_U]
        intro hVU
        have hV_eq_U : (V : Set (Fin (s ^ 2) × Fin (s ^ 2))) = (U : Set _) :=
          ((isMinimalUnavoidableSet_iff.mp hUmin).eq_of_superset (hvalid𝒰 V hV)
            (Finset.coe_subset.mpr hVU)).symm
        rw [Finset.coe_inj] at hV_eq_U
        exact hU_not_in (hV_eq_U ▸ hV)
    exact hexhausted (gridIndicatorVar G') hfeas

/-- Global termination across stages $m = 1, \dots, s^4$: once stage $s^4$ is exhausted, `𝒰`
contains every minimal unavoidable set of `G`. -/
theorem proposition_cutGen_eventually_all_minimal {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))}
    (hvalid𝒰 : ∀ V ∈ 𝒰, IsUnavoidableSet G (V : Set (Fin (s ^ 2) × Fin (s ^ 2))))
    (hprev : ∀ V : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
      V.card < s ^ 4 →
      IsMinimalUnavoidableSet G (V : Set (Fin (s ^ 2) × Fin (s ^ 2))) → V ∈ 𝒰)
    (hexhausted : ∀ x, ¬ IsCutGenILPFeasible G (s ^ 4) 𝒰 x) :
    ∀ U : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
      IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) → U ∈ 𝒰 := by
  intro U hUmin
  have hle : U.card ≤ s ^ 4 := by
    calc
      U.card ≤ (Finset.univ : Finset (Fin (s ^ 2) × Fin (s ^ 2))).card :=
        Finset.card_le_univ U
      _ = s ^ 4 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        ring
  exact proposition_cutGen_complete hvalid𝒰 hprev hexhausted U hle hUmin

/-! ### 3. Sequential Cut-Generation Procedure State Machine -/

/-- State of the sequential unavoidable-set cut-generation algorithm, recording the current
difference cardinality `m` and the accumulated collection of no-good cut cell sets `cuts`. -/
@[ext]
structure CutGenState (s : ℕ) where
  /-- Current target Hamming distance `m ≥ 1` in constraint `(D1)`. -/
  m : ℕ
  /-- Finite collection `𝒰` of unavoidable sets generated so far. -/
  cuts : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))

/-- Initial state `(m = 1, 𝒰 = ∅)` of the cut-generation procedure. -/
def CutGenState.init {s : ℕ} : CutGenState s :=
  ⟨1, ∅⟩

@[simp] theorem CutGenState.init_m (s : ℕ) :
    (CutGenState.init (s := s)).m = 1 := by
  change (⟨1, ∅⟩ : CutGenState s).m = 1
  rfl

@[simp] theorem CutGenState.init_cuts (s : ℕ) :
    (CutGenState.init (s := s)).cuts = ∅ := by
  change (⟨1, ∅⟩ : CutGenState s).cuts = ∅
  rfl

theorem CutGenState.init_def (s : ℕ) :
    (CutGenState.init (s := s)) = ⟨1, ∅⟩ := by
  ext <;> simp

/-- Single transition step of the sequential cut-generation procedure: either solve the
`m`-parameterized ILP for a feasible `x` and insert `diffCellsOfILPVar G x` into `cuts` (`addCut`),
or, once the `m`-parameterized ILP is infeasible, advance to `m + 1` (`nextSize`). -/
def CutGenStep {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (st st' : CutGenState s) : Prop :=
  (∃ x, IsCutGenILPFeasible G st.m st.cuts x ∧
      st' = ⟨st.m, insert (diffCellsOfILPVar G x) st.cuts⟩) ∨
    ((∀ x, ¬ IsCutGenILPFeasible G st.m st.cuts x) ∧
      st' = ⟨st.m + 1, st.cuts⟩)

@[simp] theorem cutGenStep_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {st st' : CutGenState s} :
    CutGenStep G st st' ↔
      (∃ x, IsCutGenILPFeasible G st.m st.cuts x ∧
          st' = ⟨st.m, insert (diffCellsOfILPVar G x) st.cuts⟩) ∨
        ((∀ x, ¬ IsCutGenILPFeasible G st.m st.cuts x) ∧
          st' = ⟨st.m + 1, st.cuts⟩) :=
  Iff.rfl

theorem cutGenStep_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (st st' : CutGenState s) :
    CutGenStep G st st' =
      ((∃ x, IsCutGenILPFeasible G st.m st.cuts x ∧
          st' = ⟨st.m, insert (diffCellsOfILPVar G x) st.cuts⟩) ∨
        ((∀ x, ¬ IsCutGenILPFeasible G st.m st.cuts x) ∧
          st' = ⟨st.m + 1, st.cuts⟩)) :=
  propext cutGenStep_iff

/-- Adding a new cut generated from a feasible ILP solution `x` is a valid `CutGenStep`. -/
theorem CutGenStep.addCut {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {st : CutGenState s}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ}
    (hx : IsCutGenILPFeasible G st.m st.cuts x) :
    CutGenStep G st ⟨st.m, insert (diffCellsOfILPVar G x) st.cuts⟩ :=
  Or.inl ⟨x, hx, rfl⟩

/-- Advancing from an exhausted stage `st.m` to `st.m + 1` is a valid `CutGenStep`. -/
theorem CutGenStep.nextSize {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {st : CutGenState s}
    (hex : ∀ x, ¬ IsCutGenILPFeasible G st.m st.cuts x) :
    CutGenStep G st ⟨st.m + 1, st.cuts⟩ :=
  Or.inr ⟨hex, rfl⟩

/-- Multi-step reachability relation of the iterative cut-generation procedure. -/
def CutGenReachable {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    CutGenState s → CutGenState s → Prop :=
  Relation.ReflTransGen (CutGenStep G)

@[simp] theorem cutGenReachable_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {st st' : CutGenState s} :
    CutGenReachable G st st' ↔ Relation.ReflTransGen (CutGenStep G) st st' :=
  Iff.rfl

theorem cutGenReachable_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (st st' : CutGenState s) :
    CutGenReachable G st st' = Relation.ReflTransGen (CutGenStep G) st st' :=
  propext cutGenReachable_iff

/-- Loop invariant maintained along every run of the cut-generation procedure from `(1, ∅)`:
1. `1 ≤ st.m`;
2. every generated set in `st.cuts` is minimally unavoidable for `G`;
3. every minimal unavoidable set of `G` with cardinality strictly less than `st.m` is already
   contained in `st.cuts`. -/
def CutGenInvariant {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (st : CutGenState s) : Prop :=
  1 ≤ st.m ∧
    (∀ U ∈ st.cuts, IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2)))) ∧
    (∀ U : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
      U.card < st.m → IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) →
        U ∈ st.cuts)

@[simp] theorem cutGenInvariant_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {st : CutGenState s} :
    CutGenInvariant G st ↔
      1 ≤ st.m ∧
        (∀ U ∈ st.cuts, IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2)))) ∧
        (∀ U : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
          U.card < st.m → IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) →
            U ∈ st.cuts) :=
  Iff.rfl

theorem cutGenInvariant_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (st : CutGenState s) :
    CutGenInvariant G st =
      (1 ≤ st.m ∧
        (∀ U ∈ st.cuts, IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2)))) ∧
        (∀ U : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
          U.card < st.m → IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) →
            U ∈ st.cuts)) :=
  propext cutGenInvariant_iff

/-- The initial state `(m = 1, 𝒰 = ∅)` satisfies `CutGenInvariant`. -/
theorem cutGenInvariant_init {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    CutGenInvariant G CutGenState.init := by
  refine cutGenInvariant_iff.mpr ⟨le_rfl, fun U hU ↦ ?_, fun U hlt hUmin ↦ ?_⟩
  · simp at hU
  · simp only [CutGenState.init_m, Nat.lt_one_iff, Finset.card_eq_zero] at hlt
    subst hlt
    have hempty : ((∅ : Finset (Fin (s ^ 2) × Fin (s ^ 2))) :
        Set (Fin (s ^ 2) × Fin (s ^ 2))) = ∅ := Finset.coe_empty
    have hUunav : IsUnavoidableSet G ∅ := by
      simpa [hempty] using hUmin.isUnavoidableSet
    exact absurd hUunav (not_isUnavoidableSet_empty G)

/-- Every transition step `CutGenStep G st st'` preserves `CutGenInvariant G`. -/
theorem CutGenStep.preserve_invariant {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {st st' : CutGenState s}
    (hinv : CutGenInvariant G st) (hstep : CutGenStep G st st') :
    CutGenInvariant G st' := by
  rcases cutGenInvariant_iff.mp hinv with ⟨hm, hmin, hprev⟩
  rcases cutGenStep_iff.mp hstep with ⟨x, hx, rfl⟩ | ⟨hex, rfl⟩
  · have hnew :
        IsMinimalUnavoidableSet G
          (diffCellsOfILPVar G x : Set (Fin (s ^ 2) × Fin (s ^ 2))) :=
      proposition_cutGen_minimal hm hprev hx
    refine cutGenInvariant_iff.mpr ⟨hm, fun U hU ↦ ?_, fun U hlt hUmin ↦ ?_⟩
    · rcases Finset.mem_insert.mp hU with rfl | hU_old
      · exact hnew
      · exact hmin U hU_old
    · exact Finset.mem_insert_of_mem (hprev U hlt hUmin)
  · have hvalid : ∀ V ∈ st.cuts, IsUnavoidableSet G (V : Set (Fin (s ^ 2) × Fin (s ^ 2))) :=
      fun V hV ↦ (hmin V hV).isUnavoidableSet
    refine cutGenInvariant_iff.mpr ⟨Nat.le_succ_of_le hm, hmin, fun U hlt hUmin ↦ ?_⟩
    exact proposition_cutGen_complete hvalid hprev hex U (Nat.lt_succ_iff.mp hlt) hUmin

/-- Every state reachable from `(m = 1, 𝒰 = ∅)` satisfies `CutGenInvariant`. -/
theorem cutGenReachable_invariant {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {st : CutGenState s}
    (hreach : CutGenReachable G CutGenState.init st) :
    CutGenInvariant G st := by
  rw [cutGenReachable_iff] at hreach
  induction hreach with
  | refl => exact cutGenInvariant_init G
  | tail _ hstep ih => exact hstep.preserve_invariant ih

/-- **Iterated cut generation preserves minimality on procedure runs**: at any state `st`
reachable from `(m = 1, ∅)` and any feasible solution `x` of the current stage `st.m`, the newly
added cut `diffCellsOfILPVar G x` is minimally unavoidable for `G` and was not already present in
`st.cuts`. -/
theorem proposition_cutGen_run_minimal {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {st : CutGenState s}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ}
    (hreach : CutGenReachable G CutGenState.init st)
    (hx : IsCutGenILPFeasible G st.m st.cuts x) :
    IsMinimalUnavoidableSet G (diffCellsOfILPVar G x : Set (Fin (s ^ 2) × Fin (s ^ 2))) ∧
      diffCellsOfILPVar G x ∉ st.cuts := by
  rcases cutGenInvariant_iff.mp (cutGenReachable_invariant hreach) with ⟨hm, _, hprev⟩
  refine ⟨proposition_cutGen_minimal hm hprev hx, fun hmem ↦ ?_⟩
  exact (diffCellsOfILPVar_properties hm hx).2.2 _ hmem Finset.Subset.rfl

/-- Helper: in any feasible solution `x` of `IsCutGenILPFeasible G m 𝒰 x` with `1 ≤ m`, the stage
parameter `m` cannot exceed the board size `s ^ 4`. -/
private theorem le_pow_four_of_isCutGenILPFeasible {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {m : ℕ} {𝒰 : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ}
    (hm : 1 ≤ m) (hx : IsCutGenILPFeasible G m 𝒰 x) :
    m ≤ s ^ 4 := by
  rcases diffCellsOfILPVar_properties hm hx with ⟨hcard, _, _⟩
  rw [← hcard]
  calc
    (diffCellsOfILPVar G x).card ≤
        (Finset.univ : Finset (Fin (s ^ 2) × Fin (s ^ 2))).card := Finset.card_le_univ _
    _ = s ^ 4 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      ring

/-- Helper: constructive finite termination of the iterative cut-generation procedure from any
state `st` with `st.m ≤ s ^ 4 + 1` reachable from `(1, ∅)`, proved by nested strong induction on
`a = s ^ 4 + 1 - st.m` and `b = Finset.univ.card - st.cuts.card`. -/
private theorem exists_complete_cutGen_run_from {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    ∀ (a b : ℕ) (st : CutGenState s),
      s ^ 4 + 1 - st.m = a →
      (Finset.univ : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))).card - st.cuts.card = b →
      CutGenReachable G CutGenState.init st →
      st.m ≤ s ^ 4 + 1 →
      ∃ st' : CutGenState s,
        CutGenReachable G st st' ∧
        st'.m = s ^ 4 + 1 ∧
        (∀ x, ¬ IsCutGenILPFeasible G st'.m st'.cuts x) := by
  classical
  intro a
  induction a using Nat.strong_induction_on with
  | ind a iha =>
    intro b
    induction b using Nat.strong_induction_on with
    | ind b ihb =>
      intro st ha hb hreach hle
      rcases cutGenInvariant_iff.mp (cutGenReachable_invariant hreach) with ⟨hm, _, _⟩
      by_cases hdone : st.m = s ^ 4 + 1
      · refine ⟨st, Relation.ReflTransGen.refl, hdone, fun x hx ↦ ?_⟩
        have hbad := le_pow_four_of_isCutGenILPFeasible hm hx
        omega
      · have hst_le : st.m ≤ s ^ 4 := by omega
        by_cases hex : ∃ x, IsCutGenILPFeasible G st.m st.cuts x
        · rcases hex with ⟨x, hx⟩
          let st₁ : CutGenState s := ⟨st.m, insert (diffCellsOfILPVar G x) st.cuts⟩
          have hstep : CutGenStep G st st₁ := CutGenStep.addCut hx
          have hreach₁ : CutGenReachable G CutGenState.init st₁ :=
            Relation.ReflTransGen.tail hreach hstep
          have hnotmem : diffCellsOfILPVar G x ∉ st.cuts :=
            (proposition_cutGen_run_minimal hreach hx).2
          have hcard_lt : st.cuts.card < st₁.cuts.card := by
            change st.cuts.card < (insert (diffCellsOfILPVar G x) st.cuts).card
            rw [Finset.card_insert_of_notMem hnotmem]
            exact Nat.lt_succ_self _
          have hcard_le_univ :
              st₁.cuts.card ≤
                (Finset.univ : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))).card :=
            Finset.card_le_univ _
          have hb_lt :
              (Finset.univ : Finset (Finset (Fin (s ^ 2) × Fin (s ^ 2)))).card -
                st₁.cuts.card < b := by
            omega
          rcases ihb _ hb_lt st₁ ha rfl hreach₁ hle with ⟨st', hreach', hm', hex'⟩
          exact ⟨st', Relation.ReflTransGen.head hstep hreach', hm', hex'⟩
        · push Not at hex
          let st₁ : CutGenState s := ⟨st.m + 1, st.cuts⟩
          have hstep : CutGenStep G st st₁ := CutGenStep.nextSize hex
          have hreach₁ : CutGenReachable G CutGenState.init st₁ :=
            Relation.ReflTransGen.tail hreach hstep
          have hle₁ : st₁.m ≤ s ^ 4 + 1 := by
            change st.m + 1 ≤ s ^ 4 + 1
            omega
          have ha_lt : s ^ 4 + 1 - st₁.m < a := by
            change s ^ 4 + 1 - (st.m + 1) < a
            omega
          rcases iha _ ha_lt _ st₁ rfl rfl hreach₁ hle₁ with ⟨st', hreach', hm', hex'⟩
          exact ⟨st', Relation.ReflTransGen.head hstep hreach', hm', hex'⟩

/-- **Completeness and finite termination of the iterative cut-generation procedure**:
1. Any state `st` reachable from `(m = 1, 𝒰 = ∅)` with `s ^ 4 < st.m` has accumulated the exact
   set of all minimal unavoidable sets of `G`.
2. For every grid `G`, there exists a finite run starting at `CutGenState.init` and terminating at
   a state `st` with `st.m = s ^ 4 + 1` where `st.cuts` equals the set of all minimal unavoidable
   sets of `G` and no further `addCut` transition is possible. -/
theorem proposition_cutGen_run_complete {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    (∀ st : CutGenState s,
      CutGenReachable G CutGenState.init st → s ^ 4 < st.m →
        ∀ U : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
          U ∈ st.cuts ↔ IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2)))) ∧
    ∃ st : CutGenState s,
      CutGenReachable G CutGenState.init st ∧
      st.m = s ^ 4 + 1 ∧
      (∀ U : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
        U ∈ st.cuts ↔ IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2)))) ∧
      (∀ x, ¬ IsCutGenILPFeasible G st.m st.cuts x) := by
  have hcomplete :
      ∀ st : CutGenState s,
        CutGenReachable G CutGenState.init st → s ^ 4 < st.m →
          ∀ U : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
            U ∈ st.cuts ↔ IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) := by
    intro st hreach hdone U
    rcases cutGenInvariant_iff.mp (cutGenReachable_invariant hreach) with ⟨_, hmin, hprev⟩
    refine ⟨fun hU ↦ hmin U hU, fun hUmin ↦ hprev U ?_ hUmin⟩
    have hle : U.card ≤ s ^ 4 := by
      calc
        U.card ≤ (Finset.univ : Finset (Fin (s ^ 2) × Fin (s ^ 2))).card :=
          Finset.card_le_univ U
        _ = s ^ 4 := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          ring
    exact lt_of_le_of_lt hle hdone
  have hinit_le : (CutGenState.init (s := s)).m ≤ s ^ 4 + 1 := by
    rw [CutGenState.init_m]
    exact Nat.le_add_left 1 (s ^ 4)
  rcases exists_complete_cutGen_run_from G _ _ CutGenState.init rfl rfl
      Relation.ReflTransGen.refl hinit_le with ⟨st, hreach, hm_eq, hex⟩
  refine ⟨hcomplete, st, hreach, hm_eq, hcomplete st hreach (by omega), hex⟩

/-- Existence of a finite terminating run of the cut-generation procedure starting from
`CutGenState.init` that enumerates all minimal unavoidable sets of `G`. -/
theorem exists_complete_cutGen_run {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    ∃ st : CutGenState s,
      CutGenReachable G CutGenState.init st ∧
      st.m = s ^ 4 + 1 ∧
      (∀ U : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
        U ∈ st.cuts ↔ IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2)))) ∧
      (∀ x, ¬ IsCutGenILPFeasible G st.m st.cuts x) :=
  (proposition_cutGen_run_complete G).2

end Papers.arxiv_2305_01697
