module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Terpin, Nicolas Lanzetti, Florian
   Dörfler, "Dynamic Programming in Probability Spaces via Optimal Transport", arXiv:2302.13550
   (v1), https://arxiv.org/abs/2302.13550, DOI: https://doi.org/10.1137/23M1560902. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.FreeMarginal

/-!
# Measure-Space Dynamic Programming Definitions for Optimal Control

Definitions for discrete-time finite-horizon optimal control in probability spaces via optimal
transport and its ground-space counterpart, following Terpin, Lanzetti, and Dörfler
(*Dynamic Programming in Probability Spaces via Optimal Transport*, `arXiv:2302.13550v1`).

## Main declarations

- `Papers.arxiv_2302_13550.instTopologicalSpaceOptionElim'`,
  `Papers.arxiv_2302_13550.instPolishSpaceOptionElim'`,
  `Papers.arxiv_2302_13550.instBorelSpaceOptionElim'`: scoped topological, Polish, and Borel
  instances on `Option.elim' Y X j`.
- `Papers.arxiv_2302_13550.TailIdx`, `Papers.arxiv_2302_13550.tailHead`,
  `Papers.arxiv_2302_13550.tailLastIdx`, `Papers.arxiv_2302_13550.tailCastSucc`,
  `Papers.arxiv_2302_13550.tailEquivOption`, `Papers.arxiv_2302_13550.tailLastEquivPUnit`,
  `Papers.arxiv_2302_13550.tailZeroEquiv`: tail reference index types and equivalences.
- `Papers.arxiv_2302_13550.groundStateTraj`, `Papers.arxiv_2302_13550.groundOptimalCost`,
  `Papers.arxiv_2302_13550.groundCostToGo`,
  `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo`: ground-space state trajectory,
  finite-horizon optimal control problem, and backward dynamic programming cost-to-go.
- `Papers.arxiv_2302_13550.IsAdmissibleProbControl`,
  `Papers.arxiv_2302_13550.probOptimalCost`, `Papers.arxiv_2302_13550.probCostToGo`:
  probability-space admissible state-input trajectories, optimal control problem, and dynamic
  programming cost-to-go.
- `Papers.arxiv_2302_13550.stochGroundCostToGo`,
  `Papers.arxiv_2302_13550.stochProbCostToGo`: stochastic local-noise ground-space and
  probability-space dynamic programming recursions.
- `Papers.arxiv_2302_13550.groundCostToGo_finOne_real`,
  `Papers.arxiv_2302_13550.groundCostToGo_finOne_real_zero`,
  `Papers.arxiv_2302_13550.probCostToGo_finOne_real_dirac`,
  `Papers.arxiv_2302_13550.probCostToGo_finOne_real_dirac_zero`: concrete witnesses (under
  standard Lean axioms) on `ℝ`.

## Source correspondence

- `sections/3A_Problem.tex`:
  - Problem:
    `Papers.arxiv_2302_13550.IsAdmissibleProbControl`,
    `Papers.arxiv_2302_13550.probOptimalCost`.
  - Definition 3.6 (`\label{definition:dpa}`, `\eqref{equation:dynamicprogrammingalgorithm}`):
    `Papers.arxiv_2302_13550.probCostToGo`.
  - Auxiliary ground-space problem and DP (`\eqref{equation:dp:originalspace:extended}`):
    `Papers.arxiv_2302_13550.groundStateTraj`, `Papers.arxiv_2302_13550.groundOptimalCost`,
    `Papers.arxiv_2302_13550.groundCostToGo`.
- `sections/3B_MainResult.tex`:
  - Reference-independent stage-cost DP (`\eqref{equation:dp:originalspace}`):
    `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo`.
- `sections/5_Examples.tex`:
  - Stochastic local-noise DP (`\eqref{equation:dpa:stochastic}`):
    `Papers.arxiv_2302_13550.stochGroundCostToGo`,
    `Papers.arxiv_2302_13550.stochProbCostToGo`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13550

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

section OptionElimInstances

universe u v

/-- Topological space on `Option.elim' Y X j` from `Y` at `none` and `X i` at `some i`. -/
scoped instance instTopologicalSpaceOptionElim' {ι : Type u} {X : ι → Type v} {Y : Type v}
    [instX : ∀ i, TopologicalSpace (X i)] [instY : TopologicalSpace Y] (j : Option ι) :
    TopologicalSpace (Option.elim' Y X j) :=
  Option.rec (motive := fun k ↦ TopologicalSpace (Option.elim' Y X k)) instY instX j

/-- Polish space instance on `Option.elim' Y X j`. -/
scoped instance instPolishSpaceOptionElim' {ι : Type u} {X : ι → Type v} {Y : Type v}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y]
    [hX : ∀ i, PolishSpace (X i)] [hY : PolishSpace Y] (j : Option ι) :
    PolishSpace (Option.elim' Y X j) := by
  cases j with
  | none => exact hY
  | some i => exact hX i

/-- Borel space instance on `Option.elim' Y X j` matching `instMeasurableSpaceOptionElim'`. -/
scoped instance instBorelSpaceOptionElim' {ι : Type u} {X : ι → Type v} {Y : Type v}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y]
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    [hX : ∀ i, BorelSpace (X i)] [hY : BorelSpace Y] (j : Option ι) :
    BorelSpace (Option.elim' Y X j) := by
  cases j with
  | none => exact hY
  | some i => exact hX i

end OptionElimInstances

/-! ### Tail index types and equivalences -/

section TailIdx

/-- Indices `t : Fin (N + 1)` from stage `k` to the horizon `N`. -/
abbrev TailIdx (N : ℕ) (k : Fin (N + 1)) : Type :=
  {t : Fin (N + 1) // k.1 ≤ t.1}

/-- Fintype instance on `TailIdx N k`. -/
scoped instance instFintypeTailIdx (N : ℕ) (k : Fin (N + 1)) : Fintype (TailIdx N k) :=
  Subtype.fintype _

/-- `TailIdx N k` is nonempty since `k ∈ TailIdx N k`. -/
scoped instance instNonemptyTailIdx (N : ℕ) (k : Fin (N + 1)) : Nonempty (TailIdx N k) :=
  ⟨⟨k, le_rfl⟩⟩

/-- Initial index `k` as an element of `TailIdx N k`. -/
def tailHead {N : ℕ} (k : Fin (N + 1)) : TailIdx N k :=
  ⟨k, le_rfl⟩

@[simp, grind =] theorem tailHead_coe {N : ℕ} (k : Fin (N + 1)) :
    ((tailHead k : TailIdx N k) : Fin (N + 1)) = k := rfl

/-- Terminal index `Fin.last N` as an element of `TailIdx N k`. -/
def tailLastIdx {N : ℕ} (k : Fin (N + 1)) : TailIdx N k :=
  ⟨Fin.last N, Nat.lt_succ_iff.mp k.2⟩

@[simp, grind =] theorem tailLastIdx_coe {N : ℕ} (k : Fin (N + 1)) :
    ((tailLastIdx k : TailIdx N k) : Fin (N + 1)) = Fin.last N := rfl

/-- Inclusion of `TailIdx N k.succ` into `TailIdx N k.castSucc`. -/
def tailCastSucc {N : ℕ} {k : Fin N} (t : TailIdx N k.succ) : TailIdx N k.castSucc :=
  ⟨t.1, (Nat.le_succ k.1).trans t.2⟩

@[simp, grind =] theorem tailCastSucc_coe {N : ℕ} {k : Fin N} (t : TailIdx N k.succ) :
    ((tailCastSucc t : TailIdx N k.castSucc) : Fin (N + 1)) = t.1 := rfl

/-- Splitting `TailIdx N k.castSucc` into `none` (corresponding to `tailHead k.castSucc`) and
`some t` (corresponding to `tailCastSucc t`). -/
def tailEquivOption {N : ℕ} {k : Fin N} : TailIdx N k.castSucc ≃ Option (TailIdx N k.succ) where
  toFun t :=
    if h : t.1.1 = k.1 then none
    else some ⟨t.1, Nat.lt_of_le_of_ne t.2 (Ne.symm h)⟩
  invFun
    | none => tailHead k.castSucc
    | some t => tailCastSucc t
  left_inv t := by
    by_cases h : t.1.1 = k.1
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (Fin.ext h.symm)
    · simp [h, tailCastSucc]
  right_inv
    | none => by simp [tailHead]
    | some t => by
      have hne : t.1.1 ≠ k.1 := Nat.ne_of_gt t.2
      simp [tailCastSucc, hne]

@[simp, grind =] theorem tailEquivOption_tailHead {N : ℕ} (k : Fin N) :
    tailEquivOption (tailHead k.castSucc) = none := by
  simp [tailEquivOption, tailHead]

@[simp, grind =] theorem tailEquivOption_tailCastSucc {N : ℕ} {k : Fin N} (t : TailIdx N k.succ) :
    tailEquivOption (tailCastSucc t) = some t := by
  have hne : t.1.1 ≠ k.1 := Nat.ne_of_gt t.2
  simp [tailEquivOption, tailCastSucc, hne]

@[simp, grind =] theorem tailEquivOption_symm_none {N : ℕ} (k : Fin N) :
    (tailEquivOption (N := N) (k := k)).symm none = tailHead k.castSucc := rfl

@[simp, grind =] theorem tailEquivOption_symm_some {N : ℕ} {k : Fin N} (t : TailIdx N k.succ) :
    (tailEquivOption (N := N) (k := k)).symm (some t) = tailCastSucc t := rfl

@[simp] theorem tailEquivOption_eq_none_iff {N : ℕ} {k : Fin N} {t : TailIdx N k.castSucc} :
    tailEquivOption t = none ↔ t = tailHead k.castSucc :=
  tailEquivOption.eq_symm_apply.symm

/-- `TailIdx N (Fin.last N)` has a single element, hence is equivalent to `Unit`. -/
def tailLastEquivPUnit (N : ℕ) : TailIdx N (Fin.last N) ≃ Unit where
  toFun _ := ()
  invFun _ := tailHead (Fin.last N)
  left_inv t := Subtype.ext (Fin.ext (le_antisymm t.2 (Nat.lt_succ_iff.mp t.1.2)))
  right_inv _ := rfl

@[simp, grind =] theorem tailLastEquivPUnit_apply (N : ℕ) (t : TailIdx N (Fin.last N)) :
    tailLastEquivPUnit N t = () := rfl

@[simp, grind =] theorem tailLastEquivPUnit_symm_apply (N : ℕ) (u : Unit) :
    (tailLastEquivPUnit N).symm u = tailHead (Fin.last N) := rfl

/-- Subsingleton instance on `TailIdx N (Fin.last N)`. -/
scoped instance instSubsingletonTailIdxLast (N : ℕ) : Subsingleton (TailIdx N (Fin.last N)) :=
  (tailLastEquivPUnit N).injective.subsingleton

/-- Every element of `TailIdx N (Fin.last N)` equals `tailHead (Fin.last N)`. -/
theorem tailIdx_last_eq {N : ℕ} (t : TailIdx N (Fin.last N)) : t = tailHead (Fin.last N) :=
  Subsingleton.elim _ _

/-- `TailIdx N 0` is equivalent to `Fin (N + 1)`. -/
def tailZeroEquiv (N : ℕ) : TailIdx N 0 ≃ Fin (N + 1) where
  toFun t := t.1
  invFun i := ⟨i, Nat.zero_le _⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem tailZeroEquiv_apply (N : ℕ) (t : TailIdx N 0) :
    tailZeroEquiv N t = t.1 := rfl

theorem tailZeroEquiv_symm_apply (N : ℕ) (i : Fin (N + 1)) :
    (tailZeroEquiv N).symm i = ⟨i, Nat.zero_le _⟩ := rfl

@[simp, grind =] theorem tailZeroEquiv_symm_coe (N : ℕ) (i : Fin (N + 1)) :
    (((tailZeroEquiv N).symm i : TailIdx N 0) : Fin (N + 1)) = i := rfl

end TailIdx

/-! ### Ground-space optimal control problem and dynamic programming -/

section GroundProblem

variable {N : ℕ} {X R : Fin (N + 1) → Type*} {U : Fin N → Type*}

/-- State trajectory generated by ground dynamics `f`, initial state `x₀`, and control sequence
`u`. -/
def groundStateTraj (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (x₀ : X 0)
    (u : ∀ k : Fin N, U k) : ∀ k : Fin (N + 1), X k :=
  Fin.induction x₀ (fun k xk ↦ f k (xk, u k))

/-- Definitional unfolding of `Papers.arxiv_2302_13550.groundStateTraj`. -/
theorem groundStateTraj_def (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (x₀ : X 0)
    (u : ∀ k : Fin N, U k) :
    groundStateTraj f x₀ u = Fin.induction x₀ (fun k xk ↦ f k (xk, u k)) := rfl

@[simp, grind =] theorem groundStateTraj_zero (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (x₀ : X 0) (u : ∀ k : Fin N, U k) : groundStateTraj f x₀ u 0 = x₀ := rfl

@[simp, grind =] theorem groundStateTraj_succ (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (x₀ : X 0) (u : ∀ k : Fin N, U k) (k : Fin N) :
    groundStateTraj f x₀ u k.succ = f k (groundStateTraj f x₀ u k.castSucc, u k) := rfl

/-- Ground-space finite-horizon optimal control value from initial state `x₀` along reference
trajectory `r`. -/
def groundOptimalCost (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (x₀ : X 0) (r : ∀ k : Fin (N + 1), R k) : ℝ≥0∞ :=
  ⨅ u : ∀ k : Fin N, U k,
    V (groundStateTraj f x₀ u (Fin.last N), r (Fin.last N)) +
      ∑ k : Fin N, g k ((groundStateTraj f x₀ u k.castSucc, u k), r k.castSucc)

/-- Defining infimum representation of `Papers.arxiv_2302_13550.groundOptimalCost`. -/
theorem groundOptimalCost_def (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (x₀ : X 0) (r : ∀ k : Fin (N + 1), R k) :
    groundOptimalCost f g V x₀ r =
      ⨅ u : ∀ k : Fin N, U k,
        V (groundStateTraj f x₀ u (Fin.last N), r (Fin.last N)) +
          ∑ k : Fin N, g k ((groundStateTraj f x₀ u k.castSucc, u k), r k.castSucc) := rfl

/-- Any admissible ground control sequence bounds `groundOptimalCost` from above. -/
theorem groundOptimalCost_le (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (x₀ : X 0) (r : ∀ k : Fin (N + 1), R k) (u : ∀ k : Fin N, U k) :
    groundOptimalCost f g V x₀ r ≤
      V (groundStateTraj f x₀ u (Fin.last N), r (Fin.last N)) +
        ∑ k : Fin N, g k ((groundStateTraj f x₀ u k.castSucc, u k), r k.castSucc) :=
  iInf_le _ u

/-- A lower bound across all control sequences bounds `groundOptimalCost` from below. -/
theorem le_groundOptimalCost {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    {x₀ : X 0} {r : ∀ k : Fin (N + 1), R k} {a : ℝ≥0∞}
    (h : ∀ u : ∀ k : Fin N, U k,
      a ≤ V (groundStateTraj f x₀ u (Fin.last N), r (Fin.last N)) +
        ∑ k : Fin N, g k ((groundStateTraj f x₀ u k.castSucc, u k), r k.castSucc)) :
    a ≤ groundOptimalCost f g V x₀ r :=
  le_iInf h

/-- At horizon `N = 0`, `groundOptimalCost` evaluates directly to `V (x₀, r 0)`. -/
@[simp] theorem groundOptimalCost_zero {X R : Fin 1 → Type*} {U : Fin 0 → Type*}
    (f : ∀ k : Fin 0, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin 0, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last 0) × R (Fin.last 0) → ℝ≥0∞)
    (x₀ : X 0) (r : ∀ k : Fin 1, R k) :
    groundOptimalCost f g V x₀ r = V (x₀, r 0) := by
  refine le_antisymm ?_ (le_groundOptimalCost fun u ↦ by simp)
  exact (groundOptimalCost_le f g V x₀ r fun k ↦ k.elim0).trans_eq (by simp)

/-- Ground-space dynamic programming cost-to-go `j_k(x_k, y_k, ..., y_N)` defined by backward
recursion from `Fin.last N`. -/
def groundCostToGo (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) :
    ∀ k : Fin (N + 1), X k × (∀ t : TailIdx N k, R t.1) → ℝ≥0∞ :=
  Fin.reverseInduction
    (motive := fun k ↦ X k × (∀ t : TailIdx N k, R t.1) → ℝ≥0∞)
    (fun p ↦ V (p.1, p.2 (tailHead (Fin.last N))))
    (fun k next p ↦
      ⨅ u : U k, g k ((p.1, u), p.2 (tailHead k.castSucc)) +
        next (f k (p.1, u), fun t ↦ p.2 (tailCastSucc t)))

/-- Definitional unfolding of `Papers.arxiv_2302_13550.groundCostToGo`. -/
theorem groundCostToGo_def (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) :
    groundCostToGo f g V =
      Fin.reverseInduction
        (motive := fun k ↦ X k × (∀ t : TailIdx N k, R t.1) → ℝ≥0∞)
        (fun p ↦ V (p.1, p.2 (tailHead (Fin.last N))))
        (fun k next p ↦
          ⨅ u : U k, g k ((p.1, u), p.2 (tailHead k.castSucc)) +
            next (f k (p.1, u), fun t ↦ p.2 (tailCastSucc t))) := rfl

@[simp, grind =] theorem groundCostToGo_last (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (p : X (Fin.last N) × (∀ t : TailIdx N (Fin.last N), R t.1)) :
    groundCostToGo f g V (Fin.last N) p = V (p.1, p.2 (tailHead (Fin.last N))) := by
  rw [groundCostToGo_def, Fin.reverseInduction_last]

@[simp, grind =] theorem groundCostToGo_castSucc (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (k : Fin N) (p : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) :
    groundCostToGo f g V k.castSucc p =
      ⨅ u : U k, g k ((p.1, u), p.2 (tailHead k.castSucc)) +
        groundCostToGo f g V k.succ (f k (p.1, u), fun t ↦ p.2 (tailCastSucc t)) := by
  rw [groundCostToGo_def, Fin.reverseInduction_castSucc]

/-- Every input choice `u : U k` bounds `groundCostToGo` at stage `k.castSucc` from above. -/
theorem groundCostToGo_le (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    {k : Fin N} (p : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) (u : U k) :
    groundCostToGo f g V k.castSucc p ≤
      g k ((p.1, u), p.2 (tailHead k.castSucc)) +
        groundCostToGo f g V k.succ (f k (p.1, u), fun t ↦ p.2 (tailCastSucc t)) := by
  rw [groundCostToGo_castSucc]
  exact iInf_le _ u

/-- A lower bound uniform over `u : U k` bounds `groundCostToGo` at stage `k.castSucc`. -/
theorem le_groundCostToGo {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    {k : Fin N} {p : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)} {a : ℝ≥0∞}
    (h : ∀ u : U k, a ≤ g k ((p.1, u), p.2 (tailHead k.castSucc)) +
      groundCostToGo f g V k.succ (f k (p.1, u), fun t ↦ p.2 (tailCastSucc t))) :
    a ≤ groundCostToGo f g V k.castSucc p := by
  rw [groundCostToGo_castSucc]
  exact le_iInf h

end GroundProblem

section TwoMarginalGround

variable {N : ℕ} {X : Fin (N + 1) → Type*} {U : Fin N → Type*} {R : Type*}

/-- Ground-space dynamic programming cost-to-go `j_k(x_k, y_N)` for stage costs `g_k(x_k, u_k)`
independent of intermediate references. -/
def twoMarginalGroundCostToGo (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) :
    ∀ k : Fin (N + 1), X k × R → ℝ≥0∞ :=
  Fin.reverseInduction
    (motive := fun k ↦ X k × R → ℝ≥0∞)
    V
    (fun k next p ↦ ⨅ u : U k, g k (p.1, u) + next (f k (p.1, u), p.2))

/-- Definitional unfolding of `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo`. -/
theorem twoMarginalGroundCostToGo_def (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) :
    twoMarginalGroundCostToGo f g V =
      Fin.reverseInduction
        (motive := fun k ↦ X k × R → ℝ≥0∞)
        V
        (fun k next p ↦ ⨅ u : U k, g k (p.1, u) + next (f k (p.1, u), p.2)) := rfl

@[simp, grind =] theorem twoMarginalGroundCostToGo_last
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (p : X (Fin.last N) × R) :
    twoMarginalGroundCostToGo f g V (Fin.last N) p = V p := by
  rw [twoMarginalGroundCostToGo_def, Fin.reverseInduction_last]

@[simp, grind =] theorem twoMarginalGroundCostToGo_castSucc
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (k : Fin N) (p : X k.castSucc × R) :
    twoMarginalGroundCostToGo f g V k.castSucc p =
      ⨅ u : U k, g k (p.1, u) + twoMarginalGroundCostToGo f g V k.succ (f k (p.1, u), p.2) := by
  rw [twoMarginalGroundCostToGo_def, Fin.reverseInduction_castSucc]

/-- Every input choice `u : U k` bounds `twoMarginalGroundCostToGo` from above. -/
theorem twoMarginalGroundCostToGo_le
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) {k : Fin N} (p : X k.castSucc × R) (u : U k) :
    twoMarginalGroundCostToGo f g V k.castSucc p ≤
      g k (p.1, u) + twoMarginalGroundCostToGo f g V k.succ (f k (p.1, u), p.2) := by
  rw [twoMarginalGroundCostToGo_castSucc]
  exact iInf_le _ u

/-- A lower bound uniform over `u : U k` bounds `twoMarginalGroundCostToGo` from below. -/
theorem le_twoMarginalGroundCostToGo
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞}
    {V : X (Fin.last N) × R → ℝ≥0∞} {k : Fin N} {p : X k.castSucc × R} {a : ℝ≥0∞}
    (h : ∀ u : U k, a ≤ g k (p.1, u) + twoMarginalGroundCostToGo f g V k.succ (f k (p.1, u), p.2)) :
    a ≤ twoMarginalGroundCostToGo f g V k.castSucc p := by
  rw [twoMarginalGroundCostToGo_castSucc]
  exact le_iInf h

end TwoMarginalGround

/-! ### Probability-space optimal control problem and dynamic programming -/

section ProbabilityProblem

variable {N : ℕ} {X : Fin (N + 1) → Type*} {U : Fin N → Type*}
  [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)]

/-- Admissibility of a state-input measure trajectory `(μ, lam)` from initial probability measure
`μ₀` under pushforward dynamics `f`. -/
structure IsAdmissibleProbControl (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (μ₀ : Measure (X 0)) (μ : ∀ k : Fin (N + 1), Measure (X k))
    (lam : ∀ k : Fin N, Measure (X k.castSucc × U k)) : Prop where
  /-- Each state distribution `μ k` is a probability measure. -/
  prob_state : ∀ k, IsProbabilityMeasure (μ k)
  /-- Each state-input distribution `lam k` is a probability measure. -/
  prob_input : ∀ k, IsProbabilityMeasure (lam k)
  /-- The initial state distribution equals `μ₀`. -/
  init_eq : μ 0 = μ₀
  /-- The first marginal of `lam k` equals `μ k.castSucc`. -/
  fst_eq : ∀ k, (lam k).fst = μ k.castSucc
  /-- The next state distribution is the pushforward of `lam k` under `f k`. -/
  next_eq : ∀ k, μ k.succ = (lam k).map (f k)

/-- Unfolded equivalence for `Papers.arxiv_2302_13550.IsAdmissibleProbControl`. -/
theorem isAdmissibleProbControl_iff (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (μ₀ : Measure (X 0)) (μ : ∀ k : Fin (N + 1), Measure (X k))
    (lam : ∀ k : Fin N, Measure (X k.castSucc × U k)) :
    IsAdmissibleProbControl f μ₀ μ lam ↔
      (∀ k, IsProbabilityMeasure (μ k)) ∧ (∀ k, IsProbabilityMeasure (lam k)) ∧
        μ 0 = μ₀ ∧ (∀ k, (lam k).fst = μ k.castSucc) ∧ (∀ k, μ k.succ = (lam k).map (f k)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

section WithReference

variable {R : Fin (N + 1) → Type*} [∀ k, MeasurableSpace (R k)]

/-- Probability-space finite-horizon optimal control problem from initial state distribution `μ₀`
along reference distribution trajectory `ρ`. -/
def probOptimalCost (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (μ₀ : Measure (X 0)) (ρ : ∀ k : Fin (N + 1), Measure (R k)) : ℝ≥0∞ :=
  ⨅ (μ : ∀ k : Fin (N + 1), Measure (X k))
    (lam : ∀ k : Fin N, Measure (X k.castSucc × U k))
    (_ : IsAdmissibleProbControl f μ₀ μ lam),
    TauCeti.transportCost V (μ (Fin.last N)) (ρ (Fin.last N)) +
      ∑ k : Fin N, TauCeti.transportCost (g k) (lam k) (ρ k.castSucc)

/-- Defining infimum representation of `Papers.arxiv_2302_13550.probOptimalCost`. -/
theorem probOptimalCost_def (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (μ₀ : Measure (X 0)) (ρ : ∀ k : Fin (N + 1), Measure (R k)) :
    probOptimalCost f g V μ₀ ρ =
      ⨅ (μ : ∀ k : Fin (N + 1), Measure (X k))
        (lam : ∀ k : Fin N, Measure (X k.castSucc × U k))
        (_ : IsAdmissibleProbControl f μ₀ μ lam),
        TauCeti.transportCost V (μ (Fin.last N)) (ρ (Fin.last N)) +
          ∑ k : Fin N, TauCeti.transportCost (g k) (lam k) (ρ k.castSucc) := rfl

/-- Any admissible probability control trajectory bounds `probOptimalCost` from above. -/
theorem probOptimalCost_le (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    {μ₀ : Measure (X 0)} (ρ : ∀ k : Fin (N + 1), Measure (R k))
    {μ : ∀ k : Fin (N + 1), Measure (X k)} {lam : ∀ k : Fin N, Measure (X k.castSucc × U k)}
    (hadm : IsAdmissibleProbControl f μ₀ μ lam) :
    probOptimalCost f g V μ₀ ρ ≤
      TauCeti.transportCost V (μ (Fin.last N)) (ρ (Fin.last N)) +
        ∑ k : Fin N, TauCeti.transportCost (g k) (lam k) (ρ k.castSucc) :=
  iInf₂_le_of_le μ lam (iInf_le _ hadm)

/-- A lower bound across all admissible probability control trajectories bounds
`probOptimalCost` from below. -/
theorem le_probOptimalCost {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    {μ₀ : Measure (X 0)} {ρ : ∀ k : Fin (N + 1), Measure (R k)} {a : ℝ≥0∞}
    (h : ∀ μ lam, IsAdmissibleProbControl f μ₀ μ lam →
      a ≤ TauCeti.transportCost V (μ (Fin.last N)) (ρ (Fin.last N)) +
        ∑ k : Fin N, TauCeti.transportCost (g k) (lam k) (ρ k.castSucc)) :
    a ≤ probOptimalCost f g V μ₀ ρ :=
  le_iInf fun μ ↦ le_iInf₂ fun lam hadm ↦ h μ lam hadm

/-- At horizon `N = 0`, `probOptimalCost` from a probability measure `μ₀` equals
`TauCeti.transportCost V μ₀ (ρ 0)`. -/
@[simp] theorem probOptimalCost_zero {X R : Fin 1 → Type*} {U : Fin 0 → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)] [∀ k, MeasurableSpace (R k)]
    (f : ∀ k : Fin 0, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin 0, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last 0) × R (Fin.last 0) → ℝ≥0∞)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀] (ρ : ∀ k : Fin 1, Measure (R k)) :
    probOptimalCost f g V μ₀ ρ = TauCeti.transportCost V μ₀ (ρ 0) := by
  refine le_antisymm ?_ (le_probOptimalCost fun μ lam hadm ↦ ?_)
  · let μ : ∀ k : Fin 1, Measure (X k) := fun k ↦ (Fin.eq_zero k).symm ▸ μ₀
    have hprob : ∀ k : Fin 1, IsProbabilityMeasure (μ k) := fun k ↦ by
      obtain rfl := Fin.eq_zero k; infer_instance
    have hadm0 : IsAdmissibleProbControl f μ₀ μ (fun k ↦ k.elim0) :=
      ⟨hprob, fun k ↦ k.elim0, rfl, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
    exact (probOptimalCost_le f g V ρ hadm0).trans_eq (by simp [μ])
  · simp [hadm.init_eq]

private lemma isProbabilityMeasure_of_fst_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {lam : Measure (α × β)} (hfst : lam.fst = μ) :
    IsProbabilityMeasure lam :=
  ⟨by rw [← Measure.fst_univ, hfst, measure_univ]⟩

/-- Probability-space dynamic programming cost-to-go `J_k(μ_k, ρ_k, ..., ρ_N)` defined by
backward recursion from `Fin.last N`. -/
def probCostToGo (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) :
    ∀ k : Fin (N + 1), Measure (X k) → (∀ t : TailIdx N k, Measure (R t.1)) → ℝ≥0∞ :=
  Fin.reverseInduction
    (motive := fun k ↦ Measure (X k) → (∀ t : TailIdx N k, Measure (R t.1)) → ℝ≥0∞)
    (fun μ ρTail ↦ TauCeti.transportCost V μ (ρTail (tailHead (Fin.last N))))
    (fun k next μ ρTail ↦
      ⨅ (lam : Measure (X k.castSucc × U k)) (_ : IsProbabilityMeasure lam) (_ : lam.fst = μ),
        TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) +
          next (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t)))

/-- Definitional unfolding of `Papers.arxiv_2302_13550.probCostToGo`. -/
theorem probCostToGo_def (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) :
    probCostToGo f g V =
      Fin.reverseInduction
        (motive := fun k ↦ Measure (X k) → (∀ t : TailIdx N k, Measure (R t.1)) → ℝ≥0∞)
        (fun μ ρTail ↦ TauCeti.transportCost V μ (ρTail (tailHead (Fin.last N))))
        (fun k next μ ρTail ↦
          ⨅ (lam : Measure (X k.castSucc × U k)) (_ : IsProbabilityMeasure lam) (_ : lam.fst = μ),
            TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) +
              next (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t))) := rfl

@[simp, grind =] theorem probCostToGo_last (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (μ : Measure (X (Fin.last N))) (ρTail : ∀ t : TailIdx N (Fin.last N), Measure (R t.1)) :
    probCostToGo f g V (Fin.last N) μ ρTail =
      TauCeti.transportCost V μ (ρTail (tailHead (Fin.last N))) := by
  rw [probCostToGo_def, Fin.reverseInduction_last]

@[simp, grind =] theorem probCostToGo_castSucc (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (k : Fin N) (μ : Measure (X k.castSucc)) (ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)) :
    probCostToGo f g V k.castSucc μ ρTail =
      ⨅ (lam : Measure (X k.castSucc × U k)) (_ : IsProbabilityMeasure lam) (_ : lam.fst = μ),
        TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) +
          probCostToGo f g V k.succ (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t)) := by
  rw [probCostToGo_def, Fin.reverseInduction_castSucc]

/-- Every probability state-input distribution `lam` with first marginal `μ` bounds
`probCostToGo` from above. -/
theorem probCostToGo_le (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    {k : Fin N} {μ : Measure (X k.castSucc)} {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)}
    {lam : Measure (X k.castSucc × U k)} [IsProbabilityMeasure lam] (hfst : lam.fst = μ) :
    probCostToGo f g V k.castSucc μ ρTail ≤
      TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) +
        probCostToGo f g V k.succ (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t)) := by
  rw [probCostToGo_castSucc]
  exact iInf₂_le_of_le lam inferInstance (iInf_le _ hfst)

/-- For a probability state distribution `μ`, any state-input measure `lam` with `lam.fst = μ`
is automatically a probability measure and bounds `probCostToGo` from above. -/
theorem probCostToGo_le_of_fst_eq (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    {k : Fin N} {μ : Measure (X k.castSucc)} [IsProbabilityMeasure μ]
    {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)}
    {lam : Measure (X k.castSucc × U k)} (hfst : lam.fst = μ) :
    probCostToGo f g V k.castSucc μ ρTail ≤
      TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) +
        probCostToGo f g V k.succ (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t)) :=
  have : IsProbabilityMeasure lam := isProbabilityMeasure_of_fst_eq hfst
  probCostToGo_le f g V hfst

/-- A lower bound uniform over probability state-input distributions `lam` with `lam.fst = μ`
bounds `probCostToGo` from below. -/
theorem le_probCostToGo {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    {k : Fin N} {μ : Measure (X k.castSucc)} {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)}
    {a : ℝ≥0∞}
    (h : ∀ lam : Measure (X k.castSucc × U k), IsProbabilityMeasure lam → lam.fst = μ →
      a ≤ TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) +
        probCostToGo f g V k.succ (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t))) :
    a ≤ probCostToGo f g V k.castSucc μ ρTail := by
  rw [probCostToGo_castSucc]
  exact le_iInf fun lam ↦ le_iInf₂ fun hlam hfst ↦ h lam hlam hfst

end WithReference

end ProbabilityProblem

/-! ### Stochastic local-noise dynamic programming -/

section StochasticDP

section StochGround

variable {N : ℕ} {X : Fin (N + 1) → Type*} {U W : Fin N → Type*} {R : Type*}
  [∀ k, MeasurableSpace (W k)]

/-- Stochastic ground-space dynamic programming cost-to-go with local noise `ξ k` on `W k`. -/
def stochGroundCostToGo (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k)) :
    ∀ k : Fin (N + 1), X k × R → ℝ≥0∞ :=
  Fin.reverseInduction
    (motive := fun k ↦ X k × R → ℝ≥0∞)
    V
    (fun k next p ↦
      ⨅ u : U k, ∫⁻ w : W k, g k (p.1, u, w) + next (f k (p.1, u, w), p.2) ∂(ξ k))

/-- Definitional unfolding of `Papers.arxiv_2302_13550.stochGroundCostToGo`. -/
theorem stochGroundCostToGo_def (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k)) :
    stochGroundCostToGo f g V ξ =
      Fin.reverseInduction
        (motive := fun k ↦ X k × R → ℝ≥0∞)
        V
        (fun k next p ↦
          ⨅ u : U k, ∫⁻ w : W k, g k (p.1, u, w) + next (f k (p.1, u, w), p.2) ∂(ξ k)) := rfl

@[simp, grind =] theorem stochGroundCostToGo_last
    (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k))
    (p : X (Fin.last N) × R) :
    stochGroundCostToGo f g V ξ (Fin.last N) p = V p := by
  rw [stochGroundCostToGo_def, Fin.reverseInduction_last]

@[simp, grind =] theorem stochGroundCostToGo_castSucc
    (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k))
    (k : Fin N) (p : X k.castSucc × R) :
    stochGroundCostToGo f g V ξ k.castSucc p =
      ⨅ u : U k, ∫⁻ w : W k,
        g k (p.1, u, w) + stochGroundCostToGo f g V ξ k.succ (f k (p.1, u, w), p.2) ∂(ξ k) := by
  rw [stochGroundCostToGo_def, Fin.reverseInduction_castSucc]

/-- Every input choice `u : U k` bounds `stochGroundCostToGo` from above. -/
theorem stochGroundCostToGo_le
    (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k))
    {k : Fin N} (p : X k.castSucc × R) (u : U k) :
    stochGroundCostToGo f g V ξ k.castSucc p ≤
      ∫⁻ w : W k,
        g k (p.1, u, w) + stochGroundCostToGo f g V ξ k.succ (f k (p.1, u, w), p.2) ∂(ξ k) := by
  rw [stochGroundCostToGo_castSucc]
  exact iInf_le _ u

/-- A lower bound uniform over `u : U k` bounds `stochGroundCostToGo` from below. -/
theorem le_stochGroundCostToGo
    {f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ}
    {g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞}
    {V : X (Fin.last N) × R → ℝ≥0∞} {ξ : ∀ k : Fin N, Measure (W k)}
    {k : Fin N} {p : X k.castSucc × R} {a : ℝ≥0∞}
    (h : ∀ u : U k, a ≤ ∫⁻ w : W k,
      g k (p.1, u, w) + stochGroundCostToGo f g V ξ k.succ (f k (p.1, u, w), p.2) ∂(ξ k)) :
    a ≤ stochGroundCostToGo f g V ξ k.castSucc p := by
  rw [stochGroundCostToGo_castSucc]
  exact le_iInf h

end StochGround

section StochProb

variable {N : ℕ} {X : Fin (N + 1) → Type*} {U W : Fin N → Type*} {R : Type*}
  [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)]
  [∀ k, MeasurableSpace (W k)] [MeasurableSpace R]

/-- Probability-space dynamic programming cost-to-go under local noise `ξ k` on `W k`. -/
def stochProbCostToGo (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k)) :
    ∀ k : Fin (N + 1), Measure (X k) → Measure R → ℝ≥0∞ :=
  Fin.reverseInduction
    (motive := fun k ↦ Measure (X k) → Measure R → ℝ≥0∞)
    (fun μ ρN ↦ TauCeti.transportCost V μ ρN)
    (fun k next μ ρN ↦
      ⨅ (lam : Measure (X k.castSucc × U k)) (_ : IsProbabilityMeasure lam) (_ : lam.fst = μ),
        TauCeti.transportCost (fun p : (X k.castSucc × U k) × W k ↦ g k (p.1.1, p.1.2, p.2))
            lam (ξ k) +
          next ((lam.prod (ξ k)).map fun p : (X k.castSucc × U k) × W k ↦
            f k (p.1.1, p.1.2, p.2)) ρN)

/-- Definitional unfolding of `Papers.arxiv_2302_13550.stochProbCostToGo`. -/
theorem stochProbCostToGo_def (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k)) :
    stochProbCostToGo f g V ξ =
      Fin.reverseInduction
        (motive := fun k ↦ Measure (X k) → Measure R → ℝ≥0∞)
        (fun μ ρN ↦ TauCeti.transportCost V μ ρN)
        (fun k next μ ρN ↦
          ⨅ (lam : Measure (X k.castSucc × U k)) (_ : IsProbabilityMeasure lam) (_ : lam.fst = μ),
            TauCeti.transportCost (fun p : (X k.castSucc × U k) × W k ↦ g k (p.1.1, p.1.2, p.2))
                lam (ξ k) +
              next ((lam.prod (ξ k)).map fun p : (X k.castSucc × U k) × W k ↦
                f k (p.1.1, p.1.2, p.2)) ρN) := rfl

@[simp, grind =] theorem stochProbCostToGo_last
    (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k))
    (μ : Measure (X (Fin.last N))) (ρN : Measure R) :
    stochProbCostToGo f g V ξ (Fin.last N) μ ρN = TauCeti.transportCost V μ ρN := by
  rw [stochProbCostToGo_def, Fin.reverseInduction_last]

@[simp, grind =] theorem stochProbCostToGo_castSucc
    (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k))
    (k : Fin N) (μ : Measure (X k.castSucc)) (ρN : Measure R) :
    stochProbCostToGo f g V ξ k.castSucc μ ρN =
      ⨅ (lam : Measure (X k.castSucc × U k)) (_ : IsProbabilityMeasure lam) (_ : lam.fst = μ),
        TauCeti.transportCost (fun p : (X k.castSucc × U k) × W k ↦ g k (p.1.1, p.1.2, p.2))
            lam (ξ k) +
          stochProbCostToGo f g V ξ k.succ
            ((lam.prod (ξ k)).map fun p : (X k.castSucc × U k) × W k ↦ f k (p.1.1, p.1.2, p.2))
            ρN := by
  rw [stochProbCostToGo_def, Fin.reverseInduction_castSucc]

/-- Every probability state-input distribution `lam` with first marginal `μ` bounds
`stochProbCostToGo` from above. -/
theorem stochProbCostToGo_le
    (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k))
    {k : Fin N} {μ : Measure (X k.castSucc)} {ρN : Measure R}
    {lam : Measure (X k.castSucc × U k)} [IsProbabilityMeasure lam] (hfst : lam.fst = μ) :
    stochProbCostToGo f g V ξ k.castSucc μ ρN ≤
      TauCeti.transportCost (fun p : (X k.castSucc × U k) × W k ↦ g k (p.1.1, p.1.2, p.2))
          lam (ξ k) +
        stochProbCostToGo f g V ξ k.succ
          ((lam.prod (ξ k)).map fun p : (X k.castSucc × U k) × W k ↦ f k (p.1.1, p.1.2, p.2))
          ρN := by
  rw [stochProbCostToGo_castSucc]
  exact iInf₂_le_of_le lam inferInstance (iInf_le _ hfst)

/-- For a probability state distribution `μ`, any state-input measure `lam` with `lam.fst = μ`
is automatically a probability measure and bounds `stochProbCostToGo` from above. -/
theorem stochProbCostToGo_le_of_fst_eq
    (f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (ξ : ∀ k : Fin N, Measure (W k))
    {k : Fin N} {μ : Measure (X k.castSucc)} [IsProbabilityMeasure μ]
    {ρN : Measure R} {lam : Measure (X k.castSucc × U k)} (hfst : lam.fst = μ) :
    stochProbCostToGo f g V ξ k.castSucc μ ρN ≤
      TauCeti.transportCost (fun p : (X k.castSucc × U k) × W k ↦ g k (p.1.1, p.1.2, p.2))
          lam (ξ k) +
        stochProbCostToGo f g V ξ k.succ
          ((lam.prod (ξ k)).map fun p : (X k.castSucc × U k) × W k ↦ f k (p.1.1, p.1.2, p.2))
          ρN :=
  have : IsProbabilityMeasure lam := isProbabilityMeasure_of_fst_eq hfst
  stochProbCostToGo_le f g V ξ hfst

/-- A lower bound uniform over probability state-input distributions `lam` with `lam.fst = μ`
bounds `stochProbCostToGo` from below. -/
theorem le_stochProbCostToGo
    {f : ∀ k : Fin N, X k.castSucc × U k × W k → X k.succ}
    {g : ∀ k : Fin N, X k.castSucc × U k × W k → ℝ≥0∞}
    {V : X (Fin.last N) × R → ℝ≥0∞} {ξ : ∀ k : Fin N, Measure (W k)}
    {k : Fin N} {μ : Measure (X k.castSucc)} {ρN : Measure R} {a : ℝ≥0∞}
    (h : ∀ lam : Measure (X k.castSucc × U k), IsProbabilityMeasure lam → lam.fst = μ →
      a ≤ TauCeti.transportCost (fun p : (X k.castSucc × U k) × W k ↦ g k (p.1.1, p.1.2, p.2))
            lam (ξ k) +
          stochProbCostToGo f g V ξ k.succ
            ((lam.prod (ξ k)).map fun p : (X k.castSucc × U k) × W k ↦ f k (p.1.1, p.1.2, p.2))
            ρN) :
    a ≤ stochProbCostToGo f g V ξ k.castSucc μ ρN := by
  rw [stochProbCostToGo_castSucc]
  exact le_iInf fun lam ↦ le_iInf₂ fun hlam hfst ↦ h lam hlam hfst

end StochProb

end StochasticDP

/-! ### Non-vacuity witnesses on ℝ -/

section Witnesses

private lemma two_le_sq_add_sub_two_sq (u : ℝ) :
    (2 : ℝ≥0∞) ≤ edist u 0 ^ 2 + edist (0 + u) 2 ^ 2 := by
  rw [zero_add, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, sub_zero,
    ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), sq_abs, sq_abs,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u - 1)])

/-- Non-vacuity witness on `ℝ`: 1-step linear integrator `x + u` with quadratic control effort and
terminal distance to `2` attains exact cost `2` from `x₀ = 0`. -/
theorem groundCostToGo_finOne_real :
    groundCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
      (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
      0 (0, fun _ ↦ (2 : ℝ)) = 2 := by
  change groundCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
    (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
    (0 : Fin 1).castSucc (0, fun _ ↦ (2 : ℝ)) = 2
  rw [groundCostToGo_castSucc]
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · refine (iInf_le _ (1 : ℝ)).trans_eq ?_
    erw [groundCostToGo_last]
    dsimp only
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    norm_num
  · erw [groundCostToGo_last]
    exact two_le_sq_add_sub_two_sq u

/-- Zero-cost witness on `ℝ`: 1-step linear integrator with target `0` from `x₀ = 0` attains `0`. -/
theorem groundCostToGo_finOne_real_zero :
    groundCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
      (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
      0 (0, fun _ ↦ (0 : ℝ)) = 0 := by
  change groundCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
    (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
    (0 : Fin 1).castSucc (0, fun _ ↦ (0 : ℝ)) = 0
  refine le_antisymm ?_ zero_le
  refine (groundCostToGo_le (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
    (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
    (0, fun _ ↦ (0 : ℝ)) (0 : ℝ)).trans_eq ?_
  erw [groundCostToGo_last]
  simp

/-- Probability-space witness on `ℝ`: 1-step linear integrator from `δ₀` to `δ₂` attains `2`. -/
theorem probCostToGo_finOne_real_dirac :
    probCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
      (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
      0 (Measure.dirac 0) (fun _ ↦ Measure.dirac 2) = 2 := by
  change probCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
    (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
    (0 : Fin 1).castSucc (Measure.dirac 0) (fun _ ↦ Measure.dirac 2) = 2
  let X : Fin 2 → Type := fun _ ↦ ℝ
  let f : ∀ k : Fin 1, X k.castSucc × ℝ → X k.succ := fun _ p ↦ p.1 + p.2
  let g : ∀ k : Fin 1, (X k.castSucc × ℝ) × X k.castSucc → ℝ≥0∞ :=
    fun _ p ↦ edist p.1.2 0 ^ 2
  let V : X (Fin.last 1) × X (Fin.last 1) → ℝ≥0∞ := fun p ↦ edist p.1 p.2 ^ 2
  have hg : Measurable (g 0) := by fun_prop
  have hV : Measurable V := by fun_prop
  refine le_antisymm ?_ (le_probCostToGo fun lam hlam hfst ↦ ?_)
  · let lam₀ : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), (1 : ℝ))
    have hfst₀ : lam₀.fst = Measure.dirac (0 : ℝ) := by
      rw [Measure.fst, Measure.map_dirac' measurable_fst]
    refine (probCostToGo_le f g V hfst₀).trans_eq ?_
    have hmap₀ : lam₀.map (f 0) = Measure.dirac (1 : ℝ) := by
      rw [Measure.map_dirac' (by fun_prop)]; simp [f]
    erw [probCostToGo_last]
    rw [hmap₀]
    simp only [lam₀, TauCeti.transportCost_dirac_dirac hg, TauCeti.transportCost_dirac_dirac hV]
    dsimp only [g, V]
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    norm_num
  · have : IsProbabilityMeasure lam := hlam
    have hlam_eq : lam = lam.snd.map (Prod.mk 0) :=
      (⟨hfst, rfl⟩ : TauCeti.IsCoupling lam (Measure.dirac 0) lam.snd).eq_map_prodMk
    have htc1 : TauCeti.transportCost (g 0) lam (Measure.dirac (2 : ℝ)) =
        ∫⁻ p, edist p.2 0 ^ 2 ∂lam := by
      rw [TauCeti.transportCost_dirac_right hg 2]
    have htc2 : probCostToGo f g V (0 : Fin 1).succ (lam.map (f 0)) (fun _ ↦ Measure.dirac 2) =
        ∫⁻ p, edist (p.1 + p.2) 2 ^ 2 ∂lam := by
      have hf0 : Measurable (f 0) := by fun_prop
      erw [probCostToGo_last]
      rw [TauCeti.transportCost_dirac_right hV 2]
      exact lintegral_map (f := fun x : X (Fin.last 1) ↦ V (x, 2)) (by fun_prop) hf0
    rw [htc1, htc2, ← lintegral_add_left (by fun_prop), hlam_eq,
      lintegral_map (by fun_prop) measurable_prodMk_left]
    calc (2 : ℝ≥0∞) = ∫⁻ _ : ℝ, (2 : ℝ≥0∞) ∂lam.snd := by simp
      _ ≤ ∫⁻ u : ℝ, edist u 0 ^ 2 + edist (0 + u) 2 ^ 2 ∂lam.snd :=
          lintegral_mono two_le_sq_add_sub_two_sq

/-- Zero-cost probability-space witness on `ℝ`: from `δ₀` to `δ₀` attains `0`. -/
theorem probCostToGo_finOne_real_dirac_zero :
    probCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
      (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
      0 (Measure.dirac 0) (fun _ ↦ Measure.dirac 0) = 0 := by
  change probCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
    (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
    (0 : Fin 1).castSucc (Measure.dirac 0) (fun _ ↦ Measure.dirac 0) = 0
  refine le_antisymm ?_ zero_le
  let X : Fin 2 → Type := fun _ ↦ ℝ
  let f : ∀ k : Fin 1, X k.castSucc × ℝ → X k.succ := fun _ p ↦ p.1 + p.2
  let g : ∀ k : Fin 1, (X k.castSucc × ℝ) × X k.castSucc → ℝ≥0∞ :=
    fun _ p ↦ edist p.1.2 0 ^ 2
  let V : X (Fin.last 1) × X (Fin.last 1) → ℝ≥0∞ := fun p ↦ edist p.1 p.2 ^ 2
  have hg : Measurable (g 0) := by fun_prop
  have hV : Measurable V := by fun_prop
  let lam₀ : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), (0 : ℝ))
  have hfst₀ : lam₀.fst = Measure.dirac (0 : ℝ) := by
    rw [Measure.fst, Measure.map_dirac' measurable_fst]
  refine (probCostToGo_le f g V hfst₀).trans_eq ?_
  have hmap₀ : lam₀.map (f 0) = Measure.dirac (0 : ℝ) := by
    rw [Measure.map_dirac' (by fun_prop)]; simp [f]
  erw [probCostToGo_last]
  rw [hmap₀]
  simp only [lam₀, TauCeti.transportCost_dirac_dirac hg, TauCeti.transportCost_dirac_dirac hV]
  simp [g, V]

end Witnesses

end Papers.arxiv_2302_13550
