module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Kozlov, Alexander G. Tatashev,
   Marina V. Yashina, "Sufficient Loading Conditions for Self-organization in the
   $n$-dimensional Version of BML Model with Stochastic Direction Choice", arXiv:2310.02291
   (v1), https://arxiv.org/abs/2310.02291. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_02291/README.md.
-/

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Reachability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# $n$-Dimensional BML Traffic Model with Stochastic Direction Choice

This module formalizes the dynamical system and Markov transition kernel of the $n$-dimensional
Biham--Middleton--Levine (BML) traffic model with stochastic direction changes on a discrete
torus $N_1 \times \dots \times N_n$.

At each discrete time step, particles move sequentially by type $i = 0, \dots, n - 1$: each
particle of type $i$ advances by one cell in coordinate $i$ if the target cell is currently
unoccupied, and remains stationary otherwise. After all $n$ directional sub-steps complete,
each particle independently keeps its direction with probability $1 - q$ and switches uniformly
to one of the remaining $n - 1$ directions with probability $q / (n - 1)$ (or keeps its sole
direction when $n \le 1$).

## Main declarations

* `Torus`, `unitStep`: the $n$-dimensional discrete torus `(j : Fin n) → ZMod (N j)` and standard
  coordinate unit steps.
* `BMLState`: particle configuration `(pos, dir)` with injective positions and direction types.
* `subStepFun`, `subStep`, `posBeforeStep`, `movePos`, `Moves`, `bmlDetStep`, `stepVelocity`:
  priority ECA-184 directional sub-step dynamics and step velocity.
* `dirStepPMF`, `bmlStepPMF`, `bmlKernel`: stochastic direction-change kernel and full one-step
  Markov kernel on `BMLState N m`.
* `IsFreeMovement`: free-movement state predicate and its reachability, deterministic ($q = 0$),
  and unit-velocity characterizations.
* `ContourIndex`, `contourCell`, `card_contourIndex`, `contourCell_injective`,
  `contourCell_succ`, `existsUnique_contour_mem`, `subStep_contour_eca184`: Buslaev net contour
  decomposition of the torus into $\prod_{j \ne i} N_j$ contours of type $i$.

## Source correspondence

* Section 2 (`KTYA_01.tex`): discrete torus `Torus`, state space `BMLState`, sequential priority
  movement rules `subStep`, `posBeforeStep`, `movePos`, `Moves`, and stochastic direction update
  `dirStepPMF`, `bmlStepPMF`, `bmlKernel`.
* Section 3 (`KTYA_01.tex`): Buslaev net contour decomposition (`ContourIndex`, `contourCell`,
  `card_contourIndex`, `existsUnique_contour_mem`, `subStep_contour_eca184`) for $q = 0$.
* Section 4 (`KTYA_01.tex`, opening definition): state of free movement `IsFreeMovement` and
  velocity equal to $1$ (`stepVelocity_eq_one_of_isFreeMovement`).

## Formalization Notes

Sections 2 and 3 of `KTYA_01.tex` contain only model definitions (no theorems or lemmas). Minor
typographical slips in the informal prose—writing $0 \le x_j \le N_j$ and $(0,i),\dots,(N_1,i)$
for $0$-indexed periodic coordinates modulo $N_j$, $j = 1,\dots,N$ for $j = 1,\dots,n$, and
$N_1 \cdot N_2 \cdot N_{i-1} \cdot \dots \cdot N_{i+1} \cdot N_n$ for $\prod_{j \ne i} N_j$—are
handled directly via `ZMod (N j)` and `Finset.univ.erase i`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2310_02291

/-! ### Discrete torus and unit steps -/

/-- The `n`-dimensional discrete torus with side lengths `N : Fin n → ℕ`. -/
abbrev Torus {n : ℕ} (N : Fin n → ℕ) : Type := (j : Fin n) → ZMod (N j)

/-- The unit step `+1` along coordinate `i` in `Torus N`. -/
def unitStep {n : ℕ} (N : Fin n → ℕ) (i : Fin n) : Torus N := Pi.single i 1

/-- Evaluating `unitStep N i` at coordinate `i` yields `1`. -/
@[simp]
theorem unitStep_apply_self {n : ℕ} (N : Fin n → ℕ) (i : Fin n) :
    unitStep N i i = 1 :=
  Pi.single_eq_same i 1

/-- Evaluating `unitStep N i` at any coordinate `j ≠ i` yields `0`. -/
@[simp]
theorem unitStep_apply_ne {n : ℕ} (N : Fin n → ℕ) {i j : Fin n} (hij : j ≠ i) :
    unitStep N i j = 0 :=
  Pi.single_eq_of_ne hij 1

/-- When `1 < N i`, the unit step along coordinate `i` is nonzero. -/
@[simp]
theorem unitStep_ne_zero {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (hNi : 1 < N i) :
    unitStep N i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp only [unitStep_apply_self, Pi.zero_apply, ZMod.one_eq_zero_iff] at hi
  omega

/-! ### Particle configurations -/

/-- Configuration of `m` distinguishable particles on `Torus N`, consisting of an injective
position assignment `pos` and a movement direction `dir` for each particle. -/
@[ext]
structure BMLState {n : ℕ} (N : Fin n → ℕ) (m : ℕ) : Type where
  /-- Distinct torus cells occupied by the particles. -/
  pos : Fin m ↪ Torus N
  /-- Movement coordinate in `Fin n` assigned to each particle. -/
  dir : Fin m → Fin n

/-- Equivalence identifying `BMLState N m` with pairs `(pos, dir)`. -/
def bmlStateEquiv {n : ℕ} (N : Fin n → ℕ) (m : ℕ) :
    BMLState N m ≃ (Fin m ↪ Torus N) × (Fin m → Fin n) where
  toFun σ := (σ.pos, σ.dir)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem bmlStateEquiv_apply {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m) :
    bmlStateEquiv N m σ = (σ.pos, σ.dir) := rfl

@[simp]
theorem bmlStateEquiv_symm_apply {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (p : (Fin m ↪ Torus N) × (Fin m → Fin n)) :
    (bmlStateEquiv N m).symm p = ⟨p.1, p.2⟩ := rfl

instance {n : ℕ} (N : Fin n → ℕ) (m : ℕ) : DecidableEq (BMLState N m) :=
  let _ : DecidableEq (Fin m ↪ Torus N) := DFunLike.coe_injective.decidableEq
  (bmlStateEquiv N m).decidableEq

noncomputable instance {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ) :
    Fintype (BMLState N m) :=
  Fintype.ofEquiv _ (bmlStateEquiv N m).symm

instance {n : ℕ} (N : Fin n → ℕ) (m : ℕ) : MeasurableSpace (BMLState N m) := ⊤

instance {n : ℕ} (N : Fin n → ℕ) (m : ℕ) : MeasurableSingletonClass (BMLState N m) where
  measurableSet_singleton _ := MeasurableSpace.measurableSet_top

/-! ### Priority ECA-184 directional sub-steps -/

/-- Position update function for directional sub-step `i`: a particle `s` of direction `i`
advances by `unitStep N i` iff `p s + unitStep N i` is vacant in `p`. -/
noncomputable def subStepFun {n : ℕ} (N : Fin n → ℕ) {m : ℕ} (dir : Fin m → Fin n) (i : Fin n)
    (p : Fin m ↪ Torus N) (s : Fin m) : Torus N :=
  if dir s = i ∧ p s + unitStep N i ∉ Set.range p then p s + unitStep N i else p s

/-- Directional sub-step updates preserve injectivity of particle positions. -/
theorem subStepFun_injective {n : ℕ} (N : Fin n → ℕ) {m : ℕ} (dir : Fin m → Fin n) (i : Fin n)
    (p : Fin m ↪ Torus N) : Function.Injective (subStepFun N dir i p) := by
  classical
  intro s₁ s₂ h
  dsimp only [subStepFun] at h
  split_ifs at h with h₁ h₂ h₂
  · exact p.injective (add_right_cancel h)
  · exact False.elim (h₁.2 ⟨s₂, h.symm⟩)
  · exact False.elim (h₂.2 ⟨s₁, h⟩)
  · exact p.injective h

/-- Embedding of updated particle positions after directional sub-step `i`. -/
noncomputable def subStep {n : ℕ} (N : Fin n → ℕ) {m : ℕ} (dir : Fin m → Fin n) (i : Fin n)
    (p : Fin m ↪ Torus N) : Fin m ↪ Torus N :=
  ⟨subStepFun N dir i p, subStepFun_injective N dir i p⟩

@[simp]
theorem subStep_apply {n : ℕ} (N : Fin n → ℕ) {m : ℕ} (dir : Fin m → Fin n) (i : Fin n)
    (p : Fin m ↪ Torus N) (s : Fin m) :
    subStep N dir i p s = subStepFun N dir i p s := rfl

private theorem subStepFun_of_ne {n : ℕ} (N : Fin n → ℕ) {m : ℕ} (dir : Fin m → Fin n)
    {i : Fin n} (p : Fin m ↪ Torus N) {s : Fin m} (hs : dir s ≠ i) :
    subStepFun N dir i p s = p s := by
  classical
  dsimp only [subStepFun]
  split_ifs with h
  · exact absurd h.1 hs
  · rfl

/-- Particle positions before sub-step `k` during one movement round from `σ`. -/
noncomputable def posBeforeStep {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m) :
    ℕ → (Fin m ↪ Torus N)
  | 0 => σ.pos
  | k + 1 =>
      if h : k < n then subStep N σ.dir ⟨k, h⟩ (posBeforeStep σ k) else posBeforeStep σ k

/-- Particle positions after completing all `n` directional sub-steps from `σ`. -/
noncomputable def movePos {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m) : Fin m ↪ Torus N :=
  posBeforeStep σ n

/-- Predicate asserting that particle `s` moves during its directional sub-step in `σ`. -/
def Moves {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m) (s : Fin m) : Prop :=
  let p := posBeforeStep σ (σ.dir s).1
  p s + unitStep N (σ.dir s) ∉ Set.range p

/-- Before or at its own directional sub-step, particle `s` remains at its initial position. -/
theorem posBeforeStep_apply_of_le {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m)
    {s : Fin m} {k : ℕ} (hk : k ≤ (σ.dir s).1) :
    posBeforeStep σ k s = σ.pos s := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk_lt : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (σ.dir s).isLt.le)
      rw [posBeforeStep]
      split_ifs
      rw [subStep_apply, subStepFun_of_ne, ih (Nat.le_of_succ_le hk)]
      intro heq
      have hval : (σ.dir s).1 = k := congrArg Fin.val heq
      omega

private theorem posBeforeStep_apply_of_gt_aux {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (σ : BMLState N m) {s : Fin m} {k : ℕ} (hk : (σ.dir s).1 < k) :
    posBeforeStep σ k s = posBeforeStep σ ((σ.dir s).1 + 1) s := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
      · rfl
      · rw [← ih hlt, posBeforeStep]
        split_ifs with hkn
        · rw [subStep_apply, subStepFun_of_ne]
          intro heq
          have hval : (σ.dir s).1 = k := congrArg Fin.val heq
          omega
        · rfl

/-- After its own directional sub-step, particle `s` already occupies its final position
`movePos σ s`. -/
theorem posBeforeStep_apply_of_gt {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m)
    {s : Fin m} {k : ℕ} (hk : (σ.dir s).1 < k) :
    posBeforeStep σ k s = movePos σ s := by
  rw [posBeforeStep_apply_of_gt_aux σ hk, movePos,
    posBeforeStep_apply_of_gt_aux σ (σ.dir s).isLt]

/-- A moving particle advances by `unitStep N (σ.dir s)`. -/
theorem movePos_apply_of_moves {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m)
    {s : Fin m} (hs : Moves σ s) :
    movePos σ s = σ.pos s + unitStep N (σ.dir s) := by
  classical
  have hlt : (σ.dir s).1 < (σ.dir s).1 + 1 := Nat.lt_succ_self _
  rw [← posBeforeStep_apply_of_gt σ hlt, posBeforeStep]
  split_ifs with h
  · dsimp only [subStep_apply, subStepFun]
    split_ifs with hcond
    · rw [posBeforeStep_apply_of_le σ le_rfl]
    · exact absurd ⟨rfl, hs⟩ hcond
  · exact absurd (σ.dir s).isLt h

/-- A blocked particle remains at its initial position `σ.pos s`. -/
theorem movePos_apply_of_not_moves {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m)
    {s : Fin m} (hs : ¬ Moves σ s) :
    movePos σ s = σ.pos s := by
  classical
  have hlt : (σ.dir s).1 < (σ.dir s).1 + 1 := Nat.lt_succ_self _
  rw [← posBeforeStep_apply_of_gt σ hlt, posBeforeStep]
  split_ifs with h
  · dsimp only [subStep_apply, subStepFun]
    split_ifs with hcond
    · exact absurd hcond.2 hs
    · rw [posBeforeStep_apply_of_le σ le_rfl]
  · exact absurd (σ.dir s).isLt h

/-- If particle `s` does not move in `σ`, some particle `s'` either occupies its target cell
initially or moves into its target cell during an earlier directional sub-step. -/
theorem exists_blocking_particle_of_not_moves {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (σ : BMLState N m) {s : Fin m} (hs : ¬ Moves σ s) :
    ∃ s' : Fin m, σ.pos s' = σ.pos s + unitStep N (σ.dir s) ∨
      (σ.dir s' < σ.dir s ∧ Moves σ s' ∧
        σ.pos s' + unitStep N (σ.dir s') = σ.pos s + unitStep N (σ.dir s)) := by
  classical
  dsimp only [Moves] at hs
  rw [not_not, posBeforeStep_apply_of_le σ le_rfl] at hs
  obtain ⟨s', hs'⟩ := hs
  refine ⟨s', ?_⟩
  rcases le_or_gt (σ.dir s).1 (σ.dir s').1 with hle | hlt
  · left
    rw [← posBeforeStep_apply_of_le σ hle, hs']
  · by_cases hs'm : Moves σ s'
    · right
      refine ⟨hlt, hs'm, ?_⟩
      rw [← movePos_apply_of_moves σ hs'm, ← posBeforeStep_apply_of_gt σ hlt, hs']
    · left
      rw [← movePos_apply_of_not_moves σ hs'm, ← posBeforeStep_apply_of_gt σ hlt, hs']

/-- When `1 < N (σ.dir s)`, a blocked particle `s` is blocked by a distinct particle `s' ≠ s`. -/
theorem exists_other_blocking_particle_of_not_moves {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (σ : BMLState N m) {s : Fin m} (hN : 1 < N (σ.dir s)) (hs : ¬ Moves σ s) :
    ∃ s' : Fin m, s' ≠ s ∧ (σ.pos s' = σ.pos s + unitStep N (σ.dir s) ∨
      (σ.dir s' < σ.dir s ∧ Moves σ s' ∧
        σ.pos s' + unitStep N (σ.dir s') = σ.pos s + unitStep N (σ.dir s))) := by
  obtain ⟨s', hs'⟩ := exists_blocking_particle_of_not_moves σ hs
  refine ⟨s', ?_, hs'⟩
  intro hss'
  rw [hss'] at hs'
  rcases hs' with h | ⟨hlt, _, _⟩
  · have hu : unitStep N (σ.dir s) = 0 := add_eq_left.mp h.symm
    exact unitStep_ne_zero N (σ.dir s) hN hu
  · exact lt_irrefl _ hlt

/-- Deterministic BML update step (`q = 0`), advancing positions via `movePos` and preserving
directions. -/
noncomputable def bmlDetStep {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m) :
    BMLState N m :=
  ⟨movePos σ, σ.dir⟩

@[simp]
theorem bmlDetStep_pos {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m) :
    (bmlDetStep σ).pos = movePos σ := rfl

@[simp]
theorem bmlDetStep_dir {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m) :
    (bmlDetStep σ).dir = σ.dir := rfl

/-- Fraction of particles that move during one step from `σ`. -/
noncomputable def stepVelocity {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m) : ℝ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter (fun s : Fin m ↦ Moves σ s)).card / (m : ℝ)

/-- If every particle moves in `σ` and `0 < m`, then `stepVelocity σ = 1`. -/
theorem stepVelocity_eq_one_of_forall_moves {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hm : 0 < m) (σ : BMLState N m) (hmoves : ∀ s : Fin m, Moves σ s) :
    stepVelocity σ = 1 := by
  classical
  dsimp only [stepVelocity]
  have hfilt : @Finset.filter (Fin m) (fun s => Moves σ s)
      (fun s => Classical.propDecidable (Moves σ s)) Finset.univ = Finset.univ :=
    Finset.filter_true_of_mem fun s _ => hmoves s
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hm.ne')

/-! ### Stochastic direction-change kernel -/

/-- One-step direction transition distribution: stays at `i` with probability `1 - q` and jumps
uniformly to `i' ≠ i` with probability `q / (n - 1)` when `1 < n`, or stays at `i` when
`n ≤ 1`. -/
noncomputable def dirStepPMF (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : Fin n) :
    PMF (Fin n) :=
  if hn : 1 < n then
    PMF.ofFintype
      (fun i' => if i' = i then ENNReal.ofReal (1 - q) else ENNReal.ofReal (q / ((n : ℝ) - 1)))
      (by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true]
        have hsum : ∑ x ∈ Finset.univ.erase i,
            (if x = i then ENNReal.ofReal (1 - q)
             else ENNReal.ofReal (q / ((n : ℝ) - 1))) =
            ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (q / ((n : ℝ) - 1)) := by
          have hcongr : ∀ x ∈ Finset.univ.erase i,
              (if x = i then ENNReal.ofReal (1 - q) else ENNReal.ofReal (q / ((n : ℝ) - 1))) =
              ENNReal.ofReal (q / ((n : ℝ) - 1)) :=
            fun x hx => by simp [Finset.ne_of_mem_erase hx]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul]
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
          linarith
        have hcast : ((n - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) - 1) := by
          rw [← ENNReal.ofReal_natCast, Nat.cast_pred (lt_trans Nat.zero_lt_one hn)]
        rw [hsum, hcast, ← ENNReal.ofReal_mul hn1_pos.le, mul_div_cancel₀ q hn1_pos.ne',
          ← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one])
  else
    PMF.pure i

/-- Probability of retaining the same direction `i` when `1 < n`. -/
@[simp]
theorem dirStepPMF_apply_self_of_one_lt {n : ℕ} (hn : 1 < n) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (i : Fin n) :
    dirStepPMF n q hq0 hq1 i i = ENNReal.ofReal (1 - q) := by
  rw [dirStepPMF]
  split_ifs
  rw [PMF.ofFintype_apply]
  simp

/-- Probability of switching from `i` to a distinct direction `i' ≠ i` when `1 < n`. -/
@[simp]
theorem dirStepPMF_apply_ne_of_one_lt {n : ℕ} (hn : 1 < n) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {i i' : Fin n} (hii' : i' ≠ i) :
    dirStepPMF n q hq0 hq1 i i' = ENNReal.ofReal (q / ((n : ℝ) - 1)) := by
  rw [dirStepPMF]
  split_ifs
  rw [PMF.ofFintype_apply]
  simp [hii']

/-- At `q = 0`, the direction transition distribution is deterministic at `i`. -/
@[simp]
theorem dirStepPMF_zero (n : ℕ) (i : Fin n) :
    dirStepPMF n 0 le_rfl zero_le_one i = PMF.pure i := by
  by_cases hn : 1 < n
  · ext i'
    rcases eq_or_ne i' i with rfl | hii'
    · simp [hn]
    · simp [hn, hii']
  · rw [dirStepPMF]
    split_ifs
    rfl

/-- When `q < 1`, retaining direction `i` has strictly positive probability. -/
@[simp]
theorem dirStepPMF_pos_of_lt_one (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q < 1) (i : Fin n) :
    0 < dirStepPMF n q hq0 hq1 i i := by
  by_cases hn : 1 < n
  · rw [dirStepPMF_apply_self_of_one_lt hn q hq0 hq1 i]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hq)
  · rw [dirStepPMF]
    split_ifs
    rw [PMF.pure_apply_self]
    exact zero_lt_one

/-- When `0 < q < 1`, every direction transition `i → i'` has strictly positive probability. -/
@[simp]
theorem dirStepPMF_pos_of_pos_of_lt_one (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq0' : 0 < q) (hq1' : q < 1) (i i' : Fin n) :
    0 < dirStepPMF n q hq0 hq1 i i' := by
  rcases eq_or_ne i' i with rfl | hii'
  · exact dirStepPMF_pos_of_lt_one n q hq0 hq1 hq1' i'
  · have hn : 1 < n := by
      by_contra hle
      have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (not_lt.mp hle)
      exact hii' (Subsingleton.elim i' i)
    rw [dirStepPMF_apply_ne_of_one_lt hn q hq0 hq1 hii']
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
      linarith
    exact ENNReal.ofReal_pos.mpr (div_pos hq0' hn1)

/-- One-step transition probability mass function on `BMLState N m`: moves particles
deterministically to `movePos σ` and updates each particle's direction independently via
`dirStepPMF`. -/
noncomputable def bmlStepPMF {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : BMLState N m) : PMF (BMLState N m) :=
  PMF.ofFintype
    (fun σ' => if σ'.pos = movePos σ then
      ∏ s : Fin m, dirStepPMF n q hq0 hq1 (σ.dir s) (σ'.dir s) else 0)
    (by
      refine (Fintype.sum_equiv (bmlStateEquiv N m) _
        (fun p => if p.1 = movePos σ then
          ∏ s : Fin m, dirStepPMF n q hq0 hq1 (σ.dir s) (p.2 s) else 0)
        (fun _ => rfl)).trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (movePos σ)]
      · simp only [ite_true]
        rw [← Fintype.prod_sum (fun s i' => dirStepPMF n q hq0 hq1 (σ.dir s) i')]
        refine Finset.prod_eq_one fun s _ => ?_
        simpa [tsum_fintype] using (dirStepPMF n q hq0 hq1 (σ.dir s)).tsum_coe
      · intro pos' _ hne
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _)))

/-- Explicit transition weight of `bmlStepPMF` from `σ` to `σ'`. -/
@[simp]
theorem bmlStepPMF_apply {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ σ' : BMLState N m) :
    bmlStepPMF N m q hq0 hq1 σ σ' =
      if σ'.pos = movePos σ then ∏ s : Fin m, dirStepPMF n q hq0 hq1 (σ.dir s) (σ'.dir s)
      else 0 :=
  PMF.ofFintype_apply _ σ'

/-- At `q = 0`, `bmlStepPMF` reduces to the Dirac mass at `bmlDetStep σ`. -/
@[simp]
theorem bmlStepPMF_zero {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (σ : BMLState N m) :
    bmlStepPMF N m 0 le_rfl zero_le_one σ = PMF.pure (bmlDetStep σ) := by
  ext σ'
  rw [bmlStepPMF_apply, PMF.pure_apply]
  by_cases h : σ' = bmlDetStep σ
  · subst h
    simp [bmlDetStep]
  · simp only [h, ite_false]
    split_ifs with hpos
    · have hdir : σ'.dir ≠ σ.dir := by
        intro heq
        exact h (BMLState.ext hpos heq)
      obtain ⟨s, hs⟩ := Function.ne_iff.mp hdir
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      simp [hs]
    · rfl

/-- Any state `σ'` reachable in one step with positive probability from `σ` has positions
`movePos σ`. -/
theorem pos_of_bmlStepPMF_pos {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {σ σ' : BMLState N m}
    (h : 0 < bmlStepPMF N m q hq0 hq1 σ σ') :
    σ'.pos = movePos σ := by
  by_contra hne
  simp [hne] at h

/-- When `q < 1`, the deterministic continuation `bmlDetStep σ` has positive one-step
transition probability from `σ`. -/
theorem bmlStepPMF_det_pos {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q < 1) (σ : BMLState N m) :
    0 < bmlStepPMF N m q hq0 hq1 σ (bmlDetStep σ) := by
  rw [bmlStepPMF_apply]
  split_ifs with hpos
  · exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun s _ =>
      (dirStepPMF_pos_of_lt_one n q hq0 hq1 hq (σ.dir s)).ne')
  · exact absurd rfl hpos

/-- When `0 < q < 1`, every state `σ'` with `σ'.pos = movePos σ` has positive one-step
transition probability from `σ`. -/
theorem bmlStepPMF_pos_of_pos_of_lt_one {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq0' : 0 < q) (hq1' : q < 1)
    {σ σ' : BMLState N m} (hpos : σ'.pos = movePos σ) :
    0 < bmlStepPMF N m q hq0 hq1 σ σ' := by
  rw [bmlStepPMF_apply]
  split_ifs
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun s _ =>
    (dirStepPMF_pos_of_pos_of_lt_one n q hq0 hq1 hq0' hq1' (σ.dir s) (σ'.dir s)).ne')

/-- Markov transition kernel of the $n$-dimensional BML model with direction-change probability
`q`. -/
noncomputable def bmlKernel {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ProbabilityTheory.Kernel (BMLState N m) (BMLState N m) :=
  ProbabilityTheory.Kernel.ofPMF (bmlStepPMF N m q hq0 hq1)

noncomputable instance {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ProbabilityTheory.IsMarkovKernel (bmlKernel N m q hq0 hq1) :=
  inferInstanceAs (ProbabilityTheory.IsMarkovKernel
    (ProbabilityTheory.Kernel.ofPMF (bmlStepPMF N m q hq0 hq1)))

@[simp]
theorem bmlKernel_apply_singleton {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ σ' : BMLState N m) :
    bmlKernel N m q hq0 hq1 σ {σ'} = bmlStepPMF N m q hq0 hq1 σ σ' :=
  ProbabilityTheory.Kernel.ofPMF_apply_singleton (bmlStepPMF N m q hq0 hq1) σ σ'

@[simp]
theorem bmlKernel_zero {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ) :
    bmlKernel N m 0 le_rfl zero_le_one =
      ProbabilityTheory.Kernel.deterministic bmlDetStep (measurable_of_countable bmlDetStep) := by
  rw [bmlKernel, ← ProbabilityTheory.Kernel.ofPMF_pure]
  congr 1
  funext σ
  exact bmlStepPMF_zero N m σ

/-! ### State of free movement -/

/-- A configuration `σ` is in a state of free movement if, starting from `σ`, at every time
`t : ℕ` all particles move with probability `1`. -/
def IsFreeMovement {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : BMLState N m) : Prop :=
  ∀ t : ℕ, ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac σ)
    (bmlKernel N m q hq0 hq1), ∀ s : Fin m, Moves (ω t) s

/-- Unfolding lemma for `IsFreeMovement`. -/
theorem isFreeMovement_def {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : BMLState N m) :
    IsFreeMovement N m q hq0 hq1 σ ↔
      ∀ t : ℕ, ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac σ)
        (bmlKernel N m q hq0 hq1), ∀ s : Fin m, Moves (ω t) s :=
  Iff.rfl

/-- `IsFreeMovement` is equivalent to almost every trajectory having all particles move at
every time `t : ℕ`. -/
theorem isFreeMovement_iff_ae_forall {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : BMLState N m) :
    IsFreeMovement N m q hq0 hq1 σ ↔
      ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac σ)
        (bmlKernel N m q hq0 hq1), ∀ t : ℕ, ∀ s : Fin m, Moves (ω t) s :=
  MeasureTheory.ae_all_iff.symm

/-- `IsFreeMovement` is equivalent to every state reachable from `σ` under `bmlKernel` having
all particles move. -/
theorem isFreeMovement_iff_forall_reaches {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : BMLState N m) :
    IsFreeMovement N m q hq0 hq1 σ ↔
      ∀ σ' : BMLState N m, (bmlKernel N m q hq0 hq1).Reaches σ σ' →
        ∀ s : Fin m, Moves σ' s := by
  let κ := bmlKernel N m q hq0 hq1
  constructor
  · intro h σ' hreach
    obtain ⟨t, ht⟩ := (ProbabilityTheory.Kernel.reaches_def σ σ').mp hreach
    have hmeas : markovChainLaw (Measure.dirac σ) κ {ω | ω t = σ'} = (κ ^ t) σ {σ'} := by
      rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
    have hpos : 0 < markovChainLaw (Measure.dirac σ) κ {ω | ω t = σ'} := hmeas ▸ ht
    by_contra hnot
    have hsub : {ω : ℕ → BMLState N m | ω t = σ'} ⊆ {ω | ¬ ∀ s : Fin m, Moves (ω t) s} := by
      intro ω hω hmoves
      exact hnot (hω ▸ hmoves)
    have hzero : markovChainLaw (Measure.dirac σ) κ {ω | ¬ ∀ s : Fin m, Moves (ω t) s} = 0 :=
      ae_iff.mp (h t)
    exact hpos.ne' (le_antisymm (hzero ▸ measure_mono hsub) bot_le)
  · intro h
    rw [isFreeMovement_iff_ae_forall]
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ σ,
      κ.ae_forall_reaches (Measure.dirac σ)] with ω h0 hreach t
    exact h (ω t) (h0 ▸ hreach 0 t (Nat.zero_le t))

/-- Free movement is preserved along reachable transitions. -/
theorem isFreeMovement_of_reaches {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {σ σ' : BMLState N m}
    (h : IsFreeMovement N m q hq0 hq1 σ) (hreach : (bmlKernel N m q hq0 hq1).Reaches σ σ') :
    IsFreeMovement N m q hq0 hq1 σ' := by
  rw [isFreeMovement_iff_forall_reaches] at h ⊢
  intro σ'' hreach'
  exact h σ'' (hreach.trans hreach')

/-- At `q = 0`, `IsFreeMovement` reduces to all particles moving at every iterate of
`bmlDetStep`. -/
theorem isFreeMovement_zero_iff {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (m : ℕ)
    (σ : BMLState N m) :
    IsFreeMovement N m 0 le_rfl zero_le_one σ ↔
      ∀ t : ℕ, ∀ s : Fin m, Moves (bmlDetStep^[t] σ) s := by
  rw [isFreeMovement_iff_forall_reaches, bmlKernel_zero]
  simp only [ProbabilityTheory.Kernel.reaches_deterministic, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- In a state of free movement with `0 < m`, the step velocity equals `1`. -/
theorem stepVelocity_eq_one_of_isFreeMovement {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)]
    (m : ℕ) (hm : 0 < m) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : BMLState N m)
    (h : IsFreeMovement N m q hq0 hq1 σ) :
    stepVelocity σ = 1 :=
  stepVelocity_eq_one_of_forall_moves hm σ
    ((isFreeMovement_iff_forall_reaches N m q hq0 hq1 σ).mp h σ
      (ProbabilityTheory.Kernel.Reaches.refl σ))

/-! ### Buslaev net contour decomposition -/

/-- Index type for contours of type `i` in `Torus N`, specifying all coordinates `j ≠ i`. -/
def ContourIndex {n : ℕ} (N : Fin n → ℕ) (i : Fin n) : Type :=
  (j : {j : Fin n // j ≠ i}) → ZMod (N j.1)

instance {n : ℕ} (N : Fin n → ℕ) (i : Fin n) : DecidableEq (ContourIndex N i) :=
  inferInstanceAs (DecidableEq ((j : {j : Fin n // j ≠ i}) → ZMod (N j.1)))

instance {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (i : Fin n) :
    Fintype (ContourIndex N i) :=
  inferInstanceAs (Fintype ((j : {j : Fin n // j ≠ i}) → ZMod (N j.1)))

/-- The number of contours of type `i` is `∏ j ∈ Finset.univ.erase i, N j`. -/
theorem card_contourIndex {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] (i : Fin n) :
    Fintype.card (ContourIndex N i) = ∏ j ∈ Finset.univ.erase i, N j := by
  change Fintype.card ((j : {j : Fin n // j ≠ i}) → ZMod (N j.1)) = _
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  refine (Finset.prod_subtype (Finset.univ.erase i) (fun j => ?_) N).symm
  simp

/-- The `k`-th cell along the `c`-th contour of type `i` in `Torus N`. -/
def contourCell {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (c : ContourIndex N i)
    (k : ZMod (N i)) : Torus N :=
  fun j => if h : j = i then h ▸ k else c ⟨j, h⟩

/-- Cells along a fixed contour `c` of type `i` are indexed injectively by `ZMod (N i)`. -/
theorem contourCell_injective {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (c : ContourIndex N i) :
    Function.Injective (contourCell N i c) := by
  intro k₁ k₂ h
  have hi := congrFun h i
  simpa [contourCell] using hi

/-- Advancing one step along contour `c` of type `i` adds `unitStep N i`. -/
theorem contourCell_succ {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (c : ContourIndex N i)
    (k : ZMod (N i)) :
    contourCell N i c (k + 1) = contourCell N i c k + unitStep N i := by
  ext j
  dsimp [contourCell]
  split_ifs with h
  · subst h
    simp
  · simp [h]

/-- Every cell of `Torus N` belongs to a unique contour of type `i`. -/
theorem existsUnique_contour_mem {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (x : Torus N) :
    ∃! c : ContourIndex N i, x ∈ Set.range (contourCell N i c) := by
  refine ⟨fun j => x j.1, ⟨x i, ?_⟩, ?_⟩
  · ext j
    dsimp [contourCell]
    split_ifs with h
    · subst h
      rfl
    · rfl
  · rintro c ⟨k, rfl⟩
    funext ⟨j, hj⟩
    dsimp [contourCell]
    split_ifs with h
    · exact absurd h hj
    · rfl

/-- During directional sub-step `i`, any particle `s` of type `i` on contour `c` evolves along `c`
according to the ECA-184 rule. -/
theorem subStep_contour_eca184 {n : ℕ} (N : Fin n → ℕ) {m : ℕ} (dir : Fin m → Fin n)
    (i : Fin n) (p : Fin m ↪ Torus N) (c : ContourIndex N i) (k : ZMod (N i))
    {s : Fin m} (hs_dir : dir s = i) (hs_pos : p s = contourCell N i c k) :
    subStep N dir i p s =
      if contourCell N i c (k + 1) ∉ Set.range p then
        contourCell N i c (k + 1)
      else
        contourCell N i c k := by
  rw [subStep_apply, subStepFun, hs_pos, ← contourCell_succ N i c k]
  simp [hs_dir]

end Papers.arxiv_2310_02291

end
