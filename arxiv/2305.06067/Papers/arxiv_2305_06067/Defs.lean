module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adri Bhattacharya, Barun Gorain, Partha
   Sarathi Mandal, "Pebble guided Treasure Hunt in Plane", arXiv:2305.06067,
   https://arxiv.org/abs/2305.06067. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pebble-Guided Treasure Hunt in the Euclidean Plane: Core Model

Formalizes the mathematical model of pebble-guided treasure hunt in the Euclidean plane from
Section 1 of Adri Bhattacharya, Barun Gorain, and Partha Sarathi Mandal,
*Pebble guided Treasure Hunt in Plane* (`arXiv:2305.06067`).

## Main definitions

- `Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `mkPoint`, `pointX`, `pointY`, `unitDir`: coordinate constructors, projections, and unit compass
  direction vectors in `Plane`.
- `IsSeparated`, `ValidOracle`: pairwise distance `≥ 1` pebble-placement constraint and `k`-pebble
  oracle validity.
- `landmarks`, `IsRayHit`, `IsFirstHit`, `nextHit`: ray-casting first-encounter semantics.
- `Observation`, `Algorithm`, `ExecState`, `execStep`, `execN`, `FindsTreasureAtCost`,
  `FindsTreasure`: deterministic mobile-agent execution model with perfect compass and no distance
  measurement.

## Main results

- `nextHit_eq_some_iff`, `nextHit_eq_none_iff`: exact characterization of first landmark encounters.
- `execN_translate`, `findsTreasureAtCost_translate_iff`: translation invariance of execution.
- `findsTreasureAtCost_unique`, `findsTreasureAtCost_nonneg`: uniqueness and nonnegativity of
  treasure-hunt cost.
-/

public section

namespace Papers.arxiv_2305_06067

/-- The ambient Euclidean plane `ℝ²` endowed with its canonical Euclidean metric. -/
public abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in the Euclidean plane `Plane`. -/
def mkPoint (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

/-- The `x`-coordinate of a point in `Plane`. -/
def pointX (p : Plane) : ℝ := p.ofLp 0

/-- The `y`-coordinate of a point in `Plane`. -/
def pointY (p : Plane) : ℝ := p.ofLp 1

/-- The unit vector at compass angle `θ` measured counterclockwise from the positive `x`-axis. -/
noncomputable def unitDir (θ : ℝ) : Plane := mkPoint (Real.cos θ) (Real.sin θ)

@[simp]
theorem pointX_mkPoint (x y : ℝ) : pointX (mkPoint x y) = x := by rfl

@[simp]
theorem pointY_mkPoint (x y : ℝ) : pointY (mkPoint x y) = y := by rfl

@[simp]
theorem pointX_zero : pointX (0 : Plane) = 0 := by rfl

@[simp]
theorem pointY_zero : pointY (0 : Plane) = 0 := by rfl

@[simp]
theorem pointX_add (p q : Plane) : pointX (p + q) = pointX p + pointX q := by rfl

@[simp]
theorem pointY_add (p q : Plane) : pointY (p + q) = pointY p + pointY q := by rfl

@[simp]
theorem pointX_sub (p q : Plane) : pointX (p - q) = pointX p - pointX q := by rfl

@[simp]
theorem pointY_sub (p q : Plane) : pointY (p - q) = pointY p - pointY q := by rfl

@[simp]
theorem pointX_neg (p : Plane) : pointX (-p) = -pointX p := by rfl

@[simp]
theorem pointY_neg (p : Plane) : pointY (-p) = -pointY p := by rfl

@[simp]
theorem pointX_smul (c : ℝ) (p : Plane) : pointX (c • p) = c * pointX p := by rfl

@[simp]
theorem pointY_smul (c : ℝ) (p : Plane) : pointY (c • p) = c * pointY p := by rfl

@[simp]
theorem pointX_unitDir (θ : ℝ) : pointX (unitDir θ) = Real.cos θ := by rfl

@[simp]
theorem pointY_unitDir (θ : ℝ) : pointY (unitDir θ) = Real.sin θ := by rfl

/-- Coordinate extensionality for points in `Plane`. -/
@[ext]
theorem plane_ext {p q : Plane} (hx : pointX p = pointX q) (hy : pointY p = pointY q) :
    p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

theorem mkPoint_zero_zero : mkPoint 0 0 = (0 : Plane) := by
  ext <;> simp

theorem mkPoint_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkPoint x₁ y₁ + mkPoint x₂ y₂ = mkPoint (x₁ + x₂) (y₁ + y₂) := by
  ext <;> simp

theorem mkPoint_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkPoint x₁ y₁ - mkPoint x₂ y₂ = mkPoint (x₁ - x₂) (y₁ - y₂) := by
  ext <;> simp

theorem mkPoint_neg (x y : ℝ) : -mkPoint x y = mkPoint (-x) (-y) := by
  ext <;> simp

theorem smul_mkPoint (c x y : ℝ) : c • mkPoint x y = mkPoint (c * x) (c * y) := by
  ext <;> simp

theorem mkPoint_eta (p : Plane) : mkPoint (pointX p) (pointY p) = p := by
  ext <;> simp

/-- Squared Euclidean norm of a point in coordinates. -/
theorem norm_sq_eq (p : Plane) : ‖p‖ ^ 2 = pointX p ^ 2 + pointY p ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, pointX, pointY]

/-- Euclidean norm of a point in coordinates. -/
theorem norm_eq_sqrt (p : Plane) : ‖p‖ = Real.sqrt (pointX p ^ 2 + pointY p ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg p), norm_sq_eq]

/-- Euclidean distance between two points in coordinates. -/
theorem dist_eq_sqrt (p q : Plane) :
    dist p q = Real.sqrt ((pointX p - pointX q) ^ 2 + (pointY p - pointY q) ^ 2) := by
  rw [dist_eq_norm, norm_eq_sqrt]
  simp

/-- Squared Euclidean distance between two points in coordinates. -/
theorem dist_sq_eq (p q : Plane) :
    dist p q ^ 2 = (pointX p - pointX q) ^ 2 + (pointY p - pointY q) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp

/-- Inner product of two points in `Plane` in coordinates. -/
theorem inner_eq (p q : Plane) :
    inner ℝ p q = pointX p * pointX q + pointY p * pointY q := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [pointX, pointY, mul_comm]

theorem abs_pointX_sub_le_dist (p q : Plane) : |pointX p - pointX q| ≤ dist p q := by
  rw [dist_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (pointY p - pointY q)])

theorem abs_pointY_sub_le_dist (p q : Plane) : |pointY p - pointY q| ≤ dist p q := by
  rw [dist_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (pointX p - pointX q)])

theorem abs_pointX_le_norm (p : Plane) : |pointX p| ≤ ‖p‖ := by
  simpa using abs_pointX_sub_le_dist p 0

theorem abs_pointY_le_norm (p : Plane) : |pointY p| ≤ ‖p‖ := by
  simpa using abs_pointY_sub_le_dist p 0

@[simp]
theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  rw [norm_eq_sqrt]
  simp [Real.cos_sq_add_sin_sq]

theorem unitDir_ne_zero (θ : ℝ) : unitDir θ ≠ 0 := by
  intro h
  have h1 := norm_unitDir θ
  rw [h, norm_zero] at h1
  norm_num at h1

@[simp]
theorem unitDir_add_pi (θ : ℝ) : unitDir (θ + Real.pi) = -unitDir θ := by
  ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]

@[simp]
theorem unitDir_sub_pi (θ : ℝ) : unitDir (θ - Real.pi) = -unitDir θ := by
  ext <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

theorem unitDir_zero : unitDir 0 = mkPoint 1 0 := by
  ext <;> simp

theorem unitDir_pi : unitDir Real.pi = mkPoint (-1) 0 := by
  ext <;> simp

theorem unitDir_pi_div_two : unitDir (Real.pi / 2) = mkPoint 0 1 := by
  ext <;> simp

theorem unitDir_neg_pi_div_two : unitDir (-(Real.pi / 2)) = mkPoint 0 (-1) := by
  ext <;> simp

theorem unitDir_three_pi_div_two : unitDir (3 * Real.pi / 2) = mkPoint 0 (-1) := by
  ext
  · simp [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring]
  · simp [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring]

/-! ### Pebble Separation and Oracle Validity -/

/-- A finite pebble placement satisfies the minimum separation constraint if every two distinct
pebbles are at Euclidean distance at least `1`. -/
def IsSeparated (S : Finset Plane) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (1 : ℝ) ≤ dist p q

theorem isSeparated_iff {S : Finset Plane} :
    IsSeparated S ↔ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (1 : ℝ) ≤ dist p q := Iff.rfl

/-- A `k`-pebble oracle maps any `(P, T)` (agent start and treasure location) to a finite set of
at most `k` pairwise `1`-separated pebbles. -/
def ValidOracle (k : ℕ) (oracle : Plane → Plane → Finset Plane) : Prop :=
  ∀ P T : Plane, (oracle P T).card ≤ k ∧ IsSeparated (oracle P T)

theorem validOracle_iff {k : ℕ} {oracle : Plane → Plane → Finset Plane} :
    ValidOracle k oracle ↔ ∀ P T : Plane, (oracle P T).card ≤ k ∧ IsSeparated (oracle P T) :=
  Iff.rfl

theorem isSeparated_empty : IsSeparated ∅ := by
  intro p hp
  simp at hp

theorem isSeparated_image_add (S : Finset Plane) (v : Plane) :
    IsSeparated (S.image (· + v)) ↔ IsSeparated S := by
  constructor
  · intro h p hp q hq hpq
    have hp' : p + v ∈ S.image (· + v) := Finset.mem_image_of_mem _ hp
    have hq' : q + v ∈ S.image (· + v) := Finset.mem_image_of_mem _ hq
    have hne : p + v ≠ q + v := fun heq ↦ hpq (add_right_cancel heq)
    simpa [dist_add_right] using h (p + v) hp' (q + v) hq' hne
  · intro h p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
    have hne : p₀ ≠ q₀ := fun heq ↦ hpq (by rw [heq])
    simpa [dist_add_right] using h p₀ hp₀ q₀ hq₀ hne

theorem isSeparated_image_neg (S : Finset Plane) :
    IsSeparated (S.image (- ·)) ↔ IsSeparated S := by
  constructor
  · intro h p hp q hq hpq
    have hp' : -p ∈ S.image (- ·) := Finset.mem_image_of_mem _ hp
    have hq' : -q ∈ S.image (- ·) := Finset.mem_image_of_mem _ hq
    have hne : -p ≠ -q := fun heq ↦ hpq (neg_inj.mp heq)
    simpa [dist_neg_neg] using h (-p) hp' (-q) hq' hne
  · intro h p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
    have hne : p₀ ≠ q₀ := fun heq ↦ hpq (by rw [heq])
    simpa [dist_neg_neg] using h p₀ hp₀ q₀ hq₀ hne

/-! ### Ray-Casting First-Encounter Operational Semantics -/

/-- The finite set of all detectable landmarks: the start point `P`, the treasure `T`, and the
pebbles in `S`. -/
noncomputable def landmarks (P T : Plane) (S : Finset Plane) : Finset Plane := by
  classical
  exact insert P (insert T S)

@[simp]
theorem mem_landmarks (P T : Plane) (S : Finset Plane) (q : Plane) :
    q ∈ landmarks P T S ↔ q = P ∨ q = T ∨ q ∈ S := by
  classical
  simp [landmarks]

/-- Point `q` lies strictly ahead of `x` along the open ray in compass direction `θ` at positive
distance `t`. -/
structure IsRayHit (x : Plane) (θ : ℝ) (t : ℝ) (q : Plane) : Prop where
  /-- The hit distance along the ray is strictly positive. -/
  pos : 0 < t
  /-- Point `q` equals `x + t • unitDir θ`. -/
  eq_add : q = x + t • unitDir θ

theorem isRayHit_dist {x q : Plane} {θ t : ℝ} (h : IsRayHit x θ t q) : dist x q = t := by
  rcases h with ⟨ht, rfl⟩
  rw [dist_eq_norm]
  simp [norm_smul, abs_of_pos ht]

theorem isRayHit_unique_dist {x q : Plane} {θ t₁ t₂ : ℝ}
    (h₁ : IsRayHit x θ t₁ q) (h₂ : IsRayHit x θ t₂ q) : t₁ = t₂ := by
  rw [← isRayHit_dist h₁, isRayHit_dist h₂]

/-- `q` is the first landmark encountered when moving from `x` along compass direction `θ`, at
positive distance `t`. -/
structure IsFirstHit (P T : Plane) (S : Finset Plane) (x : Plane) (θ : ℝ) (q : Plane)
    (t : ℝ) : Prop where
  /-- The encountered point belongs to `landmarks P T S`. -/
  mem : q ∈ landmarks P T S
  /-- The point lies on the open ray from `x` along `θ` at distance `t`. -/
  rayHit : IsRayHit x θ t q
  /-- No landmark lies on the ray at a strictly smaller positive distance. -/
  minimal : ∀ q' ∈ landmarks P T S, ∀ t', IsRayHit x θ t' q' → t ≤ t'

theorem isFirstHit_unique {P T x q₁ q₂ : Plane} {S : Finset Plane} {θ t₁ t₂ : ℝ}
    (h₁ : IsFirstHit P T S x θ q₁ t₁) (h₂ : IsFirstHit P T S x θ q₂ t₂) :
    q₁ = q₂ ∧ t₁ = t₂ := by
  have ht : t₁ = t₂ := le_antisymm (h₁.minimal q₂ h₂.mem t₂ h₂.rayHit)
    (h₂.minimal q₁ h₁.mem t₁ h₁.rayHit)
  refine ⟨?_, ht⟩
  rw [h₁.rayHit.eq_add, h₂.rayHit.eq_add, ht]

theorem exists_isFirstHit_of_exists_hit {P T x : Plane} {S : Finset Plane} {θ : ℝ}
    (h : ∃ q ∈ landmarks P T S, ∃ t, IsRayHit x θ t q) :
    ∃ p : Plane × ℝ, IsFirstHit P T S x θ p.1 p.2 := by
  classical
  let hitPts : Finset Plane := (landmarks P T S).filter (fun q ↦ ∃ t, IsRayHit x θ t q)
  have hne : hitPts.Nonempty := by
    rcases h with ⟨q, hq, t, ht⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, t, ht⟩⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image hitPts (fun q ↦ dist x q) hne
  rcases Finset.mem_filter.mp hq with ⟨hqL, t, ht⟩
  refine ⟨(q, t), ⟨hqL, ht, ?_⟩⟩
  intro q' hq'L t' ht'
  have hq'mem : q' ∈ hitPts := Finset.mem_filter.mpr ⟨hq'L, t', ht'⟩
  have hle := hmin q' hq'mem
  rwa [isRayHit_dist ht, isRayHit_dist ht'] at hle

/-- The next landmark and traversal distance encountered when moving from `x` along compass
direction `θ`, or `none` if the open ray misses all landmarks. -/
noncomputable def nextHit (P T : Plane) (S : Finset Plane) (x : Plane) (θ : ℝ) :
    Option (Plane × ℝ) := by
  classical
  exact if h : ∃ p : Plane × ℝ, IsFirstHit P T S x θ p.1 p.2 then
    some (Classical.choose h)
  else
    none

theorem nextHit_eq_some_iff {P T x q : Plane} {S : Finset Plane} {θ t : ℝ} :
    nextHit P T S x θ = some (q, t) ↔ IsFirstHit P T S x θ q t := by
  classical
  unfold nextHit
  split_ifs with h
  · constructor
    · intro heq
      have hspec := Classical.choose_spec h
      have hpair : Classical.choose h = (q, t) := Option.some.inj heq
      rw [hpair] at hspec
      exact hspec
    · intro hhit
      have hspec := Classical.choose_spec h
      obtain ⟨hq, ht⟩ := isFirstHit_unique hspec hhit
      exact congrArg some (Prod.ext hq ht)
  · constructor
    · intro heq
      cases heq
    · intro hhit
      exact absurd ⟨(q, t), hhit⟩ h

theorem nextHit_eq_none_iff {P T x : Plane} {S : Finset Plane} {θ : ℝ} :
    nextHit P T S x θ = none ↔ ∀ q ∈ landmarks P T S, ∀ t, ¬ IsRayHit x θ t q := by
  classical
  unfold nextHit
  split_ifs with h
  · constructor
    · intro heq
      cases heq
    · intro hno
      rcases h with ⟨⟨q, t⟩, hhit⟩
      exact absurd hhit.rayHit (hno q hhit.mem t)
  · constructor
    · intro _ q hq t ht
      exact h (exists_isFirstHit_of_exists_hit ⟨q, hq, t, ht⟩)
    · intro _
      rfl

/-! ### Deterministic Mobile Agent Algorithms and Execution -/

/-- Discrete observation available to the mobile agent upon stopping at a non-treasure landmark:
whether the point is the initial position `P`, and whether a pebble is present there. -/
@[ext]
structure Observation where
  /-- Whether the current point is the special initial location `P`. -/
  isStart : Bool
  /-- Whether a pebble is placed at the current location. -/
  hasPebble : Bool
  deriving DecidableEq

/-- A deterministic treasure-hunt algorithm with unbounded memory and a perfect compass.
Given whether a pebble is present at the initial point `P` and the list of observations encountered
so far, it chooses the next compass angle (`some θ`), or halts without finding the treasure
(`none`). -/
@[ext]
structure Algorithm where
  /-- Next compass direction as a function of the initial pebble flag at `P` and observation
  history. -/
  nextAngle : Bool → List Observation → Option ℝ

/-- Execution state of a mobile agent during a treasure hunt. -/
inductive ExecState
  | running (pos : Plane) (cost : ℝ) (hist : List Observation)
  | found (cost : ℝ)
  | diverged

/-- Initial execution state at `P`: if `P = T`, the treasure is immediately found at cost `0`. -/
noncomputable def initState (P T : Plane) : ExecState := by
  classical
  exact if P = T then .found 0 else .running P 0 []

theorem initState_of_eq {P T : Plane} (h : P = T) : initState P T = .found 0 := by
  classical
  simp [initState, h]

theorem initState_of_ne {P T : Plane} (h : P ≠ T) : initState P T = .running P 0 [] := by
  classical
  simp [initState, h]

/-- Single move of the mobile agent under algorithm `alg`, start `P`, treasure `T`, and pebble
configuration `S`. -/
noncomputable def execStep (alg : Algorithm) (P T : Plane) (S : Finset Plane) :
    ExecState → ExecState
  | .found c => .found c
  | .diverged => .diverged
  | .running x c hist => by
      classical
      exact match alg.nextAngle (decide (P ∈ S)) hist with
        | none => .diverged
        | some θ =>
            match nextHit P T S x θ with
            | none => .diverged
            | some (q, t) =>
                if q = T then
                  .found (c + t)
                else
                  .running q (c + t)
                    (hist ++ [⟨decide (q = P), decide (q ∈ S)⟩])

/-- State of the mobile agent after `n` steps of execution. -/
noncomputable def execN (alg : Algorithm) (P T : Plane) (S : Finset Plane) (n : ℕ) : ExecState :=
  (execStep alg P T S)^[n] (initState P T)

/-- Predicate stating that `alg` finds treasure `T` starting from `P` with pebble set `S` at exact
total distance cost `c`. -/
def FindsTreasureAtCost (alg : Algorithm) (P T : Plane) (S : Finset Plane) (c : ℝ) : Prop :=
  ∃ n : ℕ, execN alg P T S n = .found c

theorem findsTreasureAtCost_iff {alg : Algorithm} {P T : Plane} {S : Finset Plane} {c : ℝ} :
    FindsTreasureAtCost alg P T S c ↔ ∃ n : ℕ, execN alg P T S n = .found c := Iff.rfl

/-- Predicate stating that `alg` finds treasure `T` starting from `P` with pebble set `S` at some
finite cost. -/
def FindsTreasure (alg : Algorithm) (P T : Plane) (S : Finset Plane) : Prop :=
  ∃ c : ℝ, FindsTreasureAtCost alg P T S c

theorem findsTreasure_iff {alg : Algorithm} {P T : Plane} {S : Finset Plane} :
    FindsTreasure alg P T S ↔ ∃ c : ℝ, FindsTreasureAtCost alg P T S c := Iff.rfl

theorem findsTreasureAtCost_of_eq (alg : Algorithm) (P : Plane) (S : Finset Plane) :
    FindsTreasureAtCost alg P P S 0 :=
  ⟨0, initState_of_eq rfl⟩

@[simp]
theorem execN_zero (alg : Algorithm) (P T : Plane) (S : Finset Plane) :
    execN alg P T S 0 = initState P T := by rfl

theorem execN_succ (alg : Algorithm) (P T : Plane) (S : Finset Plane) (n : ℕ) :
    execN alg P T S (n + 1) = execStep alg P T S (execN alg P T S n) :=
  Function.iterate_succ_apply' _ _ _

theorem execN_add (alg : Algorithm) (P T : Plane) (S : Finset Plane) (m n : ℕ) :
    execN alg P T S (m + n) = (execStep alg P T S)^[n] (execN alg P T S m) := by
  simp only [execN, add_comm m n, Function.iterate_add_apply]

theorem execStep_found (alg : Algorithm) (P T : Plane) (S : Finset Plane) (c : ℝ) :
    execStep alg P T S (.found c) = .found c := by rfl

theorem execStep_diverged (alg : Algorithm) (P T : Plane) (S : Finset Plane) :
    execStep alg P T S .diverged = .diverged := by rfl

theorem iterate_execStep_found (alg : Algorithm) (P T : Plane) (S : Finset Plane)
    (c : ℝ) (n : ℕ) : (execStep alg P T S)^[n] (.found c) = .found c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, execStep_found]

theorem iterate_execStep_diverged (alg : Algorithm) (P T : Plane) (S : Finset Plane) (n : ℕ) :
    (execStep alg P T S)^[n] .diverged = .diverged := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, execStep_diverged]

theorem execN_found_mono {alg : Algorithm} {P T : Plane} {S : Finset Plane} {c : ℝ} {m n : ℕ}
    (hm : execN alg P T S m = .found c) (hmn : m ≤ n) :
    execN alg P T S n = .found c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [execN_add, hm, iterate_execStep_found]

theorem execN_diverged_mono {alg : Algorithm} {P T : Plane} {S : Finset Plane} {m n : ℕ}
    (hm : execN alg P T S m = .diverged) (hmn : m ≤ n) :
    execN alg P T S n = .diverged := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [execN_add, hm, iterate_execStep_diverged]

/-- If execution ever reaches `.diverged`, the algorithm never finds the treasure. -/
theorem not_findsTreasure_of_diverged {alg : Algorithm} {P T : Plane} {S : Finset Plane} {m : ℕ}
    (hm : execN alg P T S m = .diverged) : ¬ FindsTreasure alg P T S := by
  rintro ⟨c, n, hn⟩
  have h1 := execN_diverged_mono hm (le_max_left m n)
  have h2 := execN_found_mono hn (le_max_right m n)
  rw [h1] at h2
  cases h2

/-- The cost at which an execution finds the treasure is unique. -/
theorem findsTreasureAtCost_unique {alg : Algorithm} {P T : Plane} {S : Finset Plane}
    {c₁ c₂ : ℝ} (h₁ : FindsTreasureAtCost alg P T S c₁)
    (h₂ : FindsTreasureAtCost alg P T S c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨n₁, hn₁⟩
  rcases h₂ with ⟨n₂, hn₂⟩
  have h1 := execN_found_mono hn₁ (le_max_left n₁ n₂)
  have h2 := execN_found_mono hn₂ (le_max_right n₁ n₂)
  rw [h1] at h2
  exact ExecState.found.inj h2

private theorem execN_cost_nonneg (alg : Algorithm) (P T : Plane) (S : Finset Plane) (n : ℕ) :
    match execN alg P T S n with
    | .running _ c _ => 0 ≤ c
    | .found c => 0 ≤ c
    | .diverged => True := by
  induction n with
  | zero =>
      classical
      simp only [execN_zero, initState]
      split_ifs <;> simp
  | succ n ih =>
      classical
      rw [execN_succ]
      cases hst : execN alg P T S n with
      | found c =>
          rw [hst] at ih
          simpa [execStep] using ih
      | diverged =>
          simp [execStep]
      | running x c hist =>
          rw [hst] at ih
          simp only [execStep]
          cases hdir : alg.nextAngle (decide (P ∈ S)) hist with
          | none => trivial
          | some θ =>
              dsimp only
              cases hhit : nextHit P T S x θ with
              | none => trivial
              | some qt =>
                  rcases qt with ⟨q, t⟩
                  have ht : 0 < t := (nextHit_eq_some_iff.mp hhit).rayHit.pos
                  dsimp only
                  split_ifs <;> dsimp only <;> linarith

/-- Every treasure-hunt cost is nonnegative. -/
theorem findsTreasureAtCost_nonneg {alg : Algorithm} {P T : Plane} {S : Finset Plane} {c : ℝ}
    (h : FindsTreasureAtCost alg P T S c) : 0 ≤ c := by
  rcases h with ⟨n, hn⟩
  have hnn := execN_cost_nonneg alg P T S n
  rw [hn] at hnn
  exact hnn

private theorem decide_eq_bool_of_iff {p : Prop} [Decidable p] {b : Bool}
    (h : p ↔ b = true) : decide p = b := by
  cases b
  · simp [h]
  · simp [h]

/-- Convenience lemma for one running step reaching a non-treasure landmark, avoiding `Decidable`
instance mismatches via explicit boolean flags. -/
theorem execStep_running_of_hit_ne {alg : Algorithm} {P T x q : Plane} {S : Finset Plane}
    {c t θ : ℝ} {hist : List Observation} {b₀ bP bS : Bool}
    (hb₀ : P ∈ S ↔ b₀ = true)
    (hdir : alg.nextAngle b₀ hist = some θ)
    (hhit : IsFirstHit P T S x θ q t) (hne : q ≠ T)
    (hbP : q = P ↔ bP = true) (hbS : q ∈ S ↔ bS = true) :
    execStep alg P T S (.running x c hist) =
      .running q (c + t) (hist ++ [⟨bP, bS⟩]) := by
  classical
  have hd0 : decide (P ∈ S) = b₀ := decide_eq_bool_of_iff hb₀
  have hdP : decide (q = P) = bP := decide_eq_bool_of_iff hbP
  have hdS : decide (q ∈ S) = bS := decide_eq_bool_of_iff hbS
  simp [execStep, hd0, hdir, nextHit_eq_some_iff.mpr hhit, hne, hdP, hdS]

/-- Convenience lemma for one running step reaching the treasure `T`. -/
theorem execStep_running_of_hit_treasure {alg : Algorithm} {P T x : Plane} {S : Finset Plane}
    {c t θ : ℝ} {hist : List Observation} {b₀ : Bool}
    (hb₀ : P ∈ S ↔ b₀ = true)
    (hdir : alg.nextAngle b₀ hist = some θ)
    (hhit : IsFirstHit P T S x θ T t) :
    execStep alg P T S (.running x c hist) = .found (c + t) := by
  classical
  have hd0 : decide (P ∈ S) = b₀ := decide_eq_bool_of_iff hb₀
  simp [execStep, hd0, hdir, nextHit_eq_some_iff.mpr hhit]

/-- Convenience lemma for one running step that diverges because the algorithm halts early. -/
theorem execStep_running_of_none {alg : Algorithm} {P T x : Plane} {S : Finset Plane}
    {c : ℝ} {hist : List Observation} {b₀ : Bool}
    (hb₀ : P ∈ S ↔ b₀ = true)
    (hdir : alg.nextAngle b₀ hist = none) :
    execStep alg P T S (.running x c hist) = .diverged := by
  classical
  have hd0 : decide (P ∈ S) = b₀ := decide_eq_bool_of_iff hb₀
  simp [execStep, hd0, hdir]

/-- Convenience lemma for one running step that diverges because the ray misses all landmarks. -/
theorem execStep_running_of_miss {alg : Algorithm} {P T x : Plane} {S : Finset Plane}
    {c θ : ℝ} {hist : List Observation} {b₀ : Bool}
    (hb₀ : P ∈ S ↔ b₀ = true)
    (hdir : alg.nextAngle b₀ hist = some θ)
    (hmiss : ∀ q ∈ landmarks P T S, ∀ t, ¬ IsRayHit x θ t q) :
    execStep alg P T S (.running x c hist) = .diverged := by
  classical
  have hd0 : decide (P ∈ S) = b₀ := decide_eq_bool_of_iff hb₀
  simp [execStep, hd0, hdir, nextHit_eq_none_iff.mpr hmiss]

/-! ### Translation Invariance and `180°` Rotational Symmetry -/

/-- Translate an execution state's spatial position by a vector `v`. -/
def translateState (v : Plane) : ExecState → ExecState
  | .running x c hist => .running (x + v) c hist
  | .found c => .found c
  | .diverged => .diverged

@[simp]
theorem translateState_running (v x : Plane) (c : ℝ) (hist : List Observation) :
    translateState v (.running x c hist) = .running (x + v) c hist := by rfl

@[simp]
theorem translateState_found (v : Plane) (c : ℝ) :
    translateState v (.found c) = .found c := by rfl

@[simp]
theorem translateState_diverged (v : Plane) :
    translateState v .diverged = .diverged := by rfl

theorem isFirstHit_translate (P T x q v : Plane) (S : Finset Plane) (θ t : ℝ) :
    IsFirstHit (P + v) (T + v) (S.image (· + v)) (x + v) θ (q + v) t ↔
      IsFirstHit P T S x θ q t := by
  constructor
  · rintro ⟨hqL, ⟨ht, hqeq⟩, hmin⟩
    have hqL' : q ∈ landmarks P T S := by
      simp only [mem_landmarks, Finset.mem_image] at hqL ⊢
      rcases hqL with h | h | ⟨s, hs, hse⟩
      · exact Or.inl (add_right_cancel h)
      · exact Or.inr (Or.inl (add_right_cancel h))
      · exact Or.inr (Or.inr (by rwa [← add_right_cancel hse]))
    refine ⟨hqL', ⟨ht, ?_⟩, ?_⟩
    · have : q + v = (x + t • unitDir θ) + v := by
        simpa [add_assoc, add_comm, add_left_comm] using hqeq
      exact add_right_cancel this
    · intro q' hq' t' ⟨ht', hq'eq⟩
      have hq'L : q' + v ∈ landmarks (P + v) (T + v) (S.image (· + v)) := by
        simp only [mem_landmarks, Finset.mem_image] at hq' ⊢
        rcases hq' with rfl | rfl | hs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q', hs, rfl⟩)
      exact hmin (q' + v) hq'L t'
        ⟨ht', by rw [hq'eq]; abel⟩
  · rintro ⟨hqL, ⟨ht, hqeq⟩, hmin⟩
    have hqL' : q + v ∈ landmarks (P + v) (T + v) (S.image (· + v)) := by
      simp only [mem_landmarks, Finset.mem_image] at hqL ⊢
      rcases hqL with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨q, hs, rfl⟩)
    refine ⟨hqL', ⟨ht, by rw [hqeq]; abel⟩, ?_⟩
    intro q' hq' t' ⟨ht', hq'eq⟩
    have hq'L : q' - v ∈ landmarks P T S := by
      simp only [mem_landmarks, Finset.mem_image] at hq' ⊢
      rcases hq' with rfl | rfl | ⟨s, hs, rfl⟩
      · exact Or.inl (add_sub_cancel_right P v)
      · exact Or.inr (Or.inl (add_sub_cancel_right T v))
      · exact Or.inr (Or.inr (by simpa using hs))
    exact hmin (q' - v) hq'L t'
      ⟨ht', by rw [hq'eq]; abel⟩

/-- Translating `P`, `T`, and `S` by `v` commutes with a single execution step. -/
theorem execStep_translate (alg : Algorithm) (P T v : Plane) (S : Finset Plane) (st : ExecState) :
    execStep alg (P + v) (T + v) (S.image (· + v)) (translateState v st) =
      translateState v (execStep alg P T S st) := by
  classical
  cases st with
  | found c => rfl
  | diverged => rfl
  | running x c hist =>
      have hPmem : (P + v ∈ S.image (· + v)) ↔ (P ∈ S) := by
        constructor
        · intro h
          rcases Finset.mem_image.mp h with ⟨s, hs, hse⟩
          rwa [← add_right_cancel hse]
        · exact Finset.mem_image_of_mem _
      simp only [translateState, execStep, hPmem]
      cases hdir : alg.nextAngle (decide (P ∈ S)) hist with
      | none => rfl
      | some θ =>
          dsimp only
          cases hhit : nextHit P T S x θ with
          | none =>
              have hmiss : ∀ q ∈ landmarks (P + v) (T + v) (S.image (· + v)),
                  ∀ t, ¬ IsRayHit (x + v) θ t q := by
                intro q hq t ⟨ht, hqeq⟩
                have hq' : q - v ∈ landmarks P T S := by
                  simp only [mem_landmarks, Finset.mem_image] at hq ⊢
                  rcases hq with rfl | rfl | ⟨s, hs, rfl⟩
                  · exact Or.inl (add_sub_cancel_right P v)
                  · exact Or.inr (Or.inl (add_sub_cancel_right T v))
                  · exact Or.inr (Or.inr (by simpa using hs))
                exact (nextHit_eq_none_iff.mp hhit) (q - v) hq' t
                  ⟨ht, by rw [hqeq]; abel⟩
              rw [nextHit_eq_none_iff.mpr hmiss]
          | some qt =>
              rcases qt with ⟨q, t⟩
              have hhit' : IsFirstHit (P + v) (T + v) (S.image (· + v)) (x + v) θ (q + v) t :=
                (isFirstHit_translate P T x q v S θ t).mpr (nextHit_eq_some_iff.mp hhit)
              rw [nextHit_eq_some_iff.mpr hhit']
              dsimp only
              have hqT : (q + v = T + v) ↔ (q = T) :=
                ⟨add_right_cancel, fun h ↦ by rw [h]⟩
              have hqP : (q + v = P + v) ↔ (q = P) :=
                ⟨add_right_cancel, fun h ↦ by rw [h]⟩
              by_cases h : q = T
              · simp [h]
              · simp [h, hqT.not.mpr h, hqP]

/-- Translating `P`, `T`, and `S` by `v` translates the execution state at every step `n`. -/
theorem execN_translate (alg : Algorithm) (P T v : Plane) (S : Finset Plane) (n : ℕ) :
    execN alg (P + v) (T + v) (S.image (· + v)) n = translateState v (execN alg P T S n) := by
  classical
  induction n with
  | zero =>
      simp only [execN_zero, initState, translateState]
      have heq : (P + v = T + v) ↔ (P = T) := ⟨add_right_cancel, fun h ↦ by rw [h]⟩
      by_cases hPT : P = T
      · simp [hPT]
      · simp [hPT, heq.not.mpr hPT]
  | succ n ih =>
      rw [execN_succ, execN_succ, ih, execStep_translate]

/-- Treasure-hunt cost is invariant under simultaneous translation of `P`, `T`, and `S`. -/
theorem findsTreasureAtCost_translate_iff (alg : Algorithm) (P T v : Plane)
    (S : Finset Plane) (c : ℝ) :
    FindsTreasureAtCost alg (P + v) (T + v) (S.image (· + v)) c ↔
      FindsTreasureAtCost alg P T S c := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [execN_translate] at hn
    cases h : execN alg P T S n with
    | found c' =>
        rw [h] at hn
        exact congrArg ExecState.found (ExecState.found.inj hn).symm ▸ rfl
    | running x c' hist =>
        rw [h] at hn; cases hn
    | diverged =>
        rw [h] at hn; cases hn
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [execN_translate, hn]; rfl⟩

/-- Finding the treasure is invariant under simultaneous translation of `P`, `T`, and `S`. -/
theorem findsTreasure_translate_iff (alg : Algorithm) (P T v : Plane) (S : Finset Plane) :
    FindsTreasure alg (P + v) (T + v) (S.image (· + v)) ↔ FindsTreasure alg P T S := by
  simp only [FindsTreasure, findsTreasureAtCost_translate_iff]

/-- Negate an execution state's spatial position (`180°` rotation about the origin). -/
def negState : ExecState → ExecState
  | .running x c hist => .running (-x) c hist
  | .found c => .found c
  | .diverged => .diverged

theorem isFirstHit_neg (P T x q : Plane) (S : Finset Plane) (θ t : ℝ) :
    IsFirstHit (-P) (-T) (S.image (- ·)) (-x) (θ + Real.pi) (-q) t ↔
      IsFirstHit P T S x θ q t := by
  constructor
  · rintro ⟨hqL, ⟨ht, hqeq⟩, hmin⟩
    have hqL' : q ∈ landmarks P T S := by
      simp only [mem_landmarks, Finset.mem_image] at hqL ⊢
      rcases hqL with h | h | ⟨s, hs, hse⟩
      · exact Or.inl (neg_inj.mp h)
      · exact Or.inr (Or.inl (neg_inj.mp h))
      · exact Or.inr (Or.inr (by rwa [← neg_inj.mp hse]))
    refine ⟨hqL', ⟨ht, ?_⟩, ?_⟩
    · rw [unitDir_add_pi, smul_neg, ← neg_add] at hqeq
      exact neg_inj.mp hqeq
    · intro q' hq' t' ⟨ht', hq'eq⟩
      have hq'L : -q' ∈ landmarks (-P) (-T) (S.image (- ·)) := by
        simp only [mem_landmarks, Finset.mem_image] at hq' ⊢
        rcases hq' with rfl | rfl | hs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q', hs, rfl⟩)
      exact hmin (-q') hq'L t'
        ⟨ht', by rw [hq'eq, unitDir_add_pi, smul_neg, neg_add]⟩
  · rintro ⟨hqL, ⟨ht, hqeq⟩, hmin⟩
    have hqL' : -q ∈ landmarks (-P) (-T) (S.image (- ·)) := by
      simp only [mem_landmarks, Finset.mem_image] at hqL ⊢
      rcases hqL with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨q, hs, rfl⟩)
    refine ⟨hqL', ⟨ht, by rw [hqeq, unitDir_add_pi, smul_neg, neg_add]⟩, ?_⟩
    intro q' hq' t' ⟨ht', hq'eq⟩
    have hq'L : -q' ∈ landmarks P T S := by
      simp only [mem_landmarks, Finset.mem_image] at hq' ⊢
      rcases hq' with rfl | rfl | ⟨s, hs, rfl⟩
      · exact Or.inl (neg_neg P)
      · exact Or.inr (Or.inl (neg_neg T))
      · exact Or.inr (Or.inr (by simpa using hs))
    refine hmin (-q') hq'L t' ⟨ht', ?_⟩
    rw [unitDir_add_pi, smul_neg, ← neg_add] at hq'eq
    rw [hq'eq, neg_neg]

end Papers.arxiv_2305_06067

end
