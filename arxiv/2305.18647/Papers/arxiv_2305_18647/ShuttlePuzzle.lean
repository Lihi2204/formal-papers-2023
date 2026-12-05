module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v1, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2305_18647.HikerPuzzle

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Another Hiker Puzzle: Cyclic Shuttles and Multi-Day Itineraries

This module formalizes the multi-day shuttle backpacking puzzle from Greg Bodwin
(`arXiv:2305.18647`) on finite edge-weighted simple graphs `G : SimpleGraph V` with symmetric
trail difficulty ratings `w : V → V → ℝ` and cyclic shuttle `shuttle : Fin (Fintype.card V) ≃ V`:

1. **Shuttle Steps, Daily Walks, and Itineraries**: defines `ShuttleStep`, `DayWalk`, `DayPlan`,
   `DayChain`, `ShuttleItinerary`, and `ShuttleItinerary.IsValid`, proving full-trip nonincreasing
   difficulty and full-trip no-immediate-backtracking across overnight camps.
2. **Bucketed Swap-and-Shuttle Proof**: proves `exists_valid_shuttleItinerary_trails_ge` and
   `exists_valid_shuttleItinerary_trails_ge_div` (`2mt / n` hiked trails), with a `Fin 4` witness.

All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_18647.ShuttleStep`, `Papers.arxiv_2305_18647.DayWalk`,
  `Papers.arxiv_2305_18647.DayPlan`, `Papers.arxiv_2305_18647.DayChain`,
  `Papers.arxiv_2305_18647.ShuttleItinerary`,
  `Papers.arxiv_2305_18647.ShuttleItinerary.IsValid`
- `Papers.arxiv_2305_18647.exists_valid_shuttleItinerary_trails_ge`,
  `Papers.arxiv_2305_18647.exists_valid_shuttleItinerary_trails_ge_div`,
  `Papers.arxiv_2305_18647.fin4_exists_valid_shuttleItinerary_trails_ge_six`

## Source correspondence

Corresponds to `final-theoretics.tex`, Section 5.3
(`\label{puzzle:another}`, lines 1519–1732).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18647

open SimpleGraph
open scoped BigOperators

private def symEdgeWeight {V : Type*} {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) :
    Sym2 V → ℝ := Sym2.lift ⟨w, hw⟩
private lemma symEdgeWeight_dart_edge {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) (d : G.Dart) : symEdgeWeight hw d.edge = w d.fst d.snd := rfl

private lemma sum_add_two_of_bijective {V : Type*} [Fintype V] (pos : V ≃ V)
    {u v : V} (huv : u ≠ v) (f g : V → ℕ) (hu : ∀ h, pos h = u → g h = f h + 1)
    (hv : ∀ h, pos h = v → g h = f h + 1) (ho : ∀ h, pos h ≠ u → pos h ≠ v → g h = f h) :
    ∑ h : V, g h = (∑ h : V, f h) + 2 := by
  classical
  let h₁ : V := pos.symm u; let h₂ : V := pos.symm v
  have hh₁₂ : h₁ ≠ h₂ := fun heq ↦ huv (by simpa [h₁, h₂] using congrArg pos heq)
  have hpoint : ∀ h : V,
      g h = (f h + if h = h₁ then 1 else 0) + if h = h₂ then 1 else 0 := fun h ↦ by
    by_cases h_eq₁ : h = h₁
    · subst h_eq₁; simp [hh₁₂, hu h₁ (pos.apply_symm_apply u)]
    · by_cases h_eq₂ : h = h₂
      · subst h_eq₂; simp [h_eq₁, hv h₂ (pos.apply_symm_apply v)]
      · simp [h_eq₁, h_eq₂, ho h (fun hp ↦ h_eq₁ (by simpa [h₁] using congrArg pos.symm hp))
          (fun hp ↦ h_eq₂ (by simpa [h₂] using congrArg pos.symm hp))]
  simp_rw [hpoint, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']

private lemma exists_card_mul_ge_of_le_sum {V : Type*} [Fintype V] [Nonempty V]
    (f : V → ℕ) {K : ℕ} (hK : K ≤ ∑ h : V, f h) : ∃ h : V, K ≤ Fintype.card V * f h := by
  obtain ⟨h₀, -, hh₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨h₀, hK.trans ((Finset.sum_le_sum fun h hx ↦ hh₀ h hx).trans_eq (by simp))⟩

/-! ### 1. Shuttle Steps, Daily Walks, and Multi-Day Itineraries -/

section ShuttleDefs
variable {V : Type*}

/-- Atomic action in a park `G` equipped with cyclic shuttle `shuttle`: hiking a trail, riding the
shuttle 1 stop forward, or riding 1 stop backward. -/
inductive ShuttleStep (G : SimpleGraph V) [Fintype V]
    (shuttle : Fin (Fintype.card V) ≃ V) : V → V → Type _
  /-- Hike trail `(u, v)` from `u` to `v`. -/
  | hike {u v : V} (h : G.Adj u v) : ShuttleStep G shuttle u v
  /-- Ride the shuttle 1 stop forward from `shuttle i`. -/
  | shuttleFwd (i : Fin (Fintype.card V)) : ShuttleStep G shuttle (shuttle i)
      (shuttle ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
  /-- Ride the shuttle 1 stop backward from `shuttle i`. -/
  | shuttleBwd (i : Fin (Fintype.card V)) : ShuttleStep G shuttle (shuttle i)
      (shuttle ⟨(i.val + Fintype.card V - 1) % Fintype.card V,
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

namespace ShuttleStep
variable {G : SimpleGraph V} [Fintype V] {shuttle : Fin (Fintype.card V) ≃ V}
/-- Number of shuttle stops (`0` or `1`) used by a single `ShuttleStep`. -/
def stops {u v : V} : ShuttleStep G shuttle u v → ℕ
  | .hike _ => 0 | .shuttleFwd _ => 1 | .shuttleBwd _ => 1
@[simp, grind =] theorem stops_hike {u v : V} (h : G.Adj u v) :
    (hike (shuttle := shuttle) h).stops = 0 := by rfl
@[simp, grind =] theorem stops_shuttleFwd (i : Fin (Fintype.card V)) :
    (shuttleFwd (G := G) (shuttle := shuttle) i).stops = 1 := by rfl
@[simp, grind =] theorem stops_shuttleBwd (i : Fin (Fintype.card V)) :
    (shuttleBwd (G := G) (shuttle := shuttle) i).stops = 1 := by rfl
/-- Optional oriented dart of a `ShuttleStep` (`some d` for a hike, `none` otherwise). -/
def hikedDart? {u v : V} : ShuttleStep G shuttle u v → Option G.Dart
  | .hike h => some ⟨(u, v), h⟩ | .shuttleFwd _ => none | .shuttleBwd _ => none
@[simp, grind =] theorem hikedDart?_hike {u v : V} (h : G.Adj u v) :
    (hike (shuttle := shuttle) h).hikedDart? = some ⟨(u, v), h⟩ := by rfl
@[simp, grind =] theorem hikedDart?_shuttleFwd (i : Fin (Fintype.card V)) :
    (shuttleFwd (G := G) (shuttle := shuttle) i).hikedDart? = none := by rfl
@[simp, grind =] theorem hikedDart?_shuttleBwd (i : Fin (Fintype.card V)) :
    (shuttleBwd (G := G) (shuttle := shuttle) i).hikedDart? = none := by rfl
end ShuttleStep

/-- Composable sequence of `ShuttleStep`s forming a single day's plan from `u` to `v`. -/
inductive DayWalk (G : SimpleGraph V) [Fintype V]
    (shuttle : Fin (Fintype.card V) ≃ V) : V → V → Type _
  /-- Empty daily walk staying at landmark `u`. -/
  | nil {u : V} : DayWalk G shuttle u u
  /-- Prepend an atomic `ShuttleStep` to a daily walk. -/
  | cons {u v z : V} (step : ShuttleStep G shuttle u v) (rest : DayWalk G shuttle v z) :
      DayWalk G shuttle u z

namespace DayWalk
section NoStepBacktrack
variable {G : SimpleGraph V}
/-- Two consecutive atomic steps do not backtrack a trail if they are not `some d₁` immediately
followed by `some d₁.symm`. -/
def NoStepBacktrack (x y : Option G.Dart) : Prop :=
  ∀ d₁ d₂ : G.Dart, x = some d₁ → y = some d₂ → d₂ ≠ d₁.symm
theorem noStepBacktrack_def (x y : Option G.Dart) :
    NoStepBacktrack x y = (∀ d₁ d₂ : G.Dart, x = some d₁ → y = some d₂ → d₂ ≠ d₁.symm) := by rfl
@[simp] theorem noStepBacktrack_none_left (y : Option G.Dart) : NoStepBacktrack none y := by
  intro _ _ h; cases h
@[simp] theorem noStepBacktrack_none_right (x : Option G.Dart) : NoStepBacktrack x none := by
  intro _ _ _ h; cases h
@[simp] theorem noStepBacktrack_some_some (d₁ d₂ : G.Dart) :
    NoStepBacktrack (some d₁) (some d₂) ↔ d₂ ≠ d₁.symm := by simp [NoStepBacktrack]
end NoStepBacktrack

section Operations
variable {G : SimpleGraph V} [Fintype V] {shuttle : Fin (Fintype.card V) ≃ V}
/-- Concatenate two compatible daily walks. -/
def append : ∀ {u v z : V}, DayWalk G shuttle u v → DayWalk G shuttle v z → DayWalk G shuttle u z
  | _, _, _, .nil, q => q | _, _, _, .cons s p, q => .cons s (p.append q)
/-- Total number of forward and backward shuttle stops used during the day. -/
def shuttleStops : ∀ {u v : V}, DayWalk G shuttle u v → ℕ
  | _, _, .nil => 0 | _, _, .cons s p => s.stops + p.shuttleStops
/-- Ordered list of optional darts (`some d` for hiking `d`, `none` for a shuttle stop). -/
def stepDarts? : ∀ {u v : V}, DayWalk G shuttle u v → List (Option G.Dart)
  | _, _, .nil => [] | _, _, .cons s p => s.hikedDart? :: p.stepDarts?
variable {u v z : V}
/-- Transport endpoints of a `DayWalk` along landmark equalities. -/
def copy {u' v' : V} (p : DayWalk G shuttle u v) (hu : u = u') (hv : v = v') :
    DayWalk G shuttle u' v' := hu ▸ hv ▸ p
/-- Ordered list of oriented darts hiked during the day. -/
def hikedDarts (p : DayWalk G shuttle u v) : List G.Dart := p.stepDarts?.filterMap id
theorem hikedDarts_def (p : DayWalk G shuttle u v) :
    p.hikedDarts = p.stepDarts?.filterMap id := by rfl
/-- Number of trails hiked during the day. -/
def hikedCount (p : DayWalk G shuttle u v) : ℕ := p.hikedDarts.length
/-- A `DayWalk` has no trail backtracking if no `ShuttleStep.hike h₁` (`u → v`) is immediately
followed as the very next step by `ShuttleStep.hike h₂` (`v → u`). -/
def IsNoTrailBacktrack (p : DayWalk G shuttle u v) : Prop := p.stepDarts?.IsChain NoStepBacktrack
theorem isNoTrailBacktrack_def (p : DayWalk G shuttle u v) :
    p.IsNoTrailBacktrack = p.stepDarts?.IsChain NoStepBacktrack := by rfl
@[simp, grind =] theorem isNoTrailBacktrack_iff {p : DayWalk G shuttle u v} :
    p.IsNoTrailBacktrack ↔ p.stepDarts?.IsChain NoStepBacktrack := by rfl
@[simp] theorem shuttleStops_nil : (nil : DayWalk G shuttle u u).shuttleStops = 0 := by rfl
@[simp] theorem shuttleStops_cons (s : ShuttleStep G shuttle u v) (p : DayWalk G shuttle v z) :
    (cons s p).shuttleStops = s.stops + p.shuttleStops := by rfl
@[simp] theorem shuttleStops_copy {u' v' : V} (p : DayWalk G shuttle u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).shuttleStops = p.shuttleStops := by
  subst hu hv; rfl
@[simp] theorem shuttleStops_append (p : DayWalk G shuttle u v) (q : DayWalk G shuttle v z) :
    (p.append q).shuttleStops = p.shuttleStops + q.shuttleStops := by
  induction p with | nil => simp [append] | cons _ _ ih => simp [append, ih, Nat.add_assoc]
@[simp] theorem stepDarts?_nil : (nil : DayWalk G shuttle u u).stepDarts? = [] := by rfl
@[simp] theorem stepDarts?_cons (s : ShuttleStep G shuttle u v) (p : DayWalk G shuttle v z) :
    (cons s p).stepDarts? = s.hikedDart? :: p.stepDarts? := by rfl
@[simp] theorem stepDarts?_copy {u' v' : V} (p : DayWalk G shuttle u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).stepDarts? = p.stepDarts? := by subst hu hv; rfl
@[simp] theorem stepDarts?_append (p : DayWalk G shuttle u v) (q : DayWalk G shuttle v z) :
    (p.append q).stepDarts? = p.stepDarts? ++ q.stepDarts? := by
  induction p with | nil => rfl | cons _ _ ih => simp [append, ih]
@[simp] theorem hikedDarts_nil : (nil : DayWalk G shuttle u u).hikedDarts = [] := by rfl
@[simp] theorem hikedDarts_cons_hike (h : G.Adj u v) (p : DayWalk G shuttle v z) :
    (cons (.hike h) p).hikedDarts = ⟨(u, v), h⟩ :: p.hikedDarts := by rfl
@[simp] theorem hikedDarts_append (p : DayWalk G shuttle u v) (q : DayWalk G shuttle v z) :
    (p.append q).hikedDarts = p.hikedDarts ++ q.hikedDarts := by simp [hikedDarts]
@[simp] theorem hikedDarts_copy {u' v' : V} (p : DayWalk G shuttle u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).hikedDarts = p.hikedDarts := by subst hu hv; rfl
@[simp, grind =] theorem hikedCount_eq_length (p : DayWalk G shuttle u v) :
    p.hikedCount = p.hikedDarts.length := by rfl
theorem isNoTrailBacktrack_nil : (nil : DayWalk G shuttle u u).IsNoTrailBacktrack := by simp
theorem isNoTrailBacktrack_cons_hike_hike {y : V} (h₁ : G.Adj u v) (h₂ : G.Adj v z)
    (p : DayWalk G shuttle z y) :
    (cons (.hike h₁) (cons (.hike h₂) p)).IsNoTrailBacktrack ↔
      z ≠ u ∧ (cons (.hike h₂) p).IsNoTrailBacktrack := by simp [Dart.ext_iff]
theorem mem_stepDarts?_some_iff (p : DayWalk G shuttle u v) (d : G.Dart) :
    some d ∈ p.stepDarts? ↔ d ∈ p.hikedDarts := by simp [hikedDarts]
theorem stepDarts?_ne_nil_of_hikedDarts_ne_nil {p : DayWalk G shuttle u v}
    (hp : p.hikedDarts ≠ []) : p.stepDarts? ≠ [] := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil p.hikedDarts hp
  exact List.ne_nil_of_mem ((p.mem_stepDarts?_some_iff d).mpr hd)
end Operations
end DayWalk

/-- Bundled single-day plan recording start landmark, evening campsite landmark, and `DayWalk`. -/
structure DayPlan (G : SimpleGraph V) [Fintype V] (shuttle : Fin (Fintype.card V) ≃ V) where
  /-- Morning starting landmark of the day. -/
  start : V
  /-- Evening campsite landmark of the day. -/
  finish : V
  /-- Sequence of hike and shuttle steps executed during the day. -/
  walk : DayWalk G shuttle start finish

namespace DayPlan
variable {G : SimpleGraph V} [Fintype V] {shuttle : Fin (Fintype.card V) ≃ V}
/-- Shuttle stops used on a `DayPlan`. -/
def shuttleStops (d : DayPlan G shuttle) : ℕ := d.walk.shuttleStops
theorem shuttleStops_def (d : DayPlan G shuttle) : d.shuttleStops = d.walk.shuttleStops := by rfl
/-- Ordered list of darts hiked on a `DayPlan`. -/
def hikedDarts (d : DayPlan G shuttle) : List G.Dart := d.walk.hikedDarts
theorem hikedDarts_def (d : DayPlan G shuttle) : d.hikedDarts = d.walk.hikedDarts := by rfl
/-- Number of trails hiked on a `DayPlan`. -/
def hikedCount (d : DayPlan G shuttle) : ℕ := d.walk.hikedCount
theorem hikedCount_def (d : DayPlan G shuttle) : d.hikedCount = d.walk.hikedCount := by rfl
/-- No-immediate-backtracking predicate on a `DayPlan`. -/
def IsNoTrailBacktrack (d : DayPlan G shuttle) : Prop := d.walk.IsNoTrailBacktrack
theorem isNoTrailBacktrack_def (d : DayPlan G shuttle) :
    d.IsNoTrailBacktrack = d.walk.IsNoTrailBacktrack := by rfl
end DayPlan

/-- Composable multi-day chain of daily plans from `u` to `v`, enforcing continuous campsites. -/
inductive DayChain (G : SimpleGraph V) [Fintype V]
    (shuttle : Fin (Fintype.card V) ≃ V) : V → V → Type _
  /-- Zero-day chain staying at landmark `u`. -/
  | nil {u : V} : DayChain G shuttle u u
  /-- Prepend one day's walk `u → v` to a multi-day chain `v → z`. -/
  | cons {u v z : V} (day : DayWalk G shuttle u v) (rest : DayChain G shuttle v z) :
      DayChain G shuttle u z

namespace DayChain
variable {G : SimpleGraph V} [Fintype V] {shuttle : Fin (Fintype.card V) ≃ V}
/-- Ordered list of daily `DayPlan`s in a `DayChain`. -/
def daysList : ∀ {u v : V}, DayChain G shuttle u v → List (DayPlan G shuttle)
  | _, _, .nil => [] | _, _, .cons day rest => ⟨_, _, day⟩ :: rest.daysList
/-- Flatten a multi-day `DayChain` into the single full-trip `DayWalk` from `u` to `v`. -/
def flatten : ∀ {u v : V}, DayChain G shuttle u v → DayWalk G shuttle u v
  | _, _, .nil => .nil | _, _, .cons day rest => day.append rest.flatten
variable {u v z : V}
/-- Transport endpoints of a `DayChain` along landmark equalities. -/
def copy {u' v' : V} (c : DayChain G shuttle u v) (hu : u = u') (hv : v = v') :
    DayChain G shuttle u' v' := hu ▸ hv ▸ c
@[simp] theorem daysList_nil : (nil : DayChain G shuttle u u).daysList = [] := by rfl
@[simp] theorem daysList_cons (day : DayWalk G shuttle u v) (rest : DayChain G shuttle v z) :
    (cons day rest).daysList = ⟨u, v, day⟩ :: rest.daysList := by rfl
@[simp] theorem daysList_copy {u' v' : V} (c : DayChain G shuttle u v)
    (hu : u = u') (hv : v = v') : (c.copy hu hv).daysList = c.daysList := by subst hu hv; rfl
@[simp] theorem hikedDarts_flatten (c : DayChain G shuttle u v) :
    c.flatten.hikedDarts = (c.daysList.map DayPlan.hikedDarts).flatten := by
  induction c with | nil => rfl | cons _ _ ih => simp [flatten, DayPlan.hikedDarts, ih]
@[simp] theorem stepDarts?_flatten (c : DayChain G shuttle u v) :
    c.flatten.stepDarts? = (c.daysList.map fun d ↦ d.walk.stepDarts?).flatten := by
  induction c with | nil => rfl | cons _ _ ih => simp [flatten, ih]
end DayChain

/-- Multi-day backpacking itinerary in `G` with shuttle loop `shuttle`, bundling a start landmark,
a finish landmark, and a composable chain of daily plans between them. -/
structure ShuttleItinerary (G : SimpleGraph V) [Fintype V]
    (shuttle : Fin (Fintype.card V) ≃ V) where
  /-- Starting landmark of the backpacking trip. -/
  start : V
  /-- Ending landmark of the backpacking trip. -/
  finish : V
  /-- Composable sequence of daily plans from `start` to `finish`. -/
  days : DayChain G shuttle start finish

namespace ShuttleItinerary
variable {G : SimpleGraph V} [Fintype V] {shuttle : Fin (Fintype.card V) ≃ V}
/-- Ordered list of daily plans of an itinerary. -/
def daysList (x : ShuttleItinerary G shuttle) : List (DayPlan G shuttle) := x.days.daysList
theorem daysList_def (x : ShuttleItinerary G shuttle) : x.daysList = x.days.daysList := by rfl
/-- Flattened full-trip `DayWalk` from `x.start` to `x.finish`. -/
def flatten (x : ShuttleItinerary G shuttle) : DayWalk G shuttle x.start x.finish :=
  x.days.flatten
theorem flatten_def (x : ShuttleItinerary G shuttle) : x.flatten = x.days.flatten := by rfl
/-- Ordered list of all oriented darts hiked across the entire multi-day itinerary. -/
def allHikedDarts (x : ShuttleItinerary G shuttle) : List G.Dart := x.flatten.hikedDarts
theorem allHikedDarts_def (x : ShuttleItinerary G shuttle) :
    x.allHikedDarts = x.flatten.hikedDarts := by rfl
/-- Total number of trails hiked across all days of the itinerary. -/
def totalHikedTrails (x : ShuttleItinerary G shuttle) : ℕ := x.allHikedDarts.length
theorem totalHikedTrails_def (x : ShuttleItinerary G shuttle) :
    x.totalHikedTrails = x.allHikedDarts.length := by rfl
@[simp, grind =] theorem totalHikedTrails_eq_sum (itin : ShuttleItinerary G shuttle) :
    itin.totalHikedTrails = (itin.daysList.map fun d ↦ d.hikedDarts.length).sum := by
  simp [totalHikedTrails, allHikedDarts, flatten, daysList, List.length_flatten, List.map_map,
    Function.comp_def]
/-- Validity of a `ShuttleItinerary` for difficulty `w` and pass parameter `t`: `≤ 2 * t` daily
shuttle stops, `≥ 1` daily trail, no immediate backtracking, and decreasing daily difficulty. -/
def IsValid (itin : ShuttleItinerary G shuttle) (w : V → V → ℝ) (t : ℕ) : Prop :=
  (∀ d ∈ itin.daysList, d.shuttleStops ≤ 2 * t) ∧ (∀ d ∈ itin.daysList, 1 ≤ d.hikedDarts.length) ∧
  (∀ d ∈ itin.daysList, d.IsNoTrailBacktrack) ∧
  (∀ d ∈ itin.daysList, (d.hikedDarts.map fun x ↦ w x.fst x.snd).IsChain (· ≥ ·)) ∧
  itin.daysList.IsChain fun d₁ d₂ ↦
    ∀ x ∈ d₁.hikedDarts, ∀ y ∈ d₂.hikedDarts, w y.fst y.snd < w x.fst x.snd

theorem isValid_def (s : ShuttleItinerary G shuttle) (w : V → V → ℝ) (t : ℕ) :
    s.IsValid w t = ((∀ d ∈ s.daysList, d.shuttleStops ≤ 2 * t) ∧
      (∀ d ∈ s.daysList, 1 ≤ d.hikedDarts.length) ∧ (∀ d ∈ s.daysList, d.IsNoTrailBacktrack) ∧
      (∀ d ∈ s.daysList, (d.hikedDarts.map fun x ↦ w x.fst x.snd).IsChain (· ≥ ·)) ∧
      s.daysList.IsChain fun d₁ d₂ ↦
        ∀ x ∈ d₁.hikedDarts, ∀ y ∈ d₂.hikedDarts, w y.fst y.snd < w x.fst x.snd) := by rfl
@[simp, grind =] theorem isValid_iff {s : ShuttleItinerary G shuttle} {w : V → V → ℝ} {t : ℕ} :
    s.IsValid w t ↔ (∀ d ∈ s.daysList, d.shuttleStops ≤ 2 * t) ∧
      (∀ d ∈ s.daysList, 1 ≤ d.hikedDarts.length) ∧ (∀ d ∈ s.daysList, d.IsNoTrailBacktrack) ∧
      (∀ d ∈ s.daysList, (d.hikedDarts.map fun x ↦ w x.fst x.snd).IsChain (· ≥ ·)) ∧
      s.daysList.IsChain fun d₁ d₂ ↦
        ∀ x ∈ d₁.hikedDarts, ∀ y ∈ d₂.hikedDarts, w y.fst y.snd < w x.fst x.snd := by rfl

/-- Over the entire valid itinerary, all hiked trails appear in nonincreasing order of
difficulty. -/
theorem IsValid.isChain_allHikedDarts {itin : ShuttleItinerary G shuttle} {w : V → V → ℝ} {t : ℕ}
    (h : itin.IsValid w t) :
    (itin.allHikedDarts.map fun d ↦ w d.fst d.snd).IsChain (· ≥ ·) := by
  obtain ⟨-, hpos, -, hdayChain, hdays⟩ := h
  rw [allHikedDarts, flatten, DayChain.hikedDarts_flatten, ← daysList, List.map_flatten,
    List.map_map]
  have hne : [] ∉ itin.daysList.map (List.map (fun d ↦ w d.fst d.snd) ∘ DayPlan.hikedDarts) := by
    simp only [List.mem_map, Function.comp_apply, List.map_eq_nil_iff]
    rintro ⟨day, hmem, hnil⟩; have hlen := hpos day hmem; simp [hnil] at hlen
  rw [List.isChain_flatten hne]
  refine ⟨by simpa using hdayChain, (List.isChain_map _).mpr ?_⟩
  refine hdays.imp fun _ _ hlt x hx y hy ↦ ?_
  rcases List.mem_map.mp (List.mem_of_mem_getLast? hx) with ⟨d₁, hd₁, rfl⟩
  rcases List.mem_map.mp (List.mem_of_mem_head? hy) with ⟨d₂, hd₂, rfl⟩
  exact (hlt d₁ hd₁ d₂ hd₂).le

/-- Across the flattened full-trip step sequence of any valid itinerary for symmetric weights `w`,
no trail is ever immediately backtracked, even across overnight camp boundaries. -/
theorem IsValid.isNoTrailBacktrack_flatten {itin : ShuttleItinerary G shuttle} {w : V → V → ℝ}
    {t : ℕ} (h : itin.IsValid w t) (hw : ∀ x y, w x y = w y x) :
    itin.flatten.IsNoTrailBacktrack := by
  obtain ⟨-, hpos, hnb, -, hdays⟩ := h
  rw [DayWalk.isNoTrailBacktrack_iff, flatten, DayChain.stepDarts?_flatten, ← daysList]
  have hne : [] ∉ itin.daysList.map fun d ↦ d.walk.stepDarts? := by
    simp only [List.mem_map]; rintro ⟨day, hmem, hnil⟩
    have hlen : 1 ≤ day.walk.hikedDarts.length := hpos day hmem
    exact DayWalk.stepDarts?_ne_nil_of_hikedDarts_ne_nil
      (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero (by omega))) hnil
  rw [List.isChain_flatten hne]
  refine ⟨by simpa [DayPlan.IsNoTrailBacktrack] using hnb, (List.isChain_map _).mpr ?_⟩
  refine hdays.imp fun day₁ day₂ hlt x hx y hy d₁ d₂ hxd₁ hyd₂ heq ↦ ?_
  subst hxd₁ hyd₂ heq
  have hd₁ := (day₁.walk.mem_stepDarts?_some_iff d₁).mp (List.mem_of_mem_getLast? hx)
  have hd₂ := (day₂.walk.mem_stepDarts?_some_iff d₁.symm).mp (List.mem_of_mem_head? hy)
  have hstrict : w d₁.snd d₁.fst < w d₁.fst d₁.snd := hlt d₁ hd₁ d₁.symm hd₂
  rw [hw d₁.snd d₁.fst] at hstrict; exact lt_irrefl _ hstrict

end ShuttleItinerary
end ShuttleDefs

/-! ### 3. Proof of Another Hiker Puzzle -/

section ShuttleProof
private def shuttleFwdIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
private def shuttleBwdIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
private lemma shuttleBwdIdx_shuttleFwdIdx {n : ℕ} (i : Fin n) :
    shuttleBwdIdx (shuttleFwdIdx i) = i := by
  ext; simp only [shuttleFwdIdx, shuttleBwdIdx]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · rw [show i.val + 1 = n by omega, Nat.mod_self, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
private lemma shuttleFwdIdx_shuttleBwdIdx {n : ℕ} (i : Fin n) :
    shuttleFwdIdx (shuttleBwdIdx i) = i := by
  ext; simp only [shuttleFwdIdx, shuttleBwdIdx]
  by_cases h : i.val = 0
  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < n), show i.val - 1 + 1 = i.val by omega,
      Nat.mod_eq_of_lt i.isLt]
private def shuttleFwdPerm {n : ℕ} : Equiv.Perm (Fin n) :=
  ⟨shuttleFwdIdx, shuttleBwdIdx, shuttleBwdIdx_shuttleFwdIdx, shuttleFwdIdx_shuttleBwdIdx⟩

section ShiftHelpers
variable {V : Type*} [Fintype V] (shuttle : Fin (Fintype.card V) ≃ V)
private def landmarkShift : Equiv.Perm V := shuttle.symm.trans (shuttleFwdPerm.trans shuttle)
private lemma shuttle_fwd_target_eq (x : V) :
    shuttle ⟨((shuttle.symm x).val + 1) % Fintype.card V,
      Nat.mod_lt _ (Nat.zero_lt_of_lt (shuttle.symm x).isLt)⟩ = landmarkShift shuttle x := rfl
private lemma shuttle_bwd_target_eq (x : V) :
    shuttle ⟨((shuttle.symm x).val + Fintype.card V - 1) % Fintype.card V,
      Nat.mod_lt _ (Nat.zero_lt_of_lt (shuttle.symm x).isLt)⟩ =
      (landmarkShift shuttle).symm x := rfl
end ShiftHelpers

section StepHelpers
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (shuttle : Fin (Fintype.card V) ≃ V)
private def fwdOne (x : V) : DayWalk G shuttle x (landmarkShift shuttle x) :=
  (DayWalk.cons (.shuttleFwd (shuttle.symm x)) .nil).copy (shuttle.apply_symm_apply x)
    (shuttle_fwd_target_eq shuttle x)
private def bwdOne (x : V) : DayWalk G shuttle x ((landmarkShift shuttle).symm x) :=
  (DayWalk.cons (.shuttleBwd (shuttle.symm x)) .nil).copy (shuttle.apply_symm_apply x)
    (shuttle_bwd_target_eq shuttle x)
@[simp] private lemma stops_fwdOne (x : V) : (fwdOne G shuttle x).shuttleStops = 1 := by
  rw [fwdOne, DayWalk.shuttleStops_copy]; rfl
@[simp] private lemma stepDarts?_fwdOne (x : V) : (fwdOne G shuttle x).stepDarts? = [none] := by
  rw [fwdOne, DayWalk.stepDarts?_copy]; rfl
@[simp] private lemma hikedDarts_fwdOne (x : V) : (fwdOne G shuttle x).hikedDarts = [] := by
  rw [fwdOne, DayWalk.hikedDarts_copy]; rfl
@[simp] private lemma stops_bwdOne (x : V) : (bwdOne G shuttle x).shuttleStops = 1 := by
  rw [bwdOne, DayWalk.shuttleStops_copy]; rfl
@[simp] private lemma stepDarts?_bwdOne (x : V) : (bwdOne G shuttle x).stepDarts? = [none] := by
  rw [bwdOne, DayWalk.stepDarts?_copy]; rfl
@[simp] private lemma hikedDarts_bwdOne (x : V) : (bwdOne G shuttle x).hikedDarts = [] := by
  rw [bwdOne, DayWalk.hikedDarts_copy]; rfl

private structure EdgePassResult (pos : V ≃ V) (B : List (Sym2 V)) where
  endPos : V ≃ V
  walk : ∀ h : V, DayWalk G shuttle (pos h) (endPos h)
  stops_zero : ∀ h : V, (walk h).shuttleStops = 0
  noBacktrack : ∀ h : V, (walk h).IsNoTrailBacktrack
  edges_mem : ∀ (h : V), ∀ d ∈ (walk h).hikedDarts, d.edge ∈ B
  idle_eq : ∀ h : V, (walk h).hikedDarts = [] → endPos h = pos h
  sum_hiked : ∑ h : V, (walk h).hikedDarts.length = 2 * B.length
private noncomputable def buildEdgePass : ∀ (pos : V ≃ V) (B : List (Sym2 V)),
    (∀ e ∈ B, e ∈ G.edgeSet) → B.Nodup → EdgePassResult G shuttle pos B
  | pos, [], _, _ => ⟨pos, fun _ ↦ .nil, fun _ ↦ rfl, fun _ ↦ DayWalk.isNoTrailBacktrack_nil,
      by simp, fun _ _ ↦ rfl, by simp⟩
  | pos, e :: B', hsub, hnodup => by
    classical
    obtain ⟨he_not_mem, hnodup'⟩ := List.nodup_cons.mp hnodup
    let u := e.out.1; let v := e.out.2; have huv_eq : s(u, v) = e := Sym2.mk_fst_out_snd_out e
    have hadj : G.Adj u v := by
      rw [← SimpleGraph.mem_edgeSet, huv_eq]; exact hsub e List.mem_cons_self
    have huv_ne : u ≠ v := hadj.ne; let pos₁ : V ≃ V := pos.trans (Equiv.swap u v)
    let step₀ : ∀ h : V, DayWalk G shuttle (pos h) (pos₁ h) := fun h ↦
      if hu : pos h = u then
        (DayWalk.cons (.hike hadj) .nil).copy hu.symm (by simp [pos₁, hu, Equiv.swap_apply_left])
      else if hv : pos h = v then (DayWalk.cons (.hike hadj.symm) .nil).copy hv.symm
        (by simp [pos₁, hv, Equiv.swap_apply_right])
      else DayWalk.nil.copy rfl (by simp [pos₁, Equiv.swap_apply_of_ne_of_ne hu hv])
    let rest := buildEdgePass pos₁ B' (fun e' he' ↦ hsub e' (List.mem_cons_of_mem e he')) hnodup'
    have hstep₀_edge : ∀ (h : V), ∀ d ∈ (step₀ h).hikedDarts, d.edge = e := fun h d hd ↦ by
      dsimp only [step₀] at hd; split_ifs at hd with hu hv
      · simp only [DayWalk.hikedDarts_copy, DayWalk.hikedDarts_cons_hike, DayWalk.hikedDarts_nil,
          List.mem_singleton] at hd; subst hd; exact huv_eq
      · simp only [DayWalk.hikedDarts_copy, DayWalk.hikedDarts_cons_hike, DayWalk.hikedDarts_nil,
          List.mem_singleton] at hd; subst hd; rw [Dart.edge_mk, Sym2.eq_swap, huv_eq]
      · simp at hd
    have hstep₀_nb : ∀ h : V, (step₀ h).IsNoTrailBacktrack := fun h ↦ by
      dsimp only [step₀]; split_ifs <;> simp
    have hstep₀_sum : ∑ h : V, (step₀ h).hikedDarts.length = 2 := by
      simpa using sum_add_two_of_bijective pos huv_ne (fun _ ↦ 0)
        (fun h ↦ (step₀ h).hikedDarts.length) (fun h hu ↦ by simp [step₀, hu])
        (fun h hv ↦ by simp [step₀, hv, huv_ne.symm]) (fun h hnu hnv ↦ by simp [step₀, hnu, hnv])
    refine ⟨rest.endPos, fun h ↦ (step₀ h).append (rest.walk h), fun h ↦ ?_, fun h ↦ ?_,
      fun h d hd ↦ ?_, fun h hidle ↦ ?_, ?_⟩
    · have h₀ : (step₀ h).shuttleStops = 0 := by dsimp only [step₀]; split_ifs <;> simp
      simp [h₀, rest.stops_zero h]
    · rw [DayWalk.isNoTrailBacktrack_iff, DayWalk.stepDarts?_append]
      refine (hstep₀_nb h).append (rest.noBacktrack h) fun x hx y hy d₁ d₂ hxd₁ hyd₂ heq ↦ ?_
      subst hxd₁ hyd₂
      have hd₁ := ((step₀ h).mem_stepDarts?_some_iff d₁).mp (List.mem_of_mem_getLast? hx)
      have hd₂ := ((rest.walk h).mem_stepDarts?_some_iff d₂).mp (List.mem_of_mem_head? hy)
      have he₂ := rest.edges_mem h d₂ hd₂
      rw [heq, Dart.edge_symm, hstep₀_edge h d₁ hd₁] at he₂; exact he_not_mem he₂
    · rw [DayWalk.hikedDarts_append, List.mem_append] at hd
      exact hd.elim (fun hd ↦ List.mem_cons.mpr (.inl (hstep₀_edge h d hd)))
        (fun hd ↦ List.mem_cons_of_mem e (rest.edges_mem h d hd))
    · rw [DayWalk.hikedDarts_append, List.append_eq_nil_iff] at hidle
      have hpos₁ : pos₁ h = pos h := by
        have h₀_nil := hidle.1; dsimp only [step₀] at h₀_nil
        split_ifs at h₀_nil with hu hv
        · simp at h₀_nil
        · simp at h₀_nil
        · simp [pos₁, Equiv.swap_apply_of_ne_of_ne hu hv]
      rw [rest.idle_eq h hidle.2, hpos₁]
    · simp_rw [DayWalk.hikedDarts_append, List.length_append, Finset.sum_add_distrib,
        hstep₀_sum, rest.sum_hiked, List.length_cons]; omega
private structure RoundsResult (pos : V ≃ V) (B : List (Sym2 V)) (k : ℕ) where
  endPos : V ≃ V
  walk : ∀ h : V, DayWalk G shuttle (pos h) (endPos h)
  stops_eq : ∀ h : V, (walk h).shuttleStops = k
  noBacktrack : ∀ h : V, (walk h).IsNoTrailBacktrack
  edges_mem : ∀ (h : V), ∀ d ∈ (walk h).hikedDarts, d.edge ∈ B
  idle_eq : ∀ h : V, (walk h).hikedDarts = [] → endPos h = ((landmarkShift shuttle) ^ k) (pos h)
  sum_hiked : ∑ h : V, (walk h).hikedDarts.length = 2 * B.length * k
private noncomputable def buildRounds (pos : V ≃ V) (B : List (Sym2 V))
    (hsub : ∀ e ∈ B, e ∈ G.edgeSet) (hnodup : B.Nodup) : ∀ k : ℕ, RoundsResult G shuttle pos B k
  | 0 => ⟨pos, fun _ ↦ .nil, fun _ ↦ rfl, fun _ ↦ DayWalk.isNoTrailBacktrack_nil, by simp,
      fun _ _ ↦ rfl, by simp⟩
  | k + 1 =>
    let prev := buildRounds pos B hsub hnodup k
    let pass := buildEdgePass G shuttle (prev.endPos.trans (landmarkShift shuttle)) B hsub hnodup
    let roundWalk : ∀ h : V, DayWalk G shuttle (prev.endPos h) (pass.endPos h) := fun h ↦
      ((fwdOne G shuttle (prev.endPos h)).copy rfl
        (Equiv.trans_apply prev.endPos (landmarkShift shuttle) h).symm).append (pass.walk h)
    have hround_head : ∀ h : V, (roundWalk h).stepDarts?.head? = some none := fun h ↦ by
      simp only [roundWalk, DayWalk.stepDarts?_append, DayWalk.stepDarts?_copy,
        stepDarts?_fwdOne, List.singleton_append, List.head?_cons]
    have hround_nb : ∀ h : V, (roundWalk h).IsNoTrailBacktrack := fun h ↦ by
      rw [DayWalk.isNoTrailBacktrack_iff]; simp only [roundWalk, DayWalk.stepDarts?_append,
        DayWalk.stepDarts?_copy, stepDarts?_fwdOne, List.singleton_append]
      exact List.IsChain.cons (pass.noBacktrack h) fun _ _ ↦ DayWalk.noStepBacktrack_none_left _
    ⟨pass.endPos, fun h ↦ (prev.walk h).append (roundWalk h),
      fun h ↦ by simp only [roundWalk, DayWalk.shuttleStops_append, DayWalk.shuttleStops_copy,
        stops_fwdOne, prev.stops_eq h, pass.stops_zero h],
      fun h ↦ by
        rw [DayWalk.isNoTrailBacktrack_iff, DayWalk.stepDarts?_append]
        refine (prev.noBacktrack h).append (hround_nb h) fun x _ y hy ↦ ?_
        rw [hround_head h, Option.mem_some_iff] at hy; subst hy
        exact DayWalk.noStepBacktrack_none_right x,
      fun h d hd ↦ by
        simp only [DayWalk.hikedDarts_append, roundWalk, DayWalk.hikedDarts_copy,
          hikedDarts_fwdOne, List.nil_append, List.mem_append] at hd
        exact hd.elim (prev.edges_mem h d) (pass.edges_mem h d),
      fun h hidle ↦ by
        simp only [DayWalk.hikedDarts_append, roundWalk, DayWalk.hikedDarts_copy,
          hikedDarts_fwdOne, List.nil_append, List.append_eq_nil_iff] at hidle
        rw [pass.idle_eq h hidle.2]; change landmarkShift shuttle (prev.endPos h) = _
        rw [prev.idle_eq h hidle.1, pow_succ', Equiv.Perm.mul_apply],
      by
        have h_eq : ∀ h : V, ((prev.walk h).append (roundWalk h)).hikedDarts.length =
            (prev.walk h).hikedDarts.length + (pass.walk h).hikedDarts.length := fun h ↦ by
          simp only [roundWalk, DayWalk.hikedDarts_append, DayWalk.hikedDarts_copy,
            hikedDarts_fwdOne, List.nil_append, List.length_append]
        simp_rw [h_eq, Finset.sum_add_distrib, prev.sum_hiked, pass.sum_hiked, Nat.mul_succ]⟩
private def buildBwdSteps :
    ∀ (k : ℕ) (x : V), DayWalk G shuttle x (((landmarkShift shuttle)⁻¹ ^ k) x)
  | 0, _ => .nil
  | k + 1, x => (bwdOne G shuttle x).append
      ((buildBwdSteps k ((landmarkShift shuttle).symm x)).copy rfl
        (by rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]))
private lemma shuttleStops_buildBwdSteps (k : ℕ) (x : V) :
    (buildBwdSteps G shuttle k x).shuttleStops = k := by
  induction k generalizing x with | zero => rfl | succ k ih =>
    rw [buildBwdSteps, DayWalk.shuttleStops_append, stops_bwdOne, DayWalk.shuttleStops_copy, ih,
      Nat.add_comm]
private lemma hikedDarts_buildBwdSteps (k : ℕ) (x : V) :
    (buildBwdSteps G shuttle k x).hikedDarts = [] := by
  induction k generalizing x with | zero => rfl | succ k ih =>
    rw [buildBwdSteps, DayWalk.hikedDarts_append, hikedDarts_bwdOne, DayWalk.hikedDarts_copy, ih,
      List.nil_append]
private lemma stepDarts?_buildBwdSteps_eq_none (k : ℕ) (x : V) :
    ∀ y ∈ (buildBwdSteps G shuttle k x).stepDarts?, y = none := by
  induction k generalizing x with | zero => intro _ hy; cases hy | succ k ih =>
    intro y hy; rw [buildBwdSteps, DayWalk.stepDarts?_append, stepDarts?_bwdOne,
      DayWalk.stepDarts?_copy, List.singleton_append, List.mem_cons] at hy
    exact hy.elim id (ih _ y)
private lemma isNoTrailBacktrack_buildBwdSteps (k : ℕ) (x : V) :
    (buildBwdSteps G shuttle k x).IsNoTrailBacktrack := by
  rw [DayWalk.isNoTrailBacktrack_iff]
  refine List.isChain_iff_forall_rel_of_append_cons_cons.mpr fun a b _ _ heq ↦ ?_
  rw [stepDarts?_buildBwdSteps_eq_none G shuttle k x a (by simp [heq])]
  exact DayWalk.noStepBacktrack_none_left b
end StepHelpers

section MultiDayHelpers
private structure MultiDayResult {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (shuttle : Fin (Fintype.card V) ≃ V) (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (t : ℕ) (pos : V ≃ V) (levels : List ℝ) where
  endPos : V ≃ V
  chain : ∀ h : V, DayChain G shuttle (pos h) (endPos h)
  valid : ∀ h : V, ({ start := pos h, finish := endPos h, days := chain h } :
      ShuttleItinerary G shuttle).IsValid w t
  weights_mem : ∀ (h : V), ∀ day ∈ (chain h).daysList, ∀ d ∈ day.hikedDarts,
    w d.fst d.snd ∈ levels
  sum_trails : ∑ h : V, (chain h).flatten.hikedDarts.length =
    (levels.map fun r ↦ 2 * (G.edgeFinset.filter fun e ↦ symEdgeWeight hw e = r).card * t).sum

private noncomputable def buildMultiDay {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (shuttle : Fin (Fintype.card V) ≃ V) (w : V → V → ℝ)
    (hw : ∀ x y, w x y = w y x) (t : ℕ) :
    ∀ (pos : V ≃ V) (levels : List ℝ), levels.Pairwise (· > ·) →
      MultiDayResult G shuttle w hw t pos levels
  | pos, [], _ => ⟨pos, fun _ ↦ .nil, fun _ ↦ by simp [ShuttleItinerary.daysList], by simp,
      by simp [DayChain.flatten]⟩
  | pos, w₀ :: restLevels, hpw => by
    classical
    obtain ⟨hw₀_gt, hpw_rest⟩ := List.pairwise_cons.mp hpw
    let bucketFin : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ symEdgeWeight hw e = w₀
    let B : List (Sym2 V) := bucketFin.toList
    have hB_sub : ∀ e ∈ B, e ∈ G.edgeSet := fun e he ↦
      G.mem_edgeFinset.mp (Finset.mem_of_mem_filter e (Finset.mem_toList.mp he))
    have hB_wt : ∀ e ∈ B, symEdgeWeight hw e = w₀ := fun e he ↦
      (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2
    let rds := buildRounds G shuttle pos B hB_sub bucketFin.nodup_toList t
    let pos₁ : V ≃ V := rds.endPos.trans ((landmarkShift shuttle)⁻¹ ^ t)
    let dayWalk : ∀ h : V, DayWalk G shuttle (pos h) (pos₁ h) := fun h ↦
      (rds.walk h).append ((buildBwdSteps G shuttle t (rds.endPos h)).copy rfl
        (Equiv.trans_apply rds.endPos ((landmarkShift shuttle)⁻¹ ^ t) h).symm)
    have hday_stops : ∀ h : V, (dayWalk h).shuttleStops ≤ 2 * t := fun h ↦ by
      simp only [dayWalk, DayWalk.shuttleStops_append, DayWalk.shuttleStops_copy, rds.stops_eq h,
        shuttleStops_buildBwdSteps]; omega
    have hday_darts : ∀ h : V, (dayWalk h).hikedDarts = (rds.walk h).hikedDarts := fun h ↦ by
      simp [dayWalk, hikedDarts_buildBwdSteps]
    have hday_wt : ∀ (h : V), ∀ d ∈ (dayWalk h).hikedDarts, w d.fst d.snd = w₀ := fun h d hd ↦ by
      rw [hday_darts h] at hd; rw [← symEdgeWeight_dart_edge hw d]
      exact hB_wt d.edge (rds.edges_mem h d hd)
    have hday_chain : ∀ h : V,
        ((dayWalk h).hikedDarts.map fun d ↦ w d.fst d.snd).IsChain (· ≥ ·) := fun h ↦ by
      refine List.isChain_iff_forall_rel_of_append_cons_cons.mpr fun a b _ _ heq ↦ ?_
      rcases List.mem_map.mp (by rw [heq]; simp : a ∈ _) with ⟨d₁, hd₁, rfl⟩
      rcases List.mem_map.mp (by rw [heq]; simp : b ∈ _) with ⟨d₂, hd₂, rfl⟩
      rw [hday_wt h d₁ hd₁, hday_wt h d₂ hd₂]
    have hday_nb : ∀ h : V, (dayWalk h).IsNoTrailBacktrack := fun h ↦ by
      simp only [dayWalk, DayWalk.isNoTrailBacktrack_iff, DayWalk.stepDarts?_append,
        DayWalk.stepDarts?_copy]
      refine (rds.noBacktrack h).append (isNoTrailBacktrack_buildBwdSteps G shuttle t _)
        fun x _ y hy ↦ ?_
      rw [stepDarts?_buildBwdSteps_eq_none G shuttle t _ y (List.mem_of_mem_head? hy)]
      exact DayWalk.noStepBacktrack_none_right x
    have hday_idle : ∀ h : V, (dayWalk h).hikedDarts = [] → pos₁ h = pos h := fun h hidle ↦ by
      rw [hday_darts h] at hidle; change ((landmarkShift shuttle)⁻¹ ^ t) (rds.endPos h) = pos h
      rw [rds.idle_eq h hidle, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel,
        Equiv.Perm.one_apply]
    let tailRes := buildMultiDay G shuttle w hw t pos₁ restLevels hpw_rest
    let fullChain : ∀ h : V, DayChain G shuttle (pos h) (tailRes.endPos h) := fun h ↦
      if hidle : (dayWalk h).hikedDarts = [] then (tailRes.chain h).copy (hday_idle h hidle) rfl
      else .cons (dayWalk h) (tailRes.chain h)
    refine ⟨tailRes.endPos, fullChain, fun h ↦ ?_, fun h day hday d hd ↦ ?_, ?_⟩
    · obtain ⟨ht_stops, ht_pos, ht_nb, ht_dch, ht_ch⟩ := tailRes.valid h
      dsimp only [ShuttleItinerary.daysList] at ht_stops ht_pos ht_nb ht_dch ht_ch
      rw [ShuttleItinerary.isValid_iff]; dsimp only [ShuttleItinerary.daysList, fullChain]
      split_ifs with hidle
      · simp only [DayChain.daysList_copy]; exact ⟨ht_stops, ht_pos, ht_nb, ht_dch, ht_ch⟩
      · simp only [DayChain.daysList_cons, List.mem_cons, forall_eq_or_imp]
        refine ⟨⟨hday_stops h, ht_stops⟩,
          ⟨Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hidle).ne', ht_pos⟩,
          ⟨hday_nb h, ht_nb⟩, ⟨hday_chain h, ht_dch⟩,
          List.IsChain.cons ht_ch fun nextDay hhead d₁ hd₁ d₂ hd₂ ↦ ?_⟩
        rw [hday_wt h d₁ hd₁]
        exact hw₀_gt _ (tailRes.weights_mem h nextDay (List.mem_of_mem_head? hhead) d₂ hd₂)
    · dsimp only [fullChain] at hday; split_ifs at hday with hidle
      · rw [DayChain.daysList_copy] at hday
        exact List.mem_cons_of_mem w₀ (tailRes.weights_mem h day hday d hd)
      · simp only [DayChain.daysList_cons, List.mem_cons] at hday; rcases hday with rfl | hday
        · exact List.mem_cons.mpr (.inl (hday_wt h d hd))
        · exact List.mem_cons_of_mem w₀ (tailRes.weights_mem h day hday d hd)
    · have h_len : ∀ h : V, (fullChain h).flatten.hikedDarts.length =
          (rds.walk h).hikedDarts.length + (tailRes.chain h).flatten.hikedDarts.length :=
        fun h ↦ by
          dsimp only [fullChain]; split_ifs with hidle
          · have hidle' : (rds.walk h).hikedDarts = [] := by rwa [← hday_darts h]
            simp [hidle']
          · simp [DayChain.flatten, hday_darts h]
      simp_rw [h_len, Finset.sum_add_distrib, rds.sum_hiked, tailRes.sum_trails,
        List.map_cons, List.sum_cons]
      have hB_len : B.length = (G.edgeFinset.filter fun e ↦ symEdgeWeight hw e = w₀).card := by
        simp [B, bucketFin]
      rw [hB_len]
end MultiDayHelpers

/-- Division-free form of Another Hiker Puzzle: for every nonempty finite simple graph `G` with
symmetric difficulty ratings `w`, cyclic landmark shuttle `shuttle`, and pass parameter `t`, there
exists a valid backpacking itinerary hiking at least `2mt / n` trails. -/
theorem exists_valid_shuttleItinerary_trails_ge {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (shuttle : Fin (Fintype.card V) ≃ V) (t : ℕ) :
    ∃ itin : ShuttleItinerary G shuttle,
      itin.IsValid w t ∧ 2 * G.edgeFinset.card * t ≤ Fintype.card V * itin.totalHikedTrails := by
  classical
  let wtSet : Finset ℝ := G.edgeFinset.image (symEdgeWeight hw)
  let levels : List ℝ := (wtSet.sort (· ≤ ·)).reverse
  have hsorted_lt : (wtSet.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((wtSet.pairwise_sort (· ≤ ·)).and (wtSet.sort_nodup (· ≤ ·))).imp fun h ↦
      lt_of_le_of_ne h.1 h.2
  let res := buildMultiDay G shuttle w hw t (Equiv.refl V) levels
    (List.pairwise_reverse.mpr hsorted_lt)
  let g : ℝ → ℕ := fun r ↦ 2 * (G.edgeFinset.filter fun e ↦ symEdgeWeight hw e = r).card * t
  have hsum_levels : (levels.map g).sum = 2 * G.edgeFinset.card * t := by
    have hrev : (levels.map g).sum = ((wtSet.sort (· ≤ ·)).map g).sum := by
      dsimp only [levels]; rw [List.map_reverse, List.sum_reverse]
    have hcoe : ((wtSet.sort (· ≤ ·)).map g).sum = ∑ r ∈ wtSet, g r := by
      change (Multiset.map g ↑(wtSet.sort (· ≤ ·))).sum = (Multiset.map g wtSet.val).sum
      rw [Finset.sort_eq]
    rw [hrev, hcoe]
    have hfib := (Finset.card_eq_sum_card_image (symEdgeWeight hw) G.edgeFinset).symm
    calc ∑ r ∈ wtSet, 2 * (G.edgeFinset.filter fun e ↦ symEdgeWeight hw e = r).card * t
        = 2 * (∑ r ∈ wtSet, (G.edgeFinset.filter fun e ↦ symEdgeWeight hw e = r).card) * t := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * G.edgeFinset.card * t := by rw [hfib]
  have htotal : ∑ h : V, ({ start := h, finish := res.endPos h, days := res.chain h } :
      ShuttleItinerary G shuttle).totalHikedTrails = 2 * G.edgeFinset.card * t := by
    simpa [ShuttleItinerary.totalHikedTrails, ShuttleItinerary.allHikedDarts,
      ShuttleItinerary.flatten, g, hsum_levels] using res.sum_trails
  obtain ⟨h₀, hh₀⟩ := exists_card_mul_ge_of_le_sum
    (fun h ↦ ({ start := h, finish := res.endPos h, days := res.chain h } :
      ShuttleItinerary G shuttle).totalHikedTrails) (le_of_eq htotal.symm)
  exact ⟨{ start := h₀, finish := res.endPos h₀, days := res.chain h₀ }, res.valid h₀, hh₀⟩

/-- Ratio form of Another Hiker Puzzle: for every nonempty finite simple graph `G` with symmetric
difficulty ratings `w`, cyclic landmark shuttle `shuttle`, and pass parameter `t`, there exists a
valid backpacking itinerary hiking at least `2mt / n` trails. -/
theorem exists_valid_shuttleItinerary_trails_ge_div {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (shuttle : Fin (Fintype.card V) ≃ V) (t : ℕ) :
    ∃ itin : ShuttleItinerary G shuttle, itin.IsValid w t ∧
      ((2 : ℝ) * G.edgeFinset.card * t) / (Fintype.card V : ℝ) ≤ (itin.totalHikedTrails : ℝ) := by
  obtain ⟨itin, hvalid, htrails⟩ := exists_valid_shuttleItinerary_trails_ge G w hw shuttle t
  exact ⟨itin, hvalid,
    (div_le_iff₀' (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by exact_mod_cast htrails)⟩
end ShuttleProof

/-! ### 3. Concrete Non-Vacuity Witness on `Fin 4` -/

section Fin4Witness
private lemma card_edgeFinset_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide

/-- Concrete non-vacuity witness for Another Hiker Puzzle on `⊤ : SimpleGraph (Fin 4)` (`m = 6`,
`n = 4`) at pass parameter `t = 2`: there exists a valid multi-day shuttle itinerary hiking at
least `6` trails. -/
theorem fin4_exists_valid_shuttleItinerary_trails_ge_six :
    ∃ itin : ShuttleItinerary (⊤ : SimpleGraph (Fin 4)) (finCongr (Fintype.card_fin 4)),
      itin.IsValid fin4HikerWeight 2 ∧ 6 ≤ itin.totalHikedTrails := by
  obtain ⟨itin, hvalid, htrails⟩ :=
    exists_valid_shuttleItinerary_trails_ge (⊤ : SimpleGraph (Fin 4))
      fin4HikerWeight fin4HikerWeight_symm (finCongr (Fintype.card_fin 4)) 2
  rw [card_edgeFinset_top_fin4] at htrails
  have htrails' : 2 * 6 * 2 ≤ 4 * itin.totalHikedTrails := by
    simpa only [Fintype.card_fin] using htrails
  exact ⟨itin, hvalid, by omega⟩
end Fin4Witness

end Papers.arxiv_2305_18647
