module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.CellProbe.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Approximate Distance Oracles with Sub-2 Stretch

This module defines the data-structure model, asymptotic lower-bound predicate, Set Intersection
problem and hypothesis, approximate distance oracles, distinguisher oracles, and truncated BFS /
partial eccentricity graph invariants from Tsvi Kopelowitz, Ariel Korin, and Liam Roditty,
*On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch* (`arXiv:2310.12239`).

## Main definitions

- `Papers.arxiv_2310_12239.StaticCellProbeDS`: static cell-probe data structure built on
  `Cslib.CellProbe.Mem` and `Cslib.CellProbe.ProbeTree` with space `S`, word size `w`, and
  worst-case query depth `T`.
- `Papers.arxiv_2310_12239.SetIntersectionInstance`, `SolvesSetIntersection`,
  `SetIntersectionFamily`, `SetIntersectionHypothesis`: Problem 1.1 and Hypothesis 1.2
  (`main.tex:196-203`).
- `Papers.arxiv_2310_12239.HasStretch`, `IsDistinguisher`, `ApproxDistanceOracleFamily`,
  `DistinguisherOracleFamily`: $(\alpha, \beta)$-stretch ADOs (`main.tex:172-173`) and
  $(a, b)$-distinguisher oracles (Problem 1.3, `main.tex:215-217`).
- `Papers.arxiv_2310_12239.layer`, `puncturedBall`, `bfsPrefix`, `bfsPrefixReal`,
  `partialEccENat`, `partialEcc`, `partialEccReal`, `partialRad`, `partialRadReal`: Section 2
  preliminaries (`main.tex:379-401`).

## Main results

- `Papers.arxiv_2310_12239.isDistinguisher_of_hasStretch_two_sub`: a $(2, 1 - k)$-stretch ADO
  acts as a $(k, k + 2)$-distinguisher oracle (`main.tex:302, 631`).
- `Papers.arxiv_2310_12239.puncturedBall_eq_biUnion_layer`:
  $T_G(v, r) = \bigcup_{i=1}^r L_G(v, i)$ (`main.tex:395`).
- `Papers.arxiv_2310_12239.card_bfsPrefix`, `partialEcc_card_sub_one`,
  `partialRad_card_sub_one`: basic cardinality and boundary identities (`main.tex:397-400`).
-/

public section

namespace Papers.arxiv_2310_12239

open SimpleGraph Finset Cslib.CellProbe

/-! ### Static cell-probe data structures -/

/-- A static cell-probe data structure for input instances `I`, queries `Q`, and answers `A`,
occupying `S` memory cells of `w`-bit words (`Cslib.CellProbe.Mem S w`) and answering every query
in at most `T` adaptive cell probes via a uniform `Cslib.CellProbe.ProbeTree`. -/
structure StaticCellProbeDS (I Q : Type*) (A : Type) (S w T : ℕ) where
  /-- Preprocessing maps an input instance to an `S`-cell, `w`-bit memory image. -/
  preprocess : I → Mem S w
  /-- Uniform adaptive cell-probe query tree independent of the preprocessed instance. -/
  query : Q → ProbeTree S w A
  /-- Worst-case probe depth bound per query. -/
  depth_le : ∀ q, (query q).depth ≤ T

namespace StaticCellProbeDS

variable {I I' Q Q' : Type*} {A B : Type} {S w T : ℕ}

/-- Answer returned by `ds` on instance `x` and query `q`. -/
def eval (ds : StaticCellProbeDS I Q A S w T) (x : I) (q : Q) : A :=
  (ds.query q).eval (ds.preprocess x)

theorem eval_eq (ds : StaticCellProbeDS I Q A S w T) (x : I) (q : Q) :
    ds.eval x q = (ds.query q).eval (ds.preprocess x) := by
  rfl

/-- Pathwise probe count never exceeds the worst-case bound `T`. -/
theorem probes_le (ds : StaticCellProbeDS I Q A S w T) (x : I) (q : Q) :
    (ds.query q).probes (ds.preprocess x) ≤ T :=
  (ProbeTree.probes_le_depth _ _).trans (ds.depth_le q)

/-- Reduce a data structure along input, query, and output translations at zero extra space or
probe cost. -/
def reduce (ds : StaticCellProbeDS I Q A S w T) (encI : I' → I) (encQ : Q' → Q) (dec : A → B) :
    StaticCellProbeDS I' Q' B S w T where
  preprocess x := ds.preprocess (encI x)
  query q := dec <$> ds.query (encQ q)
  depth_le q := by
    rw [ProbeTree.depth_map]
    exact ds.depth_le (encQ q)

@[simp]
theorem eval_reduce (ds : StaticCellProbeDS I Q A S w T) (encI : I' → I) (encQ : Q' → Q)
    (dec : A → B) (x : I') (q : Q') :
    (ds.reduce encI encQ dec).eval x q = dec (ds.eval (encI x) (encQ q)) := by
  simp [reduce, eval, ProbeTree.eval]

end StaticCellProbeDS

/-! ### Asymptotic $\tilde{\Omega}(N^2)$ lower-bound predicate -/

/-- A space function `f : ℕ → ℕ` satisfies `f(N) = \tilde{\Omega}(N^2)`, i.e., there exist
constants `C > 0`, `d : ℕ`, and `N₀ : ℕ` such that `C * N^2 ≤ f(N) * (log₂ N + 1)^d` for all
`N ≥ N₀`. -/
def IsPolylogOmegaSq (f : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    C * (N : ℝ) ^ 2 ≤ (f N : ℝ) * (Real.logb 2 N + 1) ^ d

theorem isPolylogOmegaSq_iff (f : ℕ → ℕ) :
    IsPolylogOmegaSq f ↔
      ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        C * (N : ℝ) ^ 2 ≤ (f N : ℝ) * (Real.logb 2 N + 1) ^ d :=
  Iff.rfl

/-! ### Problem 1.1 and Hypothesis 1.2 (Set Intersection) -/

/-- An instance of the Set Intersection problem (Problem 1.1, `main.tex:196-198`): `N` subsets
`S₁, …, S_N ⊆ [X]`. -/
abbrev SetIntersectionInstance (N X : ℕ) : Type :=
  Fin N → Finset (Fin X)

/-- Universe size `max 1 ⌈(log₂ N)^c⌉` for Problem 1.1 (`main.tex:197`). -/
noncomputable def setIntersectionUniverse (c N : ℕ) : ℕ :=
  max 1 (Nat.ceil ((Real.logb 2 N) ^ c))

theorem setIntersectionUniverse_eq (c N : ℕ) :
    setIntersectionUniverse c N = max 1 (Nat.ceil ((Real.logb 2 N) ^ c)) := by
  rfl

/-- A static cell-probe data structure solves Set Intersection for `(N, X)` if every query `(i, j)`
returns whether `S_i ∩ S_j ≠ ∅`. -/
def SolvesSetIntersection {N X S w T : ℕ}
    (ds : StaticCellProbeDS (SetIntersectionInstance N X) (Fin N × Fin N) Bool S w T) : Prop :=
  ∀ (inst : SetIntersectionInstance N X) (i j : Fin N),
    ds.eval inst (i, j) = decide ((inst i ∩ inst j).Nonempty)

theorem solvesSetIntersection_iff {N X S w T : ℕ}
    (ds : StaticCellProbeDS (SetIntersectionInstance N X) (Fin N × Fin N) Bool S w T) :
    SolvesSetIntersection ds ↔
      ∀ (inst : SetIntersectionInstance N X) (i j : Fin N),
        ds.eval inst (i, j) = decide ((inst i ∩ inst j).Nonempty) := by
  rfl

/-- A uniform family of constant-query-time, `O(log N)`-word-size static cell-probe data structures
solving Problem 1.1 with universe size `X N`. -/
structure SetIntersectionFamily (X : ℕ → ℕ) where
  /-- Number of memory cells used for instances of size `N`. -/
  space : ℕ → ℕ
  /-- Word width in bits for instances of size `N`. -/
  wordBits : ℕ → ℕ
  /-- Constant worst-case query probe bound across all `N`. -/
  queryTime : ℕ
  /-- Standard word-size assumption `w(N) = O(log N)`. -/
  wordBits_bound : ∃ Cw : ℕ, ∀ N, wordBits N ≤ Cw * (Nat.log 2 N + 1)
  /-- The static data structure at size `N`. -/
  ds : ∀ N, StaticCellProbeDS (SetIntersectionInstance N (X N)) (Fin N × Fin N) Bool
    (space N) (wordBits N) queryTime
  /-- Exact correctness on every instance and query pair. -/
  correct : ∀ N, SolvesSetIntersection (ds N)

/-- Set Intersection Hypothesis at a specific polylogarithmic exponent `c` (`X = ⌈(log₂ N)^c⌉`):
every constant-query-time data structure solving Problem 1.1 requires `\tilde{\Omega}(N^2)`
space (`main.tex:201-203`). -/
def SetIntersectionHypothesisAt (c : ℕ) : Prop :=
  ∀ F : SetIntersectionFamily (setIntersectionUniverse c), IsPolylogOmegaSq F.space

theorem setIntersectionHypothesisAt_iff (c : ℕ) :
    SetIntersectionHypothesisAt c ↔
      ∀ F : SetIntersectionFamily (setIntersectionUniverse c), IsPolylogOmegaSq F.space := by
  rfl

/-- **Hypothesis 1.2** (Set Intersection Hypothesis, `main.tex:201-203`): for a sufficiently large
constant `c ≥ 1`, every constant-query-time data structure solving Problem 1.1 with
`X = ⌈(log₂ N)^c⌉` requires `\tilde{\Omega}(N^2)` space. -/
def SetIntersectionHypothesis : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ SetIntersectionHypothesisAt c

theorem setIntersectionHypothesis_iff :
    SetIntersectionHypothesis ↔
      ∃ c : ℕ, 1 ≤ c ∧ ∀ F : SetIntersectionFamily (setIntersectionUniverse c),
        IsPolylogOmegaSq F.space :=
  Iff.rfl

/-! ### Approximate Distance Oracles and Distinguisher Oracles -/

/-- An estimator `est : V → V → Option ℕ` (where `none` represents `∞`) has `(\alpha, \beta)`-
stretch on `G` if unreachable pairs return `none` and reachable pairs return `some d` satisfying
`d_G(u, v) ≤ d ≤ max(d_G(u, v), α * d_G(u, v) + β)` (`main.tex:172-173`). -/
def HasStretch {V : Type*} (G : SimpleGraph V) (α β : ℝ) (est : V → V → Option ℕ) : Prop :=
  ∀ u v : V,
    (¬ G.Reachable u v → est u v = none) ∧
    (G.Reachable u v → ∃ d : ℕ, est u v = some d ∧
      (G.dist u v : ℝ) ≤ (d : ℝ) ∧
      (d : ℝ) ≤ max (G.dist u v : ℝ) (α * (G.dist u v : ℝ) + β))

theorem hasStretch_iff {V : Type*} {G : SimpleGraph V} {α β : ℝ} {est : V → V → Option ℕ} :
    HasStretch G α β est ↔
      ∀ u v : V,
        (¬ G.Reachable u v → est u v = none) ∧
        (G.Reachable u v → ∃ d : ℕ, est u v = some d ∧
          (G.dist u v : ℝ) ≤ (d : ℝ) ∧
          (d : ℝ) ≤ max (G.dist u v : ℝ) (α * (G.dist u v : ℝ) + β)) := by
  rfl

/-- An `(a, b)`-distinguisher answer function on `G` returns `true` when `d_G(u, v) ≤ a`,
`false` when `d_G(u, v) ≥ b` (including unreachable pairs), and an arbitrary Boolean when
`a < d_G(u, v) < b` (Problem 1.3, `main.tex:215-217`). -/
def IsDistinguisher {V : Type*} (G : SimpleGraph V) (a b : ℕ) (ans : V → V → Bool) : Prop :=
  ∀ u v : V,
    (G.edist u v ≤ (a : ℕ∞) → ans u v = true) ∧
    ((b : ℕ∞) ≤ G.edist u v → ans u v = false)

theorem isDistinguisher_iff {V : Type*} {G : SimpleGraph V} {a b : ℕ} {ans : V → V → Bool} :
    IsDistinguisher G a b ans ↔
      ∀ u v : V,
        (G.edist u v ≤ (a : ℕ∞) → ans u v = true) ∧
        ((b : ℕ∞) ≤ G.edist u v → ans u v = false) := by
  rfl

/-- Thresholding a `(2, 1 - k)`-stretch distance estimate at `k + 1` yields a
`(k, k + 2)`-distinguisher (`main.tex:302, 631`). -/
theorem isDistinguisher_of_hasStretch_two_sub {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {est : V → V → Option ℕ} (h : HasStretch G 2 (1 - (k : ℝ)) est) :
    IsDistinguisher G k (k + 2) (fun u v =>
      match est u v with
      | some d => decide (d ≤ k + 1)
      | none => false) := by
  intro u v
  obtain ⟨hUnreach, hReach⟩ := h u v
  constructor
  · intro hle
    have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    have hr : G.Reachable u v := G.reachable_of_edist_ne_top hne
    obtain ⟨d, hEq, _, hUp⟩ := hReach hr
    have hdist : G.dist u v ≤ k := by
      have hcoe : (G.dist u v : ℕ∞) ≤ (k : ℕ∞) := by rwa [hr.coe_dist_eq_edist]
      exact_mod_cast hcoe
    have hd_real : (d : ℝ) ≤ (k : ℝ) + 1 := by
      have hdist_r : (G.dist u v : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdist
      exact hUp.trans (max_le (by linarith) (by linarith))
    have hd_nat : d ≤ k + 1 := by exact_mod_cast hd_real
    simp [hEq, hd_nat]
  · intro hge
    by_cases hr : G.Reachable u v
    · obtain ⟨d, hEq, hLo, _⟩ := hReach hr
      have hdist : k + 2 ≤ G.dist u v := by
        have hcoe : ((k + 2 : ℕ) : ℕ∞) ≤ (G.dist u v : ℕ∞) := by
          simpa [hr.coe_dist_eq_edist] using hge
        exact_mod_cast hcoe
      have hd_nat : k + 2 ≤ d := by
        have hdist_r : ((k + 2 : ℕ) : ℝ) ≤ (G.dist u v : ℝ) := by exact_mod_cast hdist
        exact_mod_cast hdist_r.trans hLo
      have hnot : ¬ d ≤ k + 1 := by omega
      simp [hEq, hnot]
    · simp [hUnreach hr]

/-- A uniform family of constant-query-time, `O(log n)`-word-size `(α n, β n)`-stretch ADOs for a
graph family `P`. -/
structure ApproxDistanceOracleFamily (P : ∀ n, SimpleGraph (Fin n) → Prop)
    (α β : ℕ → ℝ) where
  /-- Space usage in memory cells for `n`-vertex graphs. -/
  space : ℕ → ℕ
  /-- Word width in bits for `n`-vertex graphs. -/
  wordBits : ℕ → ℕ
  /-- Constant worst-case query probe bound. -/
  queryTime : ℕ
  /-- Standard word-size assumption `w(n) = O(log n)`. -/
  wordBits_bound : ∃ Cw : ℕ, ∀ n, wordBits n ≤ Cw * (Nat.log 2 n + 1)
  /-- The static cell-probe ADO at vertex count `n`. -/
  ds : ∀ n, StaticCellProbeDS {G : SimpleGraph (Fin n) // P n G} (Fin n × Fin n) (Option ℕ)
    (space n) (wordBits n) queryTime
  /-- Stretch guarantee on every graph in the family. -/
  correct : ∀ n (G : {G : SimpleGraph (Fin n) // P n G}),
    HasStretch G.1 (α n) (β n) (fun u v => (ds n).eval G (u, v))

/-- A uniform family of constant-query-time, `O(log n)`-word-size `(a n, b n)`-distinguisher
oracles for a graph family `P` (Problem 1.3, `main.tex:215-217`). -/
structure DistinguisherOracleFamily (P : ∀ n, SimpleGraph (Fin n) → Prop)
    (a b : ℕ → ℕ) where
  /-- Space usage in memory cells for `n`-vertex graphs. -/
  space : ℕ → ℕ
  /-- Word width in bits for `n`-vertex graphs. -/
  wordBits : ℕ → ℕ
  /-- Constant worst-case query probe bound. -/
  queryTime : ℕ
  /-- Standard word-size assumption `w(n) = O(log n)`. -/
  wordBits_bound : ∃ Cw : ℕ, ∀ n, wordBits n ≤ Cw * (Nat.log 2 n + 1)
  /-- The static cell-probe distinguisher oracle at vertex count `n`. -/
  ds : ∀ n, StaticCellProbeDS {G : SimpleGraph (Fin n) // P n G} (Fin n × Fin n) Bool
    (space n) (wordBits n) queryTime
  /-- Distinguisher guarantee on every graph in the family. -/
  correct : ∀ n (G : {G : SimpleGraph (Fin n) // P n G}),
    IsDistinguisher G.1 (a n) (b n) (fun u v => (ds n).eval G (u, v))

/-- Convert a `(2, 1 - k n)`-stretch ADO family into a `(k n, k n + 2)`-distinguisher oracle family
with identical space, word width, and query probe depth (`main.tex:302, 631`). -/
def ApproxDistanceOracleFamily.toDistinguisher {P : ∀ n, SimpleGraph (Fin n) → Prop}
    {k : ℕ → ℕ} (ado : ApproxDistanceOracleFamily P (fun _ => 2) (fun n => 1 - (k n : ℝ))) :
    DistinguisherOracleFamily P k (fun n => k n + 2) where
  space := ado.space
  wordBits := ado.wordBits
  queryTime := ado.queryTime
  wordBits_bound := ado.wordBits_bound
  ds n := (ado.ds n).reduce id id (fun o =>
    match o with
    | some d => decide (d ≤ k n + 1)
    | none => false)
  correct n G := by
    simpa [StaticCellProbeDS.eval_reduce] using
      isDistinguisher_of_hasStretch_two_sub (ado.correct n G)

theorem ApproxDistanceOracleFamily.toDistinguisher_space {P : ∀ n, SimpleGraph (Fin n) → Prop}
    {k : ℕ → ℕ} (ado : ApproxDistanceOracleFamily P (fun _ => 2) (fun n => 1 - (k n : ℝ))) :
    ado.toDistinguisher.space = ado.space := by
  rfl

/-! ### Section 2 Preliminaries: layers, punctured balls, BFS prefixes, and partial eccentricity -/

section GraphPrelims

variable {V : Type*} [Fintype V]

/-- The `r`-th BFS layer around `v`: `L_G(v, r) = { u ∈ V \ {v} | d_G(u, v) = r }`
(`main.tex:394`). -/
noncomputable def layer (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun u => u ≠ v ∧ G.edist v u = (r : ℕ∞)

/-- The punctured closed ball of radius `r` around `v`:
`T_G(v, r) = { u ∈ V | 0 < d_G(u, v) ≤ r }` (`main.tex:394`). -/
noncomputable def puncturedBall (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun u => 0 < G.edist v u ∧ G.edist v u ≤ (r : ℕ∞)

theorem mem_layer_iff {G : SimpleGraph V} {v u : V} {r : ℕ} :
    u ∈ layer G v r ↔ u ≠ v ∧ G.edist v u = (r : ℕ∞) := by
  classical
  simp [layer]

theorem mem_puncturedBall_iff {G : SimpleGraph V} {v u : V} {r : ℕ} :
    u ∈ puncturedBall G v r ↔ 0 < G.edist v u ∧ G.edist v u ≤ (r : ℕ∞) := by
  classical
  simp [puncturedBall]

theorem mem_puncturedBall_iff_ne {G : SimpleGraph V} {v u : V} {r : ℕ} :
    u ∈ puncturedBall G v r ↔ u ≠ v ∧ G.edist v u ≤ (r : ℕ∞) := by
  rw [mem_puncturedBall_iff]
  constructor
  · rintro ⟨hpos, hle⟩
    refine ⟨?_, hle⟩
    rintro rfl
    simp at hpos
  · rintro ⟨hne, hle⟩
    exact ⟨G.edist_pos_of_ne hne.symm, hle⟩

@[simp]
theorem layer_zero (G : SimpleGraph V) (v : V) : layer G v 0 = ∅ := by
  ext u
  rw [mem_layer_iff]
  simp [G.edist_eq_zero_iff, eq_comm]

@[simp]
theorem puncturedBall_zero (G : SimpleGraph V) (v : V) : puncturedBall G v 0 = ∅ := by
  ext u
  rw [mem_puncturedBall_iff]
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, Finset.notMem_empty, iff_false, not_and]
  intro hpos h0
  rw [h0] at hpos
  exact lt_irrefl _ hpos

theorem layer_subset_puncturedBall {G : SimpleGraph V} {v : V} {i r : ℕ} (hi : i ≤ r) :
    layer G v i ⊆ puncturedBall G v r := by
  intro u hu
  rw [mem_layer_iff] at hu
  rw [mem_puncturedBall_iff_ne]
  exact ⟨hu.1, hu.2.le.trans (by exact_mod_cast hi)⟩

theorem puncturedBall_mono {G : SimpleGraph V} {v : V} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    puncturedBall G v r₁ ⊆ puncturedBall G v r₂ := by
  intro u hu
  rw [mem_puncturedBall_iff] at hu ⊢
  exact ⟨hu.1, hu.2.trans (by exact_mod_cast h)⟩

/-- `T_G(v, r) = ⋃_{i = 1}^{r} L_G(v, i)` (`main.tex:395`). -/
theorem puncturedBall_eq_biUnion_layer [DecidableEq V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    puncturedBall G v r = (Finset.Icc 1 r).biUnion (layer G v) := by
  ext u
  rw [mem_puncturedBall_iff_ne, Finset.mem_biUnion]
  constructor
  · rintro ⟨hne, hle⟩
    obtain ⟨d, hd, hdl⟩ := ENat.le_natCast_iff.mp hle
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0] at hd
      exact hne (G.edist_eq_zero_iff.mp (by simpa using hd)).symm
    exact ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hdl⟩, mem_layer_iff.mpr ⟨hne, hd⟩⟩
  · rintro ⟨i, hi, hu⟩
    rw [Finset.mem_Icc] at hi
    rw [mem_layer_iff] at hu
    exact ⟨hu.1, hu.2.le.trans (by exact_mod_cast hi.2)⟩

/-- Strict BFS traversal order starting at `v` with consistent tie-breaking order `ord`
(`main.tex:392`). -/
def bfsLt {W : Type*} (G : SimpleGraph W) (ord : LinearOrder W) (v u₁ u₂ : W) : Prop :=
  G.edist v u₁ < G.edist v u₂ ∨ (G.edist v u₁ = G.edist v u₂ ∧ ord.lt u₁ u₂)

omit [Fintype V] in
theorem bfsLt_of_edist_lt {G : SimpleGraph V} {ord : LinearOrder V} {v u₁ u₂ : V}
    (h : G.edist v u₁ < G.edist v u₂) : bfsLt G ord v u₁ u₂ :=
  Or.inl h

omit [Fintype V] in
theorem bfsLt_irrefl (G : SimpleGraph V) (ord : LinearOrder V) (v u : V) :
    ¬ bfsLt G ord v u u := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact @lt_irrefl V ord.toPreorder u h

omit [Fintype V] in
theorem bfsLt_trans (G : SimpleGraph V) (ord : LinearOrder V) (v : V) {a b c : V}
    (hab : bfsLt G ord v a b) (hbc : bfsLt G ord v b c) : bfsLt G ord v a c := by
  rcases hab with h1 | ⟨he1, hl1⟩ <;> rcases hbc with h2 | ⟨he2, hl2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, @lt_trans V ord.toPreorder a b c hl1 hl2⟩

omit [Fintype V] in
theorem bfsLt_trichotomy (G : SimpleGraph V) (ord : LinearOrder V) (v a b : V) :
    bfsLt G ord v a b ∨ a = b ∨ bfsLt G ord v b a := by
  rcases lt_trichotomy (G.edist v a) (G.edist v b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases @lt_trichotomy V ord a b with h1 | rfl | h2
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- 0-based position of `u` among `V \ {v}` in the BFS traversal order from `v`. -/
noncomputable def bfsRank (G : SimpleGraph V) (ord : LinearOrder V) (v u : V) : ℕ := by
  classical
  exact ((Finset.univ.erase v).filter fun w => bfsLt G ord v w u).card

theorem bfsRank_lt_of_bfsLt {G : SimpleGraph V} {ord : LinearOrder V} {v u₁ u₂ : V}
    (hu₁ : u₁ ≠ v) (h : bfsLt G ord v u₁ u₂) :
    bfsRank G ord v u₁ < bfsRank G ord v u₂ := by
  classical
  unfold bfsRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u₁, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu₁, Finset.mem_univ _⟩, h⟩
    · intro hm
      exact bfsLt_irrefl G ord v u₁ (Finset.mem_filter.mp hm).2
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, bfsLt_trans G ord v hw.2 h⟩

theorem bfsRank_lt_card_sub_one {G : SimpleGraph V} {ord : LinearOrder V} {v u : V}
    (hu : u ≠ v) : bfsRank G ord v u < Fintype.card V - 1 := by
  classical
  unfold bfsRank
  have hsub : (Finset.univ.erase v).filter (fun w => bfsLt G ord v w u) ⊂ Finset.univ.erase v := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, ?_⟩
    intro hm
    exact bfsLt_irrefl G ord v u (Finset.mem_filter.mp hm).2
  calc ((Finset.univ.erase v).filter (fun w => bfsLt G ord v w u)).card
      < (Finset.univ.erase v).card := Finset.card_lt_card hsub
    _ = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

theorem bfsRank_injOn (G : SimpleGraph V) (ord : LinearOrder V) (v : V) :
    Set.InjOn (bfsRank G ord v) {u : V | u ≠ v} := by
  intro a ha b hb heq
  rcases bfsLt_trichotomy G ord v a b with h1 | rfl | h2
  · exact absurd heq (bfsRank_lt_of_bfsLt ha h1).ne
  · rfl
  · exact absurd heq.symm (bfsRank_lt_of_bfsLt hb h2).ne

theorem image_bfsRank_erase (G : SimpleGraph V) (ord : LinearOrder V) (v : V) :
    (Finset.univ.erase v).image (bfsRank G ord v) = Finset.range (Fintype.card V - 1) := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
    exact Finset.mem_range.mpr (bfsRank_lt_card_sub_one (Finset.mem_erase.mp hu).1)
  · rw [Finset.card_range, Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    · intro a ha b hb hab
      exact bfsRank_injOn G ord v (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1 hab

/-- The set `N_G(v, s)` of the first `s` vertices visited after `v` in a BFS from `v`
(`main.tex:392`). -/
noncomputable def bfsPrefix (G : SimpleGraph V) (ord : LinearOrder V) (v : V) (s : ℕ) :
    Finset V := by
  classical
  exact (Finset.univ.erase v).filter fun u => bfsRank G ord v u < s

/-- Real-valued version `N_G(v, s) = N_G(v, ⌊s⌋)` (`main.tex:393`). -/
noncomputable def bfsPrefixReal (G : SimpleGraph V) (ord : LinearOrder V) (v : V) (s : ℝ) :
    Finset V :=
  bfsPrefix G ord v ⌊s⌋₊

theorem mem_bfsPrefix_iff {G : SimpleGraph V} {ord : LinearOrder V} {v u : V} {s : ℕ} :
    u ∈ bfsPrefix G ord v s ↔ u ≠ v ∧ bfsRank G ord v u < s := by
  classical
  simp [bfsPrefix]

theorem bfsPrefix_mono {G : SimpleGraph V} {ord : LinearOrder V} {v : V} {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) : bfsPrefix G ord v s₁ ⊆ bfsPrefix G ord v s₂ := by
  intro u hu
  rw [mem_bfsPrefix_iff] at hu ⊢
  exact ⟨hu.1, lt_of_lt_of_le hu.2 h⟩

theorem bfsPrefix_subset_erase (G : SimpleGraph V) (ord : LinearOrder V) (v : V) (s : ℕ) :
    bfsPrefix G ord v s ⊆ Finset.univ.erase v := by
  classical
  exact Finset.filter_subset _ _

theorem bfsPrefix_eq_erase_of_ge {G : SimpleGraph V} {ord : LinearOrder V} {v : V} {s : ℕ}
    (hs : Fintype.card V - 1 ≤ s) : bfsPrefix G ord v s = Finset.univ.erase v := by
  ext u
  rw [mem_bfsPrefix_iff, Finset.mem_erase]
  exact ⟨fun h => ⟨h.1, Finset.mem_univ _⟩,
    fun h => ⟨h.1, (bfsRank_lt_card_sub_one h.1).trans_le hs⟩⟩

/-- Cardinality of `N_G(v, s)`: equals `min s (|V| - 1)`. -/
theorem card_bfsPrefix_eq_min (G : SimpleGraph V) (ord : LinearOrder V) (v : V) (s : ℕ) :
    (bfsPrefix G ord v s).card = min s (Fintype.card V - 1) := by
  classical
  have himg : (bfsPrefix G ord v s).image (bfsRank G ord v) =
      Finset.range (min s (Fintype.card V - 1)) := by
    ext k
    simp only [Finset.mem_image, mem_bfsPrefix_iff, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨u, ⟨hu, hlt⟩, rfl⟩
      exact ⟨hlt, bfsRank_lt_card_sub_one hu⟩
    · rintro ⟨h1, h2⟩
      have hk : k ∈ (Finset.univ.erase v).image (bfsRank G ord v) := by
        rw [image_bfsRank_erase]
        exact Finset.mem_range.mpr h2
      rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
      exact ⟨u, ⟨(Finset.mem_erase.mp hu).1, h1⟩, rfl⟩
  rw [← Finset.card_range (min s (Fintype.card V - 1)), ← himg, Finset.card_image_of_injOn]
  intro a ha b hb hab
  exact bfsRank_injOn G ord v (mem_bfsPrefix_iff.mp ha).1 (mem_bfsPrefix_iff.mp hb).1 hab

/-- For `s ≤ |V| - 1`, `|N_G(v, s)| = s`. -/
theorem card_bfsPrefix {G : SimpleGraph V} {ord : LinearOrder V} {v : V} {s : ℕ}
    (hs : s ≤ Fintype.card V - 1) : (bfsPrefix G ord v s).card = s := by
  rw [card_bfsPrefix_eq_min, min_eq_left hs]

/-- Every punctured ball `T_G(v, r)` is a prefix of the BFS order: specifically,
`T_G(v, r) = N_G(v, |T_G(v, r)|)`. -/
theorem puncturedBall_eq_bfsPrefix_card (G : SimpleGraph V) (ord : LinearOrder V) (v : V)
    (r : ℕ) : puncturedBall G v r = bfsPrefix G ord v (puncturedBall G v r).card := by
  classical
  have hlt : ∀ u₁ ∈ puncturedBall G v r, ∀ u₂ ∈ Finset.univ.erase v,
      u₂ ∉ puncturedBall G v r → bfsRank G ord v u₁ < bfsRank G ord v u₂ := by
    intro u₁ hu₁ u₂ hu₂ hnu₂
    rw [mem_puncturedBall_iff_ne] at hu₁ hnu₂
    have hu₂_ne : u₂ ≠ v := (Finset.mem_erase.mp hu₂).1
    have hgt : (r : ℕ∞) < G.edist v u₂ := by
      by_contra hle
      exact hnu₂ ⟨hu₂_ne, not_lt.mp hle⟩
    exact bfsRank_lt_of_bfsLt hu₁.1 (Or.inl (hu₁.2.trans_lt hgt))
  have hsub : puncturedBall G v r ⊆ bfsPrefix G ord v (puncturedBall G v r).card := by
    intro u hu
    rw [mem_bfsPrefix_iff]
    refine ⟨(mem_puncturedBall_iff_ne.mp hu).1, ?_⟩
    have hfilt : (Finset.univ.erase v).filter (fun w => bfsLt G ord v w u) ⊂
        puncturedBall G v r := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, hu, ?_⟩
        intro hm
        exact bfsLt_irrefl G ord v u (Finset.mem_filter.mp hm).2
      · intro w hw
        rw [Finset.mem_filter] at hw
        by_contra hnw
        have hlt' := hlt u hu w hw.1 hnw
        have hlt'' := bfsRank_lt_of_bfsLt (Finset.mem_erase.mp hw.1).1 hw.2
        omega
    exact Finset.card_lt_card hfilt
  have hcard_le : (puncturedBall G v r).card ≤ Fintype.card V - 1 := by
    calc (puncturedBall G v r).card
        ≤ (Finset.univ.erase v).card := Finset.card_le_card fun u hu =>
            Finset.mem_erase.mpr ⟨(mem_puncturedBall_iff_ne.mp hu).1, Finset.mem_univ _⟩
      _ = Fintype.card V - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_bfsPrefix hcard_le])

/-- `T_G(v, k) ⊆ N_G(v, s)` iff `|T_G(v, k)| ≤ s` (whenever `s ≤ |V| - 1`). -/
theorem puncturedBall_subset_bfsPrefix_iff {G : SimpleGraph V} {ord : LinearOrder V} {v : V}
    {k s : ℕ} (hs : s ≤ Fintype.card V - 1) :
    puncturedBall G v k ⊆ bfsPrefix G ord v s ↔ (puncturedBall G v k).card ≤ s := by
  constructor
  · intro h
    calc (puncturedBall G v k).card
        ≤ (bfsPrefix G ord v s).card := Finset.card_le_card h
      _ = s := card_bfsPrefix hs
  · intro hle
    rw [puncturedBall_eq_bfsPrefix_card G ord v k]
    exact bfsPrefix_mono hle

/-- Extended partial eccentricity `ecc_G(v, s) ∈ ℕ∞`, defined as the supremum of integers
`k ∈ [0, ecc_G(v)]` for which `T_G(v, k) ⊆ N_G(v, s)` (`main.tex:396`). Using `ℕ∞` avoids
truncation on disconnected induced subgraphs in Lemma 3.4 (`lem:1`). -/
noncomputable def partialEccENat (G : SimpleGraph V) (ord : LinearOrder V) (v : V) (s : ℕ) :
    ℕ∞ :=
  ⨆ (k : ℕ) (_ : (k : ℕ∞) ≤ G.eccent v ∧ puncturedBall G v k ⊆ bfsPrefix G ord v s), (k : ℕ∞)

/-- Integer partial eccentricity `ecc_G(v, s)` (`main.tex:396`). For connected `G`, this equals
`partialEccENat G ord v s` without truncation. -/
noncomputable def partialEcc (G : SimpleGraph V) (ord : LinearOrder V) (v : V) (s : ℕ) : ℕ :=
  (partialEccENat G ord v s).toNat

/-- Real-argument partial eccentricity `ecc_G(v, s) = ecc_G(v, ⌊s⌋)` (`main.tex:396`). -/
noncomputable def partialEccReal (G : SimpleGraph V) (ord : LinearOrder V) (v : V) (s : ℝ) : ℕ :=
  partialEcc G ord v ⌊s⌋₊

/-- Partial radius `rad_G(s) = min_{v ∈ V} ecc_G(v, s)` (`main.tex:399`). -/
noncomputable def partialRad [Nonempty V] (G : SimpleGraph V) (ord : LinearOrder V) (s : ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun v => partialEcc G ord v s

/-- Real-argument partial radius `rad_G(s) = rad_G(⌊s⌋)` (`main.tex:399`). -/
noncomputable def partialRadReal [Nonempty V] (G : SimpleGraph V) (ord : LinearOrder V)
    (s : ℝ) : ℕ :=
  partialRad G ord ⌊s⌋₊

theorem partialEccENat_le_eccent (G : SimpleGraph V) (ord : LinearOrder V) (v : V) (s : ℕ) :
    partialEccENat G ord v s ≤ G.eccent v :=
  iSup₂_le fun _ hk => hk.1

theorem partialEccENat_le {G : SimpleGraph V} {ord : LinearOrder V} {v : V} {s : ℕ} {b : ℕ∞}
    (h : ∀ k : ℕ, (k : ℕ∞) ≤ G.eccent v → puncturedBall G v k ⊆ bfsPrefix G ord v s →
      (k : ℕ∞) ≤ b) :
    partialEccENat G ord v s ≤ b :=
  iSup₂_le fun k hk => h k hk.1 hk.2

theorem partialEccReal_eq (G : SimpleGraph V) (ord : LinearOrder V) (v : V) (s : ℝ) :
    partialEccReal G ord v s = partialEcc G ord v ⌊s⌋₊ := by
  rfl

theorem partialRadReal_eq [Nonempty V] (G : SimpleGraph V) (ord : LinearOrder V) (s : ℝ) :
    partialRadReal G ord s = partialRad G ord ⌊s⌋₊ := by
  rfl

theorem bfsPrefixReal_eq (G : SimpleGraph V) (ord : LinearOrder V) (v : V) (s : ℝ) :
    bfsPrefixReal G ord v s = bfsPrefix G ord v ⌊s⌋₊ := by
  rfl

theorem le_partialEccENat {G : SimpleGraph V} {ord : LinearOrder V} {v : V} {s k : ℕ}
    (hke : (k : ℕ∞) ≤ G.eccent v) (hsub : puncturedBall G v k ⊆ bfsPrefix G ord v s) :
    (k : ℕ∞) ≤ partialEccENat G ord v s :=
  le_iSup₂_of_le k ⟨hke, hsub⟩ le_rfl

theorem partialEccENat_ne_top_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (ord : LinearOrder V) (v : V) (s : ℕ) : partialEccENat G ord v s ≠ ⊤ := by
  have _ : Nonempty V := ⟨v⟩
  have hecc : G.eccent v ≠ ⊤ := by
    have hdiam : G.ediam ≠ ⊤ := (G.connected_iff_ediam_ne_top).mp hconn
    exact ne_top_of_le_ne_top hdiam G.eccent_le_ediam
  exact ne_top_of_le_ne_top hecc (partialEccENat_le_eccent G ord v s)

theorem coe_partialEcc_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (ord : LinearOrder V) (v : V) (s : ℕ) :
    (partialEcc G ord v s : ℕ∞) = partialEccENat G ord v s :=
  ENat.natCast_toNat (partialEccENat_ne_top_of_connected hconn ord v s)

theorem partialEcc_le_eccent_toNat {G : SimpleGraph V} (hconn : G.Connected)
    (ord : LinearOrder V) (v : V) (s : ℕ) :
    partialEcc G ord v s ≤ (G.eccent v).toNat := by
  have _ : Nonempty V := ⟨v⟩
  have h1 : (partialEcc G ord v s : ℕ∞) ≤ G.eccent v := by
    rw [coe_partialEcc_of_connected hconn]
    exact partialEccENat_le_eccent G ord v s
  have hecc : G.eccent v ≠ ⊤ :=
    ne_top_of_le_ne_top ((G.connected_iff_ediam_ne_top).mp hconn) G.eccent_le_ediam
  rw [← ENat.natCast_toNat hecc] at h1
  exact_mod_cast h1

theorem le_partialEcc_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {ord : LinearOrder V} {v : V} {s k : ℕ}
    (hke : (k : ℕ∞) ≤ G.eccent v) (hsub : puncturedBall G v k ⊆ bfsPrefix G ord v s) :
    k ≤ partialEcc G ord v s := by
  have h1 := le_partialEccENat hke hsub
  rw [← coe_partialEcc_of_connected hconn] at h1
  exact_mod_cast h1

/-- Independence of `partialEccENat` from the BFS tie-breaking order `ord` when `s ≤ |V| - 1`
(`main.tex:392`, footnote). -/
theorem partialEccENat_eq_of_ord (G : SimpleGraph V) (ord₁ ord₂ : LinearOrder V) (v : V)
    {s : ℕ} (hs : s ≤ Fintype.card V - 1) :
    partialEccENat G ord₁ v s = partialEccENat G ord₂ v s := by
  simp only [partialEccENat, puncturedBall_subset_bfsPrefix_iff hs]

theorem partialEcc_eq_of_ord (G : SimpleGraph V) (ord₁ ord₂ : LinearOrder V) (v : V)
    {s : ℕ} (hs : s ≤ Fintype.card V - 1) :
    partialEcc G ord₁ v s = partialEcc G ord₂ v s := by
  simp only [partialEcc, partialEccENat_eq_of_ord G ord₁ ord₂ v hs]

theorem partialEccENat_mono {G : SimpleGraph V} {ord : LinearOrder V} {v : V} {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) : partialEccENat G ord v s₁ ≤ partialEccENat G ord v s₂ :=
  iSup₂_le fun _ hk => le_partialEccENat hk.1 (hk.2.trans (bfsPrefix_mono h))

theorem partialEcc_mono {G : SimpleGraph V} (hconn : G.Connected) {ord : LinearOrder V} {v : V}
    {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : partialEcc G ord v s₁ ≤ partialEcc G ord v s₂ := by
  have h1 := partialEccENat_mono (G := G) (ord := ord) (v := v) h
  rw [← coe_partialEcc_of_connected hconn, ← coe_partialEcc_of_connected hconn] at h1
  exact_mod_cast h1

theorem partialRad_le_partialEcc [Nonempty V] (G : SimpleGraph V) (ord : LinearOrder V)
    (v : V) (s : ℕ) : partialRad G ord s ≤ partialEcc G ord v s :=
  Finset.inf'_le _ (Finset.mem_univ v)

theorem le_partialRad [Nonempty V] {G : SimpleGraph V} {ord : LinearOrder V} {s k : ℕ}
    (h : ∀ v : V, k ≤ partialEcc G ord v s) : k ≤ partialRad G ord s :=
  Finset.le_inf' _ _ fun v _ => h v

theorem partialRad_mono [Nonempty V] {G : SimpleGraph V} (hconn : G.Connected)
    {ord : LinearOrder V} {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    partialRad G ord s₁ ≤ partialRad G ord s₂ :=
  le_partialRad fun v => (partialRad_le_partialEcc G ord v s₁).trans (partialEcc_mono hconn h)

/-- `ecc_G(v, n - 1) = ecc_G(v)` for connected `G` (`main.tex:397`). -/
theorem partialEcc_card_sub_one {G : SimpleGraph V} (hconn : G.Connected)
    (ord : LinearOrder V) (v : V) :
    partialEcc G ord v (Fintype.card V - 1) = (G.eccent v).toNat := by
  have _ : Nonempty V := ⟨v⟩
  refine le_antisymm (partialEcc_le_eccent_toNat hconn ord v _) ?_
  have hecc : G.eccent v ≠ ⊤ :=
    ne_top_of_le_ne_top ((G.connected_iff_ediam_ne_top).mp hconn) G.eccent_le_ediam
  refine le_partialEcc_of_connected hconn (by rw [ENat.natCast_toNat hecc]) ?_
  rw [bfsPrefix_eq_erase_of_ge le_rfl]
  intro u hu
  exact Finset.mem_erase.mpr ⟨(mem_puncturedBall_iff_ne.mp hu).1, Finset.mem_univ _⟩

/-- `rad_G(n - 1) = rad_G` for connected `G` (`main.tex:400`). -/
theorem partialRad_card_sub_one [Nonempty V] {G : SimpleGraph V} (hconn : G.Connected)
    (ord : LinearOrder V) :
    (partialRad G ord (Fintype.card V - 1) : ℕ∞) = G.radius := by
  have hecc : ∀ v : V, G.eccent v ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top ((G.connected_iff_ediam_ne_top).mp hconn) G.eccent_le_ediam
  have hrad_eq : G.radius = ⨅ v : V, G.eccent v := by
    simp only [SimpleGraph.radius_eq_iInf_iSup_edist, SimpleGraph.eccent_def]
  rw [hrad_eq]
  apply le_antisymm
  · refine le_iInf fun v => ?_
    have hle : partialRad G ord (Fintype.card V - 1) ≤ (G.eccent v).toNat := by
      rw [← partialEcc_card_sub_one hconn ord v]
      exact partialRad_le_partialEcc G ord v _
    calc (partialRad G ord (Fintype.card V - 1) : ℕ∞)
        ≤ ((G.eccent v).toNat : ℕ∞) := by exact_mod_cast hle
      _ = G.eccent v := ENat.natCast_toNat (hecc v)
  · obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun v => partialEcc G ord v (Fintype.card V - 1))
    calc ⨅ v : V, G.eccent v
        ≤ G.eccent v₀ := iInf_le _ v₀
      _ = ((G.eccent v₀).toNat : ℕ∞) := (ENat.natCast_toNat (hecc v₀)).symm
      _ = (partialEcc G ord v₀ (Fintype.card V - 1) : ℕ∞) := by
          rw [partialEcc_card_sub_one hconn ord v₀]
      _ = (partialRad G ord (Fintype.card V - 1) : ℕ∞) := by
          exact_mod_cast hv₀.symm

end GraphPrelims

end Papers.arxiv_2310_12239
