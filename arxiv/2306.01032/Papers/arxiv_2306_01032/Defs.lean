module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Konstantinos Metaxas, Lampros Flokas, Georgios Piliouras, "Chaos persists in large-scale
   multi-agent learning despite adaptive learning rates", arXiv:2306.01032 (v2),
   https://arxiv.org/abs/2306.01032. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Horseshoe.LiYorke
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Problem Setup, Congestion Games, Adaptive MWU Model, and Li--Yorke Chaos

This module formalizes Section 2 (`Body/Prelims.tex`) and Definition 5.1 (`Body/Turbulence.tex`,
lines 6--9) of `arXiv:2306.01032v2`:

1. **Autonomous and non-autonomous discrete dynamical systems and Li--Yorke chaos**:
   non-autonomous orbits `nonautonomousOrbit`, scrambled pairs and sets for both step-indexed
   systems (`IsNonautonomousScrambledPair`, `IsNonautonomousScrambledSet`,
   `IsNonautonomousLiYorkeChaoticOn`, `IsNonautonomousLiYorkeChaotic`) and initial-value
   trajectory families (`IsTrajectoryScrambledPair`, `IsTrajectoryScrambledSet`,
   `IsTrajectoryLiYorkeChaoticOn`), equivalence with `Filter.limsup`/`Filter.liminf` of norms,
   compatibility with `Dynamics.IsLiYorkeChaoticOn`, and Li--Yorke's period-three theorem on
   arbitrary intervals (`isLiYorkeChaoticOn_of_minimalPeriod_three`).
2. **Two-strategy non-atomic linear congestion games and Multiplicative Weights Update**:
   game parameters (`CongestionGame`), linear route costs, raw MWU update (`rawMwuStep`), the
   normalized parametric MWU map (`mwuMap`), and the change-of-variables reduction
   (`rawMwuStep_eq_mwuMap`, `eq:transform`).
3. **Dynamic learning-rate model and turbulence definitions**:
   pseudo-regret adaptive MWU recurrences in both normalized trajectory form (`dynIter`,
   `dynRate`, `dynCumSum`, `varRateIter`) and two-dimensional state-space form on
   `EuclideanSpace ℝ (Fin 2)` (`normAdaptiveStep`, `congestionAdaptiveStep`, `eq:old-update`),
   and turbulent / strictly turbulent interval maps (`IsTurbulentPairOn`,
   `IsStrictlyTurbulentPairOn`, `IsTurbulentOn`, `IsStrictlyTurbulentOn`).

## Main declarations

- `Papers.«arxiv-2306.01032».nonautonomousOrbit`,
  `Papers.«arxiv-2306.01032».IsNonautonomousScrambledPair`,
  `Papers.«arxiv-2306.01032».IsNonautonomousLiYorkeChaotic`,
  `Papers.«arxiv-2306.01032».IsTrajectoryLiYorkeChaoticOn`
- `Papers.«arxiv-2306.01032».isLiYorkeChaoticOn_of_minimalPeriod_three`
- `Papers.«arxiv-2306.01032».CongestionGame`, `Papers.«arxiv-2306.01032».mwuMap`,
  `Papers.«arxiv-2306.01032».rawMwuStep_eq_mwuMap`
- `Papers.«arxiv-2306.01032».dynIter`, `Papers.«arxiv-2306.01032».dynRate`,
  `Papers.«arxiv-2306.01032».normAdaptiveStep`, `Papers.«arxiv-2306.01032».congestionAdaptiveStep`
- `Papers.«arxiv-2306.01032».IsTurbulentOn`, `Papers.«arxiv-2306.01032».IsStrictlyTurbulentOn`

## Source correspondence

- `Body/Prelims.tex` (`arXiv:2306.01032v2`):
  - Definition (lines 25--27): `IsNonautonomousLiYorkeChaotic`, `IsNonautonomousLiYorkeChaoticOn`,
    `IsTrajectoryLiYorkeChaoticOn`, `isTrajectoryScrambledPair_iff_limsup_liminf_norm`
  - Theorem `thm:Li-Yorke` (lines 30--32): `isLiYorkeChaoticOn_of_minimalPeriod_three`
  - Equation `eq:transform` (lines 48--50): `mwuMap`, `rawMwuStep_eq_mwuMap`
  - Equation `eq:old-update` and normalized adaptive dynamics (lines 65--83):
    `congestionAdaptiveStep`, `normAdaptiveStep`, `dynIter`, `dynRate`, `dynCumSum`
- `Body/Turbulence.tex`:
  - Definition (lines 6--9): `IsTurbulentPairOn`, `IsStrictlyTurbulentPairOn`,
    `IsTurbulentOn`, `IsStrictlyTurbulentOn`

## Formalization notes

In `Body/Prelims.tex` line 44 (`arXiv:2306.01032v2`), the change of variables is written
$a = \frac{N \eta}{\delta + \gamma}$, whereas factoring
$-\eta (c_2(1 - x) - c_1(x)) = N \eta (\delta + \gamma) (x - b)$ into `eq:transform` requires
$a = N \eta (\delta + \gamma)$ whenever $\delta + \gamma \ne 1$ (and line 66 similarly writes
$\frac{N h(r_n)}{\gamma + \delta}$). `CongestionGame.normRate` uses the exact product
$N \eta (\delta + \gamma)$ (`rawMwuStep_eq_mwuMap`), and `counterexample_div_normRate` witnesses
the discrepancy; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_01032

open Set Function Filter Dynamics Topology

/-! ### 1. Non-autonomous dynamical systems and Li--Yorke chaos -/

section DynamicalSystems

/-- Forward orbit $x_0, x_1, \dots$ of a discrete non-autonomous dynamical system
$x_{n+1} = F(x_n, n)$ starting at $x_0$. -/
def nonautonomousOrbit {X : Type*} (F : X → ℕ → X) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => F (nonautonomousOrbit F x₀ n) n

@[simp]
lemma nonautonomousOrbit_zero {X : Type*} (F : X → ℕ → X) (x₀ : X) :
    nonautonomousOrbit F x₀ 0 = x₀ := by rfl

@[simp]
lemma nonautonomousOrbit_succ {X : Type*} (F : X → ℕ → X) (x₀ : X) (n : ℕ) :
    nonautonomousOrbit F x₀ (n + 1) = F (nonautonomousOrbit F x₀ n) n := by rfl

/-- When $F(x, n) = f(x)$ is time-independent, `nonautonomousOrbit` agrees with `f^[n] x₀`. -/
@[simp]
lemma nonautonomousOrbit_const {X : Type*} (f : X → X) (x₀ : X) (n : ℕ) :
    nonautonomousOrbit (fun x _ ↦ f x) x₀ n = f^[n] x₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nonautonomousOrbit_succ, ih, Function.iterate_succ_apply']

/-- Two initial conditions $p, q \in X$ form a scrambled pair for an initial-value trajectory
family `traj : ℕ → X → Y` if their trajectories come arbitrarily close infinitely often and
separate by a uniform positive threshold infinitely often. -/
def IsTrajectoryScrambledPair {X Y : Type*} [PseudoMetricSpace Y]
    (traj : ℕ → X → Y) (p q : X) : Prop :=
  (∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, dist (traj n p) (traj n q) < ε) ∧
    ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (traj n p) (traj n q)

lemma isTrajectoryScrambledPair_def {X Y : Type*} [PseudoMetricSpace Y]
    (traj : ℕ → X → Y) (p q : X) :
    IsTrajectoryScrambledPair traj p q =
      ((∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, dist (traj n p) (traj n q) < ε) ∧
        ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (traj n p) (traj n q)) := by rfl

@[simp]
lemma isTrajectoryScrambledPair_iff {X Y : Type*} [PseudoMetricSpace Y]
    {traj : ℕ → X → Y} {p q : X} :
    IsTrajectoryScrambledPair traj p q ↔
      (∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, dist (traj n p) (traj n q) < ε) ∧
        ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (traj n p) (traj n q) := by rfl

/-- A set $S \subseteq X$ is scrambled for `traj : ℕ → X → Y` if every distinct pair in $S$ is a
scrambled pair. -/
def IsTrajectoryScrambledSet {X Y : Type*} [PseudoMetricSpace Y]
    (traj : ℕ → X → Y) (S : Set X) : Prop :=
  S.Pairwise (IsTrajectoryScrambledPair traj)

lemma isTrajectoryScrambledSet_def {X Y : Type*} [PseudoMetricSpace Y]
    (traj : ℕ → X → Y) (S : Set X) :
    IsTrajectoryScrambledSet traj S = S.Pairwise (IsTrajectoryScrambledPair traj) := by rfl

@[simp]
lemma isTrajectoryScrambledSet_iff {X Y : Type*} [PseudoMetricSpace Y]
    {traj : ℕ → X → Y} {S : Set X} :
    IsTrajectoryScrambledSet traj S ↔ S.Pairwise (IsTrajectoryScrambledPair traj) := by rfl

/-- A trajectory family `traj : ℕ → X → Y` is Li--Yorke chaotic on $D \subseteq X$ if $D$ contains
an uncountable scrambled set. -/
def IsTrajectoryLiYorkeChaoticOn {X Y : Type*} [PseudoMetricSpace Y]
    (traj : ℕ → X → Y) (D : Set X) : Prop :=
  ∃ S ⊆ D, ¬ S.Countable ∧ IsTrajectoryScrambledSet traj S

lemma isTrajectoryLiYorkeChaoticOn_def {X Y : Type*} [PseudoMetricSpace Y]
    (traj : ℕ → X → Y) (D : Set X) :
    IsTrajectoryLiYorkeChaoticOn traj D =
      (∃ S ⊆ D, ¬ S.Countable ∧ IsTrajectoryScrambledSet traj S) := by rfl

@[simp]
lemma isTrajectoryLiYorkeChaoticOn_iff {X Y : Type*} [PseudoMetricSpace Y]
    {traj : ℕ → X → Y} {D : Set X} :
    IsTrajectoryLiYorkeChaoticOn traj D ↔
      ∃ S ⊆ D, ¬ S.Countable ∧ IsTrajectoryScrambledSet traj S := by rfl

/-- Scrambled pair for a non-autonomous system $x_{n+1} = F(x_n, n)$. -/
def IsNonautonomousScrambledPair {X : Type*} [PseudoMetricSpace X]
    (F : X → ℕ → X) (p q : X) : Prop :=
  IsTrajectoryScrambledPair (fun n x ↦ nonautonomousOrbit F x n) p q

lemma isNonautonomousScrambledPair_def {X : Type*} [PseudoMetricSpace X]
    (F : X → ℕ → X) (p q : X) :
    IsNonautonomousScrambledPair F p q =
      IsTrajectoryScrambledPair (fun n x ↦ nonautonomousOrbit F x n) p q := by rfl

@[simp]
lemma isNonautonomousScrambledPair_iff {X : Type*} [PseudoMetricSpace X]
    {F : X → ℕ → X} {p q : X} :
    IsNonautonomousScrambledPair F p q ↔
      (∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
        dist (nonautonomousOrbit F p n) (nonautonomousOrbit F q n) < ε) ∧
        ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N,
          δ ≤ dist (nonautonomousOrbit F p n) (nonautonomousOrbit F q n) := by rfl

/-- Scrambled set for a non-autonomous system $x_{n+1} = F(x_n, n)$. -/
def IsNonautonomousScrambledSet {X : Type*} [PseudoMetricSpace X]
    (F : X → ℕ → X) (S : Set X) : Prop :=
  S.Pairwise (IsNonautonomousScrambledPair F)

@[simp]
lemma isNonautonomousScrambledSet_iff {X : Type*} [PseudoMetricSpace X]
    {F : X → ℕ → X} {S : Set X} :
    IsNonautonomousScrambledSet F S ↔ S.Pairwise (IsNonautonomousScrambledPair F) := by rfl

/-- A non-autonomous dynamical system $x_{n+1} = F(x_n, n)$ is Li--Yorke chaotic on $D \subseteq X$
if $D$ contains an uncountable scrambled set. -/
def IsNonautonomousLiYorkeChaoticOn {X : Type*} [PseudoMetricSpace X]
    (F : X → ℕ → X) (D : Set X) : Prop :=
  ∃ S ⊆ D, ¬ S.Countable ∧ IsNonautonomousScrambledSet F S

@[simp]
lemma isNonautonomousLiYorkeChaoticOn_iff {X : Type*} [PseudoMetricSpace X]
    {F : X → ℕ → X} {D : Set X} :
    IsNonautonomousLiYorkeChaoticOn F D ↔
      ∃ S ⊆ D, ¬ S.Countable ∧ IsNonautonomousScrambledSet F S := by rfl

/-- Global Li--Yorke chaos for a non-autonomous system $x_{n+1} = F(x_n, n)$ on the ambient state
space (`Body/Prelims.tex`, lines 25--27). -/
def IsNonautonomousLiYorkeChaotic {X : Type*} [PseudoMetricSpace X]
    (F : X → ℕ → X) : Prop :=
  ∃ S : Set X, ¬ S.Countable ∧ IsNonautonomousScrambledSet F S

@[simp]
lemma isNonautonomousLiYorkeChaotic_iff {X : Type*} [PseudoMetricSpace X]
    {F : X → ℕ → X} :
    IsNonautonomousLiYorkeChaotic F ↔
      ∃ S : Set X, ¬ S.Countable ∧ IsNonautonomousScrambledSet F S := by rfl

/-- Restricting to a subset implies global non-autonomous Li--Yorke chaos. -/
theorem IsNonautonomousLiYorkeChaoticOn.to_chaotic {X : Type*} [PseudoMetricSpace X]
    {F : X → ℕ → X} {D : Set X} (h : IsNonautonomousLiYorkeChaoticOn F D) :
    IsNonautonomousLiYorkeChaotic F := by
  obtain ⟨S, _, hcnt, hscr⟩ := h
  exact ⟨S, hcnt, hscr⟩

/-- On an autonomous system $F(x, n) = f(x)$, `IsNonautonomousLiYorkeChaoticOn` agrees with
`Dynamics.IsLiYorkeChaoticOn`. -/
theorem isNonautonomousLiYorkeChaoticOn_const_iff {X : Type*} [PseudoMetricSpace X]
    (f : X → X) (D : Set X) :
    IsNonautonomousLiYorkeChaoticOn (fun x _ ↦ f x) D ↔ IsLiYorkeChaoticOn f D := by
  have hpair : IsNonautonomousScrambledPair (fun x _ ↦ f x) = IsMetricLiYorkePair f := by
    ext p q
    simp [isNonautonomousScrambledPair_iff, isMetricLiYorkePair_iff]
  simp [isNonautonomousLiYorkeChaoticOn_iff, isNonautonomousScrambledSet_iff, hpair,
    isLiYorkeChaoticOn_iff, isScrambledSet_iff]

/-- Equivalence between `IsTrajectoryScrambledPair` and the `limsup > 0` / `liminf = 0` norm
criterion of `Body/Prelims.tex` (line 23) for bounded trajectory differences. -/
theorem isTrajectoryScrambledPair_iff_limsup_liminf_norm
    {X E : Type*} [SeminormedAddCommGroup E] {traj : ℕ → X → E} {p q : X}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖traj n p - traj n q‖)) :
    IsTrajectoryScrambledPair traj p q ↔
      0 < limsup (fun n ↦ ‖traj n p - traj n q‖) atTop ∧
        liminf (fun n ↦ ‖traj n p - traj n q‖) atTop = 0 := by
  let d : ℕ → ℝ := fun n ↦ ‖traj n p - traj n q‖
  have hd_nonneg : ∀ n, 0 ≤ d n := fun n ↦ norm_nonneg _
  have hcobdd_sup : IsCoboundedUnder (· ≤ ·) atTop d :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall hd_nonneg)
  have hbdd_inf : IsBoundedUnder (· ≥ ·) atTop d :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hd_nonneg)⟩
  have hcobdd_inf : IsCoboundedUnder (· ≥ ·) atTop d := hbdd.isCobounded_ge
  rw [isTrajectoryScrambledPair_iff]
  simp only [dist_eq_norm]
  constructor
  · rintro ⟨hprox, δ, hδ, hsep⟩
    refine ⟨?_, le_antisymm ?_ (le_liminf_of_le hcobdd_inf (Eventually.of_forall hd_nonneg))⟩
    · have hfreq : ∃ᶠ n in atTop, δ / 2 ≤ d n := by
        rw [frequently_atTop]
        intro N
        obtain ⟨n, hn, hle⟩ := hsep N
        exact ⟨n, hn, by linarith⟩
      exact lt_of_lt_of_le (half_pos hδ) (le_limsup_of_frequently_le hfreq hbdd)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hfreq : ∃ᶠ n in atTop, d n ≤ ε := by
        rw [frequently_atTop]
        intro N
        obtain ⟨n, hn, hlt⟩ := hprox ε hε N
        exact ⟨n, hn, hlt.le⟩
      exact liminf_le_of_frequently_le hfreq hbdd_inf
  · rintro ⟨hsup, hinf⟩
    refine ⟨fun ε hε N ↦ ?_, limsup d atTop / 2, half_pos hsup, fun N ↦ ?_⟩
    · have hlt : liminf d atTop < ε := hinf ▸ hε
      have hfreq := frequently_lt_of_liminf_lt hcobdd_inf hlt
      rw [frequently_atTop] at hfreq
      exact hfreq N
    · have hlt : limsup d atTop / 2 < limsup d atTop := half_lt_self hsup
      have hfreq := frequently_lt_of_lt_limsup hcobdd_sup hlt
      rw [frequently_atTop] at hfreq
      obtain ⟨n, hn, hgt⟩ := hfreq N
      exact ⟨n, hn, hgt.le⟩

/-- **Li--Yorke Period-Three Theorem** (`thm:Li-Yorke`, `Body/Prelims.tex`, lines 30--32):
if $J \subseteq \mathbb{R}$ is an interval (`J.OrdConnected`), $f : \mathbb{R} \to \mathbb{R}$ is
continuous on $J$ with $f(J) \subseteq J$, and $x_0 \in J$ has minimal period $3$ under $f$, then
$f$ is Li--Yorke chaotic on $J$. -/
theorem isLiYorkeChaoticOn_of_minimalPeriod_three {f : ℝ → ℝ} {J : Set ℝ} [hJ : J.OrdConnected]
    (hf : ContinuousOn f J) (hmaps : MapsTo f J J) {x₀ : ℝ} (hx₀ : x₀ ∈ J)
    (hper : minimalPeriod f x₀ = 3) : IsLiYorkeChaoticOn f J := by
  let x₁ := min x₀ (min (f x₀) (f^[2] x₀))
  let x₃ := max x₀ (max (f x₀) (f^[2] x₀))
  have hfx₀ : f x₀ ∈ J := hmaps hx₀
  have hf2x₀ : f^[2] x₀ ∈ J := hmaps hfx₀
  have hx₁_mem : x₁ ∈ J := by
    change min x₀ (min (f x₀) (f^[2] x₀)) ∈ J
    rcases min_cases x₀ (min (f x₀) (f^[2] x₀)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact hx₀
    · rcases min_cases (f x₀) (f^[2] x₀) with ⟨h', _⟩ | ⟨h', _⟩
      · rw [h, h']; exact hfx₀
      · rw [h, h']; exact hf2x₀
  have hx₃_mem : x₃ ∈ J := by
    change max x₀ (max (f x₀) (f^[2] x₀)) ∈ J
    rcases max_cases x₀ (max (f x₀) (f^[2] x₀)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact hx₀
    · rcases max_cases (f x₀) (f^[2] x₀) with ⟨h', _⟩ | ⟨h', _⟩
      · rw [h, h']; exact hfx₀
      · rw [h, h']; exact hf2x₀
  have hI₀_sub : Icc x₁ x₃ ⊆ J := hJ.out hx₁_mem hx₃_mem
  have hK₁_cpt : IsCompact (Icc x₁ x₃ ∪ f '' Icc x₁ x₃) :=
    isCompact_Icc.union (isCompact_Icc.image_of_continuousOn (hf.mono hI₀_sub))
  have hK₁_sub : Icc x₁ x₃ ∪ f '' Icc x₁ x₃ ⊆ J :=
    union_subset hI₀_sub (mapsTo_iff_image_subset.mp (hmaps.mono_left hI₀_sub))
  let K₂ := (Icc x₁ x₃ ∪ f '' Icc x₁ x₃) ∪ f '' (Icc x₁ x₃ ∪ f '' Icc x₁ x₃)
  have hK₂_cpt : IsCompact K₂ :=
    hK₁_cpt.union (hK₁_cpt.image_of_continuousOn (hf.mono hK₁_sub))
  have hK₂_sub : K₂ ⊆ J :=
    union_subset hK₁_sub (mapsTo_iff_image_subset.mp (hmaps.mono_left hK₁_sub))
  have hx₀_I₀ : x₀ ∈ Icc x₁ x₃ := ⟨min_le_left _ _, le_max_left _ _⟩
  have hx₀_K₂ : x₀ ∈ K₂ := Or.inl (Or.inl hx₀_I₀)
  have hK₂_ne : K₂.Nonempty := ⟨x₀, hx₀_K₂⟩
  let u := sInf K₂
  let w := sSup K₂
  have hu_mem : u ∈ J := hK₂_sub (hK₂_cpt.isClosed.csInf_mem hK₂_ne hK₂_cpt.bddBelow)
  have hw_mem : w ∈ J := hK₂_sub (hK₂_cpt.isClosed.csSup_mem hK₂_ne hK₂_cpt.bddAbove)
  have huw_sub : Icc u w ⊆ J := hJ.out hu_mem hw_mem
  have huw : u ≤ w :=
    (csInf_le hK₂_cpt.bddBelow hx₀_K₂).trans (le_csSup hK₂_cpt.bddAbove hx₀_K₂)
  have hK₂_Icc : K₂ ⊆ Icc u w := fun z hz ↦
    ⟨csInf_le hK₂_cpt.bddBelow hz, le_csSup hK₂_cpt.bddAbove hz⟩
  let clamp : ℝ → ℝ := fun x ↦ max u (min w x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x, clamp x ∈ Icc u w := fun _ ↦
    ⟨le_max_left _ _, max_le huw (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc u w, clamp x = x := fun x hx ↦ by
    simp only [clamp, min_eq_right hx.2, max_eq_right hx.1]
  let g : ℝ → ℝ := fun x ↦ f (clamp x)
  have hg_cont : Continuous g := (hf.mono huw_sub).comp_continuous hclamp_cont hclamp_mem
  have hg1 : ∀ x ∈ Icc x₁ x₃, g x = f x := fun x hx ↦
    congrArg f (hclamp_eq x (hK₂_Icc (Or.inl (Or.inl hx))))
  have hg2 : ∀ x ∈ Icc x₁ x₃, g^[2] x = f^[2] x := fun x hx ↦ by
    change g (g x) = f (f x)
    rw [hg1 x hx]
    exact congrArg f (hclamp_eq (f x) (hK₂_Icc (Or.inl (Or.inr (mem_image_of_mem f hx)))))
  have hg3 : ∀ x ∈ Icc x₁ x₃, g^[3] x = f^[3] x := fun x hx ↦ by
    change g (g^[2] x) = f (f^[2] x)
    rw [hg2 x hx]
    have hfx_K₁ : f x ∈ Icc x₁ x₃ ∪ f '' Icc x₁ x₃ := Or.inr (mem_image_of_mem f hx)
    exact congrArg f (hclamp_eq (f (f x)) (hK₂_Icc (Or.inr (mem_image_of_mem f hfx_K₁))))
  have hfx₀_I₀ : f x₀ ∈ Icc x₁ x₃ :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
  have hf2x₀_I₀ : f^[2] x₀ ∈ Icc x₁ x₃ :=
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hper_g : minimalPeriod g x₀ = 3 := by
    have hp3_f : IsPeriodicPt f 3 x₀ := hper ▸ isPeriodicPt_minimalPeriod f x₀
    have hp3_g : IsPeriodicPt g 3 x₀ := by
      change g^[3] x₀ = x₀; rw [hg3 x₀ hx₀_I₀]; exact hp3_f.eq
    refine le_antisymm (hp3_g.minimalPeriod_le (by omega)) ?_
    by_contra! hlt
    have hpos := hp3_g.minimalPeriod_pos (by omega)
    have hmp_eq : minimalPeriod g x₀ = 1 ∨ minimalPeriod g x₀ = 2 := by omega
    rcases hmp_eq with h1 | h2
    · have hfix : IsPeriodicPt f 1 x₀ := by
        change f x₀ = x₀
        have := (isPeriodicPt_minimalPeriod g x₀).eq
        rw [h1, Function.iterate_one, hg1 x₀ hx₀_I₀] at this
        exact this
      have := hfix.minimalPeriod_le Nat.one_pos; omega
    · have hper2 : IsPeriodicPt f 2 x₀ := by
        change f^[2] x₀ = x₀
        have := (isPeriodicPt_minimalPeriod g x₀).eq
        rw [h2, hg2 x₀ hx₀_I₀] at this
        exact this
      have := hper2.minimalPeriod_le (by omega); omega
  obtain ⟨a, b, hh_g, hsub⟩ := exists_horseshoe_iterate_three_of_minimalPeriod_three hg_cont
    hx₀_I₀ hper_g ⟨(hg1 x₀ hx₀_I₀).symm ▸ hfx₀_I₀, (hg2 x₀ hx₀_I₀).symm ▸ hf2x₀_I₀⟩
  have hf3_cont : ContinuousOn (f^[3]) J := by
    have hf2 : ContinuousOn (f^[2]) J := hf.comp hf hmaps
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ']
    exact hf.comp hf2 (hmaps.iterate 2)
  have hh_f : IsIntervalHorseshoe (f^[3]) a b := by
    refine isIntervalHorseshoe_iff.mpr ⟨fun _ _ hij ↦ hh_g.disjoint hij, fun i ↦ hf3_cont.mono
      (((subset_iUnion (fun j : Fin 2 ↦ Icc (a j) (b j)) i).trans hsub).trans hI₀_sub),
      fun i j ↦ ?_⟩
    have hsub_i := (subset_iUnion (fun k : Fin 2 ↦ Icc (a k) (b k)) i).trans hsub
    have himg : f^[3] '' Icc (a i) (b i) = g^[3] '' Icc (a i) (b i) :=
      image_congr fun x hx ↦ (hg3 x (hsub_i hx)).symm
    have hcov := hh_g.intervalCovers i j
    rw [intervalCovers_iff] at hcov ⊢
    rwa [himg]
  exact hh_f.isLiYorkeChaoticOn_fin_two_of_iterate (by omega) (hsub.trans hI₀_sub)

end DynamicalSystems

/-! ### 2. Linear congestion games, the MWU map, and adaptive recurrences -/

section CongestionAndAdaptive

/-- Parameters of a two-strategy non-atomic linear congestion game (`Body/Prelims.tex`, line 33):
total population flow $N > 0$ and linear route cost coefficients $\gamma, \delta > 0$. -/
@[ext]
structure CongestionGame where
  /-- Linear cost coefficient $\gamma > 0$ of the first route. -/
  gamma : ℝ
  /-- Linear cost coefficient $\delta > 0$ of the second route. -/
  delta : ℝ
  /-- Total population flow $N > 0$. -/
  flow : ℝ
  gamma_pos : 0 < gamma
  delta_pos : 0 < delta
  flow_pos : 0 < flow

/-- Cost $c_1(x) = \gamma N x$ suffered on the first action. -/
def CongestionGame.cost1 (G : CongestionGame) (x : ℝ) : ℝ :=
  G.gamma * G.flow * x

lemma CongestionGame.cost1_def (G : CongestionGame) (x : ℝ) :
    G.cost1 x = G.gamma * G.flow * x := by rfl

/-- Cost $c_2(y) = \delta N y$ suffered on the second action when fraction $y = 1 - x$ chooses
it. -/
def CongestionGame.cost2 (G : CongestionGame) (y : ℝ) : ℝ :=
  G.delta * G.flow * y

lemma CongestionGame.cost2_def (G : CongestionGame) (y : ℝ) :
    G.cost2 y = G.delta * G.flow * y := by rfl

/-- Normalized learning rate $a = N \eta (\delta + \gamma)$ matching
$-\eta (c_2(1 - x) - c_1(x)) = a (x - b)$ (`Body/Prelims.tex`, lines 39--50; see
`README.md#formalization-notes` on
the `N \eta / (\delta + \gamma)` typo on line 44). -/
def CongestionGame.normRate (G : CongestionGame) (η : ℝ) : ℝ :=
  G.flow * η * (G.delta + G.gamma)

lemma CongestionGame.normRate_def (G : CongestionGame) (η : ℝ) :
    G.normRate η = G.flow * η * (G.delta + G.gamma) := by rfl

/-- Mixed Nash equilibrium share $b = \frac{\delta}{\delta + \gamma} \in (0, 1)$ on the first
route (`Body/Prelims.tex`, line 44). -/
noncomputable def CongestionGame.eqShare (G : CongestionGame) : ℝ :=
  G.delta / (G.delta + G.gamma)

lemma CongestionGame.eqShare_def (G : CongestionGame) :
    G.eqShare = G.delta / (G.delta + G.gamma) := by rfl

lemma CongestionGame.eqShare_mem_Ioo (G : CongestionGame) : G.eqShare ∈ Ioo 0 1 := by
  have hsum : 0 < G.delta + G.gamma := add_pos G.delta_pos G.gamma_pos
  exact ⟨div_pos G.delta_pos hsum, (div_lt_one hsum).mpr (lt_add_of_pos_right _ G.gamma_pos)⟩

/-- Raw Multiplicative Weights Update step for a congestion game $G$ at learning rate $\eta$
(`Body/Prelims.tex`, lines 38--39). -/
noncomputable def CongestionGame.rawMwuStep (G : CongestionGame) (η x : ℝ) : ℝ :=
  x * Real.exp (-η * G.cost1 x) /
    (x * Real.exp (-η * G.cost1 x) + (1 - x) * Real.exp (-η * G.cost2 (1 - x)))

/-- Parametric Multiplicative Weights Update map (`eq:transform`, `Body/Prelims.tex`, line 49):
$$f(x, a, b) = \frac{x}{x + (1 - x) \exp(a (x - b))}.$$ -/
noncomputable def mwuMap (a b x : ℝ) : ℝ :=
  x / (x + (1 - x) * Real.exp (a * (x - b)))

lemma mwuMap_def (a b x : ℝ) :
    mwuMap a b x = x / (x + (1 - x) * Real.exp (a * (x - b))) := by rfl

/-- Exact reduction of the raw congestion-game MWU step to `mwuMap` (`eq:transform`,
`Body/Prelims.tex`, lines 38--50). -/
theorem rawMwuStep_eq_mwuMap (G : CongestionGame) (η x : ℝ) :
    G.rawMwuStep η x = mwuMap (G.normRate η) G.eqShare x := by
  have hsum : G.delta + G.gamma ≠ 0 := (add_pos G.delta_pos G.gamma_pos).ne'
  have hexp_diff : -η * G.cost2 (1 - x) - (-η * G.cost1 x) =
      G.normRate η * (x - G.eqShare) := by
    simp only [CongestionGame.cost1, CongestionGame.cost2, CongestionGame.normRate,
      CongestionGame.eqShare]
    field_simp [hsum]
    ring
  simp only [CongestionGame.rawMwuStep, mwuMap]
  have hfac : Real.exp (-η * G.cost2 (1 - x)) =
      Real.exp (-η * G.cost1 x) * Real.exp (G.normRate η * (x - G.eqShare)) := by
    rw [← Real.exp_add, ← hexp_diff]; ring_nf
  rw [hfac]
  have hpos : Real.exp (-η * G.cost1 x) ≠ 0 := (Real.exp_pos _).ne'
  have hden : x * Real.exp (-η * G.cost1 x) +
      (1 - x) * (Real.exp (-η * G.cost1 x) * Real.exp (G.normRate η * (x - G.eqShare))) =
      Real.exp (-η * G.cost1 x) *
        (x + (1 - x) * Real.exp (G.normRate η * (x - G.eqShare))) := by ring
  rw [hden, mul_comm x (Real.exp _), mul_div_mul_left _ _ hpos]

/-- Counterexample showing that the quotient formula $a = \frac{N \eta}{\delta + \gamma}$ printed
in `Body/Prelims.tex` line 44 disagrees with `rawMwuStep` in `eq:transform` whenever
$\delta + \gamma \ne 1$ (`README.md#formalization-notes`). -/
theorem counterexample_div_normRate :
    ∃ (G : CongestionGame) (η x : ℝ), 0 < η ∧ x ∈ Ioo (0 : ℝ) 1 ∧
      G.rawMwuStep η x ≠ mwuMap (G.flow * η / (G.delta + G.gamma)) G.eqShare x := by
  let G : CongestionGame :=
    { gamma := 1, delta := 1, flow := 1,
      gamma_pos := zero_lt_one, delta_pos := zero_lt_one, flow_pos := zero_lt_one }
  refine ⟨G, 1, 1 / 4, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [rawMwuStep_eq_mwuMap]
  have hrate : G.normRate 1 = 2 := by simp [G, CongestionGame.normRate]; norm_num
  have hdiv : G.flow * 1 / (G.delta + G.gamma) = 1 / 2 := by simp [G]; norm_num
  have heq : G.eqShare = 1 / 2 := by simp [G, CongestionGame.eqShare]; norm_num
  rw [hrate, hdiv, heq]
  intro h
  simp only [mwuMap_def] at h
  have hd1 : (0 : ℝ) < 1 / 4 + (1 - 1 / 4) * Real.exp (2 * (1 / 4 - 1 / 2)) :=
    add_pos (by norm_num) (mul_pos (by norm_num) (Real.exp_pos _))
  have hd2 : (0 : ℝ) < 1 / 4 + (1 - 1 / 4) * Real.exp (1 / 2 * (1 / 4 - 1 / 2)) :=
    add_pos (by norm_num) (mul_pos (by norm_num) (Real.exp_pos _))
  have heq_den : 1 / 4 + (1 - 1 / 4) * Real.exp (2 * (1 / 4 - 1 / 2)) =
      1 / 4 + (1 - 1 / 4) * Real.exp (1 / 2 * (1 / 4 - 1 / 2)) := by
    have := (div_eq_div_iff hd1.ne' hd2.ne').mp h
    linarith
  have hexp_eq : Real.exp (2 * (1 / 4 - 1 / 2)) = Real.exp (1 / 2 * (1 / 4 - 1 / 2)) := by
    linarith
  have := Real.exp_injective hexp_eq
  linarith

/-- Coupled state `(x_n, a_n, S_n)` of the normalized pseudo-regret adaptive MWU dynamics
(`Body/Prelims.tex`, lines 76--80), where $S_n = \sum_{i=0}^{n-1} a_i (x_i - b)$. -/
noncomputable def dynTriple (b : ℝ) (g : ℝ → ℝ) (a₀ x₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (x₀, a₀, 0)
  | n + 1 =>
    let st := dynTriple b g a₀ x₀ n
    let S' := st.2.2 + st.2.1 * (st.1 - b)
    (mwuMap st.2.1 b st.1, g (S' / ((n : ℝ) + 1)), S')

/-- Strategy iterate $x_n(x_0, a_0)$ under the adaptive MWU rule (`Body/Prelims.tex`, line 77). -/
noncomputable def dynIter (b : ℝ) (g : ℝ → ℝ) (a₀ : ℝ) (n : ℕ) (x₀ : ℝ) : ℝ :=
  (dynTriple b g a₀ x₀ n).1

/-- Adaptive normalized learning rate $a_n(x_0, a_0)$ (`Body/Prelims.tex`, line 78). -/
noncomputable def dynRate (b : ℝ) (g : ℝ → ℝ) (a₀ : ℝ) (n : ℕ) (x₀ : ℝ) : ℝ :=
  (dynTriple b g a₀ x₀ n).2.1

/-- Cumulative weighted deviation $\sum_{i=0}^{n-1} a_i (x_i - b)$. -/
noncomputable def dynCumSum (b : ℝ) (g : ℝ → ℝ) (a₀ : ℝ) (n : ℕ) (x₀ : ℝ) : ℝ :=
  (dynTriple b g a₀ x₀ n).2.2

@[simp]
lemma dynIter_zero (b : ℝ) (g : ℝ → ℝ) (a₀ x₀ : ℝ) : dynIter b g a₀ 0 x₀ = x₀ := by rfl

@[simp]
lemma dynRate_zero (b : ℝ) (g : ℝ → ℝ) (a₀ x₀ : ℝ) : dynRate b g a₀ 0 x₀ = a₀ := by rfl

@[simp]
lemma dynCumSum_zero (b : ℝ) (g : ℝ → ℝ) (a₀ x₀ : ℝ) : dynCumSum b g a₀ 0 x₀ = 0 := by rfl

@[simp]
lemma dynIter_succ (b : ℝ) (g : ℝ → ℝ) (a₀ : ℝ) (n : ℕ) (x₀ : ℝ) :
    dynIter b g a₀ (n + 1) x₀ = mwuMap (dynRate b g a₀ n x₀) b (dynIter b g a₀ n x₀) := by rfl

@[simp]
lemma dynCumSum_succ (b : ℝ) (g : ℝ → ℝ) (a₀ : ℝ) (n : ℕ) (x₀ : ℝ) :
    dynCumSum b g a₀ (n + 1) x₀ =
      dynCumSum b g a₀ n x₀ + dynRate b g a₀ n x₀ * (dynIter b g a₀ n x₀ - b) := by rfl

@[simp]
lemma dynRate_succ (b : ℝ) (g : ℝ → ℝ) (a₀ : ℝ) (n : ℕ) (x₀ : ℝ) :
    dynRate b g a₀ (n + 1) x₀ = g (dynCumSum b g a₀ (n + 1) x₀ / ((n : ℝ) + 1)) := by rfl

lemma dynCumSum_eq_sum (b : ℝ) (g : ℝ → ℝ) (a₀ : ℝ) (n : ℕ) (x₀ : ℝ) :
    dynCumSum b g a₀ n x₀ =
      ∑ i ∈ Finset.range n, dynRate b g a₀ i x₀ * (dynIter b g a₀ i x₀ - b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [dynCumSum_succ, ih, Finset.sum_range_succ]

/-- Normalized two-dimensional non-autonomous state update $(x_n, r_n) \mapsto (x_{n+1}, r_{n+1})$
on `EuclideanSpace ℝ (Fin 2)` (`Body/Prelims.tex`, lines 66--79). -/
noncomputable def normAdaptiveStep (b : ℝ) (g : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![mwuMap (g (z 1)) b (z 0),
    ((n : ℝ) * z 1 + g (z 1) * (z 0 - b)) / ((n : ℝ) + 1)]

@[simp]
lemma normAdaptiveStep_apply (b : ℝ) (g : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    normAdaptiveStep b g z n =
      WithLp.toLp 2 ![mwuMap (g (z 1)) b (z 0),
        ((n : ℝ) * z 1 + g (z 1) * (z 0 - b)) / ((n : ℝ) + 1)] := by rfl

/-- Unnormalized congestion-game two-dimensional non-autonomous state update (`eq:old-update`,
`Body/Prelims.tex`, lines 65--68) on `EuclideanSpace ℝ (Fin 2)` with rate-adaptation function
$h : \mathbb{R} \to \mathbb{R}$ ($\eta_n = h(r_n)$). -/
noncomputable def congestionAdaptiveStep (G : CongestionGame) (h : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![mwuMap (G.normRate (h (z 1))) G.eqShare (z 0),
    ((n : ℝ) * z 1 + h (z 1) * (G.cost1 (z 0) - G.cost2 (1 - z 0))) / ((n : ℝ) + 1)]

@[simp]
lemma congestionAdaptiveStep_apply (G : CongestionGame) (h : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    congestionAdaptiveStep G h z n =
      WithLp.toLp 2 ![mwuMap (G.normRate (h (z 1))) G.eqShare (z 0),
        ((n : ℝ) * z 1 + h (z 1) * (G.cost1 (z 0) - G.cost2 (1 - z 0))) / ((n : ℝ) + 1)] := by rfl

/-- Exact equivalence between `congestionAdaptiveStep` (`eq:old-update`) and the normalized
two-dimensional system `normAdaptiveStep` under $g(r) = N h(r) (\delta + \gamma)$ and
$b = \delta / (\delta + \gamma)$. -/
theorem congestionAdaptiveStep_eq_normAdaptiveStep (G : CongestionGame) (h : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    congestionAdaptiveStep G h z n =
      normAdaptiveStep G.eqShare (fun r ↦ G.normRate (h r)) z n := by
  have hsum : G.delta + G.gamma ≠ 0 := (add_pos G.delta_pos G.gamma_pos).ne'
  have hcoord :
      h (z 1) * (G.cost1 (z 0) - G.cost2 (1 - z 0)) =
        G.normRate (h (z 1)) * (z 0 - G.eqShare) := by
    simp only [CongestionGame.cost1_def, CongestionGame.cost2_def,
      CongestionGame.normRate_def, CongestionGame.eqShare_def]
    field_simp [hsum]
    ring
  rw [congestionAdaptiveStep_apply, normAdaptiveStep_apply, hcoord]

/-- General varying-step-size MWU iterate $x_{n+1}(x_0) = f(x_n(x_0), a_n(x_0), b)$ driven by an
arbitrary sequence of rate maps `aSeq : ℕ → ℝ → ℝ` (Remark 4.8 and Corollary 5.5). -/
noncomputable def varRateIter (b : ℝ) (aSeq : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x₀ => x₀
  | n + 1, x₀ => mwuMap (aSeq n x₀) b (varRateIter b aSeq n x₀)

@[simp]
lemma varRateIter_zero (b : ℝ) (aSeq : ℕ → ℝ → ℝ) (x₀ : ℝ) :
    varRateIter b aSeq 0 x₀ = x₀ := by rfl

@[simp]
lemma varRateIter_succ (b : ℝ) (aSeq : ℕ → ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    varRateIter b aSeq (n + 1) x₀ = mwuMap (aSeq n x₀) b (varRateIter b aSeq n x₀) := by rfl

lemma dynIter_eq_varRateIter (b : ℝ) (g : ℝ → ℝ) (a₀ : ℝ) (n : ℕ) (x₀ : ℝ) :
    dynIter b g a₀ n x₀ = varRateIter b (dynRate b g a₀) n x₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dynIter_succ, varRateIter_succ, ih]

/-- Two non-degenerate compact subintervals $J = [u_1, v_1], K = [u_2, v_2] \subseteq I$ form a
turbulent pair for $f$ on $I$ if they share at most one point and
$J \cup K \subseteq f(J) \cap f(K)$ (`Body/Turbulence.tex`, lines 6--9). -/
def IsTurbulentPairOn (f : ℝ → ℝ) (I J K : Set ℝ) : Prop :=
  (∃ u₁ v₁ : ℝ, u₁ < v₁ ∧ J = Icc u₁ v₁) ∧
    (∃ u₂ v₂ : ℝ, u₂ < v₂ ∧ K = Icc u₂ v₂) ∧
    J ⊆ I ∧ K ⊆ I ∧ (J ∩ K).Subsingleton ∧ J ∪ K ⊆ f '' J ∩ f '' K

lemma isTurbulentPairOn_iff {f : ℝ → ℝ} {I J K : Set ℝ} :
    IsTurbulentPairOn f I J K ↔
      (∃ u₁ v₁ : ℝ, u₁ < v₁ ∧ J = Icc u₁ v₁) ∧
        (∃ u₂ v₂ : ℝ, u₂ < v₂ ∧ K = Icc u₂ v₂) ∧
        J ⊆ I ∧ K ⊆ I ∧ (J ∩ K).Subsingleton ∧ J ∪ K ⊆ f '' J ∩ f '' K := by rfl

/-- Strict turbulent pair: compact non-degenerate disjoint subintervals $J, K \subseteq I$ with
$J \cup K \subseteq f(J) \cap f(K)$ (`Body/Turbulence.tex`, line 8). -/
def IsStrictlyTurbulentPairOn (f : ℝ → ℝ) (I J K : Set ℝ) : Prop :=
  (∃ u₁ v₁ : ℝ, u₁ < v₁ ∧ J = Icc u₁ v₁) ∧
    (∃ u₂ v₂ : ℝ, u₂ < v₂ ∧ K = Icc u₂ v₂) ∧
    J ⊆ I ∧ K ⊆ I ∧ Disjoint J K ∧ J ∪ K ⊆ f '' J ∩ f '' K

lemma isStrictlyTurbulentPairOn_iff {f : ℝ → ℝ} {I J K : Set ℝ} :
    IsStrictlyTurbulentPairOn f I J K ↔
      (∃ u₁ v₁ : ℝ, u₁ < v₁ ∧ J = Icc u₁ v₁) ∧
        (∃ u₂ v₂ : ℝ, u₂ < v₂ ∧ K = Icc u₂ v₂) ∧
        J ⊆ I ∧ K ⊆ I ∧ Disjoint J K ∧ J ∪ K ⊆ f '' J ∩ f '' K := by rfl

/-- A map $f$ is turbulent on $I$ if $f$ is continuous on $I$ with $f(I) \subseteq I$ and admits a
turbulent pair (`Body/Turbulence.tex`, lines 6--9). -/
def IsTurbulentOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContinuousOn f I ∧ MapsTo f I I ∧ ∃ J K : Set ℝ, IsTurbulentPairOn f I J K

lemma isTurbulentOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsTurbulentOn f I ↔
      ContinuousOn f I ∧ MapsTo f I I ∧ ∃ J K : Set ℝ, IsTurbulentPairOn f I J K := by rfl

/-- A map $f$ is strictly turbulent on $I$ if $f$ is continuous on $I$ with $f(I) \subseteq I$ and
admits a disjoint turbulent pair (`Body/Turbulence.tex`, line 8). -/
def IsStrictlyTurbulentOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContinuousOn f I ∧ MapsTo f I I ∧ ∃ J K : Set ℝ, IsStrictlyTurbulentPairOn f I J K

lemma isStrictlyTurbulentOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsStrictlyTurbulentOn f I ↔
      ContinuousOn f I ∧ MapsTo f I I ∧
        ∃ J K : Set ℝ, IsStrictlyTurbulentPairOn f I J K := by rfl

theorem IsStrictlyTurbulentOn.isTurbulentOn {f : ℝ → ℝ} {I : Set ℝ}
    (h : IsStrictlyTurbulentOn f I) : IsTurbulentOn f I := by
  obtain ⟨hf, hmaps, J, K, hJ, hK, hJI, hKI, hdisj, hcov⟩ := h
  exact ⟨hf, hmaps, J, K, hJ, hK, hJI, hKI,
    fun x hx _ _ ↦ (disjoint_left.mp hdisj hx.1 hx.2).elim, hcov⟩

end CongestionAndAdaptive

end Papers.arxiv_2306_01032
