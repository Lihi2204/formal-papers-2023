module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeraoulia Rafik, "Amazing behavior and
   transition to chaos of some sequences using Collatz like problems and Quibic duffing",
   arXiv:2302.01904 (v1), https://arxiv.org/abs/2302.01904v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Collatz.Basic
public import PaperLib.NumberTheory.Collatz.StoppingTime
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Collatz-Like Maps, the $\sqrt{2}$ Parity Map, and Cycle/Basin Structure

This module formalizes Sections 1 and 2 of Zeraoulia Rafik, *"Amazing behavior and transition to
chaos of some sequences using Collatz like problems and Quibic duffing"* (`arXiv:2302.01904v1`),
under standard Lean axioms:

1. **Collatz-like, borderline, and acceptable maps**: `collatzDriftTerm`, `shiftedCollatzDriftTerm`,
   `IsCollatzLikeMap`, `IsBorderlineCollatzLikeMap`, and `IsAcceptableCollatzMap` (with orbit
   finiteness and conditional `Nat.CollatzConjecture` bridges for `Nat.collatzClassicStep` and
   `Nat.collatzStep`), plus `borderlineFamilyMap` ($f_\alpha$) and `acceptableAlphaSet` ($S$) with
   explicit witnesses $1 \in S$ and $1/2 \in S$.
2. **Sharp characterization of $f_\alpha$ and tail-shifted drift**: exact counterexamples for
   $\alpha > 1$ (including $\alpha = \sqrt{2}$) and $\alpha < 1/2$, the iff characterization
   `IsBorderlineCollatzLikeMap (borderlineFamilyMap α) ↔ 1/2 ≤ α ∧ α ≤ 1`, and convergence of
   `shiftedCollatzDriftTerm (borderlineFamilyMap α) r₀` to $1$ for every $\alpha > 0$.
3. **The $\sqrt{2}$ map and computable integer reduction**: `sqrtTwoCollatzMap`, its equality with
   `borderlineFamilyMap (1 / √2)` and borderline Collatz-like proof, and its exact equivalence with
   the integer map `sqrtTwoCollatzStep`.
4. **Orbit of $73$, parity proportions, and open questions**: `orbit73Prefix`, `orbitEvenProb` and
   `orbitOddProb` at $m = 10, 100$, the growth-parity law $\delta^2 4^\alpha = 2 \iff \delta =
   \sqrt{2}^{1 - 2\alpha}$, and `Orbit73AperiodicQuestion`, `OrbitDivergenceDensityOneQuestion`,
   and `OrbitAperiodicCofiniteQuestion`.
5. **Known cycles, global basins, and $n < 100$ classification**: exact minimal periods $1, 1, 5,
   33$ for $0$, $1$, `cycle5List`, and `cycle33List`; the $n = 5$ omission in `paperBasin5List`;
   global basin identities on $\mathbb{N}$ for $\{0\}$, `basin1Set`, and `basin5Set`; and complete
   eventual-periodicity verification for all $n < 100$ with $n \ne 73$.

## Main declarations

- `Papers.arxiv_2302_01904.collatzDriftTerm`, `Papers.arxiv_2302_01904.shiftedCollatzDriftTerm`,
  `Papers.arxiv_2302_01904.IsCollatzLikeMap`,
  `Papers.arxiv_2302_01904.IsBorderlineCollatzLikeMap`,
  `Papers.arxiv_2302_01904.IsAcceptableCollatzMap`.
- `Papers.arxiv_2302_01904.borderlineFamilyMap`, `Papers.arxiv_2302_01904.acceptableAlphaSet`,
  `Papers.arxiv_2302_01904.one_mem_acceptableAlphaSet`,
  `Papers.arxiv_2302_01904.one_half_mem_acceptableAlphaSet`,
  `Papers.arxiv_2302_01904.isBorderlineCollatzLikeMap_borderlineFamilyMap_iff`,
  `Papers.arxiv_2302_01904.exists_tendsto_shiftedCollatzDriftTerm_borderlineFamilyMap`.
- `Papers.arxiv_2302_01904.sqrtTwoCollatzMap`, `Papers.arxiv_2302_01904.sqrtTwoCollatzStep`,
  `Papers.arxiv_2302_01904.sqrtTwoCollatzMap_eq_step`,
  `Papers.arxiv_2302_01904.isBorderlineCollatzLikeMap_sqrtTwoCollatzMap`.
- `Papers.arxiv_2302_01904.orbit73Prefix`, `Papers.arxiv_2302_01904.orbitEvenProb`,
  `Papers.arxiv_2302_01904.orbitOddProb`, `Papers.arxiv_2302_01904.IsSqrtTwoAperiodic`,
  `Papers.arxiv_2302_01904.Orbit73AperiodicQuestion`,
  `Papers.arxiv_2302_01904.OrbitDivergenceDensityOneQuestion`,
  `Papers.arxiv_2302_01904.OrbitAperiodicCofiniteQuestion`.
- `Papers.arxiv_2302_01904.cycle5List`, `Papers.arxiv_2302_01904.cycle33List`,
  `Papers.arxiv_2302_01904.basin1Set`, `Papers.arxiv_2302_01904.paperBasin5List`,
  `Papers.arxiv_2302_01904.basin5Set`,
  `Papers.arxiv_2302_01904.five_counterexample_paperBasin5List`,
  `Papers.arxiv_2302_01904.setOf_reaches_zero_eq`,
  `Papers.arxiv_2302_01904.setOf_reaches_one_eq`,
  `Papers.arxiv_2302_01904.setOf_reaches_cycle5_eq`,
  `Papers.arxiv_2302_01904.reaches_known_cycle_of_lt_100`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.01904v1`), Section 1 (107–149):
  classical $3n + 1$ (`isAcceptableCollatzMap_collatzClassicStep_of_collatzConjecture`,
  `isAcceptableCollatzMap_collatzStep_of_collatzConjecture`), Definition 1.1 eqs. `(1)`–`(2)`
  (`collatzDriftTerm`, `IsCollatzLikeMap`, `IsBorderlineCollatzLikeMap`, `IsAcceptableCollatzMap`,
  `borderlineFamilyMap`, `acceptableAlphaSet`,
  `isBorderlineCollatzLikeMap_borderlineFamilyMap_iff`), and the $\sqrt{2}$ map
  (`sqrtTwoCollatzMap`, `isBorderlineCollatzLikeMap_sqrtTwoCollatzMap`).
- `templateArxiv.tex` (`arXiv:2302.01904v1`), Section 2 (151–239):
  orbit of $73$ (`orbit73Prefix`, `sqrtTwoCollatzMap_iterate_73_eq_prefix`), parity proportions and
  growth law (`orbitEvenProb`, `orbitOddProb`, `orbitEvenProb_73_10`, `orbitEvenProb_73_100`,
  `sq_mul_four_rpow_eq_two_iff`), open questions (`Orbit73AperiodicQuestion`,
  `OrbitDivergenceDensityOneQuestion`, `OrbitAperiodicCofiniteQuestion`), and cycles/basins
  (`cycle5List`, `cycle33List`, `basin1Set`, `basin5Set`, `setOf_reaches_cycle5_eq`,
  `reaches_known_cycle_of_lt_100`).

## Formalization Notes

1. **Unshifted $r = 1$ drift product in Definition 1.1 (`arXiv:2302.01904v1`, lines 126–135)**:
   For $\alpha > 1$ (including $\alpha = \sqrt{2}$), $f_\alpha(1) = \lfloor 1/\alpha \rfloor = 0$;
   for $0 < \alpha < 1/2$, $f_\alpha(2) = \lfloor 2\alpha \rfloor = 0$. Hence the unshifted $r = 1$
   drift product vanishes identically for $n \ge 1$ (resp. $n \ge 2$) and tends to $0 \ne 1$. The
   unshifted product tends to $1$ iff $\alpha \in [1/2, 1]$ (including $\alpha = 1/\sqrt{2}$,
   matching `sqrtTwoCollatzMap`), while the tail-shifted product tends to $1$ for all $\alpha > 0$.
2. **Omission of $n = 5$ from the 5-cycle basin list (`arXiv:2302.01904v1`, Section 2, line 227)**:
   Line 227 omits $n = 5$ from the integers $< 10000$ reaching $(5, 7, 9, 12, 8)$
   (`five_counterexample_paperBasin5List`); restoring $5$ yields `basin5Set`, the exact global basin
   on all of $\mathbb{N}$ (`setOf_reaches_cycle5_eq`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2302_01904

/-! ### 1. Geometric-Mean Drift, Collatz-Like Maps, and Acceptable Maps -/

/-- The geometric-mean drift term $\left(\prod_{r=1}^n \frac{f(r)}{r}\right)^{1/n}$ measuring the
average multiplicative ratio of a map $f : \mathbb{N} \to \mathbb{N}$ over $\{1, \dots, n\}$. -/
noncomputable def collatzDriftTerm (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  (∏ r ∈ Finset.Icc 1 n, ((f r : ℝ) / (r : ℝ))) ^ ((n : ℝ)⁻¹)

lemma collatzDriftTerm_def (f : ℕ → ℕ) (n : ℕ) :
    collatzDriftTerm f n = (∏ r ∈ Finset.Icc 1 n, ((f r : ℝ) / (r : ℝ))) ^ ((n : ℝ)⁻¹) := rfl

@[simp, grind =]
theorem collatzDriftTerm_apply (f : ℕ → ℕ) (n : ℕ) :
    collatzDriftTerm f n = (∏ r ∈ Finset.Icc 1 n, ((f r : ℝ) / (r : ℝ))) ^ ((n : ℝ)⁻¹) := rfl

/-- At $n = 0$, the geometric-mean drift term evaluates to $1$. -/
theorem collatzDriftTerm_zero (f : ℕ → ℕ) : collatzDriftTerm f 0 = 1 := by simp

/-- Every geometric-mean drift term `collatzDriftTerm f n` is nonnegative. -/
theorem collatzDriftTerm_nonneg (f : ℕ → ℕ) (n : ℕ) : 0 ≤ collatzDriftTerm f n :=
  Real.rpow_nonneg
    (Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _

/-- If $f(r_0) = 0$ for some $1 \le r_0 \le n$, then `collatzDriftTerm f n = 0`. -/
theorem collatzDriftTerm_eq_zero_of_apply_eq_zero {f : ℕ → ℕ} {r₀ n : ℕ}
    (hr₁ : 1 ≤ r₀) (hrn : r₀ ≤ n) (hf : f r₀ = 0) : collatzDriftTerm f n = 0 := by
  rw [collatzDriftTerm_def]
  have hprod : (∏ r ∈ Finset.Icc 1 n, ((f r : ℝ) / (r : ℝ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hr₁, hrn⟩) (by simp [hf])
  rw [hprod, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

/-- Tail-shifted geometric-mean drift term $\left(\prod_{r=r_0}^n \frac{f(r)}{r}\right)^{1/n}$
starting at $r = r_0$, avoiding finitely many small-$r$ zeros of $f$. -/
noncomputable def shiftedCollatzDriftTerm (f : ℕ → ℕ) (r₀ n : ℕ) : ℝ :=
  (∏ r ∈ Finset.Icc r₀ n, ((f r : ℝ) / (r : ℝ))) ^ ((n : ℝ)⁻¹)

lemma shiftedCollatzDriftTerm_def (f : ℕ → ℕ) (r₀ n : ℕ) :
    shiftedCollatzDriftTerm f r₀ n =
      (∏ r ∈ Finset.Icc r₀ n, ((f r : ℝ) / (r : ℝ))) ^ ((n : ℝ)⁻¹) := rfl

@[simp, grind =]
theorem shiftedCollatzDriftTerm_one (f : ℕ → ℕ) (n : ℕ) :
    shiftedCollatzDriftTerm f 1 n = collatzDriftTerm f n := rfl

/-- A map $f : \mathbb{N} \to \mathbb{N}$ is **Collatz-like** if its geometric-mean drift term
converges as $n \to \infty$ to a nonzero limit $L \le 1$. -/
def IsCollatzLikeMap (f : ℕ → ℕ) : Prop :=
  ∃ L : ℝ, L ≠ 0 ∧ L ≤ 1 ∧ Filter.Tendsto (collatzDriftTerm f) Filter.atTop (nhds L)

lemma isCollatzLikeMap_def (f : ℕ → ℕ) :
    IsCollatzLikeMap f =
      (∃ L : ℝ, L ≠ 0 ∧ L ≤ 1 ∧ Filter.Tendsto (collatzDriftTerm f) Filter.atTop (nhds L)) := rfl

@[simp, grind =]
theorem isCollatzLikeMap_iff {f : ℕ → ℕ} :
    IsCollatzLikeMap f ↔
      ∃ L : ℝ, L ≠ 0 ∧ L ≤ 1 ∧ Filter.Tendsto (collatzDriftTerm f) Filter.atTop (nhds L) := Iff.rfl

/-- Because `collatzDriftTerm f` is nonnegative, `IsCollatzLikeMap f` is equivalent to convergence
to a limit $L \in (0, 1]$. -/
theorem isCollatzLikeMap_iff_pos {f : ℕ → ℕ} :
    IsCollatzLikeMap f ↔
      ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ Filter.Tendsto (collatzDriftTerm f) Filter.atTop (nhds L) := by
  rw [isCollatzLikeMap_iff]
  exact exists_congr fun L ↦ ⟨fun ⟨hne, hle, ht⟩ ↦
    ⟨lt_of_le_of_ne (ge_of_tendsto' ht (collatzDriftTerm_nonneg f)) hne.symm, hle, ht⟩,
    fun ⟨hp, hle, ht⟩ ↦ ⟨hp.ne', hle, ht⟩⟩

/-- A map $f : \mathbb{N} \to \mathbb{N}$ is **borderline Collatz-like** if its geometric-mean
drift term converges to $1$ as $n \to \infty$. -/
def IsBorderlineCollatzLikeMap (f : ℕ → ℕ) : Prop :=
  Filter.Tendsto (collatzDriftTerm f) Filter.atTop (nhds 1)

lemma isBorderlineCollatzLikeMap_def (f : ℕ → ℕ) :
    IsBorderlineCollatzLikeMap f = Filter.Tendsto (collatzDriftTerm f) Filter.atTop (nhds 1) := rfl

@[simp, grind =]
theorem isBorderlineCollatzLikeMap_iff {f : ℕ → ℕ} :
    IsBorderlineCollatzLikeMap f ↔ Filter.Tendsto (collatzDriftTerm f) Filter.atTop (nhds 1) :=
  Iff.rfl

/-- Every borderline Collatz-like map is Collatz-like (with limit $L = 1$). -/
theorem IsBorderlineCollatzLikeMap.isCollatzLikeMap {f : ℕ → ℕ}
    (h : IsBorderlineCollatzLikeMap f) : IsCollatzLikeMap f :=
  ⟨1, one_ne_zero, le_rfl, h⟩

/-- The identity map on $\mathbb{N}$ is borderline Collatz-like. -/
theorem isBorderlineCollatzLikeMap_id : IsBorderlineCollatzLikeMap id := by
  rw [isBorderlineCollatzLikeMap_iff]
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  rw [collatzDriftTerm_def]
  have hprod : (∏ r ∈ Finset.Icc 1 n, (((id r : ℕ) : ℝ) / (r : ℝ))) = 1 :=
    Finset.prod_eq_one fun r hr ↦
      div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hr).1))
  rw [hprod, Real.one_rpow]

/-- A map $f : \mathbb{N} \to \mathbb{N}$ is **acceptable** if every positive integer $n > 0$
eventually enters a cycle: $\exists m > 0, \exists r > 0, f^{\circ(m+r)}(n) = f^{\circ m}(n)$. -/
def IsAcceptableCollatzMap (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ m > 0, ∃ r > 0, f^[m + r] n = f^[m] n

lemma isAcceptableCollatzMap_def (f : ℕ → ℕ) :
    IsAcceptableCollatzMap f = (∀ n : ℕ, 0 < n → ∃ m > 0, ∃ r > 0, f^[m + r] n = f^[m] n) := rfl

@[simp, grind =]
theorem isAcceptableCollatzMap_iff {f : ℕ → ℕ} :
    IsAcceptableCollatzMap f ↔ ∀ n : ℕ, 0 < n → ∃ m > 0, ∃ r > 0, f^[m + r] n = f^[m] n := Iff.rfl

/-- Allowing $m = 0$ in eventual periodicity yields an equivalent characterization of
`IsAcceptableCollatzMap`, since applying $f$ once shifts $m \mapsto m + 1 > 0$. -/
theorem isAcceptableCollatzMap_iff_eventually_periodic {f : ℕ → ℕ} :
    IsAcceptableCollatzMap f ↔ ∀ n : ℕ, 0 < n → ∃ m r : ℕ, 0 < r ∧ f^[m + r] n = f^[m] n := by
  rw [isAcceptableCollatzMap_iff]
  refine forall₂_congr fun n _ ↦ ⟨fun ⟨m, _, r, hr, h⟩ ↦ ⟨m, r, hr, h⟩, fun ⟨m, r, hr, h⟩ ↦ ?_⟩
  exact ⟨m + 1, by omega, r, hr,
    by simpa only [← Function.iterate_succ_apply', Nat.add_right_comm m 1 r] using congrArg f h⟩

/-- `IsAcceptableCollatzMap f` holds if and only if the forward orbit
$\{f^{\circ k}(n) : k \in \mathbb{N}\}$ is finite for every positive integer $n > 0$. -/
theorem isAcceptableCollatzMap_iff_finite_orbit {f : ℕ → ℕ} :
    IsAcceptableCollatzMap f ↔ ∀ n : ℕ, 0 < n → (Set.range fun k : ℕ ↦ f^[k] n).Finite := by
  rw [isAcceptableCollatzMap_iff_eventually_periodic]
  refine forall₂_congr fun n _ ↦ ⟨?_, fun hfin ↦ ?_⟩
  · rintro ⟨m, r, hr, heq⟩
    have hper : Function.IsPeriodicPt f r (f^[m] n) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm, heq]
    refine ((Finset.range (m + r)).image fun i ↦ f^[i] n).finite_toSet.subset ?_
    rintro _ ⟨k, rfl⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    by_cases hkm : k < m
    · exact ⟨k, by omega, rfl⟩
    · have hmod_lt : (k - m) % r < r := Nat.mod_lt _ hr
      have hk_eq : k = (k - m) + m := by omega
      refine ⟨m + (k - m) % r, by omega, ?_⟩
      rw [add_comm m ((k - m) % r), Function.iterate_add_apply, hper.iterate_mod_apply (k - m),
        ← Function.iterate_add_apply, ← hk_eq]
  · have hnot_inj : ¬ Function.Injective (fun k : ℕ ↦ f^[k] n) := fun hinj ↦ by
      have huniv : (fun k ↦ f^[k] n) ⁻¹' Set.range (fun k ↦ f^[k] n) = Set.univ :=
        Set.preimage_range (fun k ↦ f^[k] n)
      exact Set.infinite_univ (huniv ▸ hfin.preimage hinj.injOn)
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact ⟨a, b - a, by omega, by rw [Nat.add_sub_of_le hab.le, hab_eq]⟩
    · exact absurd rfl hab_ne
    · exact ⟨b, a - b, by omega, by rw [Nat.add_sub_of_le hba.le, hab_eq]⟩

section
open PaperLib

/-- Conditional bridge to the classical $3n + 1$ problem: under `Nat.CollatzConjecture`, the
unaccelerated Collatz map `Nat.collatzClassicStep` is an acceptable map. -/
theorem isAcceptableCollatzMap_collatzClassicStep_of_collatzConjecture
    (h : Nat.CollatzConjecture) : IsAcceptableCollatzMap Nat.collatzClassicStep := by
  rw [isAcceptableCollatzMap_iff_eventually_periodic]
  intro n hn
  obtain ⟨k, hk⟩ := (Nat.collatzConjecture_iff_classic.mp h) n hn
  have hcyc : Nat.collatzClassicStep^[3] 1 = 1 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      Nat.collatzClassicStep_one, show (4 : ℕ) = 2 * 2 by rfl, Nat.collatzClassicStep_two_mul,
      Nat.collatzClassicStep_two]
  exact ⟨k, 3, by omega, by rw [add_comm k 3, Function.iterate_add_apply, hk, hcyc]⟩

/-- Conditional bridge to the shortcut $3n + 1$ map: under `Nat.CollatzConjecture`,
`Nat.collatzStep` is an acceptable map. -/
theorem isAcceptableCollatzMap_collatzStep_of_collatzConjecture
    (h : Nat.CollatzConjecture) : IsAcceptableCollatzMap Nat.collatzStep := by
  rw [isAcceptableCollatzMap_iff]
  intro n hn
  obtain ⟨k, hk1, hk⟩ := Nat.collatzConjecture_iff.mp h n hn
  exact ⟨k, hk1, 2, by omega,
    by rw [add_comm k 2, Function.iterate_add_apply, hk, Nat.collatzStep_iterate_two_mul_one 1]⟩

end

/-! ### 2. The Parameterized Family $f_\alpha$, Acceptable Set $S$, and Sharp Drift Theorems -/

/-- The parameterized parity-floor map $f_\alpha : \mathbb{N} \to \mathbb{N}$ sending even $n$ to
$\lfloor n \alpha \rfloor$ and odd $n$ to $\lfloor n / \alpha \rfloor$. -/
noncomputable def borderlineFamilyMap (α : ℝ) (n : ℕ) : ℕ :=
  if Even n then ⌊(n : ℝ) * α⌋₊ else ⌊(n : ℝ) / α⌋₊

lemma borderlineFamilyMap_def (α : ℝ) (n : ℕ) :
    borderlineFamilyMap α n = if Even n then ⌊(n : ℝ) * α⌋₊ else ⌊(n : ℝ) / α⌋₊ := rfl

theorem borderlineFamilyMap_apply (α : ℝ) (n : ℕ) :
    borderlineFamilyMap α n = if Even n then ⌊(n : ℝ) * α⌋₊ else ⌊(n : ℝ) / α⌋₊ := rfl

/-- Evaluation of `borderlineFamilyMap α` on an even natural number. -/
theorem borderlineFamilyMap_of_even (α : ℝ) {n : ℕ} (hn : Even n) :
    borderlineFamilyMap α n = ⌊(n : ℝ) * α⌋₊ := by simp [borderlineFamilyMap_def, hn]

/-- Evaluation of `borderlineFamilyMap α` on an odd natural number. -/
theorem borderlineFamilyMap_of_odd (α : ℝ) {n : ℕ} (hn : Odd n) :
    borderlineFamilyMap α n = ⌊(n : ℝ) / α⌋₊ := by
  simp [borderlineFamilyMap_def, Nat.not_even_iff_odd.mpr hn]

@[simp, grind =]
theorem borderlineFamilyMap_zero (α : ℝ) : borderlineFamilyMap α 0 = 0 := by
  simp [borderlineFamilyMap_def]

/-- At $\alpha = 1$, `borderlineFamilyMap 1` is the identity map on $\mathbb{N}$. -/
@[simp, grind =]
theorem borderlineFamilyMap_one_left (n : ℕ) : borderlineFamilyMap 1 n = n := by
  rcases Nat.even_or_odd n with hn | hn <;>
    simp [borderlineFamilyMap_of_even, borderlineFamilyMap_of_odd, hn]

/-- The parameter locus $S = \{\alpha > 0 : f_\alpha \text{ is acceptable}\}$. -/
def acceptableAlphaSet : Set ℝ :=
  {α : ℝ | 0 < α ∧ IsAcceptableCollatzMap (borderlineFamilyMap α)}

lemma acceptableAlphaSet_def :
    acceptableAlphaSet = {α : ℝ | 0 < α ∧ IsAcceptableCollatzMap (borderlineFamilyMap α)} := rfl

@[simp, grind =]
theorem mem_acceptableAlphaSet_iff {α : ℝ} :
    α ∈ acceptableAlphaSet ↔ 0 < α ∧ IsAcceptableCollatzMap (borderlineFamilyMap α) := Iff.rfl

/-- Benchmark witness $1 \in S$: `borderlineFamilyMap 1` fixes every integer. -/
theorem one_mem_acceptableAlphaSet : (1 : ℝ) ∈ acceptableAlphaSet := by
  refine ⟨by norm_num, fun n _ ↦ ⟨1, by omega, 1, by omega, ?_⟩⟩
  simp [funext borderlineFamilyMap_one_left]

/-- Non-identity benchmark witness $1 / 2 \in S$: under `borderlineFamilyMap (1 / 2)`, every even
integer halves until reaching its odd part $m$, which enters the 2-cycle $(m, 2m)$. -/
theorem one_half_mem_acceptableAlphaSet : (1 / 2 : ℝ) ∈ acceptableAlphaSet := by
  refine ⟨by norm_num, isAcceptableCollatzMap_iff_eventually_periodic.mpr fun n hn ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · have hstep : borderlineFamilyMap (1 / 2) (k + k) = k := by
        rw [borderlineFamilyMap_of_even (1 / 2) ⟨k, rfl⟩]
        have hval : ((k + k : ℕ) : ℝ) * (1 / 2 : ℝ) = (k : ℕ) := by push_cast; ring
        rw [hval, Nat.floor_natCast]
      obtain ⟨m, r, hr, heq⟩ := ih k (by omega) (by omega)
      refine ⟨m + 1, r, hr, ?_⟩
      rw [Nat.add_right_comm m 1 r, Function.iterate_succ_apply, Function.iterate_succ_apply,
        hstep, heq]
    · have h1 : borderlineFamilyMap (1 / 2) n = 2 * n := by
        rw [borderlineFamilyMap_of_odd (1 / 2) hodd]
        have hval : (n : ℝ) / (1 / 2 : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
        rw [hval, Nat.floor_natCast]
      have h2 : borderlineFamilyMap (1 / 2) (2 * n) = n := by
        rw [borderlineFamilyMap_of_even (1 / 2) (even_two_mul n)]
        have hval : ((2 * n : ℕ) : ℝ) * (1 / 2 : ℝ) = (n : ℝ) := by push_cast; ring
        rw [hval, Nat.floor_natCast]
      exact ⟨0, 2, by omega, by rw [zero_add, Function.iterate_succ_apply', Function.iterate_one,
        Function.iterate_zero_apply, h1, h2]⟩

/-- Nonpositive parameters never belong to `acceptableAlphaSet`. -/
theorem notMem_acceptableAlphaSet_of_nonpos {α : ℝ} (hα : α ≤ 0) : α ∉ acceptableAlphaSet :=
  fun ⟨hpos, _⟩ ↦ by linarith

/-- In particular, $0 \notin S$. -/
theorem zero_notMem_acceptableAlphaSet : (0 : ℝ) ∉ acceptableAlphaSet :=
  notMem_acceptableAlphaSet_of_nonpos le_rfl

/-- Counterexample regime $\alpha > 1$: at $r = 1$ (odd), $\lfloor 1/\alpha \rfloor = 0$, so every
unshifted drift term `collatzDriftTerm (borderlineFamilyMap α) n` with $n \ge 1$ vanishes. -/
theorem collatzDriftTerm_borderlineFamilyMap_eq_zero_of_one_lt {α : ℝ} (hα : 1 < α) {n : ℕ}
    (hn : 1 ≤ n) : collatzDriftTerm (borderlineFamilyMap α) n = 0 := by
  refine collatzDriftTerm_eq_zero_of_apply_eq_zero le_rfl hn ?_
  rw [borderlineFamilyMap_of_odd α odd_one, Nat.cast_one, Nat.floor_eq_zero]
  exact (div_lt_one (by linarith)).mpr hα

/-- For every $\alpha > 1$, `borderlineFamilyMap α` is not Collatz-like under the unshifted $r = 1$
drift product. -/
theorem not_isCollatzLikeMap_borderlineFamilyMap_of_one_lt {α : ℝ} (hα : 1 < α) :
    ¬ IsCollatzLikeMap (borderlineFamilyMap α) := by
  rintro ⟨L, hL0, -, htend⟩
  have hzero : Filter.Tendsto (collatzDriftTerm (borderlineFamilyMap α)) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (collatzDriftTerm_borderlineFamilyMap_eq_zero_of_one_lt hα hn).symm
  exact hL0 (tendsto_nhds_unique htend hzero)

/-- For every $\alpha > 1$, `borderlineFamilyMap α` is not borderline Collatz-like. -/
theorem not_isBorderlineCollatzLikeMap_borderlineFamilyMap_of_one_lt {α : ℝ} (hα : 1 < α) :
    ¬ IsBorderlineCollatzLikeMap (borderlineFamilyMap α) := fun h ↦
  not_isCollatzLikeMap_borderlineFamilyMap_of_one_lt hα h.isCollatzLikeMap

/-- Concrete instance of the $\alpha > 1$ discrepancy at $\alpha = \sqrt{2}$. -/
theorem not_isBorderlineCollatzLikeMap_borderlineFamilyMap_sqrt_two :
    ¬ IsBorderlineCollatzLikeMap (borderlineFamilyMap (Real.sqrt 2)) :=
  not_isBorderlineCollatzLikeMap_borderlineFamilyMap_of_one_lt
    (by rw [Real.lt_sqrt (by norm_num)]; norm_num)

/-- Counterexample regime $\alpha < 1 / 2$ (including $0 < \alpha < 1 / 2$): at $r = 2$ (even),
$\lfloor 2\alpha \rfloor = 0$, so `collatzDriftTerm (borderlineFamilyMap α) n = 0` for $n \ge 2$. -/
theorem collatzDriftTerm_borderlineFamilyMap_eq_zero_of_lt_one_half {α : ℝ} (hα : α < 1 / 2)
    {n : ℕ} (hn : 2 ≤ n) : collatzDriftTerm (borderlineFamilyMap α) n = 0 := by
  refine collatzDriftTerm_eq_zero_of_apply_eq_zero (r₀ := 2) (by omega) hn ?_
  rw [borderlineFamilyMap_of_even α even_two, Nat.cast_two]
  rcases lt_or_ge (2 * α) 0 with hneg | _
  · exact Nat.floor_of_nonpos hneg.le
  · rw [Nat.floor_eq_zero]; linarith

/-- For every $\alpha < 1 / 2$, `borderlineFamilyMap α` is not Collatz-like. -/
theorem not_isCollatzLikeMap_borderlineFamilyMap_of_lt_one_half {α : ℝ} (hα : α < 1 / 2) :
    ¬ IsCollatzLikeMap (borderlineFamilyMap α) := by
  rintro ⟨L, hL0, -, htend⟩
  have hzero : Filter.Tendsto (collatzDriftTerm (borderlineFamilyMap α)) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact (collatzDriftTerm_borderlineFamilyMap_eq_zero_of_lt_one_half hα hn).symm
  exact hL0 (tendsto_nhds_unique htend hzero)

/-- For every $\alpha < 1 / 2$, `borderlineFamilyMap α` is not borderline Collatz-like. -/
theorem not_isBorderlineCollatzLikeMap_borderlineFamilyMap_of_lt_one_half {α : ℝ}
    (hα : α < 1 / 2) : ¬ IsBorderlineCollatzLikeMap (borderlineFamilyMap α) := fun h ↦
  not_isCollatzLikeMap_borderlineFamilyMap_of_lt_one_half hα h.isCollatzLikeMap

private lemma tendsto_const_rpow_inv_nhds_one {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h0 : Filter.Tendsto (fun n : ℕ ↦ Real.log C * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    rw [← mul_zero (Real.log C)]
    exact tendsto_const_nhds.mul hinv
  have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (Real.log C * ((n : ℝ))⁻¹))
      Filter.atTop (nhds 1) := by
    rw [← Real.exp_zero]; exact Real.continuous_exp.continuousAt.tendsto.comp h0
  exact hexp.congr fun n ↦ (Real.rpow_def_of_pos hC ((n : ℝ)⁻¹)).symm

private lemma parity_alpha_prod_eq {α : ℝ} (hα : 0 < α) (r₀ : ℕ) :
    ∀ n : ℕ, (∏ r ∈ Finset.Icc r₀ n, (if Even r then α else α⁻¹)) =
      if n < r₀ then 1 else if Even r₀ then (if Even n then α else 1)
      else (if Even n then 1 else α⁻¹)
  | 0 => by
    rcases eq_or_ne r₀ 0 with rfl | hr0
    · simp
    · have hlt : 0 < r₀ := Nat.pos_of_ne_zero hr0
      simp [hlt]
  | n + 1 => by
    rcases lt_trichotomy (n + 1) r₀ with hlt | heq | hgt
    · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.prod_empty, ite_eq_left hlt]
    · subst heq
      rw [Finset.Icc_self, Finset.prod_singleton]
      rcases Nat.even_or_odd (n + 1) with hev | hodd
      · simp [hev]
      · simp [Nat.not_even_iff_odd.mpr hodd]
    · have hle : r₀ ≤ n := by omega
      have hnl : ¬ n < r₀ := by omega
      have hn1l : ¬ n + 1 < r₀ := by omega
      rw [Finset.prod_Icc_succ_top (by omega), parity_alpha_prod_eq hα r₀ n,
        ite_eq_right hnl, ite_eq_right hn1l]
      rcases Nat.even_or_odd n with hevn | hoddn
      · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hevn
        rcases Nat.even_or_odd r₀ with hevr | hoddr
        · simp [hevr, hevn, hn1, mul_inv_cancel₀ hα.ne']
        · simp [Nat.not_even_iff_odd.mpr hoddr, hevn, hn1]
      · have hnen : ¬ Even n := Nat.not_even_iff_odd.mpr hoddn
        have hn1 : Even (n + 1) := Nat.even_add_one.mpr hnen
        rcases Nat.even_or_odd r₀ with hevr | hoddr
        · simp [hevr, hnen, hn1]
        · simp [Nat.not_even_iff_odd.mpr hoddr, hnen, hn1, inv_mul_cancel₀ hα.ne']

private noncomputable def normDriftFactor (α : ℝ) (r : ℕ) : ℝ :=
  if Even r then (borderlineFamilyMap α r : ℝ) / ((r : ℝ) * α)
  else (borderlineFamilyMap α r : ℝ) * α / (r : ℝ)

private lemma drift_factor_eq_norm_mul {α : ℝ} (hα : 0 < α) (r : ℕ) :
    (borderlineFamilyMap α r : ℝ) / (r : ℝ) =
      normDriftFactor α r * (if Even r then α else α⁻¹) := by
  rcases Nat.even_or_odd r with hev | hodd
  · simp only [normDriftFactor, hev, ↓reduceIte]
    field_simp [hα.ne']
  · have hne : ¬ Even r := Nat.not_even_iff_odd.mpr hodd
    simp only [normDriftFactor, hne, ↓reduceIte]
    field_simp [hα.ne']

private lemma normDriftFactor_le_one {α : ℝ} (hα : 0 < α) {r : ℕ} (hr : 1 ≤ r) :
    normDriftFactor α r ≤ 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rcases Nat.even_or_odd r with hev | hodd
  · simp only [normDriftFactor, hev, ↓reduceIte, borderlineFamilyMap_of_even α hev]
    exact (div_le_one (mul_pos hr_pos hα)).mpr (Nat.floor_le (mul_nonneg hr_pos.le hα.le))
  · have hne : ¬ Even r := Nat.not_even_iff_odd.mpr hodd
    simp only [normDriftFactor, hne, ↓reduceIte, borderlineFamilyMap_of_odd α hodd]
    rw [div_le_one hr_pos]
    calc ((⌊(r : ℝ) / α⌋₊ : ℕ) : ℝ) * α ≤ ((r : ℝ) / α) * α :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hr_pos.le hα.le)) hα.le
      _ = (r : ℝ) := div_mul_cancel₀ _ hα.ne'

/-- General shifted drift limit: whenever $\alpha > 0$, $r_0 \ge 1$, and `borderlineFamilyMap α r`
is positive for all $r \ge r_0$, the tail-shifted drift product starting at $r_0$ tends to $1$. -/
theorem tendsto_shiftedCollatzDriftTerm_borderlineFamilyMap_of_one_le {α : ℝ} (hα : 0 < α)
    {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (hpos : ∀ r ≥ r₀, 1 ≤ borderlineFamilyMap α r) :
    Filter.Tendsto (shiftedCollatzDriftTerm (borderlineFamilyMap α) r₀)
      Filter.atTop (nhds 1) := by
  let lo : ℝ := min 1 (min α α⁻¹)
  let hi : ℝ := max 1 (max α α⁻¹)
  have hlo_pos : 0 < lo := lt_min zero_lt_one (lt_min hα (inv_pos.mpr hα))
  have hhi_pos : 0 < hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw_pos : ∀ r ≥ r₀, 0 < normDriftFactor α r := by
    intro r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr₀.trans hr
    have hf_pos : (0 : ℝ) < (borderlineFamilyMap α r : ℝ) := by exact_mod_cast hpos r hr
    rcases Nat.even_or_odd r with hev | hodd
    · simp only [normDriftFactor, hev, ↓reduceIte]; positivity
    · simp only [normDriftFactor, Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]; positivity
  have hp_bounds : ∀ n : ℕ,
      lo ≤ (∏ r ∈ Finset.Icc r₀ n, (if Even r then α else α⁻¹)) ∧
        (∏ r ∈ Finset.Icc r₀ n, (if Even r then α else α⁻¹)) ≤ hi := by
    intro n
    rw [parity_alpha_prod_eq hα r₀ n]
    split_ifs <;> refine ⟨?_, ?_⟩
    all_goals first
      | exact min_le_left 1 _
      | exact (min_le_right 1 _).trans (min_le_left α α⁻¹)
      | exact (min_le_right 1 _).trans (min_le_right α α⁻¹)
      | exact le_max_left 1 _
      | exact (le_max_left α α⁻¹).trans (le_max_right 1 _)
      | exact (le_max_right α α⁻¹).trans (le_max_right 1 _)
  have hfact : ∀ n : ℕ, (∏ r ∈ Finset.Icc r₀ n, ((borderlineFamilyMap α r : ℝ) / (r : ℝ))) =
      (∏ r ∈ Finset.Icc r₀ n, normDriftFactor α r) *
        (∏ r ∈ Finset.Icc r₀ n, (if Even r then α else α⁻¹)) := by
    intro n
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ drift_factor_eq_norm_mul hα r
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases le_or_gt a 0 with ha0 | ha_pos
    · filter_upwards [Filter.eventually_ge_atTop r₀] with n _
      rw [shiftedCollatzDriftTerm_def, hfact n]
      exact ha0.trans_lt (Real.rpow_pos_of_pos (mul_pos
        (Finset.prod_pos fun r hr ↦ hw_pos r (Finset.mem_Icc.mp hr).1)
        (hlo_pos.trans_le (hp_bounds n).1)) _)
    · set c : ℝ := (a + 1) / 2
      have hac : a < c := by dsimp [c]; linarith
      have hc1 : c < 1 := by dsimp [c]; linarith
      have hc_pos : 0 < c := ha_pos.trans hac
      have h1c : 0 < 1 - c := sub_pos.mpr hc1
      let R : ℕ := r₀ + ⌈(1 / (1 - c)) / α⌉₊ + ⌈(1 / (1 - c)) * α⌉₊ + 1
      have hw_ge_c : ∀ r ≥ R + 1, c ≤ normDriftFactor α r := by
        intro r hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        rcases Nat.even_or_odd r with hev | hodd
        · simp only [normDriftFactor, hev, ↓reduceIte, borderlineFamilyMap_of_even α hev,
            le_div_iff₀ (mul_pos hr_pos hα)]
          have hfl := (Nat.lt_floor_add_one ((r : ℝ) * α)).le
          have hbig : 1 / (1 - c) ≤ (r : ℝ) * α := by
            have hceil : (1 / (1 - c)) / α ≤ (r : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(1 / (1 - c)) / α⌉₊ ≤ r))
            exact (div_le_iff₀ hα).mp hceil
          have h1le := (div_le_iff₀ h1c).mp hbig
          nlinarith
        · simp only [normDriftFactor, Nat.not_even_iff_odd.mpr hodd, ↓reduceIte,
            borderlineFamilyMap_of_odd α hodd, le_div_iff₀ hr_pos]
          have hfl := (Nat.lt_floor_add_one ((r : ℝ) / α)).le
          have hbig : 1 / (1 - c) ≤ (r : ℝ) / α := by
            have hceil : (1 / (1 - c)) * α ≤ (r : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(1 / (1 - c)) * α⌉₊ ≤ r))
            exact (le_div_iff₀ hα).mpr hceil
          have h1le := (div_le_iff₀ h1c).mp hbig
          have hcle : c * ((r : ℝ) / α) ≤ (⌊(r : ℝ) / α⌋₊ : ℝ) := by linarith
          have hm := mul_le_mul_of_nonneg_right hcle hα.le
          have hs : c * ((r : ℝ) / α) * α = c * (r : ℝ) := by field_simp [hα.ne']
          linarith
      let P₀ : ℝ := ∏ r ∈ Finset.Icc r₀ R, normDriftFactor α r
      have hP₀_pos : 0 < P₀ := Finset.prod_pos fun r hr ↦ hw_pos r (Finset.mem_Icc.mp hr).1
      let A : ℝ := P₀ * lo * (c ^ R)⁻¹
      have hA_pos : 0 < A := by positivity
      have htendA : Filter.Tendsto (fun n : ℕ ↦ A ^ ((n : ℝ)⁻¹) * c) Filter.atTop (nhds c) := by
        simpa only [one_mul] using (tendsto_const_rpow_inv_nhds_one hA_pos).mul tendsto_const_nhds
      filter_upwards [htendA.eventually (lt_mem_nhds hac),
        Filter.eventually_ge_atTop (R + 1)] with n hAn hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hsplit : Finset.Icc r₀ n = Finset.Icc r₀ R ∪ Finset.Icc (R + 1) n := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc r₀ R) (Finset.Icc (R + 1) n) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_Icc.mp hx1).2; have h2 := (Finset.mem_Icc.mp hx2).1; omega
      have htail_lo : c ^ (n - R) ≤ ∏ r ∈ Finset.Icc (R + 1) n, normDriftFactor α r := by
        have hcard : (Finset.Icc (R + 1) n).card = n - R := by rw [Nat.card_Icc]; omega
        calc c ^ (n - R)
            = ∏ _r ∈ Finset.Icc (R + 1) n, c := by rw [Finset.prod_const, hcard]
          _ ≤ ∏ r ∈ Finset.Icc (R + 1) n, normDriftFactor α r := by
              gcongr with r hr
              exact hw_ge_c r (Finset.mem_Icc.mp hr).1
      have hw_split : (∏ r ∈ Finset.Icc r₀ n, normDriftFactor α r) =
          P₀ * ∏ r ∈ Finset.Icc (R + 1) n, normDriftFactor α r := by
        rw [hsplit, Finset.prod_union hdisj]
      have hprod_lo : A * c ^ n ≤
          ∏ r ∈ Finset.Icc r₀ n, ((borderlineFamilyMap α r : ℝ) / (r : ℝ)) := by
        rw [hfact n, hw_split]
        have hpow_eq : c ^ n = c ^ R * c ^ (n - R) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc A * c ^ n
            = (P₀ * c ^ (n - R)) * lo := by
                rw [hpow_eq]; dsimp only [A]; field_simp [(pow_pos hc_pos R).ne']
          _ ≤ (P₀ * ∏ r ∈ Finset.Icc (R + 1) n, normDriftFactor α r) *
                (∏ r ∈ Finset.Icc r₀ n, (if Even r then α else α⁻¹)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left htail_lo hP₀_pos.le) (hp_bounds n).1
                hlo_pos.le (mul_nonneg hP₀_pos.le ((pow_nonneg hc_pos.le _).trans htail_lo))
      have hrpow := Real.rpow_le_rpow (by positivity) hprod_lo (inv_nonneg.mpr hn_pos.le)
      have hsimp : (A * c ^ n) ^ ((n : ℝ)⁻¹) = A ^ ((n : ℝ)⁻¹) * c := by
        rw [Real.mul_rpow hA_pos.le (pow_nonneg hc_pos.le n), ← Real.rpow_natCast c n,
          ← Real.rpow_mul hc_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
      exact hAn.trans_le (hsimp ▸ hrpow)
  · have htend_hi := tendsto_const_rpow_inv_nhds_one hhi_pos
    filter_upwards [htend_hi.eventually (gt_mem_nhds hb),
      Filter.eventually_ge_atTop r₀] with n hBn _
    have hw_le : (∏ r ∈ Finset.Icc r₀ n, normDriftFactor α r) ≤ 1 := by
      calc (∏ r ∈ Finset.Icc r₀ n, normDriftFactor α r)
          ≤ ∏ _r ∈ Finset.Icc r₀ n, (1 : ℝ) := by
            gcongr with r hr
            · intro i hi; exact (hw_pos i (Finset.mem_Icc.mp hi).1).le
            · exact normDriftFactor_le_one hα (hr₀.trans (Finset.mem_Icc.mp hr).1)
        _ = 1 := Finset.prod_const_one
    have hprod_le :
        (∏ r ∈ Finset.Icc r₀ n, ((borderlineFamilyMap α r : ℝ) / (r : ℝ))) ≤ hi := by
      rw [hfact n]
      calc (∏ r ∈ Finset.Icc r₀ n, normDriftFactor α r) *
            (∏ r ∈ Finset.Icc r₀ n, (if Even r then α else α⁻¹))
          ≤ 1 * hi := mul_le_mul hw_le (hp_bounds n).2
              (hlo_pos.le.trans (hp_bounds n).1) zero_le_one
        _ = hi := one_mul hi
    have hnn : 0 ≤ ∏ r ∈ Finset.Icc r₀ n, ((borderlineFamilyMap α r : ℝ) / (r : ℝ)) :=
      Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact (Real.rpow_le_rpow hnn hprod_le (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_lt hBn

/-- For every $\alpha \in [1 / 2, 1]$ and $r \ge 1$, `borderlineFamilyMap α r ≥ 1`. -/
theorem one_le_borderlineFamilyMap {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1) {r : ℕ}
    (hr : 1 ≤ r) : 1 ≤ borderlineFamilyMap α r := by
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | hodd
  · rw [borderlineFamilyMap_of_even α ⟨k, rfl⟩, Nat.one_le_floor_iff]
    have hr2 : (2 : ℝ) ≤ (k + k : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + k)
    nlinarith
  · rw [borderlineFamilyMap_of_odd α hodd, Nat.one_le_floor_iff, one_le_div (by linarith)]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith

/-- Sharp repaired borderline theorem: for every $\alpha \in [1 / 2, 1]$, `borderlineFamilyMap α`
is unconditionally borderline Collatz-like. -/
theorem isBorderlineCollatzLikeMap_of_mem_Icc {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1) :
    IsBorderlineCollatzLikeMap (borderlineFamilyMap α) :=
  tendsto_shiftedCollatzDriftTerm_borderlineFamilyMap_of_one_le (by linarith) le_rfl
    fun _ hr ↦ one_le_borderlineFamilyMap hα_lo hα_hi hr

/-- **Sharp unshifted borderline characterization**: `borderlineFamilyMap α` is borderline
Collatz-like if and only if $1 / 2 \le \alpha \le 1$. -/
theorem isBorderlineCollatzLikeMap_borderlineFamilyMap_iff {α : ℝ} :
    IsBorderlineCollatzLikeMap (borderlineFamilyMap α) ↔ 1 / 2 ≤ α ∧ α ≤ 1 :=
  ⟨fun h ↦ ⟨by
      by_contra hlt
      exact not_isBorderlineCollatzLikeMap_borderlineFamilyMap_of_lt_one_half (lt_of_not_ge hlt) h,
    by
      by_contra hgt
      exact not_isBorderlineCollatzLikeMap_borderlineFamilyMap_of_one_lt (lt_of_not_ge hgt) h⟩,
    fun ⟨hlo, hhi⟩ ↦ isBorderlineCollatzLikeMap_of_mem_Icc hlo hhi⟩

/-- **Sharp unshifted Collatz-like characterization**: `borderlineFamilyMap α` is Collatz-like if
and only if $1 / 2 \le \alpha \le 1$. -/
theorem isCollatzLikeMap_borderlineFamilyMap_iff {α : ℝ} :
    IsCollatzLikeMap (borderlineFamilyMap α) ↔ 1 / 2 ≤ α ∧ α ≤ 1 :=
  ⟨fun h ↦ ⟨by
      by_contra hlt
      exact not_isCollatzLikeMap_borderlineFamilyMap_of_lt_one_half (lt_of_not_ge hlt) h,
    by
      by_contra hgt
      exact not_isCollatzLikeMap_borderlineFamilyMap_of_one_lt (lt_of_not_ge hgt) h⟩,
    fun ⟨hlo, hhi⟩ ↦ (isBorderlineCollatzLikeMap_of_mem_Icc hlo hhi).isCollatzLikeMap⟩

/-- **Tail-shifted borderline theorem for arbitrary $\alpha > 0$**: for every $\alpha > 0$, there
exists a cutoff $r_0 \ge 1$ past the finitely many small-$r$ zeros of $f_\alpha$ such that
`shiftedCollatzDriftTerm (borderlineFamilyMap α) r₀` converges to $1$ as $n \to \infty$. -/
theorem exists_tendsto_shiftedCollatzDriftTerm_borderlineFamilyMap {α : ℝ} (hα : 0 < α) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      Filter.Tendsto (shiftedCollatzDriftTerm (borderlineFamilyMap α) r₀)
        Filter.atTop (nhds 1) := by
  let r₀ : ℕ := max 1 (⌈α⌉₊ + ⌈1 / α⌉₊)
  refine ⟨r₀, le_max_left _ _,
    tendsto_shiftedCollatzDriftTerm_borderlineFamilyMap_of_one_le hα (le_max_left _ _) ?_⟩
  intro r hr
  have hra : α ≤ (r : ℝ) := (Nat.le_ceil α).trans
    (by exact_mod_cast (Nat.le_add_right ⌈α⌉₊ ⌈1 / α⌉₊).trans ((le_max_right 1 _).trans hr))
  have hrinv : 1 / α ≤ (r : ℝ) := (Nat.le_ceil (1 / α)).trans
    (by exact_mod_cast (Nat.le_add_left ⌈1 / α⌉₊ ⌈α⌉₊).trans ((le_max_right 1 _).trans hr))
  rcases Nat.even_or_odd r with hev | hodd
  · rw [borderlineFamilyMap_of_even α hev, Nat.one_le_floor_iff]
    have hm := mul_le_mul_of_nonneg_right hrinv hα.le
    rwa [one_div_mul_cancel hα.ne'] at hm
  · rw [borderlineFamilyMap_of_odd α hodd, Nat.one_le_floor_iff, one_le_div hα]
    exact hra

/-! ### 3. The $\sqrt{2}$ Collatz-Like Map and Computable Integer-Square-Root Reduction -/

/-- The $\sqrt{2}$ parity-floor map $f : \mathbb{N} \to \mathbb{N}$ defined by
$f(n) = \lfloor n / \sqrt{2} \rfloor$ if $n$ is even and $f(n) = \lfloor n \sqrt{2} \rfloor$ if $n$
is odd. -/
noncomputable def sqrtTwoCollatzMap (n : ℕ) : ℕ :=
  if Even n then ⌊(n : ℝ) / Real.sqrt 2⌋₊ else ⌊(n : ℝ) * Real.sqrt 2⌋₊

lemma sqrtTwoCollatzMap_def (n : ℕ) :
    sqrtTwoCollatzMap n =
      if Even n then ⌊(n : ℝ) / Real.sqrt 2⌋₊ else ⌊(n : ℝ) * Real.sqrt 2⌋₊ := rfl

theorem sqrtTwoCollatzMap_apply (n : ℕ) :
    sqrtTwoCollatzMap n =
      if Even n then ⌊(n : ℝ) / Real.sqrt 2⌋₊ else ⌊(n : ℝ) * Real.sqrt 2⌋₊ := rfl

/-- Value of `sqrtTwoCollatzMap` on an even integer $n$. -/
theorem sqrtTwoCollatzMap_of_even {n : ℕ} (hn : Even n) :
    sqrtTwoCollatzMap n = ⌊(n : ℝ) / Real.sqrt 2⌋₊ := by simp [sqrtTwoCollatzMap_def, hn]

/-- Value of `sqrtTwoCollatzMap` on an odd integer $n$. -/
theorem sqrtTwoCollatzMap_of_odd {n : ℕ} (hn : Odd n) :
    sqrtTwoCollatzMap n = ⌊(n : ℝ) * Real.sqrt 2⌋₊ := by
  simp [sqrtTwoCollatzMap_def, Nat.not_even_iff_odd.mpr hn]

@[simp, grind =]
theorem sqrtTwoCollatzMap_zero : sqrtTwoCollatzMap 0 = 0 := by simp [sqrtTwoCollatzMap_def]

/-- Exact identification of `sqrtTwoCollatzMap` with `borderlineFamilyMap (1 / √2)`. -/
theorem sqrtTwoCollatzMap_eq_borderlineFamilyMap (n : ℕ) :
    sqrtTwoCollatzMap n = borderlineFamilyMap (1 / Real.sqrt 2) n := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [sqrtTwoCollatzMap_of_even hn, borderlineFamilyMap_of_even _ hn, mul_one_div]
  · rw [sqrtTwoCollatzMap_of_odd hn, borderlineFamilyMap_of_odd _ hn, one_div, div_inv_eq_mul]

/-- Because $1 / \sqrt{2} \in [1 / 2, 1]$, `sqrtTwoCollatzMap` is unconditionally borderline
Collatz-like under the $r = 1$ geometric-mean drift product. -/
theorem isBorderlineCollatzLikeMap_sqrtTwoCollatzMap :
    IsBorderlineCollatzLikeMap sqrtTwoCollatzMap := by
  rw [funext sqrtTwoCollatzMap_eq_borderlineFamilyMap]
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact isBorderlineCollatzLikeMap_of_mem_Icc
    (one_div_le_one_div_of_le hsq_pos (by rw [Real.sqrt_le_iff]; norm_num))
    ((div_le_one hsq_pos).mpr (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num))

/-- `sqrtTwoCollatzMap` is Collatz-like. -/
theorem isCollatzLikeMap_sqrtTwoCollatzMap : IsCollatzLikeMap sqrtTwoCollatzMap :=
  isBorderlineCollatzLikeMap_sqrtTwoCollatzMap.isCollatzLikeMap

/-- Exact identity $\lfloor n / \sqrt{2} \rfloor = \lfloor \sqrt{\lfloor n^2 / 2 \rfloor} \rfloor$
for every natural number $n$. -/
theorem floor_div_sqrt_two_eq_natSqrt (n : ℕ) :
    ⌊(n : ℝ) / Real.sqrt 2⌋₊ = Nat.sqrt (n ^ 2 / 2) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hiff : ∀ k : ℕ, k ≤ ⌊(n : ℝ) / Real.sqrt 2⌋₊ ↔ k ≤ Nat.sqrt (n ^ 2 / 2) := fun k ↦ by
    rw [Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg n) hsq2.le), le_div_iff₀ hsq2, Nat.le_sqrt,
      Nat.le_div_iff_mul_le (by omega : 0 < 2)]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsq := pow_le_pow_left₀ (by positivity) h 2
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
      exact by simpa only [sq] using (by exact_mod_cast hsq : k ^ 2 * 2 ≤ n ^ 2)
    · have hreal : ((k : ℝ) * Real.sqrt 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        exact_mod_cast (by simpa only [sq] using h : k ^ 2 * 2 ≤ n ^ 2)
      exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg n) hreal
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Exact identity $\lfloor n \sqrt{2} \rfloor = \lfloor \sqrt{2 n^2} \rfloor$ for every natural
number $n$. -/
theorem floor_mul_sqrt_two_eq_natSqrt (n : ℕ) :
    ⌊(n : ℝ) * Real.sqrt 2⌋₊ = Nat.sqrt (2 * n ^ 2) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hiff : ∀ k : ℕ, k ≤ ⌊(n : ℝ) * Real.sqrt 2⌋₊ ↔ k ≤ Nat.sqrt (2 * n ^ 2) := fun k ↦ by
    rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) hsq2.le), Nat.le_sqrt]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsq := pow_le_pow_left₀ (Nat.cast_nonneg k) h 2
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm ((n : ℝ) ^ 2) 2] at hsq
      exact by simpa only [sq] using (by exact_mod_cast hsq : k ^ 2 ≤ 2 * n ^ 2)
    · have hreal : (k : ℝ) ^ 2 ≤ ((n : ℝ) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm ((n : ℝ) ^ 2) 2]
        exact_mod_cast (by simpa only [sq] using h : k ^ 2 ≤ 2 * n ^ 2)
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hreal
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Tail-recursive bitwise binary search computing $\lfloor \sqrt{x} \rfloor$ in `k` steps when
$\mathrm{acc}^2 \le x < (\mathrm{acc} + 2^k)^2$. -/
def integerSqrtLoop : ℕ → ℕ → ℕ → ℕ
  | 0, acc, _ => acc
  | bit + 1, acc, x =>
    let cand := acc + 2 ^ bit
    if cand * cand ≤ x then integerSqrtLoop bit cand x else integerSqrtLoop bit acc x

private lemma eq_natSqrt_of_bounds {x k : ℕ} (hlo : k * k ≤ x) (hhi : x < (k + 1) * (k + 1)) :
    k = Nat.sqrt x := by
  refine le_antisymm (Nat.le_sqrt.mpr hlo) ?_
  by_contra hlt
  have hge : k + 1 ≤ Nat.sqrt x := by omega
  exact ((Nat.mul_le_mul hge hge).trans (Nat.sqrt_le x)).not_gt hhi

private lemma integerSqrtLoop_eq_natSqrt :
    ∀ (k acc x : ℕ), acc * acc ≤ x → x < (acc + 2 ^ k) * (acc + 2 ^ k) →
      integerSqrtLoop k acc x = Nat.sqrt x
  | 0, acc, x, hlo, hhi => by
    simp only [integerSqrtLoop]
    exact eq_natSqrt_of_bounds hlo (by simpa using hhi)
  | bit + 1, acc, x, hlo, hhi => by
    simp only [integerSqrtLoop]
    have hpow : acc + 2 ^ bit + 2 ^ bit = acc + 2 ^ (bit + 1) := by rw [pow_succ]; omega
    split_ifs with hcond
    · exact integerSqrtLoop_eq_natSqrt bit (acc + 2 ^ bit) x hcond (by rwa [hpow])
    · exact integerSqrtLoop_eq_natSqrt bit acc x hlo (by omega)

/-- Purely integer computable formulation of `sqrtTwoCollatzMap`, agreeing identically with
$\mathrm{sqrt}(n^2 / 2)$ for even $n$ and $\mathrm{sqrt}(2 n^2)$ for odd $n$. -/
def sqrtTwoCollatzStep (n : ℕ) : ℕ :=
  let x := if n % 2 = 0 then n ^ 2 / 2 else 2 * n ^ 2
  if x < 4 ^ 20 then integerSqrtLoop 20 0 x else Nat.sqrt x

/-- Exact integer-square-root formula for `sqrtTwoCollatzStep`. -/
theorem sqrtTwoCollatzStep_eq_natSqrt (n : ℕ) :
    sqrtTwoCollatzStep n =
      if n % 2 = 0 then Nat.sqrt (n ^ 2 / 2) else Nat.sqrt (2 * n ^ 2) := by
  dsimp only [sqrtTwoCollatzStep]
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte]
    split_ifs with hlt
    · exact integerSqrtLoop_eq_natSqrt 20 0 _ (Nat.zero_le _) (by omega)
    · rfl
  · simp only [hev, ↓reduceIte]
    split_ifs with hlt
    · exact integerSqrtLoop_eq_natSqrt 20 0 _ (Nat.zero_le _) (by omega)
    · rfl

/-- Exact pointwise equality between the real-floor map `sqrtTwoCollatzMap` and the computable
integer map `sqrtTwoCollatzStep`. -/
theorem sqrtTwoCollatzMap_eq_step (n : ℕ) : sqrtTwoCollatzMap n = sqrtTwoCollatzStep n := by
  rw [sqrtTwoCollatzMap_def, sqrtTwoCollatzStep_eq_natSqrt,
    floor_div_sqrt_two_eq_natSqrt, floor_mul_sqrt_two_eq_natSqrt]
  simp only [Nat.even_iff]

/-- Exact equality of all iterates of `sqrtTwoCollatzMap` and `sqrtTwoCollatzStep`. -/
theorem sqrtTwoCollatzMap_iterate_eq_step (r n : ℕ) :
    sqrtTwoCollatzMap^[r] n = sqrtTwoCollatzStep^[r] n :=
  congrArg (fun g ↦ g^[r] n) (funext sqrtTwoCollatzMap_eq_step)

@[simp, grind =]
theorem sqrtTwoCollatzMap_one : sqrtTwoCollatzMap 1 = 1 := by
  rw [sqrtTwoCollatzMap_eq_step]; decide

/-- Quadratic preimage upper bound: if `sqrtTwoCollatzStep n ≤ M`, then $n^2 < 2 (M + 1)^2$. -/
theorem sq_lt_two_mul_succ_sq_of_sqrtTwoCollatzStep_le {n M : ℕ}
    (h : sqrtTwoCollatzStep n ≤ M) : n ^ 2 < 2 * (M + 1) ^ 2 := by
  have hle_sqrt : Nat.sqrt (n ^ 2 / 2) ≤ M := by
    rw [sqrtTwoCollatzStep_eq_natSqrt] at h
    split_ifs at h; exacts [h, (Nat.sqrt_le_sqrt (by omega)).trans h]
  have h1 : n ^ 2 / 2 < (Nat.sqrt (n ^ 2 / 2) + 1) * (Nat.sqrt (n ^ 2 / 2) + 1) :=
    Nat.lt_succ_sqrt (n ^ 2 / 2)
  have h2 : (Nat.sqrt (n ^ 2 / 2) + 1) * (Nat.sqrt (n ^ 2 / 2) + 1) ≤ (M + 1) ^ 2 := by nlinarith
  have h3 : n ^ 2 / 2 < (M + 1) ^ 2 := h1.trans_le h2
  omega

/-- Zero characterization: `sqrtTwoCollatzMap n = 0 ↔ n = 0`. -/
@[simp, grind =]
theorem sqrtTwoCollatzMap_eq_zero_iff {n : ℕ} : sqrtTwoCollatzMap n = 0 ↔ n = 0 := by
  rw [sqrtTwoCollatzMap_eq_step]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; decide⟩
  have hsq := sq_lt_two_mul_succ_sq_of_sqrtTwoCollatzStep_le h.le
  rcases eq_or_ne n 0 with rfl | hn0
  · rfl
  · rcases eq_or_ne n 1 with rfl | hn1
    · exfalso; revert h; decide
    · nlinarith [show 2 ≤ n by omega]

/-! ### 4. Orbit of $73$, Empirical Parity Proportions, and Open Dynamical Questions -/

/-- The 18-term initial orbit prefix of $n = 73$ under `sqrtTwoCollatzMap`. -/
def orbit73Prefix : List ℕ :=
  [73, 103, 145, 205, 289, 408, 288, 203, 287, 405, 572, 404, 285, 403, 569, 804, 568, 401]

lemma orbit73Prefix_def :
    orbit73Prefix =
      [73, 103, 145, 205, 289, 408, 288, 203, 287, 405, 572, 404, 285, 403, 569, 804, 568, 401] :=
  rfl

@[simp, grind =]
theorem length_orbit73Prefix : orbit73Prefix.length = 18 := rfl

private lemma step_iterate_73_fin :
    ∀ j : Fin orbit73Prefix.length, sqrtTwoCollatzStep^[j.1] 73 = orbit73Prefix[j] := by decide

/-- Verification that the first $18$ iterates of $73$ under `sqrtTwoCollatzMap` match
`orbit73Prefix` term-for-term. -/
theorem sqrtTwoCollatzMap_iterate_73_eq_prefix (i : ℕ) (hi : i < orbit73Prefix.length) :
    sqrtTwoCollatzMap^[i] 73 = orbit73Prefix[i] := by
  rw [sqrtTwoCollatzMap_iterate_eq_step]; exact step_iterate_73_fin ⟨i, hi⟩

/-- Empirical proportion $p_0(m)$ of even terms among the first $m$ iterates
$(n, f(n), \dots, f^{\circ(m-1)}(n))$ of `sqrtTwoCollatzMap` ($0$ at $m = 0$). -/
noncomputable def orbitEvenProb (n m : ℕ) : ℝ :=
  (((Finset.range m).filter fun r ↦ Even (sqrtTwoCollatzMap^[r] n)).card : ℝ) / (m : ℝ)

lemma orbitEvenProb_def (n m : ℕ) :
    orbitEvenProb n m =
      (((Finset.range m).filter fun r ↦ Even (sqrtTwoCollatzMap^[r] n)).card : ℝ) / (m : ℝ) := rfl

/-- Complementary proportion $p_1(m) := 1 - p_0(m)$. -/
noncomputable def orbitOddProb (n m : ℕ) : ℝ := 1 - orbitEvenProb n m

lemma orbitOddProb_def (n m : ℕ) : orbitOddProb n m = 1 - orbitEvenProb n m := rfl

@[simp, grind =]
theorem orbitEvenProb_zero (n : ℕ) : orbitEvenProb n 0 = 0 := by simp [orbitEvenProb_def]

/-- `orbitEvenProb n m` is nonnegative for all $n, m \in \mathbb{N}$. -/
theorem orbitEvenProb_nonneg (n m : ℕ) : 0 ≤ orbitEvenProb n m :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `orbitEvenProb n m ≤ 1` for all $n, m \in \mathbb{N}$. -/
theorem orbitEvenProb_le_one (n m : ℕ) : orbitEvenProb n m ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [orbitEvenProb_def, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)

/-- `orbitOddProb n m` is nonnegative for all $n, m \in \mathbb{N}$. -/
theorem orbitOddProb_nonneg (n m : ℕ) : 0 ≤ orbitOddProb n m :=
  sub_nonneg.mpr (orbitEvenProb_le_one n m)

/-- `orbitOddProb n m ≤ 1` for all $n, m \in \mathbb{N}$. -/
theorem orbitOddProb_le_one (n m : ℕ) : orbitOddProb n m ≤ 1 :=
  sub_le_self 1 (orbitEvenProb_nonneg n m)

/-- For $m > 0$, `orbitOddProb n m` equals the exact empirical proportion of odd terms among the
first $m$ iterates of `sqrtTwoCollatzMap` starting at $n$. -/
theorem orbitOddProb_eq_card_odd_div (n : ℕ) {m : ℕ} (hm : 0 < m) :
    orbitOddProb n m =
      (((Finset.range m).filter fun r ↦ Odd (sqrtTwoCollatzMap^[r] n)).card : ℝ) / (m : ℝ) := by
  have hpart :
      ((Finset.range m).filter fun r ↦ Even (sqrtTwoCollatzMap^[r] n)).card +
        ((Finset.range m).filter fun r ↦ Odd (sqrtTwoCollatzMap^[r] n)).card = m := by
    have hnot :
        ((Finset.range m).filter fun r ↦ Odd (sqrtTwoCollatzMap^[r] n)) =
          ((Finset.range m).filter fun r ↦ ¬ Even (sqrtTwoCollatzMap^[r] n)) := by
      ext r; simp [Nat.not_even_iff_odd]
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpart_r :
      (((Finset.range m).filter fun r ↦ Even (sqrtTwoCollatzMap^[r] n)).card : ℝ) +
        (((Finset.range m).filter fun r ↦ Odd (sqrtTwoCollatzMap^[r] n)).card : ℝ) = (m : ℝ) := by
    exact_mod_cast hpart
  rw [orbitOddProb_def, orbitEvenProb_def]; field_simp [hm0]; linarith

private def orbitEvenCountStep : ℕ → ℕ → ℕ
  | _, 0 => 0
  | n, m + 1 => (if n % 2 = 0 then 1 else 0) + orbitEvenCountStep (sqrtTwoCollatzStep n) m

private lemma card_even_eq_orbitEvenCountStep (n m : ℕ) :
    ((Finset.range m).filter fun r ↦ Even (sqrtTwoCollatzMap^[r] n)).card =
      orbitEvenCountStep n m := by
  induction m generalizing n with
  | zero => simp [orbitEvenCountStep]
  | succ m ih =>
    rw [Finset.card_filter, Finset.sum_range_succ']
    have hsum :
        (∑ x ∈ Finset.range m, if Even (sqrtTwoCollatzMap^[x + 1] n) then 1 else 0) =
          ((Finset.range m).filter fun r ↦
            Even (sqrtTwoCollatzMap^[r] (sqrtTwoCollatzStep n))).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Function.iterate_succ_apply, sqrtTwoCollatzMap_eq_step]
    rw [hsum, ih (sqrtTwoCollatzStep n), Function.iterate_zero_apply]
    simp only [Nat.even_iff, orbitEvenCountStep, add_comm]

/-- Empirical even parity proportion at $m = 10$: $p_0(10) = 1 / 5$ for $n = 73$. -/
theorem orbitEvenProb_73_10 : orbitEvenProb 73 10 = 1 / 5 := by
  rw [orbitEvenProb_def, card_even_eq_orbitEvenCountStep]
  have hc : orbitEvenCountStep 73 10 = 2 := by decide
  rw [hc]; norm_num

/-- Empirical odd parity proportion at $m = 10$: $p_1(10) = 4 / 5$ for $n = 73$. -/
theorem orbitOddProb_73_10 : orbitOddProb 73 10 = 4 / 5 := by
  rw [orbitOddProb_def, orbitEvenProb_73_10]; norm_num

/-- Empirical even parity proportion at $m = 100$: $p_0(100) = 9 / 20$ for $n = 73$. -/
theorem orbitEvenProb_73_100 : orbitEvenProb 73 100 = 9 / 20 := by
  rw [orbitEvenProb_def, card_even_eq_orbitEvenCountStep]
  have hc : orbitEvenCountStep 73 100 = 45 := by decide
  rw [hc]; norm_num

/-- Empirical odd parity proportion at $m = 100$: $p_1(100) = 11 / 20$ for $n = 73$. -/
theorem orbitOddProb_73_100 : orbitOddProb 73 100 = 11 / 20 := by
  rw [orbitOddProb_def, orbitEvenProb_73_100]; norm_num

/-- Algebraic growth-parity identity: for every $\alpha \in \mathbb{R}$, setting
$\delta = \sqrt{2}^{1 - 2\alpha}$ gives $\delta = 2^{1/2 - \alpha}$ and $\delta^2 4^\alpha = 2$. -/
theorem sqrt_two_rpow_growth_identity (α : ℝ) :
    Real.sqrt 2 ^ (1 - 2 * α) = (2 : ℝ) ^ (1 / 2 - α) ∧
      (Real.sqrt 2 ^ (1 - 2 * α)) ^ 2 * (4 : ℝ) ^ α = 2 := by
  have h1 : Real.sqrt 2 ^ (1 - 2 * α) = (2 : ℝ) ^ (1 / 2 - α) := by
    rw [Real.sqrt_eq_rpow 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  refine ⟨h1, ?_⟩
  have h4 : (4 : ℝ) ^ α = (2 : ℝ) ^ (2 * α) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h1, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h4,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp : (1 / 2 - α) * ((2 : ℕ) : ℝ) + 2 * α = 1 := by push_cast; ring
  rw [hexp, Real.rpow_one]

/-- Exact characterization of the positive root growth factor $\delta > 0$ satisfying
$\delta^2 4^\alpha = 2$: $\delta = (\sqrt{2})^{1 - 2\alpha}$. -/
theorem sq_mul_four_rpow_eq_two_iff {δ α : ℝ} (hδ : 0 < δ) :
    δ ^ 2 * (4 : ℝ) ^ α = 2 ↔ δ = Real.sqrt 2 ^ (1 - 2 * α) := by
  have hid := (sqrt_two_rpow_growth_identity α).2
  have h4_pos : 0 < (4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hr_pos : 0 < Real.sqrt 2 ^ (1 - 2 * α) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by norm_num)) _
  exact ⟨fun h ↦ (sq_eq_sq₀ hδ.le hr_pos.le).mp (mul_right_cancel₀ h4_pos.ne' (h.trans hid.symm)),
    fun h ↦ h ▸ hid⟩

/-- Critical parity threshold: $(\sqrt{2})^{1 - 2\alpha} > 1$ holds iff $\alpha < 1 / 2$. -/
theorem one_lt_sqrt_two_rpow_iff {α : ℝ} :
    1 < Real.sqrt 2 ^ (1 - 2 * α) ↔ α < 1 / 2 := by
  rw [(sqrt_two_rpow_growth_identity α).1, Real.one_lt_rpow_iff_of_pos (by norm_num)]
  exact ⟨fun h ↦ by rcases h with ⟨-, h⟩ | ⟨hlt, -⟩ <;> linarith,
    fun h ↦ Or.inl ⟨by norm_num, by linarith⟩⟩

/-- Predicate stating that the forward orbit of $n$ under `sqrtTwoCollatzMap` is aperiodic (never
enters a cycle). -/
def IsSqrtTwoAperiodic (n : ℕ) : Prop :=
  ∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] n ≠ sqrtTwoCollatzMap^[m] n

lemma isSqrtTwoAperiodic_def (n : ℕ) :
    IsSqrtTwoAperiodic n =
      (∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] n ≠ sqrtTwoCollatzMap^[m] n) := rfl

@[simp, grind =]
theorem isSqrtTwoAperiodic_iff {n : ℕ} :
    IsSqrtTwoAperiodic n ↔
      ∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] n ≠ sqrtTwoCollatzMap^[m] n := Iff.rfl

/-- **Open Question (Orbit of $73$)**: does the sequence $f^{\circ r}(73)$ under
`sqrtTwoCollatzMap` never reach a periodic cycle? -/
def Orbit73AperiodicQuestion : Prop :=
  ∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] 73 ≠ sqrtTwoCollatzMap^[m] 73

lemma orbit73AperiodicQuestion_def :
    Orbit73AperiodicQuestion =
      (∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] 73 ≠ sqrtTwoCollatzMap^[m] 73) := rfl

@[simp, grind =]
theorem orbit73AperiodicQuestion_iff :
    Orbit73AperiodicQuestion ↔
      ∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] 73 ≠ sqrtTwoCollatzMap^[m] 73 := Iff.rfl

/-- **Open Question (Natural Density One)**: does the set of starting integers $n$ whose
`sqrtTwoCollatzMap` orbit never reaches a cycle have asymptotic natural density $1$? -/
def OrbitDivergenceDensityOneQuestion : Prop :=
  ProbabilityTheory.HasAsymptoticDensity
    {n : ℕ | ∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] n ≠ sqrtTwoCollatzMap^[m] n} 1

lemma orbitDivergenceDensityOneQuestion_def :
    OrbitDivergenceDensityOneQuestion =
      ProbabilityTheory.HasAsymptoticDensity
        {n : ℕ | ∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] n ≠ sqrtTwoCollatzMap^[m] n} 1 := rfl

@[simp, grind =]
theorem orbitDivergenceDensityOneQuestion_iff :
    OrbitDivergenceDensityOneQuestion ↔
      ProbabilityTheory.HasAsymptoticDensity
        {n : ℕ | ∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] n ≠ sqrtTwoCollatzMap^[m] n} 1 :=
  Iff.rfl

/-- **Open Question (Cofiniteness)**: is the set of starting integers $n$ whose
`sqrtTwoCollatzMap` orbit never reaches a cycle cofinite in $\mathbb{N}$? -/
def OrbitAperiodicCofiniteQuestion : Prop :=
  {n : ℕ | ∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] n ≠ sqrtTwoCollatzMap^[m] n}ᶜ.Finite

lemma orbitAperiodicCofiniteQuestion_def :
    OrbitAperiodicCofiniteQuestion =
      {n : ℕ | ∀ m r : ℕ, 0 < r →
        sqrtTwoCollatzMap^[m + r] n ≠ sqrtTwoCollatzMap^[m] n}ᶜ.Finite := rfl

/-- Cofiniteness of the aperiodic starting set implies asymptotic natural density $1$. -/
theorem OrbitAperiodicCofiniteQuestion.orbitDivergenceDensityOneQuestion
    (h : OrbitAperiodicCofiniteQuestion) : OrbitDivergenceDensityOneQuestion := by
  let A : Set ℕ :=
    {n : ℕ | ∀ m r : ℕ, 0 < r → sqrtTwoCollatzMap^[m + r] n ≠ sqrtTwoCollatzMap^[m] n}
  simpa [A, compl_compl, sub_zero, orbitDivergenceDensityOneQuestion_def] using
    (h.hasAsymptoticDensity_zero.compl : ProbabilityTheory.HasAsymptoticDensity Aᶜᶜ (1 - 0))

/-- If $(f^{\circ r}(n))^{1/r} \to \delta$ with $\delta > 1$, then $f^{\circ r}(n) \to \infty$ as
$r \to \infty$. -/
theorem tendsto_iterate_atTop_of_tendsto_root {n : ℕ} {δ : ℝ} (hδ : 1 < δ)
    (htend : Filter.Tendsto (fun r : ℕ ↦ (sqrtTwoCollatzMap^[r] n : ℝ) ^ ((r : ℝ)⁻¹))
      Filter.atTop (nhds δ)) :
    Filter.Tendsto (fun r : ℕ ↦ sqrtTwoCollatzMap^[r] n) Filter.atTop Filter.atTop := by
  set c : ℝ := (1 + δ) / 2
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hcδ : c < δ := by dsimp [c]; linarith
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (htend.eventually (lt_mem_nhds hcδ))
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨R', hR'⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hc1).eventually (Filter.eventually_ge_atTop (B : ℝ)))
  refine ⟨max (max R R') 1, fun r hr ↦ ?_⟩
  have hrR : R ≤ r := (le_max_left R R').trans ((le_max_left _ 1).trans hr)
  have hrR' : R' ≤ r := (le_max_right R R').trans ((le_max_left _ 1).trans hr)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (le_max_right _ 1).trans hr; omega)
  have hpow : c ^ r ≤ ((sqrtTwoCollatzMap^[r] n : ℝ) ^ ((r : ℝ)⁻¹)) ^ r :=
    pow_le_pow_left₀ (by linarith) (hR r hrR).le r
  have hcancel : ((sqrtTwoCollatzMap^[r] n : ℝ) ^ ((r : ℝ)⁻¹)) ^ r =
      (sqrtTwoCollatzMap^[r] n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hr0,
      Real.rpow_one]
  rw [hcancel] at hpow
  exact_mod_cast (hR' r hrR').trans hpow

/-- Any orbit tending to $+\infty$ is aperiodic. -/
theorem isSqrtTwoAperiodic_of_tendsto_atTop {n : ℕ}
    (htend : Filter.Tendsto (fun r : ℕ ↦ sqrtTwoCollatzMap^[r] n) Filter.atTop Filter.atTop) :
    IsSqrtTwoAperiodic n := by
  intro m r hr heq
  have hper : Function.IsPeriodicPt sqrtTwoCollatzMap r (sqrtTwoCollatzMap^[m] n) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm, heq]
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp htend) (sqrtTwoCollatzMap^[m] n + 1)
  have hge := hK (m + K * r) (by nlinarith [show 1 ≤ r from hr])
  have hval : sqrtTwoCollatzMap^[m + K * r] n = sqrtTwoCollatzMap^[m] n := by
    rw [add_comm m (K * r), Function.iterate_add_apply, mul_comm K r]; exact hper.mul_const K
  omega

/-- If $(f^{\circ r}(73))^{1/r} \to \delta$ with $\delta > 1$, then `Orbit73AperiodicQuestion`
holds. -/
theorem orbit73AperiodicQuestion_of_tendsto_root {δ : ℝ} (hδ : 1 < δ)
    (htend : Filter.Tendsto (fun r : ℕ ↦ (sqrtTwoCollatzMap^[r] 73 : ℝ) ^ ((r : ℝ)⁻¹))
      Filter.atTop (nhds δ)) : Orbit73AperiodicQuestion :=
  isSqrtTwoAperiodic_of_tendsto_atTop (tendsto_iterate_atTop_of_tendsto_root hδ htend)

/-! ### 5. Known Cycles, Exact Minimal Periods, Global Basins, and $n < 100$ Classification -/

/-- The 5-cycle $(5, 7, 9, 12, 8)$ of `sqrtTwoCollatzMap`. -/
def cycle5List : List ℕ := [5, 7, 9, 12, 8]

lemma cycle5List_def : cycle5List = [5, 7, 9, 12, 8] := rfl

/-- The 33-cycle $(15, 21, \dots, 22)$ of `sqrtTwoCollatzMap`. -/
def cycle33List : List ℕ :=
  [15, 21, 29, 41, 57, 80, 56, 39, 55, 77, 108, 76, 53, 74, 52, 36, 25, 35, 49,
   69, 97, 137, 193, 272, 192, 135, 190, 134, 94, 66, 46, 32, 22]

lemma cycle33List_def :
    cycle33List =
      [15, 21, 29, 41, 57, 80, 56, 39, 55, 77, 108, 76, 53, 74, 52, 36, 25, 35, 49,
       69, 97, 137, 193, 272, 192, 135, 190, 134, 94, 66, 46, 32, 22] := rfl

private lemma iterate_step_of_cyclic_list {L : List ℕ} (hL : 0 < L.length)
    (hstep : ∀ i : Fin L.length,
      sqrtTwoCollatzStep L[i] = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ hL))
    (r : ℕ) (i : Fin L.length) :
    sqrtTwoCollatzMap^[r] L[i] = L[(i.1 + r) % L.length]'(Nat.mod_lt _ hL) := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, sqrtTwoCollatzMap_eq_step]
    let j : Fin L.length := ⟨(i.1 + r) % L.length, Nat.mod_lt _ hL⟩
    have hj : L[(i.1 + r) % L.length]'(Nat.mod_lt _ hL) = L[j] := rfl
    rw [hj, hstep j]; congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma minimalPeriod_of_nodup_cyclic_list {L : List ℕ} (hL : 0 < L.length)
    (hnodup : L.Nodup)
    (hstep : ∀ i : Fin L.length,
      sqrtTwoCollatzStep L[i] = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ hL))
    {x : ℕ} (hx : x ∈ L) :
    Function.IsPeriodicPt sqrtTwoCollatzMap L.length x ∧
      Function.minimalPeriod sqrtTwoCollatzMap x = L.length := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  have hit := iterate_step_of_cyclic_list hL hstep
  have hper : Function.IsPeriodicPt sqrtTwoCollatzMap L.length (L.get i) := by
    change sqrtTwoCollatzMap^[L.length] L[i] = L[i]
    rw [hit L.length i]; simp [Nat.mod_eq_of_lt i.2]
  refine ⟨hper, le_antisymm (hper.minimalPeriod_le hL) ?_⟩
  have hpos := hper.minimalPeriod_pos hL
  by_contra hlt; push Not at hlt
  set p := Function.minimalPeriod sqrtTwoCollatzMap (L.get i)
  have hp_eq : sqrtTwoCollatzMap^[p] L[i] = L[i] := Function.iterate_minimalPeriod
  rw [hit p i] at hp_eq
  let j : Fin L.length := ⟨(i.1 + p) % L.length, Nat.mod_lt _ hL⟩
  have hmod : (i.1 + p) % L.length = i.1 :=
    congrArg Fin.val ((List.Nodup.get_inj_iff hnodup).mp hp_eq)
  rcases lt_or_ge (i.1 + p) L.length with hsum_lt | hsum_ge
  · rw [Nat.mod_eq_of_lt hsum_lt] at hmod; omega
  · have hmod2 : (i.1 + p) % L.length = i.1 + p - L.length := by
      conv_lhs => rw [show i.1 + p = (i.1 + p - L.length) + L.length by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2] at hmod; omega

/-- `0` has exact minimal period $1$ under `sqrtTwoCollatzMap`. -/
@[simp]
theorem minimalPeriod_sqrtTwoCollatzMap_zero :
    Function.minimalPeriod sqrtTwoCollatzMap 0 = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr sqrtTwoCollatzMap_zero

/-- `1` has exact minimal period $1$ under `sqrtTwoCollatzMap`. -/
@[simp]
theorem minimalPeriod_sqrtTwoCollatzMap_one :
    Function.minimalPeriod sqrtTwoCollatzMap 1 = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr sqrtTwoCollatzMap_one

/-- `cycle5List` is duplicate-free of length $5$. -/
theorem nodup_cycle5List : cycle5List.Nodup ∧ cycle5List.length = 5 := by decide

private lemma cycle5_step (j : Fin cycle5List.length) :
    sqrtTwoCollatzStep cycle5List[j] =
      cycle5List[(j.1 + 1) % cycle5List.length]'(Nat.mod_lt _ (by decide)) := by
  revert j; decide

/-- Forward invariance of `cycle5List` under arbitrary iterates of `sqrtTwoCollatzMap`. -/
theorem iterate_mem_cycle5List {x : ℕ} (hx : x ∈ cycle5List) (r : ℕ) :
    sqrtTwoCollatzMap^[r] x ∈ cycle5List := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  change sqrtTwoCollatzMap^[r] cycle5List[i] ∈ cycle5List
  rw [iterate_step_of_cyclic_list (by decide) cycle5_step r i]; exact List.getElem_mem _

/-- Every member of `cycle5List` is periodic of exact minimal period $5$ under
`sqrtTwoCollatzMap`. -/
theorem minimalPeriod_sqrtTwoCollatzMap_of_mem_cycle5List {x : ℕ} (hx : x ∈ cycle5List) :
    Function.IsPeriodicPt sqrtTwoCollatzMap 5 x ∧
      Function.minimalPeriod sqrtTwoCollatzMap x = 5 :=
  minimalPeriod_of_nodup_cyclic_list (by decide) nodup_cycle5List.1 cycle5_step hx

/-- `cycle33List` is duplicate-free of length $33$. -/
theorem nodup_cycle33List : cycle33List.Nodup ∧ cycle33List.length = 33 := by decide

private lemma cycle33_step (j : Fin cycle33List.length) :
    sqrtTwoCollatzStep cycle33List[j] =
      cycle33List[(j.1 + 1) % cycle33List.length]'(Nat.mod_lt _ (by decide)) := by
  revert j; decide

/-- Forward invariance of `cycle33List` under arbitrary iterates of `sqrtTwoCollatzMap`. -/
theorem iterate_mem_cycle33List {x : ℕ} (hx : x ∈ cycle33List) (r : ℕ) :
    sqrtTwoCollatzMap^[r] x ∈ cycle33List := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  change sqrtTwoCollatzMap^[r] cycle33List[i] ∈ cycle33List
  rw [iterate_step_of_cyclic_list (by decide) cycle33_step r i]; exact List.getElem_mem _

/-- Every member of `cycle33List` is periodic of exact minimal period $33$ under
`sqrtTwoCollatzMap`. -/
theorem minimalPeriod_sqrtTwoCollatzMap_of_mem_cycle33List {x : ℕ} (hx : x ∈ cycle33List) :
    Function.IsPeriodicPt sqrtTwoCollatzMap 33 x ∧
      Function.minimalPeriod sqrtTwoCollatzMap x = 33 :=
  minimalPeriod_of_nodup_cyclic_list (by decide) nodup_cycle33List.1 cycle33_step hx

/-- Exact basin $\{1, 2, 3, 4, 6\}$ of the fixed point $1$ under `sqrtTwoCollatzMap`. -/
def basin1Set : Finset ℕ := {1, 2, 3, 4, 6}

lemma basin1Set_def : basin1Set = {1, 2, 3, 4, 6} := rfl

/-- The 16-element subset $\{7, 8, \dots, 54\}$ of integers reaching the 5-cycle
$(5, 7, 9, 12, 8)$ that omits $5$ itself. -/
def paperBasin5List : Finset ℕ :=
  {7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 26, 27, 28, 38, 40, 54}

lemma paperBasin5List_def :
    paperBasin5List = {7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 26, 27, 28, 38, 40, 54} := rfl

/-- Repaired 17-element exact basin of the 5-cycle $(5, 7, 9, 12, 8)$, restoring $n = 5$. -/
def basin5Set : Finset ℕ := insert 5 paperBasin5List

lemma basin5Set_def : basin5Set = insert 5 paperBasin5List := rfl

/-- Counterexample showing `5` is omitted from `paperBasin5List`: `5 < 10000` reaches a cycle
(`5 ∈ cycle5List`), is distinct from `0`, `basin1Set`, and `paperBasin5List`, and never enters
`cycle33List`. -/
theorem five_counterexample_paperBasin5List :
    5 < 10000 ∧ 5 ≠ 0 ∧ 5 ∉ basin1Set ∧ 5 ∉ paperBasin5List ∧ 5 ∈ cycle5List ∧
      (∃ m > 0, ∃ r > 0, sqrtTwoCollatzMap^[m + r] 5 = sqrtTwoCollatzMap^[m] 5) ∧
      (∀ r : ℕ, sqrtTwoCollatzMap^[r] 5 ∉ cycle33List) := by
  refine ⟨by omega, by omega, by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨5, by omega, 5, by omega, ?_⟩
    have hper := (minimalPeriod_sqrtTwoCollatzMap_of_mem_cycle5List (x := 5) (by decide)).1
    exact hper.apply_iterate 5
  · intro r hr_mem
    have hdisj : ∀ y ∈ cycle5List, y ∉ cycle33List := by decide
    exact hdisj _ (iterate_mem_cycle5List (x := 5) (by decide) r) hr_mem

private lemma reaches_finset_iff_mem_of_preimage_closed {C S : Finset ℕ} (hCS : C ⊆ S)
    (hreach : ∀ x ∈ S, ∃ r : ℕ, sqrtTwoCollatzStep^[r] x ∈ C)
    (hpre : ∀ n : ℕ, sqrtTwoCollatzStep n ∈ S → n ∈ S) (n : ℕ) :
    (∃ r : ℕ, sqrtTwoCollatzMap^[r] n ∈ C) ↔ n ∈ S := by
  simp only [sqrtTwoCollatzMap_iterate_eq_step]
  constructor
  · rintro ⟨r, hr⟩
    induction r generalizing n with
    | zero => exact hCS hr
    | succ r ih =>
      rw [Function.iterate_succ_apply] at hr
      exact hpre n (ih (sqrtTwoCollatzStep n) hr)
  · exact hreach n

/-- **Global Exact Basin of $0$**: across all of $\mathbb{N}$, only $n = 0$ ever reaches $0$ under
`sqrtTwoCollatzMap`. -/
theorem setOf_reaches_zero_eq :
    {n : ℕ | ∃ r : ℕ, sqrtTwoCollatzMap^[r] n = 0} = {0} := by
  ext n
  simpa using reaches_finset_iff_mem_of_preimage_closed (C := {0}) (S := {0})
    (Finset.Subset.refl _) (fun x hx ↦ ⟨0, hx⟩)
    (fun m hm ↦ by
      simp only [Finset.mem_singleton] at hm ⊢
      exact sqrtTwoCollatzMap_eq_zero_iff.mp ((sqrtTwoCollatzMap_eq_step m).trans hm)) n

private lemma basin1_reach : ∀ x ∈ basin1Set, ∃ r ∈ Finset.range 4, sqrtTwoCollatzStep^[r] x = 1 :=
  by decide

private lemma basin1_pre_lt :
    ∀ m ∈ Finset.range 10, sqrtTwoCollatzStep m ∈ basin1Set → m ∈ basin1Set := by decide

/-- **Global Exact Basin of $1$**: across all of $\mathbb{N}$, an integer $n$ eventually reaches $1$
under `sqrtTwoCollatzMap` if and only if $n \in \{1, 2, 3, 4, 6\}$. -/
theorem setOf_reaches_one_eq :
    {n : ℕ | ∃ r : ℕ, sqrtTwoCollatzMap^[r] n = 1} = (basin1Set : Set ℕ) := by
  have hreach : ∀ x ∈ basin1Set, ∃ r : ℕ, sqrtTwoCollatzStep^[r] x ∈ ({1} : Finset ℕ) := fun x hx ↦
    let ⟨r, _, hr⟩ := basin1_reach x hx; ⟨r, Finset.mem_singleton.mpr hr⟩
  have hpre : ∀ m : ℕ, sqrtTwoCollatzStep m ∈ basin1Set → m ∈ basin1Set := fun m hm ↦ by
    have hall : ∀ y ∈ basin1Set, y ≤ 6 := by decide
    have hsq := sq_lt_two_mul_succ_sq_of_sqrtTwoCollatzStep_le (hall _ hm)
    exact basin1_pre_lt m (Finset.mem_range.mpr (by nlinarith)) hm
  ext n
  simpa using reaches_finset_iff_mem_of_preimage_closed (C := {1}) (S := basin1Set)
    (by decide) hreach hpre n

private lemma basin5_reach :
    ∀ x ∈ basin5Set, ∃ r ∈ Finset.range 6, sqrtTwoCollatzStep^[r] x ∈ cycle5List.toFinset := by
  decide

private lemma basin5_pre_lt :
    ∀ m ∈ Finset.range 78, sqrtTwoCollatzStep m ∈ basin5Set → m ∈ basin5Set := by decide

/-- **Global Exact Basin of `(5, 7, 9, 12, 8)`**: across all of $\mathbb{N}$, an integer $n$
eventually enters `cycle5List` under `sqrtTwoCollatzMap` if and only if
$n \in \mathrm{basin5Set}$. -/
theorem setOf_reaches_cycle5_eq :
    {n : ℕ | ∃ r : ℕ, sqrtTwoCollatzMap^[r] n ∈ cycle5List} = (basin5Set : Set ℕ) := by
  have hreach : ∀ x ∈ basin5Set, ∃ r : ℕ, sqrtTwoCollatzStep^[r] x ∈ cycle5List.toFinset :=
    fun x hx ↦ let ⟨r, _, hr⟩ := basin5_reach x hx; ⟨r, hr⟩
  have hpre : ∀ m : ℕ, sqrtTwoCollatzStep m ∈ basin5Set → m ∈ basin5Set := fun m hm ↦ by
    have hall : ∀ y ∈ basin5Set, y ≤ 54 := by decide
    have hsq := sq_lt_two_mul_succ_sq_of_sqrtTwoCollatzStep_le (hall _ hm)
    exact basin5_pre_lt m (Finset.mem_range.mpr (by nlinarith)) hm
  ext n
  simpa using reaches_finset_iff_mem_of_preimage_closed (C := cycle5List.toFinset) (S := basin5Set)
    (by decide) hreach hpre n

private def reachesKnownRepIn : ℕ → ℕ → Bool
  | 0, n => n == 0 || n == 1 || n == 5 || n == 15
  | fuel + 1, n =>
    if n == 0 || n == 1 || n == 5 || n == 15 then true
    else reachesKnownRepIn fuel (sqrtTwoCollatzStep n)

private lemma exists_iterate_of_reachesKnownRepIn {fuel n : ℕ}
    (h : reachesKnownRepIn fuel n = true) :
    ∃ r : ℕ, sqrtTwoCollatzStep^[r] n = 0 ∨ sqrtTwoCollatzStep^[r] n = 1 ∨
      sqrtTwoCollatzStep^[r] n = 5 ∨ sqrtTwoCollatzStep^[r] n = 15 := by
  induction fuel generalizing n with
  | zero =>
    simp only [reachesKnownRepIn, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> exact ⟨0, by simp⟩
  | succ fuel ih =>
    simp only [reachesKnownRepIn] at h
    split_ifs at h with hrep
    · simp only [Bool.or_eq_true, beq_iff_eq] at hrep
      rcases hrep with ((rfl | rfl) | rfl) | rfl <;> exact ⟨0, by simp⟩
    · obtain ⟨r, hr⟩ := ih h
      exact ⟨r + 1, by simpa only [Function.iterate_succ_apply] using hr⟩

private lemma reachesKnownRepIn_lt_100 :
    ∀ k : Fin 100, k.1 = 73 ∨ reachesKnownRepIn 120 k.1 = true := by decide

/-- **Complete Classification for $n < 100$, $n \ne 73$**: every starting integer $n < 100$ other
than $73$ eventually enters one of the four known cycles $\{0\}$, $\{1\}$, `cycle5List`, or
`cycle33List` under `sqrtTwoCollatzMap`. -/
theorem reaches_known_cycle_of_lt_100 {n : ℕ} (hn : n < 100) (hne : n ≠ 73) :
    ∃ r : ℕ, sqrtTwoCollatzMap^[r] n = 0 ∨ sqrtTwoCollatzMap^[r] n = 1 ∨
      sqrtTwoCollatzMap^[r] n ∈ cycle5List ∨ sqrtTwoCollatzMap^[r] n ∈ cycle33List := by
  obtain ⟨r, hr⟩ := exists_iterate_of_reachesKnownRepIn
    ((reachesKnownRepIn_lt_100 ⟨n, hn⟩).resolve_left hne)
  refine ⟨r, ?_⟩
  rw [sqrtTwoCollatzMap_iterate_eq_step]
  rcases hr with h0 | h1 | h5 | h15
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl (h5.symm ▸ by decide)))
  · exact Or.inr (Or.inr (Or.inr (h15.symm ▸ by decide)))

/-- Every starting integer $n < 100$ other than $73$ has an eventually periodic orbit under
`sqrtTwoCollatzMap` (so `¬ IsSqrtTwoAperiodic n`). -/
theorem eventually_periodic_of_lt_100 {n : ℕ} (hn : n < 100) (hne : n ≠ 73) :
    ∃ m > 0, ∃ r > 0, sqrtTwoCollatzMap^[m + r] n = sqrtTwoCollatzMap^[m] n := by
  obtain ⟨k, hk⟩ := reaches_known_cycle_of_lt_100 hn hne
  rcases hk with h0 | h1 | h5 | h33
  · refine ⟨k + 1, by omega, 1, by omega, ?_⟩
    rw [show k + 1 + 1 = 2 + k by omega, show k + 1 = 1 + k by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, h0]; simp
  · refine ⟨k + 1, by omega, 1, by omega, ?_⟩
    rw [show k + 1 + 1 = 2 + k by omega, show k + 1 = 1 + k by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, h1]; simp
  · have hper := (minimalPeriod_sqrtTwoCollatzMap_of_mem_cycle5List h5).1
    refine ⟨k + 1, by omega, 5, by omega, ?_⟩
    rw [show k + 1 + 5 = 1 + (5 + k) by omega, show k + 1 = 1 + k by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, hper.eq]
  · have hper := (minimalPeriod_sqrtTwoCollatzMap_of_mem_cycle33List h33).1
    refine ⟨k + 1, by omega, 33, by omega, ?_⟩
    rw [show k + 1 + 33 = 1 + (33 + k) by omega, show k + 1 = 1 + k by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, hper.eq]

end Papers.arxiv_2302_01904
