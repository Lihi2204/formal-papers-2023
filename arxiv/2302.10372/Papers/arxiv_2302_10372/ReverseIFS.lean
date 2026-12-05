module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louisa F. Barnsley, Michael F. Barnsley,
   "Blowups and Tops of Overlapping Iterated Function Systems", arXiv:2302.10372,
   https://arxiv.org/abs/2302.10372v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10372.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Reverse Iterated Function Systems, Lattice Strip Dynamics, and Fast Basins

This module formalizes under standard Lean axioms Section 3 of Louisa F. Barnsley and
Michael F. Barnsley, *Blowups and Tops of Overlapping Iterated Function Systems*
(`arXiv:2302.10372v1`):

1. **Strichartz's reverse IFS invariant-set characterization**: on any discrete proper metric space
   $M$, a reverse IFS $T : \mathrm{Fin}\,m \to M \to M$ has finitely many periodic points $P$, a
   subset $S \subseteq M$ is invariant iff $S$ is a finite union of forward orbits of points in $P$,
   nonempty invariant sets exist iff $P \ne \emptyset$, and $T$ admits only finitely many invariant
   sets.
2. **Non-proper discrete counterexamples**: without `ProperSpace M`, every discrete metric space is
   locally compact, yet scaling by $2$ and $4$ on both `DyadicPowers`
   ($\{2^n : n \in \mathbb{Z}\} \subseteq \mathbb{R}$) and `DyadicRays`
   ($\{(k \cdot 2^n, 2^n)\} \subseteq \mathbb{R}^2$) has $P = \emptyset$ while admitting nonempty
   (and on `DyadicRays`, infinitely many) invariant sets.
3. **Dyadic and golden-ratio lattice examples**: for $T = \{2x, 2x - 1\}$ on $\mathbb{Z}$,
   $P = \{0, 1\}$ and $\mathbb{Z} = (-\infty, 0] \cup [1, \infty)$ is the union of the forward
   orbits of $0$ and $1$; for $\rho = (\sqrt{5} - 1)/2$ and the lattice strip
   $M = \{(x, y) \in \mathbb{Z}^2 \mid \rho x \le y \le \rho x + 1\}$, $t_1(x, y) = (-x - y, -x)$
   and $t_2(x, y) = (1 - x - y, 1 - x)$ contract lines of slope $-1/\rho$ by $\rho$, fix $(0, 0)$
   and $(0, 1)$, satisfy two-step Euclidean expansiveness ($\sqrt{2}$) and single-step
   expanding-projection expansiveness ($1/\rho$), and decompose $M$ as the union of the forward
   orbits of $(0, 0)$ and $(0, 1)$.
4. **Invertible contractive IFS, inverse IFS, and fast basins**: bounded invariant closure dichotomy
   ($\overline{S} = \emptyset$ or $\overline{S} = A$), invariance of $A$, $\mathbb{R}^n$, periodic
   forward orbits, disjunctive points, free-group orbits, and arbitrary unions, and
   $F^{-1}$-invariance of free-group orbits and the fast basin
   $\{x \mid \exists w \ne [],\, f_w(x) \in A\}$.

## Main declarations

- `exists_uniform_expansiveWith_of_isReverseIFS`, `finite_periodicPointSet_of_isReverseIFS`,
  `isInvariantSet_iff_exists_finset_periodicPointSet`,
  `exists_nonempty_isInvariantSet_iff_periodicPointSet_nonempty`,
  `finite_setOf_isInvariantSet_of_isReverseIFS`
- `DyadicPowers`, `dyadicPowersRIFS`, `isReverseIFS_dyadicPowersRIFS`,
  `periodicPointSet_dyadicPowersRIFS_eq_empty`, `isInvariantSet_univ_dyadicPowersRIFS`,
  `DyadicRays`, `dyadicRaysRIFS`, `infinite_setOf_isInvariantSet_dyadicRaysRIFS`
- `example1RIFS`, `isReverseIFS_example1RIFS`, `periodicPointSet_example1RIFS`,
  `forwardOrbit_zero_union_one_example1RIFS`, `isInvariantSet_univ_example1RIFS`
- `goldenConj`, `GoldenStrip`, `goldenPlaneMap`, `goldenStripMap`,
  `dist_goldenPlaneMap_eq_of_slope`, `not_isReverseIFS_goldenStripMap`,
  `isExpansiveWith_sqrt_two_comp_goldenStripMap`, `isReverseIFS_goldenProjMetricSpace`,
  `forwardOrbit_goldenStripPt0_union_pt1`, `isInvariantSet_univ_goldenStripMap`
- `closure_eq_empty_or_attractor_of_isInvariantSet_of_isBounded`, `freeGroupOrbit`,
  `isInvariantSet_freeGroupOrbit`, `invariant_sets_of_bijective_hyperbolicIFS_euclidean`,
  `inverseIFS`, `isInvariantSet_inverseIFS_freeGroupOrbit`, `fastBasin`,
  `fastBasin_eq_setOf_exists_ne_nil_wordMap`, `isInvariantSet_inverseIFS_fastBasin`

## Source correspondence

- `strichartz-barnsleyF1.tex` (`arXiv:2302.10372v1`), Section 3
  (`\label{reversesec}`, lines 238–365):
  - `\label{theorem2}` (lines 264–269): `isInvariantSet_iff_exists_finset_periodicPointSet`,
    `exists_nonempty_isInvariantSet_iff_periodicPointSet_nonempty`,
    `finite_setOf_isInvariantSet_of_isReverseIFS`.
  - Example 1 (lines 271–275): `example1RIFS`, `isReverseIFS_example1RIFS`,
    `forwardOrbit_zero_union_one_example1RIFS`, `isInvariantSet_univ_example1RIFS`.
  - Example 2 (lines 277–298): `GoldenStrip`, `goldenStripMap`, `dist_goldenPlaneMap_eq_of_slope`,
    `not_isReverseIFS_goldenStripMap`, `isExpansiveWith_sqrt_two_comp_goldenStripMap`,
    `isReverseIFS_goldenProjMetricSpace`, `forwardOrbit_goldenStripPt0_union_pt1`,
    `isInvariantSet_univ_goldenStripMap`.
  - `\label{theorem2x}` (lines 306–325):
    `closure_eq_empty_or_attractor_of_isInvariantSet_of_isBounded`,
    `isInvariantSet_freeGroupOrbit`, `invariant_sets_of_bijective_hyperbolicIFS_euclidean`.
  - Inverse IFS and fast basin (lines 331–352): `inverseIFS`,
    `isInvariantSet_inverseIFS_freeGroupOrbit`, `fastBasin`,
    `fastBasin_eq_setOf_exists_ne_nil_wordMap`, `isInvariantSet_inverseIFS_fastBasin`.

## Formalization notes

1. **Metric properness in `\label{theorem2}` (`arXiv:2302.10372v1`, Section 3, lines 241–269)**:
   Defining a reverse IFS on a locally compact discrete metric space $M$ without compactness of
   closed balls (`ProperSpace M`, cf. R. S. Strichartz, *Canad. J. Math.* 50 (1998), §2,
   Theorem 2.1) admits counterexamples (`DyadicPowers`, `DyadicRays`) with $P = \emptyset$ and
   nonempty (or infinitely many) invariant sets; adding `[ProperSpace M]` yields all conclusions
   unconditionally.
2. **Single-step vs. two-step Euclidean expansiveness in Example 2 (`arXiv:2302.10372v1`, Section 3,
   lines 277–286)**: In the Euclidean metric from $\mathbb{R}^2$, $t_1$ and $t_2$ preserve distance
   $1$ between $(0, 0)$ and $(0, 1)$ (`not_isReverseIFS_goldenStripMap`), whereas every two-step
   composition $t_i \circ t_j$ is Euclidean-expansive with factor $\sqrt{2}$
   (`isExpansiveWith_sqrt_two_comp_goldenStripMap`) and $t_1, t_2$ are single-step expansive with
   factor $1/\rho$ in `goldenProjMetricSpace` (`isReverseIFS_goldenProjMetricSpace`).
-/

@[expose] public section

namespace Papers.arxiv_2302_10372

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

/-! ### 1. Strichartz's Reverse IFS Invariant-Set Theorem -/

section StrichartzTheorem

/-- Every reverse IFS $T : \mathrm{Fin}\,m \to M \to M$ admits a uniform expansion factor $r > 1$
common to all $m$ branches. -/
theorem exists_uniform_expansiveWith_of_isReverseIFS {M : Type*} [PseudoMetricSpace M] {m : ℕ}
    {T : Fin m → M → M} (hT : IsReverseIFS T) :
    ∃ r : ℝ, 1 < r ∧ ∀ i : Fin m, IsExpansiveWith r (T i) := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.zero_lt_of_lt hT.one_lt⟩⟩
  choose rFn hrFn using hT.isExpansive
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty rFn
  have hr_gt : 1 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hrFn i).one_lt
  refine ⟨r, hr_gt, fun i ↦ ⟨hr_gt, fun x y hxy ↦ ?_⟩⟩
  exact (mul_le_mul_of_nonneg_right (Finset.inf'_le rFn (Finset.mem_univ i)) dist_nonneg).trans
    ((hrFn i).mul_dist_le hxy)

private lemma dist_sub_le_inv_mul_dist_apply_sub {M : Type*} [PseudoMetricSpace M] {m : ℕ}
    {T : Fin m → M → M} {r C : ℝ} (hr1 : 1 < r)
    (hr : ∀ i : Fin m, IsExpansiveWith r (T i)) (x₀ : M)
    (hC : ∀ i : Fin m, dist (T i x₀) x₀ ≤ C) (i : Fin m) (z : M) :
    dist z x₀ - C / (r - 1) ≤ r⁻¹ * (dist (T i z) x₀ - C / (r - 1)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr1
  have hstep : r * dist z x₀ ≤ dist (T i z) x₀ + C := by
    have h1 := (hr i).mul_dist_le_all z x₀
    have h2 := dist_triangle (T i z) x₀ (T i x₀)
    rw [dist_comm x₀ (T i x₀)] at h2
    linarith [hC i]
  have hR_eq : (r - 1) * (C / (r - 1)) = C := mul_div_cancel₀ C hr_sub.ne'
  have hmul : r * (dist z x₀ - C / (r - 1)) ≤ dist (T i z) x₀ - C / (r - 1) := by linarith
  calc dist z x₀ - C / (r - 1)
      = r⁻¹ * (r * (dist z x₀ - C / (r - 1))) := by rw [inv_mul_cancel_left₀ hr_pos.ne']
    _ ≤ r⁻¹ * (dist (T i z) x₀ - C / (r - 1)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hr_pos.le)

private lemma dist_sub_le_inv_pow_mul_dist_wordMap_sub {M : Type*} [PseudoMetricSpace M] {m : ℕ}
    {T : Fin m → M → M} {r C : ℝ} (hr1 : 1 < r)
    (hr : ∀ i : Fin m, IsExpansiveWith r (T i)) (x₀ : M)
    (hC : ∀ i : Fin m, dist (T i x₀) x₀ ≤ C) (w : Dynamics.Word (Fin m)) (z : M) :
    dist z x₀ - C / (r - 1) ≤
      (r⁻¹) ^ w.length * (dist (Dynamics.wordMap T w z) x₀ - C / (r - 1)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  induction w generalizing z with
  | nil => simp
  | cons i u ih =>
    rw [List.length_cons, pow_succ, Dynamics.wordMap_cons, Function.comp_apply, mul_assoc]
    exact (ih z).trans <| mul_le_mul_of_nonneg_left
      (dist_sub_le_inv_mul_dist_apply_sub hr1 hr x₀ hC i (Dynamics.wordMap T u z))
      (pow_nonneg (inv_nonneg.mpr hr_pos.le) u.length)

private def backWord {M : Type*} {m : ℕ} {S : Set M} (idx : ↥S → Fin m) (pred : ↥S → ↥S) :
    ↥S → ℕ → Dynamics.Word (Fin m)
  | _, 0 => []
  | s, n + 1 => idx s :: backWord idx pred (pred s) n

private lemma length_backWord {M : Type*} {m : ℕ} {S : Set M} (idx : ↥S → Fin m) (pred : ↥S → ↥S)
    (s : ↥S) (n : ℕ) : (backWord idx pred s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [backWord, ih]

private lemma wordMap_backWord_iterate {M : Type*} {m : ℕ} {T : Fin m → M → M} {S : Set M}
    (idx : ↥S → Fin m) (pred : ↥S → ↥S) (hpred : ∀ s : ↥S, T (idx s) (pred s).1 = s.1)
    (s : ↥S) (n : ℕ) :
    Dynamics.wordMap T (backWord idx pred s n) (pred^[n] s).1 = s.1 := by
  induction n generalizing s with
  | zero => simp [backWord]
  | succ n ih =>
    rw [backWord, Dynamics.wordMap_cons, Function.comp_apply, Function.iterate_succ_apply,
      ih (pred s), hpred s]

section ProperDiscrete

variable {M : Type*} [MetricSpace M] [DiscreteTopology M] [ProperSpace M] {m : ℕ}
  {T : Fin m → M → M}

private lemma finite_closedBall_of_proper_discrete (x₀ : M) (R : ℝ) :
    (Metric.closedBall x₀ R).Finite := by
  obtain ⟨t, ht⟩ := (isCompact_closedBall x₀ R).elim_finite_subcover
    (fun x : M ↦ ({x} : Set M)) (fun _ ↦ isOpen_discrete _) (fun x _ ↦ mem_iUnion.mpr ⟨x, rfl⟩)
  exact (t.finite_toSet.biUnion fun x _ ↦ finite_singleton x).subset ht

/-- On a discrete proper metric space $M$, the periodic point set `periodicPointSet T` of any
reverse IFS $T$ is finite. -/
theorem finite_periodicPointSet_of_isReverseIFS (hT : IsReverseIFS T) :
    (periodicPointSet T).Finite := by
  rcases isEmpty_or_nonempty M with _ | hne
  · exact Set.toFinite _
  obtain ⟨x₀⟩ := hne
  have : Nonempty (Fin m) := ⟨⟨0, Nat.zero_lt_of_lt hT.one_lt⟩⟩
  obtain ⟨r, hr1, hr⟩ := exists_uniform_expansiveWith_of_isReverseIFS hT
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ dist (T i x₀) x₀
  have hC : ∀ i : Fin m, dist (T i x₀) x₀ ≤ C :=
    fun i ↦ Finset.le_sup' (fun j : Fin m ↦ dist (T j x₀) x₀) (Finset.mem_univ i)
  let R₀ : ℝ := C / (r - 1)
  refine (finite_closedBall_of_proper_discrete x₀ R₀).subset fun p hp ↦ ?_
  rcases mem_periodicPointSet_iff.mp hp with ⟨w, hw, hfp⟩
  have hbound := dist_sub_le_inv_pow_mul_dist_wordMap_sub hr1 hr x₀ hC w p
  rw [hfp.eq] at hbound; rw [Metric.mem_closedBall]
  by_contra hgt; push Not at hgt
  have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hr1).le
  have hpow_lt : (r⁻¹) ^ w.length < 1 :=
    pow_lt_one₀ hinv_nn (inv_lt_one_of_one_lt₀ hr1) (List.length_pos_of_ne_nil hw).ne'
  linarith [mul_lt_mul_of_pos_right hpow_lt (sub_pos.mpr hgt)]

/-- Every element of an invariant set $S$ of a reverse IFS on a discrete proper metric space lies in
the forward orbit of some periodic point $p \in P \cap S$. -/
theorem exists_mem_periodicPointSet_and_mem_forwardOrbit_of_isInvariantSet
    (hT : IsReverseIFS T) {S : Set M} (hS : IsInvariantSet T S) {y : M} (hy : y ∈ S) :
    ∃ p ∈ periodicPointSet T ∩ S, y ∈ forwardOrbit T p := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.zero_lt_of_lt hT.one_lt⟩⟩
  obtain ⟨r, hr1, hr⟩ := exists_uniform_expansiveWith_of_isReverseIFS hT
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ dist (T i y) y
  have hC : ∀ i : Fin m, dist (T i y) y ≤ C :=
    fun i ↦ Finset.le_sup' (fun j : Fin m ↦ dist (T j y) y) (Finset.mem_univ i)
  let R₀ : ℝ := C / (r - 1)
  let R₁ : ℝ := R₀ + 1
  have hpre : ∀ s : ↥S, ∃ (i : Fin m) (s' : ↥S), T i s'.1 = s.1 := fun ⟨z, hz⟩ ↦ by
    rw [← hS.iUnion_image_eq, mem_iUnion] at hz
    rcases hz with ⟨i, z', hz', hzz'⟩; exact ⟨i, ⟨z', hz'⟩, hzz'⟩
  choose idx pred hpred using hpre
  let s₀ : ↥S := ⟨y, hy⟩
  have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hr1).le
  have htend : Tendsto (fun n : ℕ ↦ (r⁻¹) ^ n * (dist y y - R₀)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn (inv_lt_one_of_one_lt₀ hr1)).mul_const
        (dist y y - R₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  have hmem_ball : ∀ n ≥ N, (pred^[n] s₀).1 ∈ Metric.closedBall y R₁ := fun n hn ↦ by
    have hb := dist_sub_le_inv_pow_mul_dist_wordMap_sub hr1 hr y hC (backWord idx pred s₀ n)
      (pred^[n] s₀).1
    rw [length_backWord, wordMap_backWord_iterate idx pred hpred s₀ n] at hb
    rw [Metric.mem_closedBall]; linarith [hN n hn]
  have : Finite ↥(Metric.closedBall y R₁) := (finite_closedBall_of_proper_discrete y R₁).to_subtype
  let seq : ℕ → ↥(Metric.closedBall y R₁) :=
    fun k ↦ ⟨(pred^[N + 1 + k] s₀).1, hmem_ball (N + 1 + k) (by omega)⟩
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  wlog hab : a < b generalizing a b
  · exact this b a hab_ne.symm hab_eq.symm (lt_of_le_of_ne (not_lt.mp hab) hab_ne.symm)
  let k : ℕ := N + 1 + a
  let d : ℕ := b - a
  have hkd_eq : d + k = N + 1 + b := by omega
  let pSub : ↥S := pred^[k] s₀
  have hp_iter : (pred^[d] pSub).1 = pSub.1 := by
    have hval : (seq b).1 = (seq a).1 := congr_arg Subtype.val hab_eq.symm
    change (pred^[N + 1 + b] s₀).1 = pSub.1 at hval
    rwa [← hkd_eq, Function.iterate_add_apply] at hval
  have hp_per : pSub.1 ∈ periodicPointSet T := by
    refine mem_periodicPointSet_iff.mpr ⟨backWord idx pred pSub d, fun hnil ↦ ?_, ?_⟩
    · have hlen := length_backWord idx pred pSub d; rw [hnil] at hlen; simp at hlen; omega
    · change Dynamics.wordMap T (backWord idx pred pSub d) pSub.1 = pSub.1
      conv_lhs => rw [← hp_iter]
      exact wordMap_backWord_iterate idx pred hpred pSub d
  have hy_orb : y ∈ forwardOrbit T pSub.1 := by
    refine mem_forwardOrbit_iff.mpr ⟨backWord idx pred s₀ k, fun hnil ↦ ?_,
      wordMap_backWord_iterate idx pred hpred s₀ k⟩
    have hlen := length_backWord idx pred s₀ k; rw [hnil] at hlen; simp at hlen; omega
  exact ⟨pSub.1, ⟨hp_per, pSub.2⟩, hy_orb⟩

/-- Every invariant set $S$ of a reverse IFS on a discrete proper metric space equals the union of
the forward orbits of the periodic points contained in $S$. -/
theorem eq_biUnion_periodicPointSet_inter_of_isInvariantSet
    (hT : IsReverseIFS T) {S : Set M} (hS : IsInvariantSet T S) :
    S = ⋃ p ∈ periodicPointSet T ∩ S, forwardOrbit T p := by
  refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun _ hp ↦
    forwardOrbit_subset_of_isInvariantSet hS hp.2)
  obtain ⟨p, hp, hy_orb⟩ :=
    exists_mem_periodicPointSet_and_mem_forwardOrbit_of_isInvariantSet hT hS hy
  exact mem_biUnion hp hy_orb

/-- Strichartz's invariant-set characterization for a reverse IFS on a discrete proper metric space:
a subset $S \subseteq M$ is invariant under $T$ if and only if $S$ is a finite union of forward
orbits of periodic points $p \in P$. -/
theorem isInvariantSet_iff_exists_finset_periodicPointSet (hT : IsReverseIFS T) {S : Set M} :
    IsInvariantSet T S ↔
      ∃ Q : Finset M, (↑Q : Set M) ⊆ periodicPointSet T ∧ S = ⋃ p ∈ Q, forwardOrbit T p := by
  constructor
  · intro hS
    have hPS_fin : (periodicPointSet T ∩ S).Finite :=
      (finite_periodicPointSet_of_isReverseIFS hT).subset inter_subset_left
    refine ⟨hPS_fin.toFinset, by rw [Set.Finite.coe_toFinset]; exact inter_subset_left, ?_⟩
    simpa only [Set.Finite.mem_toFinset] using
      eq_biUnion_periodicPointSet_inter_of_isInvariantSet hT hS
  · rintro ⟨Q, hQ, rfl⟩
    exact isInvariantSet_iUnion fun p ↦ isInvariantSet_iUnion fun hp ↦
      (isInvariantSet_forwardOrbit_of_mem_periodicPointSet (hQ hp)).2

/-- For a reverse IFS on a discrete proper metric space, nonempty invariant sets exist if and only
if the periodic point set $P$ is nonempty. -/
theorem exists_nonempty_isInvariantSet_iff_periodicPointSet_nonempty (hT : IsReverseIFS T) :
    (∃ S : Set M, S.Nonempty ∧ IsInvariantSet T S) ↔ (periodicPointSet T).Nonempty := by
  constructor
  · rintro ⟨S, ⟨y, hy⟩, hS⟩
    obtain ⟨p, hp, _⟩ :=
      exists_mem_periodicPointSet_and_mem_forwardOrbit_of_isInvariantSet hT hS hy
    exact ⟨p, hp.1⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hp_mem, hp_inv⟩ := isInvariantSet_forwardOrbit_of_mem_periodicPointSet hp
    exact ⟨forwardOrbit T p, ⟨p, hp_mem⟩, hp_inv⟩

/-- A reverse IFS on a discrete proper metric space admits at most finitely many invariant sets. -/
theorem finite_setOf_isInvariantSet_of_isReverseIFS (hT : IsReverseIFS T) :
    {S : Set M | IsInvariantSet T S}.Finite := by
  have : Finite ↥(periodicPointSet T) := (finite_periodicPointSet_of_isReverseIFS hT).to_subtype
  let Φ : Set ↥(periodicPointSet T) → Set M := fun A ↦ ⋃ q ∈ A, forwardOrbit T q.1
  refine (Set.finite_range Φ).subset fun S hS ↦ ⟨{q : ↥(periodicPointSet T) | q.1 ∈ S}, ?_⟩
  ext x; simp only [Φ, mem_iUnion, exists_prop, Subtype.exists]
  conv_rhs => rw [eq_biUnion_periodicPointSet_inter_of_isInvariantSet hT hS]
  simp only [mem_iUnion, mem_inter_iff, exists_prop]; tauto

end ProperDiscrete

end StrichartzTheorem

/-! ### 2. Non-Proper Locally Compact Discrete Counterexamples -/

section NonProperCounterexample

/-- The subset $\{x \in \mathbb{R} \mid \exists n \in \mathbb{Z},\, 2^n = x\}$ of dyadic powers. -/
noncomputable def dyadicPowersSet : Set ℝ := {x : ℝ | ∃ n : ℤ, (2 : ℝ) ^ n = x}

/-- The metric space $\{2^n \mid n \in \mathbb{Z}\}$ equipped with the Euclidean distance inherited
from $\mathbb{R}$. -/
abbrev DyadicPowers : Type := ↥dyadicPowersSet

private lemma dyadicPowers_val_pos (x : DyadicPowers) : 0 < x.1 := by
  rcases x.2 with ⟨n, hxn⟩; rw [← hxn]; positivity

private lemma eq_of_abs_two_zpow_sub_lt {k n : ℤ}
    (h : |(2 : ℝ) ^ k - (2 : ℝ) ^ n| < (2 : ℝ) ^ (n - 1)) : k = n := by
  have hn1_pos : 0 < (2 : ℝ) ^ (n - 1) := by positivity
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · have hk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (n - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [zpow_sub_one₀ (by norm_num)]; ring
    have habs : (2 : ℝ) ^ (n - 1) ≤ |(2 : ℝ) ^ k - (2 : ℝ) ^ n| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  · rfl
  · have hk_ge : 2 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ k :=
      calc 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := by rw [zpow_add_one₀ (by norm_num)]; ring
        _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn1_le : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have habs : (2 : ℝ) ^ n ≤ |(2 : ℝ) ^ k - (2 : ℝ) ^ n| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    linarith

/-- Every point of `DyadicPowers` is isolated in the Euclidean metric from $\mathbb{R}$, so
`DyadicPowers` carries the discrete topology. -/
instance instDiscreteTopologyDyadicPowers : DiscreteTopology DyadicPowers := by
  rw [discreteTopology_iff_isOpen_singleton]; intro x
  rcases x.2 with ⟨n, hxn⟩; rw [Metric.isOpen_singleton_iff]
  refine ⟨(2 : ℝ) ^ (n - 1), by positivity, fun y hy ↦ Subtype.ext ?_⟩
  rcases y.2 with ⟨k, hyk⟩
  have hdist : |(2 : ℝ) ^ k - (2 : ℝ) ^ n| < (2 : ℝ) ^ (n - 1) := by
    rw [hyk, hxn]; simpa only [Subtype.dist_eq, Real.dist_eq] using hy
  rw [← hyk, ← hxn, eq_of_abs_two_zpow_sub_lt hdist]

/-- As a discrete metric space, `DyadicPowers` is locally compact. -/
theorem locallyCompactSpace_dyadicPowers : LocallyCompactSpace DyadicPowers := inferInstance

/-- Two-branch reverse IFS $t_0(x) = 2x$, $t_1(x) = 4x$ on `DyadicPowers`. -/
noncomputable def dyadicPowersRIFS : Fin 2 → DyadicPowers → DyadicPowers
  | 0 => fun x ↦ ⟨2 * x.1, let ⟨n, hxn⟩ := x.2
      ⟨n + 1, by rw [zpow_add_one₀ (by norm_num), hxn]; ring⟩⟩
  | 1 => fun x ↦ ⟨4 * x.1, let ⟨n, hxn⟩ := x.2
      ⟨n + 2, by
        have : n + 2 = n + 1 + 1 := by omega
        rw [this, zpow_add_one₀ (by norm_num), zpow_add_one₀ (by norm_num), hxn]; ring⟩⟩

@[simp] lemma dyadicPowersRIFS_zero_val (x : DyadicPowers) :
    (dyadicPowersRIFS 0 x).1 = 2 * x.1 := rfl
@[simp] lemma dyadicPowersRIFS_one_val (x : DyadicPowers) :
    (dyadicPowersRIFS 1 x).1 = 4 * x.1 := rfl

/-- Branch `0` of `dyadicPowersRIFS` is expansive with factor $2$. -/
theorem isExpansiveWith_dyadicPowersRIFS_zero : IsExpansiveWith 2 (dyadicPowersRIFS 0) :=
  ⟨by norm_num, fun x y _ ↦ le_of_eq <| by
    change 2 * |x.1 - y.1| = |2 * x.1 - 2 * y.1|
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]⟩

/-- Branch `1` of `dyadicPowersRIFS` is expansive with factor $4$. -/
theorem isExpansiveWith_dyadicPowersRIFS_one : IsExpansiveWith 4 (dyadicPowersRIFS 1) :=
  ⟨by norm_num, fun x y _ ↦ le_of_eq <| by
    change 4 * |x.1 - y.1| = |4 * x.1 - 4 * y.1|
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]⟩

/-- `dyadicPowersRIFS` is a reverse IFS on `DyadicPowers`. -/
theorem isReverseIFS_dyadicPowersRIFS : IsReverseIFS dyadicPowersRIFS :=
  ⟨by decide, fun i ↦ by
    fin_cases i
    · exact isExpansiveWith_dyadicPowersRIFS_zero.isExpansive
    · exact isExpansiveWith_dyadicPowersRIFS_one.isExpansive⟩

/-- The two branches of `dyadicPowersRIFS` are distinct maps (`Function.Injective`). -/
theorem injective_dyadicPowersRIFS : Function.Injective dyadicPowersRIFS := by
  intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso; let x₀ : DyadicPowers := ⟨1, 0, zpow_zero 2⟩
    have hval := congr_arg (fun f : DyadicPowers → DyadicPowers ↦ (f x₀).1) hij
    norm_num [dyadicPowersRIFS, x₀] at hval

/-- Both branches of `dyadicPowersRIFS` are surjective, so `univ` is a nonempty invariant set. -/
theorem isInvariantSet_univ_dyadicPowersRIFS :
    IsInvariantSet dyadicPowersRIFS (univ : Set DyadicPowers) := by
  refine isInvariantSet_univ_of_surjective fun i y ↦ ?_
  rcases y.2 with ⟨n, hyn⟩; fin_cases i
  · exact ⟨⟨(2 : ℝ) ^ (n - 1), n - 1, rfl⟩, Subtype.ext <| by
      change 2 * (2 : ℝ) ^ (n - 1) = y.1; rw [← hyn, zpow_sub_one₀ (by norm_num)]; ring⟩
  · refine ⟨⟨(2 : ℝ) ^ (n - 2), n - 2, rfl⟩, Subtype.ext ?_⟩
    change 4 * (2 : ℝ) ^ (n - 2) = y.1
    have hn : n - 2 = n - 1 - 1 := by omega
    rw [← hyn, hn, zpow_sub_one₀ (by norm_num), zpow_sub_one₀ (by norm_num)]; ring

/-- `DyadicPowers` is nonempty. -/
theorem nonempty_univ_dyadicPowers : (univ : Set DyadicPowers).Nonempty :=
  ⟨⟨1, 0, zpow_zero 2⟩, mem_univ _⟩

private lemma le_wordMap_dyadicPowersRIFS_val (w : Dynamics.Word (Fin 2)) (x : DyadicPowers) :
    x.1 ≤ (Dynamics.wordMap dyadicPowersRIFS w x).1 := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply]
    have := dyadicPowers_val_pos (Dynamics.wordMap dyadicPowersRIFS u x)
    fin_cases i <;> simp <;> linarith

/-- The periodic point set of `dyadicPowersRIFS` is empty. -/
theorem periodicPointSet_dyadicPowersRIFS_eq_empty :
    periodicPointSet dyadicPowersRIFS = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rcases mem_periodicPointSet_iff.mp hx with ⟨w, hw, hfp⟩
  cases w with
  | nil => exact hw rfl
  | cons i u =>
    have hval := congr_arg Subtype.val hfp.eq
    rw [Dynamics.wordMap_cons, Function.comp_apply] at hval
    have := le_wordMap_dyadicPowersRIFS_val u x; have := dyadicPowers_val_pos x
    fin_cases i <;> simp at hval <;> linarith

/-- `univ : Set DyadicPowers` is an invariant set of `dyadicPowersRIFS` that is not a finite union
of forward orbits of points in `periodicPointSet dyadicPowersRIFS`. -/
theorem not_exists_finset_periodicPointSet_univ_dyadicPowersRIFS :
    ¬ ∃ Q : Finset DyadicPowers,
        (↑Q : Set DyadicPowers) ⊆ periodicPointSet dyadicPowersRIFS ∧
        (univ : Set DyadicPowers) = ⋃ p ∈ Q, forwardOrbit dyadicPowersRIFS p := by
  rintro ⟨Q, hQ, huniv⟩
  rw [periodicPointSet_dyadicPowersRIFS_eq_empty, subset_empty_iff, Finset.coe_eq_empty] at hQ
  subst hQ; obtain ⟨x, hx⟩ := nonempty_univ_dyadicPowers; rw [huniv] at hx; simp at hx

/-- The planar subset $\{(k \cdot 2^n, 2^n) \mid k \in \mathbb{N},\, n \in \mathbb{Z}\} \subseteq
\mathbb{R}^2$ of countably many dyadic rays. -/
noncomputable def dyadicRaysSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ (k : ℕ) (n : ℤ), p 0 = (k : ℝ) * (2 : ℝ) ^ n ∧ p 1 = (2 : ℝ) ^ n}

/-- The metric space of countably many planar dyadic rays equipped with the Euclidean distance from
$\mathbb{R}^2$. -/
abbrev DyadicRays : Type := ↥dyadicRaysSet

/-- Every point of `DyadicRays` is isolated in $\mathbb{R}^2$, so `DyadicRays` is a discrete (and
hence locally compact) metric space. -/
instance instDiscreteTopologyDyadicRays : DiscreteTopology DyadicRays := by
  rw [discreteTopology_iff_isOpen_singleton]; intro x
  rcases x.2 with ⟨k, n, hxk, hxn⟩; rw [Metric.isOpen_singleton_iff]
  refine ⟨(2 : ℝ) ^ (n - 1), by positivity, fun y hy ↦ Subtype.ext ?_⟩
  rcases y.2 with ⟨k', n', hyk, hyn⟩
  have hdist : ‖y.1 - x.1‖ < (2 : ℝ) ^ (n - 1) := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hy
  have hc1 : |y.1 1 - x.1 1| ≤ ‖y.1 - x.1‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y.1 - x.1) 1
  have hn_eq : n' = n := eq_of_abs_two_zpow_sub_lt (by rw [← hyn, ← hxn]; exact hc1.trans_lt hdist)
  subst n'
  have hc0 : |y.1 0 - x.1 0| ≤ ‖y.1 - x.1‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y.1 - x.1) 0
  have hpow_lt : (2 : ℝ) ^ (n - 1) < (2 : ℝ) ^ n := zpow_lt_zpow_right₀ (by norm_num) (by omega)
  have hpow_pos : 0 < (2 : ℝ) ^ n := by positivity
  have hk_diff : |(k' : ℝ) - (k : ℝ)| * (2 : ℝ) ^ n < 1 * (2 : ℝ) ^ n := by
    have : |y.1 0 - x.1 0| = |(k' : ℝ) - (k : ℝ)| * (2 : ℝ) ^ n := by
      rw [hyk, hxk, ← sub_mul, abs_mul, abs_of_pos hpow_pos]
    linarith
  have hk_int : |(k' : ℤ) - (k : ℤ)| < 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right hk_diff hpow_pos.le
  have hk_eq : k' = k := by rw [abs_lt] at hk_int; omega
  subst k'; ext i; fin_cases i <;> simp [hyk, hxk, hyn, hxn]

/-- `DyadicRays` is locally compact. -/
theorem locallyCompactSpace_dyadicRays : LocallyCompactSpace DyadicRays := inferInstance

/-- Two-branch reverse IFS $t_0(p) = 2p$, $t_1(p) = 4p$ on `DyadicRays`. -/
noncomputable def dyadicRaysRIFS : Fin 2 → DyadicRays → DyadicRays
  | 0 => fun p ↦ ⟨(2 : ℝ) • p.1, by
      rcases p.2 with ⟨k, n, h0, h1⟩
      exact ⟨k, n + 1, by simp [h0, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring,
        by simp [h1, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring⟩⟩
  | 1 => fun p ↦ ⟨(4 : ℝ) • p.1, by
      rcases p.2 with ⟨k, n, h0, h1⟩
      have hn2 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by
        have : n + 2 = n + 1 + 1 := by omega
        rw [this, zpow_add_one₀ (by norm_num), zpow_add_one₀ (by norm_num)]; ring
      exact ⟨k, n + 2, by simp [h0, hn2]; ring, by simp [h1, hn2]⟩⟩

/-- `dyadicRaysRIFS` is a reverse IFS on `DyadicRays` with distinct branches. -/
theorem isReverseIFS_dyadicRaysRIFS :
    IsReverseIFS dyadicRaysRIFS ∧ Function.Injective dyadicRaysRIFS := by
  refine ⟨⟨by decide, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · refine ⟨2, by norm_num, fun x y _ ↦ le_of_eq ?_⟩
      change 2 * ‖x.1 - y.1‖ = ‖(2 : ℝ) • x.1 - (2 : ℝ) • y.1‖
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    · refine ⟨4, by norm_num, fun x y _ ↦ le_of_eq ?_⟩
      change 4 * ‖x.1 - y.1‖ = ‖(4 : ℝ) • x.1 - (4 : ℝ) • y.1‖
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso; let p₀ : DyadicRays := ⟨!₂[0, 1], 0, 0, by simp, by simp⟩
      have hval := congr_arg (fun f : DyadicRays → DyadicRays ↦ (f p₀).1 1) hij
      norm_num [dyadicRaysRIFS, p₀] at hval

private lemma le_wordMap_dyadicRaysRIFS_coord1 (w : Dynamics.Word (Fin 2)) (p : DyadicRays) :
    p.1 1 ≤ (Dynamics.wordMap dyadicRaysRIFS w p).1 1 := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply]
    rcases (Dynamics.wordMap dyadicRaysRIFS u p).2 with ⟨_, n, _, h1⟩
    have hpos : 0 < (Dynamics.wordMap dyadicRaysRIFS u p).1 1 := by rw [h1]; positivity
    fin_cases i <;> simp [dyadicRaysRIFS] <;> linarith

/-- The periodic point set of `dyadicRaysRIFS` is empty. -/
theorem periodicPointSet_dyadicRaysRIFS_eq_empty : periodicPointSet dyadicRaysRIFS = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  rcases mem_periodicPointSet_iff.mp hp with ⟨w, hw, hfp⟩
  cases w with
  | nil => exact hw rfl
  | cons i u =>
    have hval := congr_arg (fun q : DyadicRays ↦ q.1 1) hfp.eq
    rw [Dynamics.wordMap_cons, Function.comp_apply] at hval
    have hle := le_wordMap_dyadicRaysRIFS_coord1 u p
    rcases p.2 with ⟨_, n, _, h1⟩
    have hp_pos : 0 < p.1 1 := by rw [h1]; positivity
    fin_cases i <;> simp [dyadicRaysRIFS] at hval <;> linarith

/-- The $k$-th individual ray $\{p \in \mathrm{DyadicRays} \mid p_0 = k p_1\}$ in `DyadicRays`. -/
def dyadicRaySlice (k : ℕ) : Set DyadicRays := {p : DyadicRays | p.1 0 = (k : ℝ) * p.1 1}

/-- Each individual ray `dyadicRaySlice k` is an invariant set of `dyadicRaysRIFS`. -/
theorem isInvariantSet_dyadicRaySlice (k : ℕ) :
    IsInvariantSet dyadicRaysRIFS (dyadicRaySlice k) := by
  rw [isInvariantSet_iff]
  refine Subset.antisymm (iUnion_subset fun i ↦ ?_) fun p hp ↦ ?_
  · rintro _ ⟨q, hq, rfl⟩
    change (dyadicRaysRIFS i q).1 0 = (k : ℝ) * (dyadicRaysRIFS i q).1 1
    have hq0 : q.1 0 = (k : ℝ) * q.1 1 := hq
    fin_cases i <;> simp [dyadicRaysRIFS, hq0] <;> ring
  · rcases p.2 with ⟨k', n, hp0, hp1⟩
    have hp_eq : p.1 0 = (k : ℝ) * p.1 1 := hp
    have hpow_pos : 0 < (2 : ℝ) ^ n := by positivity
    have hkk : k' = k := Nat.cast_injective <|
      mul_right_cancel₀ hpow_pos.ne' (by rw [← hp0, hp_eq, hp1])
    subst k'
    let q : DyadicRays := ⟨!₂[(k : ℝ) * (2 : ℝ) ^ (n - 1), (2 : ℝ) ^ (n - 1)],
      k, n - 1, by simp, by simp⟩
    have hq_mem : q ∈ dyadicRaySlice k := by change q.1 0 = (k : ℝ) * q.1 1; simp [q]
    refine mem_iUnion.mpr ⟨0, q, hq_mem, Subtype.ext ?_⟩
    have hn : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by rw [zpow_sub_one₀ (by norm_num)]; ring
    ext j; fin_cases j
    · simp only [Fin.zero_eta, dyadicRaysRIFS, PiLp.smul_apply, smul_eq_mul, q,
        Matrix.cons_val_zero, hp0, hn]; ring
    · simp only [Fin.mk_one, dyadicRaysRIFS, PiLp.smul_apply, smul_eq_mul, q,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hp1, hn]

/-- Without `ProperSpace`, a reverse IFS on a locally compact discrete metric space can possess
infinitely many distinct invariant sets even when $P = \emptyset$. -/
theorem infinite_setOf_isInvariantSet_dyadicRaysRIFS :
    {S : Set DyadicRays | IsInvariantSet dyadicRaysRIFS S}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := dyadicRaySlice) (fun k₁ k₂ h ↦ ?_)
    isInvariantSet_dyadicRaySlice
  let p₁ : DyadicRays := ⟨!₂[(k₁ : ℝ), 1], k₁, 0, by simp, by simp⟩
  have hp₁ : p₁ ∈ dyadicRaySlice k₁ := by change p₁.1 0 = (k₁ : ℝ) * p₁.1 1; simp [p₁]
  rw [h] at hp₁; change p₁.1 0 = (k₂ : ℝ) * p₁.1 1 at hp₁
  simpa [p₁] using hp₁

end NonProperCounterexample

/-! ### 3. Example 1: Dyadic Reverse IFS on $\mathbb{Z}$ -/

section Example1

/-- The dyadic reverse IFS $t_0(x) = 2x$, $t_1(x) = 2x - 1$ on $\mathbb{Z}$. -/
def example1RIFS : Fin 2 → ℤ → ℤ
  | 0 => fun x ↦ 2 * x
  | 1 => fun x ↦ 2 * x - 1

lemma example1RIFS_def :
    example1RIFS = fun i : Fin 2 ↦ match i with | 0 => (2 * ·) | 1 => (2 * · - 1) := rfl
@[simp, grind =] lemma example1RIFS_zero (x : ℤ) : example1RIFS 0 x = 2 * x := rfl
@[simp, grind =] lemma example1RIFS_one (x : ℤ) : example1RIFS 1 x = 2 * x - 1 := rfl

/-- Each branch of `example1RIFS` on $\mathbb{Z}$ is expansive with factor $2$. -/
theorem isExpansiveWith_example1RIFS (i : Fin 2) : IsExpansiveWith 2 (example1RIFS i) := by
  refine ⟨by norm_num, fun x y _ ↦ le_of_eq ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, example1RIFS_zero, example1RIFS_one,
    Int.dist_eq, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_one]
  · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · have : (2 * (x : ℝ) - 1) - (2 * (y : ℝ) - 1) = 2 * ((x : ℝ) - (y : ℝ)) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- `example1RIFS` is a reverse IFS on the discrete proper metric space $\mathbb{Z}$. -/
theorem isReverseIFS_example1RIFS : IsReverseIFS example1RIFS :=
  ⟨by decide, fun i ↦ (isExpansiveWith_example1RIFS i).isExpansive⟩

/-- The unique fixed point of `example1RIFS 0` ($x \mapsto 2x$) is $0$. -/
@[simp] theorem fixedPoints_example1RIFS_zero : Function.fixedPoints (example1RIFS 0) = {0} := by
  ext x; simp only [Function.mem_fixedPoints_iff, example1RIFS_zero, mem_singleton_iff]; omega

/-- The unique fixed point of `example1RIFS 1` ($x \mapsto 2x - 1$) is $1$. -/
@[simp] theorem fixedPoints_example1RIFS_one : Function.fixedPoints (example1RIFS 1) = {1} := by
  ext x; simp only [Function.mem_fixedPoints_iff, example1RIFS_one, mem_singleton_iff]; omega

private lemma wordMap_example1RIFS_le_of_neg {z : ℤ} (hz : z ≤ -1) (w : Dynamics.Word (Fin 2)) :
    Dynamics.wordMap example1RIFS w z ≤ z := by
  induction w with
  | nil => simp
  | cons i u ih => rw [Dynamics.wordMap_cons, Function.comp_apply]; fin_cases i <;> simp <;> omega

private lemma ge_wordMap_example1RIFS_of_two_le {z : ℤ} (hz : 2 ≤ z) (w : Dynamics.Word (Fin 2)) :
    z ≤ Dynamics.wordMap example1RIFS w z := by
  induction w with
  | nil => simp
  | cons i u ih => rw [Dynamics.wordMap_cons, Function.comp_apply]; fin_cases i <;> simp <;> omega

/-- The periodic point set of `example1RIFS` on $\mathbb{Z}$ is $\{0, 1\}$. -/
theorem periodicPointSet_example1RIFS : periodicPointSet example1RIFS = {0, 1} := by
  ext z; simp only [mem_periodicPointSet_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, hfp⟩
    cases w with
    | nil => exact (hw rfl).elim
    | cons i u =>
      have heq : Dynamics.wordMap example1RIFS (i :: u) z = z := hfp.eq
      rw [Dynamics.wordMap_cons, Function.comp_apply] at heq
      by_cases hz0 : z ≤ -1
      · have := wordMap_example1RIFS_le_of_neg hz0 u; fin_cases i <;> simp at heq <;> omega
      · by_cases hz2 : 2 ≤ z
        · have := ge_wordMap_example1RIFS_of_two_le hz2 u; fin_cases i <;> simp at heq <;> omega
        · omega
  · rintro (rfl | rfl)
    · exact ⟨[0], List.cons_ne_nil _ _, by simp [Function.IsFixedPt]⟩
    · exact ⟨[1], List.cons_ne_nil _ _, by simp [Function.IsFixedPt]⟩

private lemma nonpos_mem_forwardOrbit_example1RIFS_zero :
    ∀ n : ℕ, -(n : ℤ) ∈ forwardOrbit example1RIFS 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using F_mem_forwardOrbit example1RIFS 0 0
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · convert F_mem_forwardOrbit_of_mem (ih k (by omega)) 0 using 1; simp
      · rcases eq_or_ne k 0 with rfl | hk0
        · simpa using F_mem_forwardOrbit example1RIFS 1 0
        · convert F_mem_forwardOrbit_of_mem (ih k (by omega)) 1 using 1; simp; omega

/-- The forward orbit of $0$ under `example1RIFS` is $\{z \in \mathbb{Z} \mid z \le 0\}$. -/
theorem forwardOrbit_example1RIFS_zero : forwardOrbit example1RIFS 0 = {z : ℤ | z ≤ 0} := by
  refine Subset.antisymm ?_ fun z hz ↦ ?_
  · refine forwardOrbit_subset_of_mapsTo (fun i x hx ↦ ?_) (by simp)
    change x ≤ 0 at hx; change example1RIFS i x ≤ 0; fin_cases i <;> simp <;> omega
  · change z ≤ 0 at hz; have hnat : z = -((-z).toNat : ℤ) := by omega
    rw [hnat]; exact nonpos_mem_forwardOrbit_example1RIFS_zero (-z).toNat

private lemma pos_mem_forwardOrbit_example1RIFS_one :
    ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∈ forwardOrbit example1RIFS 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; rcases eq_or_ne n 1 with rfl | hn1
    · simpa using F_mem_forwardOrbit example1RIFS 1 1
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · convert F_mem_forwardOrbit_of_mem (ih k (by omega) (by omega)) 0 using 1; simp
      · convert F_mem_forwardOrbit_of_mem (ih (k + 1) (by omega) (by omega)) 1 using 1; simp; omega

/-- The forward orbit of $1$ under `example1RIFS` is $\{z \in \mathbb{Z} \mid 1 \le z\}$. -/
theorem forwardOrbit_example1RIFS_one : forwardOrbit example1RIFS 1 = {z : ℤ | 1 ≤ z} := by
  refine Subset.antisymm ?_ fun z hz ↦ ?_
  · refine forwardOrbit_subset_of_mapsTo (fun i x hx ↦ ?_) (by simp)
    change 1 ≤ x at hx; change 1 ≤ example1RIFS i x; fin_cases i <;> simp <;> omega
  · change 1 ≤ z at hz; have hnat : z = (z.toNat : ℤ) := by omega
    rw [hnat]; exact pos_mem_forwardOrbit_example1RIFS_one z.toNat (by omega)

/-- $\mathbb{Z}$ equals the union of the forward orbits of the fixed points $0$ and $1$ of
`example1RIFS`. -/
theorem forwardOrbit_zero_union_one_example1RIFS :
    forwardOrbit example1RIFS 0 ∪ forwardOrbit example1RIFS 1 = (univ : Set ℤ) := by
  rw [forwardOrbit_example1RIFS_zero, forwardOrbit_example1RIFS_one]
  ext z; simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]; omega

/-- The whole integer lattice $\mathbb{Z}$ is an invariant set of `example1RIFS`. -/
theorem isInvariantSet_univ_example1RIFS : IsInvariantSet example1RIFS (univ : Set ℤ) := by
  rw [← forwardOrbit_zero_union_one_example1RIFS]
  have h0 : (0 : ℤ) ∈ periodicPointSet example1RIFS := by simp [periodicPointSet_example1RIFS]
  have h1 : (1 : ℤ) ∈ periodicPointSet example1RIFS := by simp [periodicPointSet_example1RIFS]
  exact (isInvariantSet_forwardOrbit_of_mem_periodicPointSet h0).2.union
    (isInvariantSet_forwardOrbit_of_mem_periodicPointSet h1).2

end Example1

/-! ### 4. Example 2: Strichartz's Golden-Ratio Lattice Strip -/

section Example2

/-- The golden-ratio conjugate $\rho = (\sqrt{5} - 1)/2 \in (0, 1)$, satisfying
$\rho + \rho^2 = 1$. -/
noncomputable def goldenConj : ℝ := (Real.sqrt 5 - 1) / 2

lemma goldenConj_def : goldenConj = (Real.sqrt 5 - 1) / 2 := rfl

/-- $\rho > 1/2$. -/
theorem half_lt_goldenConj : (1 / 2 : ℝ) < goldenConj := by
  have : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [goldenConj_def]; linarith

/-- $\rho > 0$. -/
theorem goldenConj_pos : 0 < goldenConj := by linarith [half_lt_goldenConj]

/-- $\rho < 1$. -/
theorem goldenConj_lt_one : goldenConj < 1 := by
  have : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [goldenConj_def]; linarith

/-- Defining quadratic identity $\rho + \rho^2 = 1$. -/
theorem goldenConj_add_sq : goldenConj + goldenConj ^ 2 = 1 := by
  rw [goldenConj_def]; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith

lemma goldenConj_sq : goldenConj ^ 2 = 1 - goldenConj := by linarith [goldenConj_add_sq]
lemma goldenConj_mul_one_add : goldenConj * (1 + goldenConj) = 1 := by nlinarith [goldenConj_add_sq]

/-- Reciprocal identity $\rho^{-1} = 1 + \rho > 1$. -/
theorem inv_goldenConj : goldenConj⁻¹ = 1 + goldenConj :=
  inv_eq_of_mul_eq_one_right goldenConj_mul_one_add

/-- $1 < \rho^{-1}$. -/
theorem one_lt_inv_goldenConj : 1 < goldenConj⁻¹ := by
  rw [inv_goldenConj]; linarith [goldenConj_pos]

/-- $\rho = (\sqrt{5} - 1)/2$ is irrational. -/
theorem irrational_goldenConj : Irrational goldenConj := by
  have h5 : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide)
  rintro ⟨q, hq⟩; exact h5 ⟨2 * q + 1, by push_cast; rw [hq, goldenConj_def]; ring⟩

/-- The integer lattice strip $M = \{(x, y) \in \mathbb{Z}^2 \mid \rho x \le y \le \rho x + 1\}$. -/
noncomputable def goldenStripSet : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | goldenConj * (p.1 : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ goldenConj * (p.1 : ℝ) + 1}

lemma goldenStripSet_def :
    goldenStripSet =
      {p : ℤ × ℤ | goldenConj * (p.1 : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ goldenConj * (p.1 : ℝ) + 1} :=
  rfl
@[simp, grind =] lemma mem_goldenStripSet_iff {p : ℤ × ℤ} :
    p ∈ goldenStripSet ↔
      goldenConj * (p.1 : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ goldenConj * (p.1 : ℝ) + 1 := Iff.rfl

/-- Carrier type of Strichartz's golden-ratio integer lattice strip $M \subseteq \mathbb{Z}^2$,
equipped with the Euclidean metric inherited from $\mathbb{R}^2$. -/
@[ext]
structure GoldenStrip where
  /-- Underlying integer lattice pair $(x, y) \in \mathbb{Z} \times \mathbb{Z}$. -/
  val : ℤ × ℤ
  /-- Strip membership $\rho x \le y \le \rho x + 1$. -/
  mem : val ∈ goldenStripSet

/-- Canonical embedding of $\mathbb{Z} \times \mathbb{Z}$ into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def intPairToEuclidean (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ), (p.2 : ℝ)]

@[simp] lemma intPairToEuclidean_zero (p : ℤ × ℤ) : intPairToEuclidean p 0 = (p.1 : ℝ) := rfl
@[simp] lemma intPairToEuclidean_one (p : ℤ × ℤ) : intPairToEuclidean p 1 = (p.2 : ℝ) := rfl

lemma injective_intPairToEuclidean : Function.Injective intPairToEuclidean := fun _ _ hpq ↦
  Prod.ext (Int.cast_injective (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq))
    (Int.cast_injective (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq))

/-- Canonical Euclidean embedding of `GoldenStrip` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def goldenStripToEuclidean (p : GoldenStrip) : EuclideanSpace ℝ (Fin 2) :=
  intPairToEuclidean p.val

lemma injective_goldenStripToEuclidean : Function.Injective goldenStripToEuclidean :=
  fun _ _ h ↦ GoldenStrip.ext (injective_intPairToEuclidean h)

/-- Standard Euclidean metric on `GoldenStrip` inherited from $\mathbb{R}^2$. -/
noncomputable instance instMetricSpaceGoldenStrip : MetricSpace GoldenStrip :=
  MetricSpace.induced goldenStripToEuclidean injective_goldenStripToEuclidean inferInstance

lemma dist_goldenStrip_eq (p q : GoldenStrip) :
    dist p q = dist (goldenStripToEuclidean p) (goldenStripToEuclidean q) := rfl

lemma dist_sq_goldenStrip (p q : GoldenStrip) :
    dist p q ^ 2 = ((p.val.1 : ℝ) - (q.val.1 : ℝ)) ^ 2 + ((p.val.2 : ℝ) - (q.val.2 : ℝ)) ^ 2 := by
  change ‖goldenStripToEuclidean p - goldenStripToEuclidean q‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [goldenStripToEuclidean, Real.norm_eq_abs, sq_abs]

/-- Distinct lattice points in `GoldenStrip` lie at Euclidean distance $\ge 1$, so `GoldenStrip`
carries the discrete topology. -/
instance instDiscreteTopologyGoldenStrip : DiscreteTopology GoldenStrip := by
  rw [discreteTopology_iff_isOpen_singleton]; intro p; rw [Metric.isOpen_singleton_iff]
  refine ⟨1, zero_lt_one, fun q hq ↦ ?_⟩
  by_contra hqp
  have hne : p.val ≠ q.val := fun h ↦ hqp (GoldenStrip.ext h.symm)
  have hsq_int : 1 ≤ (q.val.1 - p.val.1) ^ 2 + (q.val.2 - p.val.2) ^ 2 := by
    rcases ne_or_eq q.val.1 p.val.1 with hx | hx
    · have hnz : q.val.1 - p.val.1 ≠ 0 := sub_ne_zero.mpr hx
      nlinarith [sq_nonneg (q.val.2 - p.val.2), Int.one_le_abs hnz, sq_abs (q.val.1 - p.val.1)]
    · have hy : q.val.2 ≠ p.val.2 := fun hy ↦ hne (Prod.ext hx.symm hy.symm)
      have hnz : q.val.2 - p.val.2 ≠ 0 := sub_ne_zero.mpr hy
      nlinarith [sq_nonneg (q.val.1 - p.val.1), Int.one_le_abs hnz, sq_abs (q.val.2 - p.val.2)]
  have hsq_real : (1 : ℝ) ≤ dist q p ^ 2 := by rw [dist_sq_goldenStrip]; exact_mod_cast hsq_int
  have hlt1 : dist q p < 1 := hq
  nlinarith [(dist_nonneg : 0 ≤ dist q p)]

/-- Closed Euclidean balls in `GoldenStrip` are finite, hence compact. -/
instance instProperSpaceGoldenStrip : ProperSpace GoldenStrip where
  isCompact_closedBall c R := by
    refine Set.Finite.isCompact ?_
    let B : ℤ := ⌈max 0 R⌉
    let box : Finset (ℤ × ℤ) :=
      Finset.Icc (c.val.1 - B) (c.val.1 + B) ×ˢ Finset.Icc (c.val.2 - B) (c.val.2 + B)
    have hsub : GoldenStrip.val '' Metric.closedBall c R ⊆ (↑box : Set (ℤ × ℤ)) := by
      rintro _ ⟨p, hp, rfl⟩; rw [Metric.mem_closedBall] at hp
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := (le_max_left 0 R).trans (Int.le_ceil _)
      have hd_le : dist p c ≤ (B : ℝ) := hp.trans ((le_max_right 0 R).trans (Int.le_ceil _))
      have hsq := dist_sq_goldenStrip p c
      have hdx_sq : ((p.val.1 : ℝ) - (c.val.1 : ℝ)) ^ 2 ≤ (B : ℝ) ^ 2 := by
        nlinarith [dist_nonneg (x := p) (y := c), sq_nonneg ((p.val.2 : ℝ) - (c.val.2 : ℝ))]
      have hdy_sq : ((p.val.2 : ℝ) - (c.val.2 : ℝ)) ^ 2 ≤ (B : ℝ) ^ 2 := by
        nlinarith [dist_nonneg (x := p) (y := c), sq_nonneg ((p.val.1 : ℝ) - (c.val.1 : ℝ))]
      obtain ⟨hx1, hx2⟩ := abs_le_of_sq_le_sq' hdx_sq hB_nn
      obtain ⟨hy1, hy2⟩ := abs_le_of_sq_le_sq' hdy_sq hB_nn
      have : -B ≤ p.val.1 - c.val.1 := by exact_mod_cast hx1
      have : p.val.1 - c.val.1 ≤ B := by exact_mod_cast hx2
      have : -B ≤ p.val.2 - c.val.2 := by exact_mod_cast hy1
      have : p.val.2 - c.val.2 ≤ B := by exact_mod_cast hy2
      simp only [box, Finset.coe_product, Finset.coe_Icc, mem_prod, mem_Icc]
      constructor <;> constructor <;> omega
    exact (box.finite_toSet.subset hsub).of_finite_image fun _ _ _ _ h ↦ GoldenStrip.ext h

/-- `GoldenStrip` is locally compact. -/
theorem locallyCompactSpace_goldenStrip : LocallyCompactSpace GoldenStrip := inferInstance

/-- The affine extensions $t_0(x, y) = (-x - y, -x)$ and $t_1(x, y) = (1 - x - y, 1 - x)$ on the
Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def goldenPlaneMap : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun v ↦ !₂[-v 0 - v 1, -v 0]
  | 1 => fun v ↦ !₂[1 - v 0 - v 1, 1 - v 0]

/-- Viewed on $\mathbb{R}^2$, both maps $t_0$ and $t_1$ contract by factor $\rho \in (0, 1)$ any
pair of points lying on a straight line of slope $-1/\rho$
($u_1 - v_1 = -\rho^{-1}(u_0 - v_0)$). -/
theorem dist_goldenPlaneMap_eq_of_slope (i : Fin 2) {u v : EuclideanSpace ℝ (Fin 2)}
    (hslope : u 1 - v 1 = -goldenConj⁻¹ * (u 0 - v 0)) :
    dist (goldenPlaneMap i u) (goldenPlaneMap i v) = goldenConj * dist u v := by
  have hdx : u 0 - v 0 = -goldenConj * (u 1 - v 1) := by
    have hne : goldenConj ≠ 0 := goldenConj_pos.ne'
    calc u 0 - v 0 = goldenConj * (goldenConj⁻¹ * (u 0 - v 0)) := by rw [mul_inv_cancel_left₀ hne]
      _ = goldenConj * -(u 1 - v 1) := congr_arg (goldenConj * ·) (by linarith)
      _ = -goldenConj * (u 1 - v 1) := by ring
  have hdiff : goldenPlaneMap i u - goldenPlaneMap i v = goldenConj • (u - v) := by
    ext j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, goldenPlaneMap,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    · linear_combination (-(1 + goldenConj)) * hdx + (u 1 - v 1) * goldenConj_add_sq
    · linear_combination -hdx
    · linear_combination (-(1 + goldenConj)) * hdx + (u 1 - v 1) * goldenConj_add_sq
    · linear_combination -hdx
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg goldenConj_pos.le]

/-- The lattice transformations $t_0(x, y) = (-x - y, -x)$ and $t_1(x, y) = (1 - x - y, 1 - x)$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
def goldenLatticeMap : Fin 2 → ℤ × ℤ → ℤ × ℤ
  | 0 => fun p ↦ (-p.1 - p.2, -p.1)
  | 1 => fun p ↦ (1 - p.1 - p.2, 1 - p.1)

@[simp] lemma goldenLatticeMap_zero (p : ℤ × ℤ) : goldenLatticeMap 0 p = (-p.1 - p.2, -p.1) := rfl
@[simp] lemma goldenLatticeMap_one (p : ℤ × ℤ) :
    goldenLatticeMap 1 p = (1 - p.1 - p.2, 1 - p.1) := rfl

/-- Both lattice maps preserve `goldenStripSet`. -/
theorem mapsTo_goldenStripSet (i : Fin 2) :
    MapsTo (goldenLatticeMap i) goldenStripSet goldenStripSet := by
  intro p hp; rcases mem_goldenStripSet_iff.mp hp with ⟨hlo, hhi⟩
  have hη0 : 0 ≤ (p.2 : ℝ) - goldenConj * (p.1 : ℝ) := by linarith
  have hη1 : (p.2 : ℝ) - goldenConj * (p.1 : ℝ) ≤ 1 := by linarith
  have hρ0 := goldenConj_pos; have hρ1 := goldenConj_lt_one
  fin_cases i
  · rw [Fin.zero_eta, mem_goldenStripSet_iff, goldenLatticeMap_zero]; push_cast
    have hid : -(p.1 : ℝ) - goldenConj * (-(p.1 : ℝ) - (p.2 : ℝ)) =
        goldenConj * ((p.2 : ℝ) - goldenConj * (p.1 : ℝ)) := by
      linear_combination (p.1 : ℝ) * goldenConj_add_sq
    constructor <;> nlinarith
  · rw [Fin.mk_one, mem_goldenStripSet_iff, goldenLatticeMap_one]; push_cast
    have hid : (1 - (p.1 : ℝ)) - goldenConj * (1 - (p.1 : ℝ) - (p.2 : ℝ)) =
        goldenConj ^ 2 + goldenConj * ((p.2 : ℝ) - goldenConj * (p.1 : ℝ)) := by
      linear_combination ((p.1 : ℝ) - 1) * goldenConj_add_sq
    constructor <;> nlinarith [goldenConj_add_sq]

/-- Restriction of $t_0, t_1$ to `GoldenStrip`. -/
def goldenStripMap (i : Fin 2) (p : GoldenStrip) : GoldenStrip :=
  ⟨goldenLatticeMap i p.val, mapsTo_goldenStripSet i p.mem⟩

@[simp] lemma goldenStripMap_val (i : Fin 2) (p : GoldenStrip) :
    (goldenStripMap i p).val = goldenLatticeMap i p.val := rfl

/-- The lattice point $(0, 0) \in M$. -/
def goldenStripPt0 : GoldenStrip := ⟨(0, 0), by simp⟩

/-- The lattice point $(0, 1) \in M$. -/
def goldenStripPt1 : GoldenStrip := ⟨(0, 1), by simp⟩

@[simp] lemma goldenStripPt0_val : goldenStripPt0.val = (0, 0) := rfl
@[simp] lemma goldenStripPt1_val : goldenStripPt1.val = (0, 1) := rfl

/-- $(0, 0)$ is the unique fixed point of `goldenStripMap 0`. -/
@[simp] theorem fixedPoints_goldenStripMap_zero :
    Function.fixedPoints (goldenStripMap 0) = {goldenStripPt0} := by
  ext p
  rw [Function.mem_fixedPoints_iff, mem_singleton_iff, GoldenStrip.ext_iff, GoldenStrip.ext_iff,
    goldenStripMap_val, goldenLatticeMap_zero, goldenStripPt0_val, Prod.ext_iff, Prod.ext_iff]
  omega

/-- $(0, 1)$ is the unique fixed point of `goldenStripMap 1`. -/
@[simp] theorem fixedPoints_goldenStripMap_one :
    Function.fixedPoints (goldenStripMap 1) = {goldenStripPt1} := by
  ext p
  rw [Function.mem_fixedPoints_iff, mem_singleton_iff, GoldenStrip.ext_iff, GoldenStrip.ext_iff,
    goldenStripMap_val, goldenLatticeMap_one, goldenStripPt1_val, Prod.ext_iff, Prod.ext_iff]
  omega

/-- $(0, 0)$ belongs to `periodicPointSet goldenStripMap`. -/
theorem goldenStripPt0_mem_periodicPointSet :
    goldenStripPt0 ∈ periodicPointSet goldenStripMap :=
  ⟨[0], List.cons_ne_nil _ _, by
    simpa [Dynamics.wordMap_singleton] using
      Function.mem_fixedPoints.mp (by simp : goldenStripPt0 ∈ Function.fixedPoints _)⟩

/-- $(0, 1)$ belongs to `periodicPointSet goldenStripMap`. -/
theorem goldenStripPt1_mem_periodicPointSet :
    goldenStripPt1 ∈ periodicPointSet goldenStripMap :=
  ⟨[1], List.cons_ne_nil _ _, by
    simpa [Dynamics.wordMap_singleton] using
      Function.mem_fixedPoints.mp (by simp : goldenStripPt1 ∈ Function.fixedPoints _)⟩

/-- At the distinct strip points $p_0 = (0, 0)$ and $p_1 = (0, 1)$, both `goldenStripMap 0` and
`goldenStripMap 1` preserve Euclidean distance $1$ without strict expansion. -/
theorem dist_goldenStripMap_pt0_pt1 (i : Fin 2) :
    dist (goldenStripMap i goldenStripPt0) (goldenStripMap i goldenStripPt1) =
      dist goldenStripPt0 goldenStripPt1 := by
  have hsq_rhs : dist goldenStripPt0 goldenStripPt1 ^ 2 = 1 ^ 2 := by
    rw [dist_sq_goldenStrip]; norm_num
  have hsq_lhs : dist (goldenStripMap i goldenStripPt0)
      (goldenStripMap i goldenStripPt1) ^ 2 = 1 ^ 2 := by
    rw [dist_sq_goldenStrip]; fin_cases i <;> norm_num
  have hd_rhs : dist goldenStripPt0 goldenStripPt1 = 1 := by
    nlinarith [dist_nonneg (x := goldenStripPt0) (y := goldenStripPt1)]
  have hd_lhs : dist (goldenStripMap i goldenStripPt0) (goldenStripMap i goldenStripPt1) = 1 := by
    nlinarith [dist_nonneg (x := goldenStripMap i goldenStripPt0)
      (y := goldenStripMap i goldenStripPt1)]
  rw [hd_lhs, hd_rhs]

/-- Neither branch of `goldenStripMap` is single-step strictly expansive in the standard Euclidean
metric on `GoldenStrip`. -/
theorem not_isExpansive_goldenStripMap (i : Fin 2) : ¬ IsExpansive (goldenStripMap i) := by
  rintro ⟨r, hr1, hr⟩
  have hne : goldenStripPt0 ≠ goldenStripPt1 := by
    intro h; have := congr_arg (fun p : GoldenStrip ↦ p.val.2) h; norm_num at this
  have hle := hr goldenStripPt0 goldenStripPt1 hne
  rw [dist_goldenStripMap_pt0_pt1 i] at hle
  nlinarith [dist_pos.mpr hne]

/-- In the standard Euclidean metric inherited from $\mathbb{R}^2$, `goldenStripMap` does not
satisfy single-step `IsReverseIFS`. -/
theorem not_isReverseIFS_goldenStripMap : ¬ IsReverseIFS goldenStripMap :=
  fun h ↦ not_isExpansive_goldenStripMap 0 (h.isExpansive 0)

private lemma dy_nonneg_of_dx_pos_goldenStrip {p q : GoldenStrip} (hdx : 1 ≤ p.val.1 - q.val.1) :
    0 ≤ p.val.2 - q.val.2 := by
  have hp := p.mem.1; have hq := q.mem.2
  have hdx_real : (1 : ℝ) ≤ (p.val.1 : ℝ) - (q.val.1 : ℝ) := by exact_mod_cast hdx
  have hdy_int : -1 < p.val.2 - q.val.2 := by
    exact_mod_cast (show (-1 : ℝ) < (p.val.2 : ℝ) - (q.val.2 : ℝ) by nlinarith [goldenConj_pos])
  omega

/-- Every single branch `goldenStripMap i` is non-contracting (`dist p q ≤ dist (t_i p) (t_i q)`)
in the Euclidean metric on `GoldenStrip`. -/
theorem dist_le_dist_goldenStripMap (i : Fin 2) (p q : GoldenStrip) :
    dist p q ≤ dist (goldenStripMap i p) (goldenStripMap i q) := by
  have hsq_pq := dist_sq_goldenStrip p q
  have hsq_img : dist (goldenStripMap i p) (goldenStripMap i q) ^ 2 =
      (-(p.val.1 : ℝ) + (q.val.1 : ℝ) - (p.val.2 : ℝ) + (q.val.2 : ℝ)) ^ 2 +
        (-(p.val.1 : ℝ) + (q.val.1 : ℝ)) ^ 2 := by
    rw [dist_sq_goldenStrip]; fin_cases i <;> simp <;> ring
  have hprod_nn : 0 ≤ (p.val.1 - q.val.1) * (p.val.1 - q.val.1 + 2 * (p.val.2 - q.val.2)) := by
    rcases lt_trichotomy (p.val.1 - q.val.1) 0 with hneg | hzero | hpos
    · have hdy := dy_nonneg_of_dx_pos_goldenStrip (p := q) (q := p) (by omega); nlinarith
    · rw [hzero]; simp
    · have hdy := dy_nonneg_of_dx_pos_goldenStrip (p := p) (q := q) (by omega); nlinarith
  have hprod_real : (0 : ℝ) ≤ ((p.val.1 : ℝ) - (q.val.1 : ℝ)) *
      (((p.val.1 : ℝ) - (q.val.1 : ℝ)) + 2 * ((p.val.2 : ℝ) - (q.val.2 : ℝ))) := by
    exact_mod_cast hprod_nn
  exact (abs_le_of_sq_le_sq' (by nlinarith) dist_nonneg).2

/-- Every two-step composition `goldenStripMap i ∘ goldenStripMap j` is strictly expansive in the
standard Euclidean metric on `GoldenStrip` with expansion factor $\sqrt{2} > 1$. -/
theorem isExpansiveWith_sqrt_two_comp_goldenStripMap (i j : Fin 2) :
    IsExpansiveWith (Real.sqrt 2) (goldenStripMap i ∘ goldenStripMap j) := by
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨hsqrt2, fun p q _ ↦ ?_⟩; dsimp only [Function.comp_apply]
  let dx : ℤ := p.val.1 - q.val.1
  let dy : ℤ := p.val.2 - q.val.2
  have hsq_pq : dist p q ^ 2 = (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 := by
    simpa [dx, dy] using dist_sq_goldenStrip p q
  have hsq_img : dist (goldenStripMap i (goldenStripMap j p))
      (goldenStripMap i (goldenStripMap j q)) ^ 2 =
      (2 * (dx : ℝ) + (dy : ℝ)) ^ 2 + ((dx : ℝ) + (dy : ℝ)) ^ 2 := by
    rw [dist_sq_goldenStrip]; fin_cases i <;> fin_cases j <;> simp [dx, dy] <;> ring
  have hprod_nn : 0 ≤ 3 * dx * (dx + 2 * dy) := by
    rcases lt_trichotomy dx 0 with hneg | hzero | hpos
    · have hdy := dy_nonneg_of_dx_pos_goldenStrip (p := q) (q := p) (by omega)
      have : dy ≤ 0 := by omega
      nlinarith
    · rw [hzero]; simp
    · have hdy : 0 ≤ dy := dy_nonneg_of_dx_pos_goldenStrip (p := p) (q := q) (by omega); nlinarith
  have hprod_real : (0 : ℝ) ≤ 3 * (dx : ℝ) * ((dx : ℝ) + 2 * (dy : ℝ)) := by
    exact_mod_cast hprod_nn
  have hsq_le : (Real.sqrt 2 * dist p q) ^ 2 ≤
      dist (goldenStripMap i (goldenStripMap j p))
        (goldenStripMap i (goldenStripMap j q)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq_pq, hsq_img]; nlinarith
  exact (abs_le_of_sq_le_sq' hsq_le dist_nonneg).2

/-- Expanding-line coordinate $\xi(x, y) = x + \rho y$ along $y = \rho x$ on `GoldenStrip`. -/
noncomputable def goldenProj (p : GoldenStrip) : ℝ :=
  (p.val.1 : ℝ) + goldenConj * (p.val.2 : ℝ)

/-- By irrationality of $\rho$, `goldenProj` is injective on `GoldenStrip`. -/
theorem injective_goldenProj : Function.Injective goldenProj := by
  intro p q hpq; by_contra hne
  have hpq_val : p.val ≠ q.val := fun h ↦ hne (GoldenStrip.ext h)
  have hlin : ((p.val.1 - q.val.1 : ℤ) : ℝ) + goldenConj * ((p.val.2 - q.val.2 : ℤ) : ℝ) = 0 := by
    push_cast; unfold goldenProj at hpq; linarith
  by_cases hy : p.val.2 = q.val.2
  · have h0 : (p.val.1 : ℝ) - (q.val.1 : ℝ) = 0 := by rw [hy] at hlin; push_cast at hlin; linarith
    have hx : p.val.1 = q.val.1 := by
      have : p.val.1 - q.val.1 = 0 := by exact_mod_cast h0
      omega
    exact hpq_val (Prod.ext hx hy)
  · apply irrational_goldenConj
    have hy_nz : ((p.val.2 - q.val.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hy)
    refine ⟨-(p.val.1 - q.val.1 : ℚ) / (p.val.2 - q.val.2 : ℚ), mul_right_cancel₀ hy_nz ?_⟩
    have hq_eq : ((-(p.val.1 - q.val.1 : ℚ) / (p.val.2 - q.val.2 : ℚ) : ℚ) : ℝ) *
        ((p.val.2 - q.val.2 : ℤ) : ℝ) = -((p.val.1 - q.val.1 : ℤ) : ℝ) := by
      have : ((-(p.val.1 - q.val.1 : ℚ) / (p.val.2 - q.val.2 : ℚ) : ℚ) : ℝ) =
          -((p.val.1 - q.val.1 : ℤ) : ℝ) / ((p.val.2 - q.val.2 : ℤ) : ℝ) := by push_cast; ring
      rw [this, div_mul_cancel₀ _ hy_nz]
    linarith

/-- Metric space structure on `GoldenStrip` induced by the expanding-eigendirection projection
`goldenProj`. -/
@[instance_reducible]
noncomputable def goldenProjMetricSpace : MetricSpace GoldenStrip :=
  MetricSpace.induced goldenProj injective_goldenProj inferInstance

/-- With respect to `goldenProjMetricSpace`, each branch `goldenStripMap i` is single-step expansive
with factor $\rho^{-1} = (\sqrt{5} + 1)/2 > 1$. -/
theorem isExpansiveWith_goldenProjMetricSpace (i : Fin 2) :
    @IsExpansiveWith GoldenStrip goldenProjMetricSpace.toPseudoMetricSpace goldenConj⁻¹
      (goldenStripMap i) := by
  refine ⟨one_lt_inv_goldenConj, fun p q _ ↦ le_of_eq ?_⟩
  change goldenConj⁻¹ * |goldenProj p - goldenProj q| =
    |goldenProj (goldenStripMap i p) - goldenProj (goldenStripMap i q)|
  have hid : goldenProj (goldenStripMap i p) - goldenProj (goldenStripMap i q) =
      -goldenConj⁻¹ * (goldenProj p - goldenProj q) := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, goldenProj, goldenStripMap_val,
      goldenLatticeMap_zero, goldenLatticeMap_one, inv_goldenConj] <;> push_cast
    · linear_combination ((p.val.2 : ℝ) - (q.val.2 : ℝ)) * goldenConj_add_sq
    · linear_combination ((p.val.2 : ℝ) - (q.val.2 : ℝ)) * goldenConj_add_sq
  rw [hid, abs_mul, abs_neg, abs_of_pos (zero_lt_one.trans one_lt_inv_goldenConj)]

/-- With respect to `goldenProjMetricSpace`, `goldenStripMap` is a single-step reverse IFS. -/
theorem isReverseIFS_goldenProjMetricSpace :
    @IsReverseIFS GoldenStrip goldenProjMetricSpace.toPseudoMetricSpace 2 goldenStripMap :=
  ⟨by decide, fun i ↦ ⟨goldenConj⁻¹, isExpansiveWith_goldenProjMetricSpace i⟩⟩

private def goldenWeight (p : GoldenStrip) : ℕ :=
  2 * (p.val.1.natAbs + p.val.2.natAbs) + if p.val.1 < 0 then 1 else 0

private lemma strip_coord_bounds_of_neg {p : GoldenStrip} (hu : p.val.1 < 0) :
    p.val.1 < p.val.2 ∧ p.val.2 ≤ 0 := by
  rcases mem_goldenStripSet_iff.mp p.mem with ⟨hlo, hhi⟩
  have hu_real : (p.val.1 : ℝ) < 0 := Int.cast_lt_zero.mpr hu
  have hv_gt : p.val.1 < p.val.2 := by
    exact_mod_cast (show (p.val.1 : ℝ) < (p.val.2 : ℝ) by nlinarith [goldenConj_lt_one])
  have hv_lt1 : p.val.2 < 1 := by
    exact_mod_cast (show (p.val.2 : ℝ) < 1 by nlinarith [goldenConj_pos])
  exact ⟨hv_gt, by omega⟩

private lemma strip_coord_bounds_of_pos {p : GoldenStrip} (hu : 0 < p.val.1) :
    1 ≤ p.val.2 ∧ p.val.2 ≤ p.val.1 := by
  rcases mem_goldenStripSet_iff.mp p.mem with ⟨hlo, hhi⟩
  have hu_ge : (1 : ℝ) ≤ (p.val.1 : ℝ) := by exact_mod_cast (show 1 ≤ p.val.1 by omega)
  have hv_gt0 : 0 < p.val.2 := by
    exact_mod_cast (show (0 : ℝ) < (p.val.2 : ℝ) by nlinarith [goldenConj_pos])
  have hv_lt : p.val.2 < p.val.1 + 1 := by
    exact_mod_cast (show (p.val.2 : ℝ) < (p.val.1 : ℝ) + 1 by nlinarith [goldenConj_lt_one])
  exact ⟨by omega, by omega⟩

private lemma exists_preimage_lt_goldenWeight {p : GoldenStrip} (hu0 : p.val.1 ≠ 0) :
    ∃ (i : Fin 2) (q : GoldenStrip), goldenStripMap i q = p ∧ goldenWeight q < goldenWeight p := by
  let u : ℤ := p.val.1; let v : ℤ := p.val.2
  rcases mem_goldenStripSet_iff.mp p.mem with ⟨hlo, hhi⟩
  let η : ℝ := (v : ℝ) - goldenConj * (u : ℝ)
  have hη0 : 0 ≤ η := by dsimp [η, u, v]; linarith
  have hη1 : η ≤ 1 := by dsimp [η, u, v]; linarith
  have hρ_pos := goldenConj_pos; have hρ_half := half_lt_goldenConj
  by_cases hη_le : η ≤ goldenConj
  · have hq0_mem : (-v, v - u) ∈ goldenStripSet := by
      rw [mem_goldenStripSet_iff]; dsimp only; push_cast
      have hid : ((v : ℝ) - (u : ℝ)) - goldenConj * -(v : ℝ) = goldenConj⁻¹ * η := by
        rw [inv_goldenConj]; dsimp [η]; linear_combination (u : ℝ) * goldenConj_add_sq
      have hhi_q : goldenConj⁻¹ * η ≤ 1 :=
        (mul_le_mul_of_nonneg_left hη_le (inv_nonneg.mpr hρ_pos.le)).trans_eq
          (inv_mul_cancel₀ hρ_pos.ne')
      exact ⟨by linarith [mul_nonneg (inv_nonneg.mpr hρ_pos.le) hη0], by linarith⟩
    let q : GoldenStrip := ⟨(-v, v - u), hq0_mem⟩
    refine ⟨0, q, by ext <;> simp [q, u, v], ?_⟩
    rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
    · obtain ⟨_, _⟩ := strip_coord_bounds_of_neg hu_neg
      simp only [goldenWeight, q, u, v]; split_ifs <;> omega
    · obtain ⟨_, _⟩ := strip_coord_bounds_of_pos hu_pos
      simp only [goldenWeight, q, u, v]; split_ifs <;> omega
  · push Not at hη_le
    have hq1_mem : (1 - v, v - u) ∈ goldenStripSet := by
      rw [mem_goldenStripSet_iff]; dsimp only; push_cast
      have hid : ((v : ℝ) - (u : ℝ)) - goldenConj * (1 - (v : ℝ)) =
          goldenConj⁻¹ * (η - (1 - goldenConj)) := by
        rw [inv_goldenConj]; dsimp [η]; linear_combination ((u : ℝ) - 1) * goldenConj_add_sq
      have hlo_q : 0 ≤ goldenConj⁻¹ * (η - (1 - goldenConj)) :=
        mul_nonneg (inv_nonneg.mpr hρ_pos.le) (by linarith)
      have hhi_q : goldenConj⁻¹ * (η - (1 - goldenConj)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hρ_pos.le)).trans_eq
          (inv_mul_cancel₀ hρ_pos.ne')
      exact ⟨by linarith, by linarith⟩
    let q : GoldenStrip := ⟨(1 - v, v - u), hq1_mem⟩
    refine ⟨1, q, by ext <;> simp [q, u, v], ?_⟩
    rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
    · obtain ⟨_, _⟩ := strip_coord_bounds_of_neg hu_neg
      have hv_ne0 : v ≠ 0 := fun hv0 ↦ by
        rcases eq_or_lt_of_le (show u ≤ -1 by dsimp [u]; omega) with hu1 | hu2
        · have : η = goldenConj := by dsimp [η]; rw [hv0, hu1]; push_cast; ring
          linarith
        · have hu_le2 : (u : ℝ) ≤ -2 := by exact_mod_cast (show u ≤ -2 by omega)
          have hη_gt1 : 1 < η := by dsimp [η]; rw [hv0]; push_cast; nlinarith
          linarith
      simp only [goldenWeight, q, u, v]; split_ifs <;> omega
    · obtain ⟨_, _⟩ := strip_coord_bounds_of_pos hu_pos
      simp only [goldenWeight, q, u, v]; split_ifs <;> omega

private lemma mem_forwardOrbit_goldenStripPt0_or_pt1 :
    ∀ (n : ℕ) (p : GoldenStrip), goldenWeight p = n →
      p ∈ forwardOrbit goldenStripMap goldenStripPt0 ∪
        forwardOrbit goldenStripMap goldenStripPt1 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hpn; by_cases hu0 : p.val.1 = 0
    · rcases mem_goldenStripSet_iff.mp p.mem with ⟨hlo, hhi⟩
      rw [hu0] at hlo hhi; norm_num at hlo hhi
      have hv0 : 0 ≤ p.val.2 := by exact_mod_cast hlo
      have hv1 : p.val.2 ≤ 1 := by exact_mod_cast hhi
      rcases (show p.val.2 = 0 ∨ p.val.2 = 1 by omega) with hv | hv
      · subst_vars; rw [show p = goldenStripPt0 from GoldenStrip.ext (Prod.ext hu0 hv)]
        exact Or.inl (isInvariantSet_forwardOrbit_of_mem_periodicPointSet
          goldenStripPt0_mem_periodicPointSet).1
      · subst_vars; rw [show p = goldenStripPt1 from GoldenStrip.ext (Prod.ext hu0 hv)]
        exact Or.inr (isInvariantSet_forwardOrbit_of_mem_periodicPointSet
          goldenStripPt1_mem_periodicPointSet).1
    · obtain ⟨i, q, rfl, hlt⟩ := exists_preimage_lt_goldenWeight hu0
      rw [hpn] at hlt
      rcases ih (goldenWeight q) hlt q rfl with hq0 | hq1
      · exact Or.inl (F_mem_forwardOrbit_of_mem hq0 i)
      · exact Or.inr (F_mem_forwardOrbit_of_mem hq1 i)

/-- The golden-ratio lattice strip `GoldenStrip` equals the union of the forward orbits of the
fixed points $(0, 0)$ and $(0, 1)$ under `goldenStripMap`. -/
theorem forwardOrbit_goldenStripPt0_union_pt1 :
    forwardOrbit goldenStripMap goldenStripPt0 ∪ forwardOrbit goldenStripMap goldenStripPt1 =
      (univ : Set GoldenStrip) :=
  eq_univ_of_forall fun p ↦ mem_forwardOrbit_goldenStripPt0_or_pt1 (goldenWeight p) p rfl

/-- The golden-ratio lattice strip `GoldenStrip` is invariant under `goldenStripMap`. -/
theorem isInvariantSet_univ_goldenStripMap :
    IsInvariantSet goldenStripMap (univ : Set GoldenStrip) := by
  rw [← forwardOrbit_goldenStripPt0_union_pt1]
  exact (isInvariantSet_forwardOrbit_of_mem_periodicPointSet
    goldenStripPt0_mem_periodicPointSet).2.union
    (isInvariantSet_forwardOrbit_of_mem_periodicPointSet goldenStripPt1_mem_periodicPointSet).2

end Example2

/-! ### 5. Invariant Sets of Invertible Contractive IFS, Inverse IFS, and Fast Basins -/

section InvertibleContractiveIFSAndFastBasin

/-- For any finite nonempty hyperbolic IFS $F$ on a nonempty proper metric space $X$, every bounded
invariant set $S \subseteq X$ has closure equal either to $\emptyset$ or to the attractor $A$. -/
theorem closure_eq_empty_or_attractor_of_isInvariantSet_of_isBounded {ι X : Type*}
    [MetricSpace X] [ProperSpace X] [Nonempty X] [Finite ι] [Nonempty ι] {F : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFS F) {S : Set X} (hS_inv : IsInvariantSet F S)
    (hS_bdd : Bornology.IsBounded S) :
    closure S = ∅ ∨ closure S = (hw.attractor : Set X) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact Or.inl closure_empty
  · have hK_comp : IsCompact (closure S) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hS_bdd.closure
    refine Or.inr (eq_attractor_of_isCompact_of_isInvariantSet hw hK_comp hS_ne.closure ?_)
    rw [isInvariantSet_iff]
    have himg_eq : ∀ i : ι, F i '' closure S = closure (F i '' S) := fun i ↦
      Subset.antisymm (image_closure_subset_closure_image (hw.continuous i))
        (closure_minimal (image_mono subset_closure) (hK_comp.image (hw.continuous i)).isClosed)
    calc (⋃ i : ι, F i '' closure S)
        = ⋃ i : ι, closure (F i '' S) := iUnion_congr himg_eq
      _ = closure (⋃ i : ι, F i '' S) :=
          Subset.antisymm
            (iUnion_subset fun i ↦ closure_mono (subset_iUnion (fun j ↦ F j '' S) i))
            (closure_minimal (iUnion_mono fun _ ↦ subset_closure)
              (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure))
      _ = closure S := by rw [hS_inv.iUnion_image_eq]

section FreeGroupOrbits

variable {ι X : Type*} {F : ι → X → X}

/-- Permutation `Equiv.Perm X` induced by the $i$-th bijective branch of an invertible IFS. -/
noncomputable def branchPerm (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι) : Equiv.Perm X :=
  Equiv.ofBijective (F i) (hinv i)

@[simp] lemma branchPerm_apply (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι) (x : X) :
    branchPerm hinv i x = F i x := rfl
@[simp] lemma branchPerm_symm_apply (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι) (x : X) :
    (branchPerm hinv i)⁻¹ x = invBranch hinv i x := rfl

/-- Canonical homomorphism from `FreeGroup ι` into `Equiv.Perm X` sending generator `i` to the
bijection $f_i$ and `i⁻¹` to $f_i^{-1}$. -/
noncomputable def freeGroupLiftPerm (hinv : ∀ i : ι, Function.Bijective (F i)) :
    FreeGroup ι →* Equiv.Perm X :=
  FreeGroup.lift (branchPerm hinv)

@[simp] lemma freeGroupLiftPerm_of_apply (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι)
    (x : X) : freeGroupLiftPerm hinv (FreeGroup.of i) x = F i x := by simp [freeGroupLiftPerm]
lemma freeGroupLiftPerm_inv_of_apply (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι)
    (x : X) : freeGroupLiftPerm hinv (FreeGroup.of i)⁻¹ x = invBranch hinv i x := by
  simp [freeGroupLiftPerm]

/-- The orbit of $x \in X$ under the free group `FreeGroup ι` acting on $X$ via the bijective
branches of $F$ and their inverses. -/
noncomputable def freeGroupOrbit (hinv : ∀ i : ι, Function.Bijective (F i)) (x : X) : Set X :=
  range fun g : FreeGroup ι ↦ freeGroupLiftPerm hinv g x

lemma freeGroupOrbit_def (hinv : ∀ i : ι, Function.Bijective (F i)) (x : X) :
    freeGroupOrbit hinv x = range fun g : FreeGroup ι ↦ freeGroupLiftPerm hinv g x := rfl
@[simp, grind =] lemma mem_freeGroupOrbit_iff (hinv : ∀ i : ι, Function.Bijective (F i))
    {x y : X} : y ∈ freeGroupOrbit hinv x ↔ ∃ g : FreeGroup ι, freeGroupLiftPerm hinv g x = y :=
  Iff.rfl

/-- `x` belongs to its own free-group orbit under $F$. -/
theorem mem_freeGroupOrbit_self (hinv : ∀ i : ι, Function.Bijective (F i)) (x : X) :
    x ∈ freeGroupOrbit hinv x := ⟨1, by simp⟩

/-- Equivalence between `freeGroupOrbit` and the `MulAction.orbit` under the subgroup of
`Equiv.Perm X` generated by the branches of $F$. -/
theorem freeGroupOrbit_eq_mulAction_orbit_closure (hinv : ∀ i : ι, Function.Bijective (F i))
    (x : X) : freeGroupOrbit hinv x =
      MulAction.orbit (Subgroup.closure (range (branchPerm hinv))) x := by
  ext y; simp only [mem_freeGroupOrbit_iff, MulAction.mem_orbit_iff, Subtype.exists]
  rw [← FreeGroup.range_lift_eq_closure]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨freeGroupLiftPerm hinv g, ⟨g, rfl⟩, hg⟩,
    fun ⟨_, ⟨g, rfl⟩, hg⟩ ↦ ⟨g, hg⟩⟩

/-- Over a nonempty alphabet $\iota$, the orbit `freeGroupOrbit hinv x` of any point $x \in X$
under the free group generated by $F$ and $F^{-1}$ is an invariant set of $F$. -/
theorem isInvariantSet_freeGroupOrbit [Nonempty ι] (hinv : ∀ i : ι, Function.Bijective (F i))
    (x : X) : IsInvariantSet F (freeGroupOrbit hinv x) := by
  rw [isInvariantSet_iff]
  refine Subset.antisymm (iUnion_subset fun i ↦ ?_) fun y hy ↦ ?_
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; refine ⟨FreeGroup.of i * g, ?_⟩; dsimp only
    rw [map_mul, Equiv.Perm.mul_apply, freeGroupLiftPerm_of_apply]
  · rcases hy with ⟨g, rfl⟩; obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine mem_iUnion.mpr ⟨i₀, freeGroupLiftPerm hinv ((FreeGroup.of i₀)⁻¹ * g) x, ⟨_, rfl⟩, ?_⟩
    dsimp only
    rw [map_mul, Equiv.Perm.mul_apply, freeGroupLiftPerm_inv_of_apply, F_invBranch_apply hinv]

/-- The inverse iterated function system $F^{-1} = \{f_i^{-1} : X \to X \mid i \in \iota\}$ of an
invertible IFS $F$. -/
noncomputable def inverseIFS (hinv : ∀ i : ι, Function.Bijective (F i)) : ι → X → X :=
  invBranch hinv

lemma inverseIFS_def (hinv : ∀ i : ι, Function.Bijective (F i)) :
    inverseIFS hinv = invBranch hinv := rfl
@[simp, grind =] lemma inverseIFS_apply (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι)
    (x : X) : inverseIFS hinv i x = invBranch hinv i x := rfl

/-- Every branch of `inverseIFS hinv` is bijective. -/
theorem bijective_inverseIFS (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι) :
    Function.Bijective (inverseIFS hinv i) := bijective_invBranch hinv i

/-- Over a nonempty alphabet $\iota$, `freeGroupOrbit hinv x` is also invariant under the inverse
IFS `inverseIFS hinv`. -/
theorem isInvariantSet_inverseIFS_freeGroupOrbit [Nonempty ι]
    (hinv : ∀ i : ι, Function.Bijective (F i)) (x : X) :
    IsInvariantSet (inverseIFS hinv) (freeGroupOrbit hinv x) := by
  rw [isInvariantSet_iff]
  refine Subset.antisymm (iUnion_subset fun i ↦ ?_) fun y hy ↦ ?_
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; refine ⟨(FreeGroup.of i)⁻¹ * g, ?_⟩; dsimp only
    rw [map_mul, Equiv.Perm.mul_apply, freeGroupLiftPerm_inv_of_apply, inverseIFS_apply]
  · rcases hy with ⟨g, rfl⟩; obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine mem_iUnion.mpr ⟨i₀, freeGroupLiftPerm hinv (FreeGroup.of i₀ * g) x, ⟨_, rfl⟩, ?_⟩
    dsimp only
    rw [map_mul, Equiv.Perm.mul_apply, freeGroupLiftPerm_of_apply, inverseIFS_apply,
      invBranch_F_apply]

end FreeGroupOrbits

/-- Complete invariant-set catalog on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) for a finite
nonempty contractive IFS $F$ of invertible maps: bounded invariant closure dichotomy together with
invariance of (1) the attractor $A$ and $\mathbb{R}^n$, (2) forward orbits of periodic points,
(3) the disjunctive point set of $A$, (4) free-group orbits under $\langle F, F^{-1} \rangle$, and
(5) arbitrary unions of invariant sets. -/
theorem invariant_sets_of_bijective_hyperbolicIFS_euclidean {ι : Type*} {n : ℕ}
    [Finite ι] [Nonempty ι] {F : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : Dynamics.IsHyperbolicIFS F) (hinv : ∀ i : ι, Function.Bijective (F i)) :
    (∀ S : Set (EuclideanSpace ℝ (Fin n)),
        IsInvariantSet F S → Bornology.IsBounded S →
          closure S = ∅ ∨ closure S = (hw.attractor : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (IsInvariantSet F (hw.attractor : Set (EuclideanSpace ℝ (Fin n))) ∧
        IsInvariantSet F (univ : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ p ∈ periodicPointSet F, IsInvariantSet F (forwardOrbit F p)) ∧
      IsInvariantSet F (disjunctivePointSet hw) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), IsInvariantSet F (freeGroupOrbit hinv x)) ∧
      (∀ 𝒞 : Set (Set (EuclideanSpace ℝ (Fin n))),
        (∀ S ∈ 𝒞, IsInvariantSet F S) → IsInvariantSet F (⋃₀ 𝒞)) :=
  ⟨fun _ hS hB ↦ closure_eq_empty_or_attractor_of_isInvariantSet_of_isBounded hw hS hB,
    ⟨isInvariantSet_attractor hw, isInvariantSet_univ_of_surjective fun i ↦ (hinv i).2⟩,
    fun _ hp ↦ (isInvariantSet_forwardOrbit_of_mem_periodicPointSet hp).2,
    isInvariantSet_disjunctivePointSet hw,
    isInvariantSet_freeGroupOrbit hinv,
    fun _ h𝒞 ↦ isInvariantSet_sUnion h𝒞⟩

section FastBasin

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]
  {F : ι → X → X}

/-- The fast basin of the attractor $A$ with respect to an invertible hyperbolic IFS $F$: the orbit
$\bigcup_{w \in \iota^*} f_{-w}(A)$ of $A$ under $F^{-1}$. -/
noncomputable def fastBasin (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) : Set X :=
  ⋃ w : Dynamics.Word ι, invWordMap hinv w '' (hw.attractor : Set X)

lemma fastBasin_def (hw : Dynamics.IsHyperbolicIFS F) (hinv : ∀ i : ι, Function.Bijective (F i)) :
    fastBasin hw hinv = ⋃ w : Dynamics.Word ι, invWordMap hinv w '' (hw.attractor : Set X) := rfl

/-- The attractor $A$ is contained in `fastBasin hw hinv`. -/
theorem attractor_subset_fastBasin (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    (hw.attractor : Set X) ⊆ fastBasin hw hinv :=
  fun a ha ↦ mem_iUnion.mpr ⟨[], a, ha, by simp⟩

/-- Because $F_{i_0}(A) \subseteq A$, restricting `fastBasin hw hinv` to nonempty words $w \ne []$
yields the exact same set. -/
theorem fastBasin_eq_biUnion_ne_nil_invWordMap (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    fastBasin hw hinv =
      ⋃ (w : Dynamics.Word ι) (_ : w ≠ []), invWordMap hinv w '' (hw.attractor : Set X) := by
  refine Subset.antisymm (iUnion_subset fun w ↦ ?_)
    (iUnion₂_subset fun w _ ↦ subset_iUnion
      (fun u ↦ invWordMap hinv u '' (hw.attractor : Set X)) w)
  cases w with
  | nil =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro a ha; rw [invWordMap_nil, image_id] at ha
    have hsub := (isInvariantSet_attractor hw).image_subset i₀
    refine mem_iUnion₂.mpr ⟨[i₀], List.cons_ne_nil i₀ [], ?_⟩
    rw [invWordMap_singleton]
    exact ⟨F i₀ a, hsub ⟨a, ha, rfl⟩, invBranch_F_apply hinv i₀ a⟩
  | cons i u =>
    exact subset_iUnion₂ (s := fun v (_ : v ≠ []) ↦ invWordMap hinv v '' (hw.attractor : Set X))
      (i :: u) (List.cons_ne_nil i u)

/-- Semigroup forward-orbit characterization: `fastBasin hw hinv` equals the union of the nonempty
forward orbits under `inverseIFS hinv` of all points of the attractor $A$. -/
theorem fastBasin_eq_biUnion_forwardOrbit_inverseIFS (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    fastBasin hw hinv = ⋃ a ∈ (hw.attractor : Set X), forwardOrbit (inverseIFS hinv) a := by
  rw [fastBasin_eq_biUnion_ne_nil_invWordMap, inverseIFS_def]
  ext x; simp only [mem_iUnion, mem_image, mem_forwardOrbit_iff, invWordMap_def, exists_prop]
  exact ⟨fun ⟨w, hw_ne, a, ha, hx⟩ ↦ ⟨a, ha, w, hw_ne, hx⟩,
    fun ⟨a, ha, w, hw_ne, hx⟩ ↦ ⟨w, hw_ne, a, ha, hx⟩⟩

/-- Computational characterization: $x$ belongs to `fastBasin hw hinv` if and only if there exists
a finite word $w \in \iota^*$ such that $f_w(x) \in A$. -/
theorem mem_fastBasin_iff_exists_wordMap (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) {x : X} :
    x ∈ fastBasin hw hinv ↔
      ∃ w : Dynamics.Word ι, Dynamics.wordMap F w x ∈ (hw.attractor : Set X) := by
  rw [fastBasin_def, mem_iUnion]; simp_rw [mem_image_invWordMap_iff hinv]
  exact ⟨fun ⟨w, hw_mem⟩ ↦ ⟨w.reverse, hw_mem⟩,
    fun ⟨w, hw_mem⟩ ↦ ⟨w.reverse, by simpa only [List.reverse_reverse] using hw_mem⟩⟩

/-- Nonempty-address computational characterization: $x$ belongs to `fastBasin hw hinv` if and only
if there exists a nonempty finite address $w \ne []$ ($\mathbf{j} \in \Sigma_{\mathbb{N}}$) such
that $f_w(x) \in A$. -/
theorem mem_fastBasin_iff_exists_ne_nil_wordMap (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) {x : X} :
    x ∈ fastBasin hw hinv ↔
      ∃ w : Dynamics.Word ι, w ≠ [] ∧ Dynamics.wordMap F w x ∈ (hw.attractor : Set X) := by
  rw [fastBasin_eq_biUnion_ne_nil_invWordMap]
  simp only [mem_iUnion, mem_image_invWordMap_iff hinv, exists_prop]
  exact ⟨fun ⟨w, hw_ne, hw_mem⟩ ↦ ⟨w.reverse, List.reverse_ne_nil_iff.mpr hw_ne, hw_mem⟩,
    fun ⟨w, hw_ne, hw_mem⟩ ↦ ⟨w.reverse, List.reverse_ne_nil_iff.mpr hw_ne,
      by simpa only [List.reverse_reverse] using hw_mem⟩⟩

/-- Set-builder equality `fastBasin hw hinv = {x | ∃ w ≠ [], f_w(x) ∈ A}`. -/
theorem fastBasin_eq_setOf_exists_ne_nil_wordMap (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    fastBasin hw hinv =
      {x : X | ∃ w : Dynamics.Word ι, w ≠ [] ∧ Dynamics.wordMap F w x ∈ (hw.attractor : Set X)} :=
  ext fun _ ↦ mem_fastBasin_iff_exists_ne_nil_wordMap hw hinv

/-- Set-builder equality `fastBasin hw hinv = {x | ∃ w, f_w(x) ∈ A}`. -/
theorem fastBasin_eq_setOf_exists_wordMap (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    fastBasin hw hinv =
      {x : X | ∃ w : Dynamics.Word ι, Dynamics.wordMap F w x ∈ (hw.attractor : Set X)} :=
  ext fun _ ↦ mem_fastBasin_iff_exists_wordMap hw hinv

/-- The fast basin of $A$ with respect to an invertible hyperbolic IFS $F$ is an invariant set of
the inverse IFS $F^{-1}$ (`inverseIFS hinv`). -/
theorem isInvariantSet_inverseIFS_fastBasin (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    IsInvariantSet (inverseIFS hinv) (fastBasin hw hinv) := by
  rw [isInvariantSet_iff]
  refine Subset.antisymm (iUnion_subset fun i ↦ ?_) fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩; rw [fastBasin_def, mem_iUnion] at hx ⊢
    rcases hx with ⟨w, a, ha, rfl⟩
    exact ⟨i :: w, a, ha, by rw [invWordMap_cons, Function.comp_apply, inverseIFS_apply]⟩
  · rw [fastBasin_eq_biUnion_ne_nil_invWordMap] at hy
    simp only [mem_iUnion, exists_prop] at hy
    rcases hy with ⟨w, hw_ne, a, ha, rfl⟩
    cases w with
    | nil => exact (hw_ne rfl).elim
    | cons i u =>
      rw [invWordMap_cons, Function.comp_apply]
      exact mem_iUnion.mpr ⟨i, invWordMap hinv u a, mem_iUnion.mpr ⟨u, a, ha, rfl⟩, rfl⟩

end FastBasin

end InvertibleContractiveIFSAndFastBasin

end Papers.arxiv_2302_10372
