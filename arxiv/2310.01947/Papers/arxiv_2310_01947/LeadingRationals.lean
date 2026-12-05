module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2310_01947.DelayedPruning
public import Papers.arxiv_2310_01947.VitaliPacking

/-!
# Leading Rationals $Q(N, \tau)$, Approximation Covering (Lemma 5), and Ball Nesting (Lemma 6)

Formalization of the leading rational set $Q(N, \tau) \subseteq \mathbb{Z}^d \times \mathbb{N}$
associated with the active hyperplanes $\mathcal{L}_n^*$ of $\mathcal{C}^\tau(N)$, its three
structural properties, the restricted Dirichlet covering
$\mathcal{C}^\tau(N) \subseteq \mathcal{W}_d(Q(N, \tau), c \psi_{1/d})$ ($c \in \{2, 3\}$), and
the surviving-cube nesting inside every leading-rational $\tau$-ball $B(p/q, q^{-(1 + \tau)})$.

## Main declarations

- `Papers.«arxiv-2310.01947».leadingRationals`: the set $Q(N, \tau)$ of leading rational pairs.
- `Papers.«arxiv-2310.01947».pos_of_mem_leadingRationals`,
  `Papers.«arxiv-2310.01947».ratPoint_mem_unitCube_of_mem_leadingRationals`,
  `Papers.«arxiv-2310.01947».finite_leadingRationals_den_le`: denominator positivity, unit-cube
  containment, and finiteness of bounded-denominator slices of $Q(N, \tau)$.
- `Papers.«arxiv-2310.01947».exists_leadingRational_of_mem_activeHyperplaneIndices`,
  `Papers.«arxiv-2310.01947».gridCube_subset_ball_of_leadingRational`,
  `Papers.«arxiv-2310.01947».exists_active_stage_and_leadingRational_of_notMem`: Properties 1–3.
- `Papers.«arxiv-2310.01947».prunedCantorSet_subset_wellApproxCubeOf_two`,
  `Papers.«arxiv-2310.01947».prunedCantorSet_subset_wellApproxCubeOf_three`: Lemma 5
  ($\mathcal{C}^\tau(N) \subseteq \mathcal{W}_d(Q(N, \tau), 2 \psi_{1/d}) \subseteq
  \mathcal{W}_d(Q(N, \tau), 3 \psi_{1/d})$).
- `Papers.«arxiv-2310.01947».nestingConst`,
  `Papers.«arxiv-2310.01947».exists_survivingCube_subset_ball_of_ge`,
  `Papers.«arxiv-2310.01947».exists_survivingCube_subset_ball`: Lemma 6 (surviving cube inside
  $B(p/q, q^{-(1 + \tau)})$ capturing a uniform positive proportion of its Lebesgue measure).

## Source correspondence

Section `\label{subset_W(psi)}` (lines 736–845) of `arXiv:2310.01947v1`
(`compiler.tex`):
- Definition of $Q(N, \tau)$ (lines 739–745): `Papers.«arxiv-2310.01947».leadingRationals`.
- Properties 1–3 (lines 750–757):
  `Papers.«arxiv-2310.01947».exists_leadingRational_of_mem_activeHyperplaneIndices`,
  `Papers.«arxiv-2310.01947».gridCube_subset_ball_of_leadingRational`,
  `Papers.«arxiv-2310.01947».exists_active_stage_and_leadingRational_of_notMem`.
- Lemma 5 (`\label{Q_approximations}`, lines 765–803):
  `Papers.«arxiv-2310.01947».prunedCantorSet_subset_wellApproxCubeOf_two`,
  `Papers.«arxiv-2310.01947».prunedCantorSet_subset_wellApproxCubeOf_three`.
- Lemma 6 (`\label{I in B(t)}`, lines 807–844):
  `Papers.«arxiv-2310.01947».nestingConst`,
  `Papers.«arxiv-2310.01947».exists_survivingCube_subset_ball_of_ge`,
  `Papers.«arxiv-2310.01947».exists_survivingCube_subset_ball`.

## Formalization notes

All delayed-pruning objects inherit the $N = M^d$ ($M \ge 2$) grid-subdivision parameterization
documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_01947

open Filter Finset MeasureTheory Metric Set TauCeti
open scoped ENNReal Topology

/-! ### 1. Leading Rationals $Q(N, \tau)$ and Properties 1–3 -/

section LeadingRationalsSection

private lemma two_le_pow_of_two_le {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) : 2 ≤ M ^ d := by
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ M ^ 1 := Nat.pow_le_pow_left hM 1
    _ ≤ M ^ d := Nat.pow_le_pow_right (by omega) hd

private lemma rpow_neg_lt_of_lt {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    b ^ (-c) < a ^ (-c) := by
  rw [Real.rpow_neg (ha.trans hab).le, Real.rpow_neg ha.le]
  exact (inv_lt_inv₀ (Real.rpow_pos_of_pos (ha.trans hab) c) (Real.rpow_pos_of_pos ha c)).2
    (Real.rpow_lt_rpow ha.le hab hc)

private lemma gridSide_le_of_le {d t M : ℕ} (hM : 1 ≤ M) {j m : ℕ} (hjm : j ≤ m) :
    gridSide d t M m ≤ gridSide d t M j := by
  rw [gridSide_eq_mul_of_le (d := d) (t := t) hM hjm]
  have h1 : (1 : ℝ) ≤ (M ^ ((m - j) * (d + 1)) : ℝ) := by
    exact_mod_cast (one_le_pow₀ hM : 1 ≤ M ^ ((m - j) * (d + 1)))
  simpa using mul_le_mul_of_nonneg_right h1 (gridSide_nonneg d t M m)

private lemma gridSide_lt_inv_mul_rpow {d t M n q : ℕ} (hd : 1 ≤ d) (ht : 0 < t)
    (hM : 1 ≤ M) (hq_pos : 0 < q) (hq_lt : q < (M ^ d) ^ n) :
    gridSide d t M n < (t : ℝ)⁻¹ * (q : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hN_pos : (0 : ℝ) < ((M ^ d : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hM d)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
  have hpow_eq : ((M ^ d : ℕ) : ℝ) ^ (-((n : ℝ) * ((d : ℝ) + 1) / (d : ℝ))) =
      (((M ^ d) ^ n : ℕ) : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) := by
    rw [Nat.cast_pow (M ^ d) n, ← Real.rpow_natCast ((M ^ d : ℕ) : ℝ) n, ← Real.rpow_mul hN_pos.le]
    congr 1; field_simp [hdR.ne']
  rw [gridSide_eq_rpow hd hM n, hpow_eq]
  exact mul_lt_mul_of_pos_left
    (rpow_neg_lt_of_lt hqR (Nat.cast_lt.2 hq_lt) (by positivity))
    (inv_pos.2 (Nat.cast_pos.2 ht))

/-- The set $Q(N, \tau) \subseteq \mathbb{Z}^d \times \mathbb{N}$ of leading rational pairs
$(p, q)$ lying on an active hyperplane $L \in \mathcal{L}_n^*$ ($n \ge 1$) with
$N^{n - 1} \le q < N^n$ ($N = M^d$) whose $\delta(n)$-ball intersects the previous-stage
surviving cubes $\mathcal{S}_{\ell(n - 1)}$. -/
noncomputable def leadingRationals (d t M u : ℕ) (τ : ℝ) : Set ((Fin d → ℤ) × ℕ) :=
  {pq | ∃ n : ℕ, 1 ≤ n ∧ (M ^ d) ^ (n - 1) ≤ pq.2 ∧ pq.2 < (M ^ d) ^ n ∧
    (∃ idx' ∈ activeHyperplaneIndices d t M u τ n,
      ratPoint pq.1 pq.2 ∈ cubeHyperplaneSet t M n idx') ∧
    (Metric.ball (ratPoint pq.1 pq.2) (pruningDelta t (M ^ d) u τ n) ∩
      ⋃ idx ∈ survivingCubes d t M u τ (n - 1),
        gridCube t M (pruningLayer d u τ (n - 1)) idx).Nonempty}

/-- Explicit set-builder formula for `leadingRationals`. -/
theorem leadingRationals_def (d t M u : ℕ) (τ : ℝ) :
    leadingRationals d t M u τ =
      {pq | ∃ n : ℕ, 1 ≤ n ∧ (M ^ d) ^ (n - 1) ≤ pq.2 ∧ pq.2 < (M ^ d) ^ n ∧
        (∃ idx' ∈ activeHyperplaneIndices d t M u τ n,
          ratPoint pq.1 pq.2 ∈ cubeHyperplaneSet t M n idx') ∧
        (Metric.ball (ratPoint pq.1 pq.2) (pruningDelta t (M ^ d) u τ n) ∩
          ⋃ idx ∈ survivingCubes d t M u τ (n - 1),
            gridCube t M (pruningLayer d u τ (n - 1)) idx).Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_leadingRationals_iff {d t M u : ℕ} {τ : ℝ} {p : Fin d → ℤ} {q : ℕ} :
    (p, q) ∈ leadingRationals d t M u τ ↔
      ∃ n : ℕ, 1 ≤ n ∧ (M ^ d) ^ (n - 1) ≤ q ∧ q < (M ^ d) ^ n ∧
        (∃ idx' ∈ activeHyperplaneIndices d t M u τ n,
          ratPoint p q ∈ cubeHyperplaneSet t M n idx') ∧
        (Metric.ball (ratPoint p q) (pruningDelta t (M ^ d) u τ n) ∩
          ⋃ idx ∈ survivingCubes d t M u τ (n - 1),
            gridCube t M (pruningLayer d u τ (n - 1)) idx).Nonempty :=
  Iff.rfl

/-- Every leading rational pair `(p, q)` has positive denominator `0 < q` when `1 ≤ M`. -/
theorem pos_of_mem_leadingRationals {d t M u : ℕ} {τ : ℝ} (hM : 1 ≤ M)
    {p : Fin d → ℤ} {q : ℕ} (hpq : (p, q) ∈ leadingRationals d t M u τ) : 0 < q := by
  obtain ⟨n, _, hq_lo, _, _, _⟩ := mem_leadingRationals_iff.1 hpq
  exact lt_of_lt_of_le (pow_pos (pow_pos hM d) (n - 1)) hq_lo

/-- Every leading rational point `ratPoint p q` lies in `[0, 1]^d` when `0 < t` and `1 ≤ M`. -/
theorem ratPoint_mem_unitCube_of_mem_leadingRationals {d t M u : ℕ} {τ : ℝ}
    (ht : 0 < t) (hM : 1 ≤ M) {p : Fin d → ℤ} {q : ℕ}
    (hpq : (p, q) ∈ leadingRationals d t M u τ) :
    ratPoint p q ∈ Icc (0 : Fin d → ℝ) 1 := by
  obtain ⟨n, _, _, _, ⟨idx', _, hmem⟩, _⟩ := mem_leadingRationals_iff.1 hpq
  exact gridCube_subset_unitCube ht hM idx' (cubeHyperplaneSet_subset_gridCube t M n idx' hmem)

/-- Bounded-denominator slices `{pq ∈ leadingRationals d t M u τ | pq.2 ≤ B}` are finite when
`0 < t` and `1 ≤ M`. -/
theorem finite_leadingRationals_den_le {d t M u : ℕ} {τ : ℝ}
    (ht : 0 < t) (hM : 1 ≤ M) (B : ℕ) :
    {pq ∈ leadingRationals d t M u τ | pq.2 ≤ B}.Finite := by
  have hsub : {pq ∈ leadingRationals d t M u τ | pq.2 ≤ B} ⊆
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℤ) (B : ℤ)) ×ˢ Set.Icc 0 B := by
    rintro ⟨p, q⟩ ⟨hpq, hqB⟩
    have hqR : (0 : ℝ) < q := Nat.cast_pos.2 (pos_of_mem_leadingRationals hM hpq)
    have hunit := ratPoint_mem_unitCube_of_mem_leadingRationals ht hM hpq
    refine ⟨fun i _ ↦ ?_, Nat.zero_le q, hqB⟩
    have hlo : (0 : ℝ) ≤ (p i : ℝ) / (q : ℝ) := by simpa [ratPoint_apply] using hunit.1 i
    have hhi : (p i : ℝ) / (q : ℝ) ≤ 1 := by simpa [ratPoint_apply] using hunit.2 i
    have hp0 : (0 : ℝ) ≤ (p i : ℝ) :=
      (div_nonneg_iff.1 hlo).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.2 hqR))
    have hpB : (p i : ℝ) ≤ (B : ℝ) := ((div_le_one hqR).1 hhi).trans (Nat.cast_le.2 hqB)
    exact ⟨by exact_mod_cast hp0, by exact_mod_cast hpB⟩
  exact ((Set.Finite.pi fun _ ↦ Set.finite_Icc (0 : ℤ) (B : ℤ)).prod
    (Set.finite_Icc 0 B)).subset hsub

/-- Every active hyperplane `idx' ∈ activeHyperplaneIndices n` (`n ≥ 1`) contains at least one
leading rational `(p, q) ∈ leadingRationals` with `(M ^ d) ^ (n - 1) ≤ q < (M ^ d) ^ n`. -/
theorem exists_leadingRational_of_mem_activeHyperplaneIndices {d t M u : ℕ} {τ : ℝ}
    {n : ℕ} (hn : 1 ≤ n) {idx' : Fin d → Fin (gridCount d t M n)}
    (hidx' : idx' ∈ activeHyperplaneIndices d t M u τ n) :
    ∃ (p : Fin d → ℤ) (q : ℕ),
      (p, q) ∈ leadingRationals d t M u τ ∧
      (M ^ d) ^ (n - 1) ≤ q ∧ q < (M ^ d) ^ n ∧
      ratPoint p q ∈ cubeHyperplaneSet t M n idx' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨p, q, hq_lo, hq_hi, hhyp, hinter⟩ := mem_activeHyperplaneIndices_succ_iff.1 hidx'
  exact ⟨p, q, mem_leadingRationals_iff.2 ⟨k + 1, Nat.succ_pos k, hq_lo, hq_hi,
    ⟨idx', hidx', hhyp⟩, hinter⟩, hq_lo, hq_hi, hhyp⟩

/-- Any level-`n` grid cube containing `ratPoint p q` with `0 < q < (M ^ d) ^ n` lies inside
`Metric.ball (ratPoint p q) (2 * q ^ (-(1 + d⁻¹)))`. -/
theorem gridCube_subset_ball_of_leadingRational {d t M n : ℕ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 1 ≤ M)
    {idx' : Fin d → Fin (gridCount d t M n)} {p : Fin d → ℤ} {q : ℕ}
    (hpq : ratPoint p q ∈ gridCube t M n idx') (hq_pos : 0 < q) (hq_lt : q < (M ^ d) ^ n) :
    gridCube t M n idx' ⊆ Metric.ball (ratPoint p q) (2 * (q : ℝ) ^ (-(1 + (d : ℝ)⁻¹))) := by
  have ht_inv : (t : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 ht)
  have hrpow_pos : (0 : ℝ) < (q : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 hq_pos) _
  have hside : gridSide d t M n < 2 * (q : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) :=
    (gridSide_lt_inv_mul_rpow hd ht hM hq_pos hq_lt).trans_le
      ((mul_le_mul_of_nonneg_right ht_inv hrpow_pos.le).trans (by linarith))
  exact gridCube_subset_ball_of_mem hpq hside

/-- If `ratPoint p q ∈ [0, 1]^d` (`0 < q`) is not a leading rational and lies in the union of
surviving cubes at stage `j₀ < Nat.log (M ^ d) q + 1`, then at some intermediate stage
`j₀ < n < Nat.log (M ^ d) q + 1`, `ratPoint p q` lies in a removed level-$\ell(n)$ subcube
intersecting an active thickened hyperplane `idx'` whose leading rational `(r, s)` satisfies
`(M ^ d) ^ (n - 1) ≤ s < (M ^ d) ^ n` and `s < q`. -/
theorem exists_active_stage_and_leadingRational_of_notMem {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    {p : Fin d → ℤ} {q j₀ : ℕ}
    (hpq_unit : ratPoint p q ∈ Icc (0 : Fin d → ℝ) 1) (hq_pos : 0 < q)
    (hnotMem : (p, q) ∉ leadingRationals d t M u τ)
    (hj₀_lt : j₀ < Nat.log (M ^ d) q + 1)
    (hj₀_mem : ratPoint p q ∈ ⋃ idx ∈ survivingCubes d t M u τ j₀,
      gridCube t M (pruningLayer d u τ j₀) idx) :
    ∃ (n : ℕ) (idx' : Fin d → Fin (gridCount d t M n))
      (idx : Fin d → Fin (gridCount d t M (pruningLayer d u τ n)))
      (r : Fin d → ℤ) (s : ℕ),
      j₀ < n ∧ n < Nat.log (M ^ d) q + 1 ∧
      idx' ∈ activeHyperplaneIndices d t M u τ n ∧
      (∃ idx_prev ∈ survivingCubes d t M u τ (n - 1),
        idx ∈ subcubes t M (pruningLayer d u τ (n - 1)) (pruningLayer d u τ n) idx_prev) ∧
      ratPoint p q ∈ gridCube t M (pruningLayer d u τ n) idx ∧
      (gridCube t M (pruningLayer d u τ n) idx ∩
        thickenedHyperplane t M n idx' (pruningDelta t (M ^ d) u τ n)).Nonempty ∧
      (r, s) ∈ leadingRationals d t M u τ ∧
      (M ^ d) ^ (n - 1) ≤ s ∧ s < (M ^ d) ^ n ∧ s < q ∧
      ratPoint r s ∈ cubeHyperplaneSet t M n idx' := by
  classical
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ M ^ d := one_le_pow₀ hM1
  have hN2 : 2 ≤ M ^ d := two_le_pow_of_two_le hd hM
  set k₀ : ℕ := Nat.log (M ^ d) q
  have hq_lo : (M ^ d) ^ k₀ ≤ q := Nat.pow_log_le_self (M ^ d) hq_pos.ne'
  have hq_hi : q < (M ^ d) ^ (k₀ + 1) := Nat.lt_pow_succ_log_self hN2 q
  have hnot_k₀ : ratPoint p q ∉ ⋃ idx ∈ survivingCubes d t M u τ k₀,
      gridCube t M (pruningLayer d u τ k₀) idx := by
    intro hmem_k₀
    obtain ⟨idx', hpq_idx'⟩ := mem_iUnion.1
      ((iUnion_gridCube_eq_unitCube ht hM1 (k₀ + 1)).symm ▸ hpq_unit)
    have hpq_hyp := ratPoint_mem_cubeHyperplaneSet hpq_idx' hq_pos hq_hi
    have hinter : (Metric.ball (ratPoint p q) (pruningDelta t (M ^ d) u τ (k₀ + 1)) ∩
        ⋃ idx ∈ survivingCubes d t M u τ k₀,
          gridCube t M (pruningLayer d u τ k₀) idx).Nonempty :=
      ⟨ratPoint p q, Metric.mem_ball_self (pruningDelta_pos ht (pow_pos hM1 d) u τ (k₀ + 1)),
        hmem_k₀⟩
    have hact : idx' ∈ activeHyperplaneIndices d t M u τ (k₀ + 1) :=
      mem_activeHyperplaneIndices_succ_iff.2 ⟨p, q, hq_lo, hq_hi, hpq_hyp, hinter⟩
    exact hnotMem (mem_leadingRationals_iff.2 ⟨k₀ + 1, Nat.succ_pos k₀, hq_lo, hq_hi,
      ⟨idx', hact, hpq_hyp⟩, hinter⟩)
  have hj₀_lt_k₀ : j₀ < k₀ := (Nat.lt_succ_iff.1 hj₀_lt).lt_of_ne fun heq ↦
    hnot_k₀ (heq ▸ hj₀_mem)
  let P : ℕ → Prop := fun k ↦
    j₀ < k ∧ ratPoint p q ∉ ⋃ idx ∈ survivingCubes d t M u τ k,
      gridCube t M (pruningLayer d u τ k) idx
  have hexP : ∃ k, P k := ⟨k₀, hj₀_lt_k₀, hnot_k₀⟩
  let n : ℕ := Nat.find hexP
  have hn_spec : P n := Nat.find_spec hexP
  have hn_le_k₀ : n ≤ k₀ := Nat.find_min' hexP ⟨hj₀_lt_k₀, hnot_k₀⟩
  have hn_pos : 1 ≤ n := by have := hn_spec.1; omega
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hprev_mem : ratPoint p q ∈ ⋃ idx ∈ survivingCubes d t M u τ k,
      gridCube t M (pruningLayer d u τ k) idx := by
    by_cases hjk : j₀ = k
    · subst hjk; exact hj₀_mem
    · have hj₀_lt_k : j₀ < k := by have := hn_spec.1; omega
      by_contra hnot; exact Nat.find_min hexP (by omega : k < n) ⟨hj₀_lt_k, hnot⟩
  obtain ⟨idx_prev, hidx_prev, hpq_prev⟩ := mem_iUnion₂.1 hprev_mem
  obtain ⟨idx, hidx_sub, hpq_idx⟩ := mem_iUnion₂.1
    ((biUnion_subcubes_eq_gridCube ht hM1 (pruningLayer_mono hd hu hτ (Nat.le_succ k))
      idx_prev).symm ▸ hpq_prev)
  have hidx_not_surv : idx ∉ survivingCubes d t M u τ (k + 1) := fun hsurv ↦
    (hk_eq ▸ hn_spec.2) (mem_iUnion₂.2 ⟨idx, hsurv, hpq_idx⟩)
  have hex_hit : ∃ idx' ∈ activeHyperplaneIndices d t M u τ (k + 1),
      (gridCube t M (pruningLayer d u τ (k + 1)) idx ∩
        thickenedHyperplane t M (k + 1) idx' (pruningDelta t (M ^ d) u τ (k + 1))).Nonempty := by
    by_contra hnone; push Not at hnone
    exact hidx_not_surv (mem_survivingCubes_succ_iff.2 ⟨⟨idx_prev, hidx_prev, hidx_sub⟩,
      fun idx' hact ↦ Set.disjoint_iff_inter_eq_empty.2 (hnone idx' hact)⟩)
  obtain ⟨idx', hidx'_act, hhit⟩ := hex_hit
  obtain ⟨r, s, hrs_mem, hs_lo, hs_hi, hrs_hyp⟩ :=
    exists_leadingRational_of_mem_activeHyperplaneIndices (Nat.succ_pos k) hidx'_act
  have hs_lt_q : s < q :=
    lt_of_lt_of_le hs_hi ((Nat.pow_le_pow_right hN1 (by omega)).trans hq_lo)
  refine ⟨k + 1, idx', idx, r, s, by omega, by omega, hidx'_act,
    ⟨idx_prev, hidx_prev, hidx_sub⟩, hpq_idx, hhit, hrs_mem, hs_lo, hs_hi, hs_lt_q, hrs_hyp⟩

end LeadingRationalsSection

/-! ### 2. Lemma 5: Approximating $\mathcal{C}^\tau(N)$ by Leading Rationals -/

section Lemma5

private lemma exists_nat_coord_mem_gridInterval_of_dirichlet {d : ℕ} (hd : 1 ≤ d)
    {b a : ℕ} (hb : 0 < b) {x : ℝ}
    (hlo : (a : ℝ) * (b : ℝ)⁻¹ ≤ x) (hhi : x ≤ ((a + 1 : ℕ) : ℝ) * (b : ℝ)⁻¹) :
    ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∀ (p : ℤ) (q : ℕ), Q₀ ≤ q →
      |(q : ℝ) * x - (p : ℝ)| ≤ (q : ℝ) ^ (-(d : ℝ)⁻¹) →
      (a : ℝ) * (b : ℝ)⁻¹ ≤ (p : ℝ) / (q : ℝ) ∧
        (p : ℝ) / (q : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * (b : ℝ)⁻¹ := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hbdry : ∀ m : ℕ, x = (m : ℝ) * (b : ℝ)⁻¹ →
      ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∀ (p : ℤ) (q : ℕ), Q₀ ≤ q →
        |(q : ℝ) * x - (p : ℝ)| ≤ (q : ℝ) ^ (-(d : ℝ)⁻¹) → (p : ℝ) / (q : ℝ) = x := by
    intro m hxm
    refine ⟨b ^ d + 1, Nat.succ_pos _, fun p q hq hdir ↦ ?_⟩
    have hqR : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
    have hbd_lt : (b : ℝ) ^ d < (q : ℝ) := by exact_mod_cast (show b ^ d < q by omega)
    have hb_lt_rpow : (b : ℝ) < (q : ℝ) ^ ((d : ℝ)⁻¹) := by
      have h1 := Real.rpow_lt_rpow (pow_nonneg hbR.le d) hbd_lt (inv_pos.2 hdR)
      have h2 : ((b : ℝ) ^ d) ^ ((d : ℝ)⁻¹) = (b : ℝ) := by
        rw [← Real.rpow_natCast (b : ℝ) d, ← Real.rpow_mul hbR.le, mul_inv_cancel₀ hdR.ne',
          Real.rpow_one]
      rwa [h2] at h1
    have hmul_lt : (b : ℝ) * (q : ℝ) ^ (-(d : ℝ)⁻¹) < 1 := by
      calc (b : ℝ) * (q : ℝ) ^ (-(d : ℝ)⁻¹)
          < (q : ℝ) ^ ((d : ℝ)⁻¹) * (q : ℝ) ^ (-(d : ℝ)⁻¹) :=
            mul_lt_mul_of_pos_right hb_lt_rpow (Real.rpow_pos_of_pos hqR _)
        _ = 1 := by rw [← Real.rpow_add hqR, add_neg_cancel, Real.rpow_zero]
    have hdiff_eq : (b : ℝ) * ((q : ℝ) * x - (p : ℝ)) =
        (((m : ℤ) * (q : ℤ) - (b : ℤ) * p : ℤ) : ℝ) := by
      rw [hxm]; push_cast; field_simp [hbR.ne']
    have habs_int : |(((m : ℤ) * (q : ℤ) - (b : ℤ) * p : ℤ) : ℝ)| < 1 := by
      rw [← hdiff_eq, abs_mul, abs_of_pos hbR]
      exact (mul_le_mul_of_nonneg_left hdir hbR.le).trans_lt hmul_lt
    have hzero : (m : ℤ) * (q : ℤ) - (b : ℤ) * p = 0 := by
      have hltZ : |(m : ℤ) * (q : ℤ) - (b : ℤ) * p| < 1 := by exact_mod_cast habs_int
      have := abs_lt.1 hltZ; omega
    have heqR : (m : ℝ) * (q : ℝ) = (b : ℝ) * (p : ℝ) := by exact_mod_cast (sub_eq_zero.1 hzero)
    rw [hxm]; field_simp [hqR.ne', hbR.ne']; linarith
  by_cases h1 : x = (a : ℝ) * (b : ℝ)⁻¹
  · obtain ⟨Q₀, hQ1, hQ⟩ := hbdry a h1
    exact ⟨Q₀, hQ1, fun p q hq hdir ↦ by rw [hQ p q hq hdir]; exact ⟨hlo, hhi⟩⟩
  · by_cases h2 : x = ((a + 1 : ℕ) : ℝ) * (b : ℝ)⁻¹
    · obtain ⟨Q₀, hQ1, hQ⟩ := hbdry (a + 1) h2
      exact ⟨Q₀, hQ1, fun p q hq hdir ↦ by rw [hQ p q hq hdir]; exact ⟨hlo, hhi⟩⟩
    · let ε : ℝ := min (x - (a : ℝ) * (b : ℝ)⁻¹) (((a + 1 : ℕ) : ℝ) * (b : ℝ)⁻¹ - x)
      have hε : 0 < ε := lt_min (sub_pos.2 (lt_of_le_of_ne hlo (Ne.symm h1)))
        (sub_pos.2 (lt_of_le_of_ne hhi h2))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N + 1, Nat.succ_pos N, fun p q hq hdir ↦ ?_⟩
      have hqR : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
      have hrpow_le : (q : ℝ) ^ (-(d : ℝ)⁻¹) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 (by omega))
          (neg_nonpos.2 (inv_nonneg.2 hdR.le))
      have hdist_le : |x - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) := by
        have heq : x - (p : ℝ) / (q : ℝ) = ((q : ℝ) * x - (p : ℝ)) / (q : ℝ) := by
          field_simp [hqR.ne']
        rw [heq, abs_div, abs_of_pos hqR]
        exact div_le_div_of_nonneg_right (hdir.trans hrpow_le) hqR.le
      have hdiv_lt : 1 / (q : ℝ) < ε :=
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq)).trans_lt hN
      have habs := abs_lt.1 (hdist_le.trans_lt hdiv_lt)
      have hε1 : ε ≤ x - (a : ℝ) * (b : ℝ)⁻¹ := min_le_left _ _
      have hε2 : ε ≤ ((a + 1 : ℕ) : ℝ) * (b : ℝ)⁻¹ - x := min_le_right _ _
      exact ⟨by linarith, by linarith⟩

private lemma exists_nat_ratPoint_mem_gridCube_of_dirichlet {d t M k : ℕ}
    (hd : 1 ≤ d) (ht : 0 < t) (hM : 1 ≤ M)
    {idx : Fin d → Fin (gridCount d t M k)} {x : Fin d → ℝ} (hx : x ∈ gridCube t M k idx) :
    ∃ Q₀ : ℕ, ∀ (p : Fin d → ℤ) (q : ℕ), Q₀ ≤ q →
      (∀ i, |(q : ℝ) * x i - (p i : ℝ)| ≤ (q : ℝ) ^ (-(d : ℝ)⁻¹)) →
      ratPoint p q ∈ gridCube t M k idx := by
  have hcoord : ∀ i : Fin d, ∃ Q_i : ℕ, 1 ≤ Q_i ∧ ∀ (p : ℤ) (q : ℕ), Q_i ≤ q →
      |(q : ℝ) * x i - (p : ℝ)| ≤ (q : ℝ) ^ (-(d : ℝ)⁻¹) →
      ((idx i : ℕ) : ℝ) * gridSide d t M k ≤ (p : ℝ) / (q : ℝ) ∧
        (p : ℝ) / (q : ℝ) ≤ (((idx i : ℕ) + 1 : ℕ) : ℝ) * gridSide d t M k := fun i ↦ by
    have hxi := mem_gridCube_iff.1 hx i
    rw [gridSide_def] at hxi ⊢
    exact exists_nat_coord_mem_gridInterval_of_dirichlet hd (gridCount_pos ht hM k) hxi.1 hxi.2
  choose Qf _ hQf using hcoord
  refine ⟨Finset.univ.sup Qf, fun p q hq hdir ↦ mem_gridCube_iff.2 fun i ↦ ?_⟩
  simpa [ratPoint_apply] using hQf i (p i) q
    ((Finset.le_sup (f := Qf) (Finset.mem_univ i)).trans hq) (hdir i)

/-- Leading-rational Dirichlet covering with factor `2`: for `1 ≤ d`, `0 < t`, `d! < t^d`,
`2 ≤ M`, `3 < u`, and `τ > 1 / d`, every point of the delayed-pruning Cantor set
$\mathcal{C}^\tau(N)$ lies in $\mathcal{W}_d(Q(N, \tau), 2 \psi_{1/d})$. -/
theorem prunedCantorSet_subset_wellApproxCubeOf_two {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) :
    prunedCantorSet d t M u τ ⊆
      wellApproxCubeOf d (leadingRationals d t M u τ) (fun q ↦ 2 * psiPower ((d : ℝ)⁻¹) q) := by
  intro x hxC
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ M ^ d := one_le_pow₀ hM1
  have hN2 : 2 ≤ M ^ d := two_le_pow_of_two_le hd hM
  have ht_inv : (t : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast two_le_of_factorial_lt_pow ht_fac
    rw [one_div]; exact inv_anti₀ zero_lt_two ht2
  rw [mem_wellApproxCubeOf_iff]
  refine ⟨prunedCantorSet_subset_unitCube ht hM1 hxC, ?_⟩
  set S : Set ((Fin d → ℤ) × ℕ) :=
    {pq ∈ leadingRationals d t M u τ | 0 < pq.2 ∧
      ∀ i, |x i - (pq.1 i : ℝ) / (pq.2 : ℝ)| < 2 * psiPower ((d : ℝ)⁻¹) pq.2 / (pq.2 : ℝ)}
  set A : Set ((Fin d → ℤ) × ℕ) :=
    {pq | 0 < pq.2 ∧ ∀ i, |(pq.2 : ℝ) * x i - (pq.1 i : ℝ)| ≤ (pq.2 : ℝ) ^ (-(d : ℝ)⁻¹)}
  by_cases hinf_lead : (A ∩ leadingRationals d t M u τ).Infinite
  · refine hinf_lead.mono fun ⟨p, q⟩ ⟨⟨hq_pos, hdir⟩, hpq_lead⟩ ↦ ⟨hpq_lead, hq_pos, fun i ↦ ?_⟩
    have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
    have hpos : 0 < psiPower ((d : ℝ)⁻¹) q / (q : ℝ) := div_pos (psiPower_pos _ hq_pos) hqR
    rw [show x i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * x i - (p i : ℝ)) / (q : ℝ) by
      field_simp [hqR.ne'], abs_div, abs_of_pos hqR]
    calc |(q : ℝ) * x i - (p i : ℝ)| / (q : ℝ)
        ≤ (q : ℝ) ^ (-(d : ℝ)⁻¹) / (q : ℝ) := div_le_div_of_nonneg_right (hdir i) hqR.le
      _ = psiPower ((d : ℝ)⁻¹) q / (q : ℝ) := by rw [psiPower_def]
      _ < 2 * psiPower ((d : ℝ)⁻¹) q / (q : ℝ) := by rw [mul_div_assoc]; linarith
  · rw [Set.not_infinite] at hinf_lead
    obtain ⟨B_lead, hB_lead⟩ := (hinf_lead.image Prod.snd).bddAbove
    have hD_inf := infinite_simultaneousApproximationDenominators_inv_card x
    have hS_snd_inf : (Prod.snd '' S).Infinite := by
      refine Set.infinite_of_forall_exists_gt fun B ↦ ?_
      let j₀ : ℕ := B + 1
      have hB_lt_pow : B < (M ^ d) ^ j₀ :=
        (Nat.lt_succ_self B).trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hN2 j₀))
      obtain ⟨idx₀, hidx₀_surv, hx_idx₀⟩ :=
        mem_iUnion₂.1 (prunedCantorSet_subset_iUnion_survivingCubes hd ht hM1 hu hτ j₀ hxC)
      obtain ⟨Q₀, hQ₀⟩ := exists_nat_ratPoint_mem_gridCube_of_dirichlet hd ht hM1 hx_idx₀
      let Q₁ : ℕ := max (max Q₀ (B_lead + 1)) ((M ^ d) ^ j₀)
      obtain ⟨q, hq_mem, hq_ge⟩ := (hD_inf.sdiff (finite_lt_nat Q₁)).nonempty
      simp only [Set.mem_ofPred_eq, not_lt] at hq_ge
      obtain ⟨hq_pos, p, hp_dir⟩ := mem_simultaneousApproximationDenominators.1 hq_mem
      have hp_dir' : ∀ i, |(q : ℝ) * x i - (p i : ℝ)| ≤ (q : ℝ) ^ (-(d : ℝ)⁻¹) := fun i ↦ by
        simpa only [Fintype.card_fin] using hp_dir i
      have hpq_notLead : (p, q) ∉ leadingRationals d t M u τ := fun hlead ↦ by
        have hle : q ≤ B_lead := hB_lead ⟨(p, q), ⟨⟨hq_pos, hp_dir'⟩, hlead⟩, rfl⟩
        have : B_lead + 1 ≤ q := ((le_max_right _ _).trans (le_max_left _ _)).trans hq_ge
        omega
      have hpq_idx₀ := hQ₀ p q (((le_max_left _ _).trans (le_max_left _ _)).trans hq_ge) hp_dir'
      have hj₀_lt : j₀ < Nat.log (M ^ d) q + 1 :=
        Nat.lt_succ_of_le (Nat.le_log_of_pow_le hN2 ((le_max_right _ _).trans hq_ge))
      obtain ⟨n, idx', idx, r, s, hj₀_lt_n, _, _, _, hpq_idx, ⟨w, hw_idx, hw_thick⟩,
          hrs_lead, hs_lo, hs_hi, hs_lt_q, hrs_hyp⟩ :=
        exists_active_stage_and_leadingRational_of_notMem hd ht hM hu hτ
          (gridCube_subset_unitCube ht hM1 idx₀ hpq_idx₀) hq_pos hpq_notLead hj₀_lt
          (mem_iUnion₂.2 ⟨idx₀, hidx₀_surv, hpq_idx₀⟩)
      have hs_pos : 0 < s := pos_of_mem_leadingRationals hM1 hrs_lead
      have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
      have hsR : (0 : ℝ) < s := Nat.cast_pos.2 hs_pos
      have hdx_pq : dist x (ratPoint p q) ≤ (q : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) := by
        rw [dist_pi_le_iff (Real.rpow_nonneg hqR.le _)]
        intro i; rw [Real.dist_eq, ratPoint_apply]
        have heq : x i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * x i - (p i : ℝ)) / (q : ℝ) := by
          field_simp [hqR.ne']
        rw [heq, abs_div, abs_of_pos hqR, ← psiPower_div_eq ((d : ℝ)⁻¹) hq_pos, psiPower_def]
        exact div_le_div_of_nonneg_right (hp_dir' i) hqR.le
      have hq_rpow_lt := rpow_neg_lt_of_lt hsR (Nat.cast_lt.2 hs_lt_q)
        (show (0 : ℝ) < 1 + (d : ℝ)⁻¹ by positivity)
      have hside_n : gridSide d t M n < (1 / 2 : ℝ) * (s : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) :=
        (gridSide_lt_inv_mul_rpow hd ht hM1 hs_pos hs_hi).trans_le
          (mul_le_mul_of_nonneg_right ht_inv (Real.rpow_nonneg hsR.le _))
      have hside_ell : gridSide d t M (pruningLayer d u τ n) <
          (1 / 2 : ℝ) * (s : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) :=
        (gridSide_le_of_le hM1 ((Nat.le_add_right n 3).trans
          (add_three_le_pruningLayer hd hu hτ (by omega)))).trans_lt hside_n
      have hdist_rs : dist x (ratPoint r s) < 2 * (s : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) := by
        have hd1 := dist_le_gridSide_of_mem_gridCube hpq_idx hw_idx
        have hd2 := dist_le_gridSide_of_mem_gridCube
          (thickenedHyperplane_subset_gridCube t M n idx' _ hw_thick)
          (cubeHyperplaneSet_subset_gridCube t M n idx' hrs_hyp)
        linarith [dist_triangle x w (ratPoint r s), dist_triangle x (ratPoint p q) w]
      refine ⟨s, ⟨(r, s), ⟨hrs_lead, hs_pos, fun i ↦ ?_⟩, rfl⟩,
        hB_lt_pow.trans_le ((Nat.pow_le_pow_right hN1 (by omega)).trans hs_lo)⟩
      rw [mul_div_assoc, psiPower_div_eq ((d : ℝ)⁻¹) hs_pos]
      exact (dist_ratPoint_lt_iff (by positivity)).1 hdist_rs i
    exact hS_snd_inf.of_image Prod.snd

/-- Leading-rational Dirichlet covering with factor `3`: for `1 ≤ d`, `0 < t`, `d! < t^d`,
`2 ≤ M`, `3 < u`, and `τ > 1 / d`,
$\mathcal{C}^\tau(N) \subseteq \mathcal{W}_d(Q(N, \tau), 3 \psi_{1/d})$. -/
theorem prunedCantorSet_subset_wellApproxCubeOf_three {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) :
    prunedCantorSet d t M u τ ⊆
      wellApproxCubeOf d (leadingRationals d t M u τ) (fun q ↦ 3 * psiPower ((d : ℝ)⁻¹) q) :=
  (prunedCantorSet_subset_wellApproxCubeOf_two hd ht ht_fac hM hu hτ).trans
    (wellApproxCubeOf_mono fun q _ ↦
      mul_le_mul_of_nonneg_right (by norm_num) (psiPower_nonneg _ q))

end Lemma5

/-! ### 3. Lemma 6: Surviving Cubes Inside Leading-Rational $\tau$-Balls -/

section Lemma6

/-- Explicit nesting volume ratio constant
$C = 2^d t^d (M^d)^{(u - 1)(1 + \tau) d}$ for stages $n \ge 2$. -/
noncomputable def nestingConst (d t M u : ℕ) (τ : ℝ) : ℝ :=
  (2 : ℝ) ^ d * (t : ℝ) ^ d * ((M ^ d : ℕ) : ℝ) ^ (((u - 1 : ℕ) : ℝ) * (1 + τ) * (d : ℝ))

/-- Explicit formula for `nestingConst`. -/
theorem nestingConst_def (d t M u : ℕ) (τ : ℝ) :
    nestingConst d t M u τ =
      (2 : ℝ) ^ d * (t : ℝ) ^ d * ((M ^ d : ℕ) : ℝ) ^ (((u - 1 : ℕ) : ℝ) * (1 + τ) * (d : ℝ)) :=
  rfl

/-- Positivity of `nestingConst` when `0 < t` and `0 < M`. -/
theorem nestingConst_pos {d t M : ℕ} (ht : 0 < t) (hM : 0 < M) (u : ℕ) (τ : ℝ) :
    0 < nestingConst d t M u τ :=
  mul_pos (mul_pos (pow_pos zero_lt_two d) (pow_pos (Nat.cast_pos.2 ht) d))
    (Real.rpow_pos_of_pos (Nat.cast_pos.2 (pow_pos hM d)) _)

/-- Surviving-cube nesting for stages `n ≥ 2` (`M ^ d ≤ q`): for every leading rational
`(p, q) ∈ leadingRationals d t M u τ` with `M ^ d ≤ q`, there exists a surviving cube
`idx ∈ survivingCubes d t M u τ (Nat.log (M ^ d) q)` contained in
`Metric.ball (ratPoint p q) (q ^ (-(1 + τ)))` whose Lebesgue measure is at least
`(nestingConst d t M u τ)⁻¹` times the volume of that ball. -/
theorem exists_survivingCube_subset_ball_of_ge {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 2 ≤ t) (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    {p : Fin d → ℤ} {q : ℕ} (hpq : (p, q) ∈ leadingRationals d t M u τ) (hq_ge : M ^ d ≤ q) :
    ∃ idx ∈ survivingCubes d t M u τ (Nat.log (M ^ d) q),
      gridCube t M (pruningLayer d u τ (Nat.log (M ^ d) q)) idx ⊆
        Metric.ball (ratPoint p q) ((q : ℝ) ^ (-(1 + τ))) ∧
      volume (Metric.ball (ratPoint p q) ((q : ℝ) ^ (-(1 + τ)))) ≤
        ENNReal.ofReal (nestingConst d t M u τ) *
          volume (gridCube t M (pruningLayer d u τ (Nat.log (M ^ d) q)) idx) := by
  have ht_pos : 0 < t := by omega
  have hM1 : 1 ≤ M := by omega
  have hN2 : 2 ≤ M ^ d := two_le_pow_of_two_le hd hM
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hNR : (0 : ℝ) < ((M ^ d : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hM1 d)
  have hN1R : (1 : ℝ) ≤ ((M ^ d : ℕ) : ℝ) := Nat.one_le_cast.2 (one_le_pow₀ hM1)
  have h1τ_pos : 0 < 1 + τ := by linarith [lt_trans (inv_pos.2 hdR) hτ]
  have hq_pos : 0 < q := pos_of_mem_leadingRationals hM1 hpq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
  obtain ⟨n', hn'_pos, hq_lo', hq_hi', _, hinter'⟩ := mem_leadingRationals_iff.1 hpq
  set k : ℕ := Nat.log (M ^ d) q
  have hn'_eq : n' = k + 1 := by
    have h1 := Nat.le_log_of_pow_le hN2 hq_lo'
    have h2 := Nat.log_lt_of_lt_pow hq_pos.ne' hq_hi'
    omega
  subst hn'_eq
  have hk_pos : 1 ≤ k := Nat.le_log_of_pow_le hN2 (by simpa using hq_ge)
  have hq_lo : (M ^ d) ^ k ≤ q := Nat.pow_log_le_self (M ^ d) hq_pos.ne'
  have hq_hi : q < (M ^ d) ^ (k + 1) := Nat.lt_pow_succ_log_self hN2 q
  obtain ⟨w, hw_ball, hw_union⟩ := hinter'
  obtain ⟨idx, hidx_surv, hw_idx⟩ := mem_iUnion₂.1 hw_union
  refine ⟨idx, hidx_surv, ?_, ?_⟩
  · have ht_inv : (t : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div]; exact inv_anti₀ zero_lt_two (by exact_mod_cast ht)
    have hpow_hi_le : ((M ^ d : ℕ) : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (1 + τ))) ≤
        (q : ℝ) ^ (-(1 + τ)) := by
      have heq : ((M ^ d : ℕ) : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (1 + τ))) =
          (((M ^ d) ^ (k + 1) : ℕ) : ℝ) ^ (-(1 + τ)) := by
        rw [Nat.cast_pow (M ^ d) (k + 1), ← Real.rpow_natCast ((M ^ d : ℕ) : ℝ) (k + 1),
          ← Real.rpow_mul hNR.le]; congr 1; ring
      rw [heq]; exact (rpow_neg_lt_of_lt hqR (Nat.cast_lt.2 hq_hi) h1τ_pos).le
    have hside_le : gridSide d t M (pruningLayer d u τ k) ≤
        (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 + τ)) := by
      rw [gridSide_eq_rpow hd hM1 (pruningLayer d u τ k)]
      have hfl : ((k - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1)) - 1 <
          (pruningLayer d u τ k : ℝ) := by
        rw [pruningLayer_of_pos d u τ hk_pos]
        linarith [Nat.lt_floor_add_one
          (((k - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1)))]
      have hprod_lt : ((k - 1 + u : ℕ) : ℝ) * (1 + τ) - ((d : ℝ) + 1) / (d : ℝ) <
          (pruningLayer d u τ k : ℝ) * ((d : ℝ) + 1) / (d : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hfl (show (0 : ℝ) < ((d : ℝ) + 1) / (d : ℝ) by
          positivity)
        have h2 : (((k - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1)) - 1) *
            (((d : ℝ) + 1) / (d : ℝ)) =
            ((k - 1 + u : ℕ) : ℝ) * (1 + τ) - ((d : ℝ) + 1) / (d : ℝ) := by
          field_simp [hdR.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]
        linarith [show (pruningLayer d u τ k : ℝ) * (((d : ℝ) + 1) / (d : ℝ)) =
          (pruningLayer d u τ k : ℝ) * ((d : ℝ) + 1) / (d : ℝ) by ring]
      have hratio_lt : ((d : ℝ) + 1) / (d : ℝ) < 1 + τ := by
        rw [add_div, div_self hdR.ne', one_div]; linarith
      have hcast : ((k - 1 + u : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + ((u - 2 : ℕ) : ℝ) := by
        rw [show k - 1 + u = (k + 1) + (u - 2) by omega, Nat.cast_add]
      have hu2 : (2 : ℝ) ≤ ((u - 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ u - 2 by omega)
      have hexp_le : -((pruningLayer d u τ k : ℝ) * ((d : ℝ) + 1) / (d : ℝ)) ≤
          -(((k + 1 : ℕ) : ℝ) * (1 + τ)) := by rw [hcast] at hprod_lt; nlinarith
      exact mul_le_mul ht_inv
        ((Real.rpow_le_rpow_of_exponent_le hN1R hexp_le).trans hpow_hi_le)
        (Real.rpow_nonneg hNR.le _) (by norm_num)
    have hdelta_le : pruningDelta t (M ^ d) u τ (k + 1) ≤
        (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 + τ)) := by
      rw [pruningDelta_def]
      have hku : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 - 1 + u : ℕ) : ℝ) := by
        exact_mod_cast (show k + 1 ≤ k + 1 - 1 + u by omega)
      exact mul_le_mul ht_inv
        ((Real.rpow_le_rpow_of_exponent_le hN1R (by nlinarith)).trans hpow_hi_le)
        (Real.rpow_nonneg hNR.le _) (by norm_num)
    intro x hx
    rw [Metric.mem_ball]
    have hxw := dist_le_gridSide_of_mem_gridCube hx hw_idx
    have hwp := Metric.mem_ball.1 hw_ball
    linarith [dist_triangle x w (ratPoint p q)]
  · rw [volume_ball_pi (ratPoint p q) (Real.rpow_pos_of_pos hqR _), volume_gridCube,
      ← ENNReal.ofReal_mul (nestingConst_pos ht_pos hM1 u τ).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [nestingConst_def, mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (-(1 + τ))) d,
      ← Real.rpow_mul hqR.le]
    have ht_cancel : (t : ℝ) ^ d * (t : ℝ) ^ (-(d : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.2 ht_pos.ne'))]
    have hzpow : ((M ^ d : ℕ) : ℝ) ^ (-((pruningLayer d u τ k * (d + 1) : ℕ) : ℤ)) =
        ((M ^ d : ℕ) : ℝ) ^ (-((pruningLayer d u τ k : ℝ) * ((d : ℝ) + 1))) := by
      rw [← Real.rpow_intCast]; congr 1; push_cast; ring
    rw [hzpow, show ((2 : ℝ) ^ d * (t : ℝ) ^ d *
          ((M ^ d : ℕ) : ℝ) ^ (((u - 1 : ℕ) : ℝ) * (1 + τ) * (d : ℝ))) *
        ((t : ℝ) ^ (-(d : ℤ)) *
          ((M ^ d : ℕ) : ℝ) ^ (-((pruningLayer d u τ k : ℝ) * ((d : ℝ) + 1)))) =
        (2 : ℝ) ^ d * ((t : ℝ) ^ d * (t : ℝ) ^ (-(d : ℤ))) *
          (((M ^ d : ℕ) : ℝ) ^ (((u - 1 : ℕ) : ℝ) * (1 + τ) * (d : ℝ)) *
            ((M ^ d : ℕ) : ℝ) ^ (-((pruningLayer d u τ k : ℝ) * ((d : ℝ) + 1)))) by ring,
      ht_cancel, mul_one, ← Real.rpow_add hNR, ← sub_eq_add_neg]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two d)
    have hq_rpow_le : (q : ℝ) ^ (-(1 + τ) * (d : ℝ)) ≤
        ((M ^ d : ℕ) : ℝ) ^ (-((k : ℝ) * (1 + τ) * (d : ℝ))) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.2 (pow_pos (pow_pos hM1 d) k))
        (Nat.cast_le.2 hq_lo) (show -(1 + τ) * (d : ℝ) ≤ 0 by nlinarith)
      refine h1.trans_eq ?_
      rw [Nat.cast_pow (M ^ d) k, ← Real.rpow_natCast ((M ^ d : ℕ) : ℝ) k, ← Real.rpow_mul hNR.le]
      congr 1; ring
    refine hq_rpow_le.trans (Real.rpow_le_rpow_of_exponent_le hN1R ?_)
    have hfl : (pruningLayer d u τ k : ℝ) ≤
        ((k - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1)) := by
      rw [pruningLayer_of_pos d u τ hk_pos]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    have hmul : (pruningLayer d u τ k : ℝ) * ((d : ℝ) + 1) ≤
        ((k - 1 + u : ℕ) : ℝ) * (1 + τ) * (d : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hfl (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)
      have h2 : ((k - 1 + u : ℕ) : ℝ) * ((1 + τ) * (d : ℝ) / ((d : ℝ) + 1)) *
          ((d : ℝ) + 1) = ((k - 1 + u : ℕ) : ℝ) * (1 + τ) * (d : ℝ) := by
        field_simp [(show (d : ℝ) + 1 ≠ 0 by positivity)]
      linarith
    have hcast : ((k - 1 + u : ℕ) : ℝ) = (k : ℝ) + ((u - 1 : ℕ) : ℝ) := by
      rw [show k - 1 + u = k + (u - 1) by omega, Nat.cast_add]
    rw [hcast] at hmul; linarith

private lemma exists_survivingCube_subset_ball_of_lt {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    {p : Fin d → ℤ} {q : ℕ} (hpq : (p, q) ∈ leadingRationals d t M u τ) (hq_lt : q < M ^ d) :
    ∃ idx ∈ survivingCubes d t M u τ 1,
      gridCube t M (pruningLayer d u τ 1) idx ⊆
        Metric.ball (ratPoint p q) ((q : ℝ) ^ (-(1 + τ))) ∧
      volume (Metric.ball (ratPoint p q) ((q : ℝ) ^ (-(1 + τ)))) ≤
        ENNReal.ofReal
          ((2 : ℝ) ^ d * (t : ℝ) ^ d * ((M ^ d : ℕ) : ℝ) ^ (pruningLayer d u τ 1 * (d + 1))) *
          volume (gridCube t M (pruningLayer d u τ 1) idx) := by
  classical
  have hM1 : 1 ≤ M := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hNR : (0 : ℝ) < ((M ^ d : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hM1 d)
  have hN1R : (1 : ℝ) ≤ ((M ^ d : ℕ) : ℝ) := Nat.one_le_cast.2 (one_le_pow₀ hM1)
  have h1τ_pos : 0 < 1 + τ := by linarith [lt_trans (inv_pos.2 hdR) hτ]
  have hq_pos : 0 < q := pos_of_mem_leadingRationals hM1 hpq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
  have hr_pos : 0 < (q : ℝ) ^ (-(1 + τ)) := Real.rpow_pos_of_pos hqR _
  set c : ℝ := (1 + τ) * (d : ℝ) / ((d : ℝ) + 1)
  have hc1 : 1 < c := one_lt_pruningRatio hd hτ
  set j : ℕ := ⌊c⌋₊ + 1
  set ℓ₁ : ℕ := pruningLayer d u τ 1
  have hj_ge1 : 1 ≤ j := Nat.succ_pos _
  have hj_lt_ℓ₁ : j + 1 < ℓ₁ := by
    have hj_le : (j : ℝ) ≤ c + 1 := by
      push_cast [j]; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ c)]
    have hℓ_gt : (u : ℝ) * c - 1 < (ℓ₁ : ℝ) := by
      have hdef : ℓ₁ = ⌊(u : ℝ) * c⌋₊ := by
        simpa [ℓ₁, c] using pruningLayer_of_pos d u τ (n := 1) le_rfl
      rw [hdef]; linarith [Nat.lt_floor_add_one ((u : ℝ) * c)]
    have hu4 : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 4 ≤ u by omega)
    exact Nat.cast_lt.1 (show ((j + 1 : ℕ) : ℝ) < (ℓ₁ : ℝ) by push_cast; nlinarith)
  have hj_le_ℓ₁ : j ≤ ℓ₁ := by omega
  have hside_j_lt : gridSide d t M j < (q : ℝ) ^ (-(1 + τ)) := by
    have hc_lt_j : c < (j : ℝ) := by push_cast [j]; exact Nat.lt_floor_add_one c
    have h1τ_lt : 1 + τ < (j : ℝ) * ((d : ℝ) + 1) / (d : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hc_lt_j (show (0 : ℝ) < ((d : ℝ) + 1) / (d : ℝ) by
        positivity)
      have h2 : c * (((d : ℝ) + 1) / (d : ℝ)) = 1 + τ := by
        dsimp only [c]; field_simp [hdR.ne', (show (d : ℝ) + 1 ≠ 0 by positivity)]
      linarith [show (j : ℝ) * (((d : ℝ) + 1) / (d : ℝ)) = (j : ℝ) * ((d : ℝ) + 1) / (d : ℝ) by
        ring]
    rw [gridSide_eq_rpow hd hM1 j]
    have hrpow_le := Real.rpow_le_rpow_of_exponent_le hN1R (show
      -((j : ℝ) * ((d : ℝ) + 1) / (d : ℝ)) ≤ -(1 + τ) by linarith)
    have hmul := mul_le_mul (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 ht)) hrpow_le
      (Real.rpow_nonneg hNR.le _) zero_le_one
    rw [one_mul] at hmul
    exact hmul.trans_lt (rpow_neg_lt_of_lt hqR (Nat.cast_lt.2 hq_lt) h1τ_pos)
  obtain ⟨idx_j, hpq_idx_j⟩ := mem_iUnion.1
    ((iUnion_gridCube_eq_unitCube ht hM1 j).symm ▸
      ratPoint_mem_unitCube_of_mem_leadingRationals ht hM1 hpq)
  let idx₁ := parentIdx t M 1 j hM1 hj_ge1 idx_j
  have hidx_j_sub : idx_j ∈ subcubes t M 1 j idx₁ := mem_subcubes_parentIdx hM1 hj_ge1 idx_j
  obtain ⟨H, hHdim, hH_sub⟩ := exists_hyperplane_cubeHyperplaneSet hd ht ht_fac hM1 1 idx₁
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
    rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun] at hHdim; omega
  set δ₁ : ℝ := pruningDelta t (M ^ d) u τ 1
  have hδ₁_pos : 0 < δ₁ := pruningDelta_pos ht (pow_pos hM1 d) u τ 1
  have hδ₁_le : δ₁ ≤ gridSide d t M ℓ₁ := pruningDelta_le_gridSide hd hM1 h1τ_pos.le le_rfl
  set K_j : ℕ := M ^ ((ℓ₁ - j) * (d + 1))
  let bad : Finset (Fin d → Fin (gridCount d t M ℓ₁)) :=
    (subcubes t M j ℓ₁ idx_j).filter fun idx ↦
      ∃ x ∈ gridCube t M ℓ₁ idx, ∃ a ∈ H, dist x a ≤ δ₁
  have hbad_le : bad.card ≤ (3 * d + 1) * K_j ^ (d - 1) := by
    convert card_subcubes_inter_thickenedAffine_le hd ht hM1 hj_le_ℓ₁ idx_j hH_ne_top
      hδ₁_pos.le hδ₁_le
  have hbdry_le := card_boundarySubcubes_le (t := t) hM1 hj_le_ℓ₁ idx_j
  have hsub_card : (subcubes t M j ℓ₁ idx_j).card = K_j ^ d := by
    rw [card_subcubes hM1 hj_le_ℓ₁ idx_j, ← pow_mul, mul_comm d _, pow_mul]
  have hKj_gt : 5 * d + 1 < K_j := by
    have h4 : 5 * d + 1 < 2 ^ (2 * (d + 1)) := by
      clear * - hd
      induction d with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; norm_num
        · have h1 := ih (by omega)
          have hpow : 2 ^ (2 * (k + 1 + 1)) = 4 * 2 ^ (2 * (k + 1)) := by
            rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, pow_add]; ring
          omega
    have h2le : 2 ^ (2 * (d + 1)) ≤ K_j := by
      dsimp only [K_j]
      calc 2 ^ (2 * (d + 1)) ≤ M ^ (2 * (d + 1)) := Nat.pow_le_pow_left hM _
        _ ≤ M ^ ((ℓ₁ - j) * (d + 1)) :=
            Nat.pow_le_pow_right hM1 (Nat.mul_le_mul_right _ (by omega))
    exact h4.trans_le h2le
  have hexcl_lt : (boundarySubcubes t M j ℓ₁ idx_j ∪ bad).card <
      (subcubes t M j ℓ₁ idx_j).card := by
    calc (boundarySubcubes t M j ℓ₁ idx_j ∪ bad).card
        ≤ (boundarySubcubes t M j ℓ₁ idx_j).card + bad.card := Finset.card_union_le _ _
      _ ≤ 2 * d * K_j ^ (d - 1) + (3 * d + 1) * K_j ^ (d - 1) := Nat.add_le_add hbdry_le hbad_le
      _ = (5 * d + 1) * K_j ^ (d - 1) := by ring
      _ < K_j * K_j ^ (d - 1) :=
          Nat.mul_lt_mul_of_pos_right hKj_gt (pow_pos (pow_pos hM1 _) _)
      _ = K_j ^ d := by conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      _ = (subcubes t M j ℓ₁ idx_j).card := hsub_card.symm
  obtain ⟨idx, hidx_diff⟩ := Finset.sdiff_nonempty.2 fun hsub ↦
    not_lt_of_ge (Finset.card_le_card hsub) hexcl_lt
  obtain ⟨hidx_sub, hidx_not_excl⟩ := Finset.mem_sdiff.1 hidx_diff
  have hidx_surv : idx ∈ survivingCubes d t M u τ 1 := by
    rw [mem_survivingCubes_succ_iff]
    have h0_le : pruningLayer d u τ 0 ≤ ℓ₁ := pruningLayer_mono hd hu hτ (Nat.zero_le 1)
    refine ⟨⟨parentIdx t M (pruningLayer d u τ 0) ℓ₁ hM1 h0_le idx,
      by rw [survivingCubes_zero]; exact Finset.mem_univ _,
      mem_subcubes_parentIdx hM1 h0_le idx⟩, fun idx' _ ↦ ?_⟩
    by_cases h_eq : idx' = idx₁
    · subst h_eq; rw [Set.disjoint_left]
      intro x hx_cube hx_thick
      obtain ⟨_, a, ha_hyp, hxa⟩ := mem_thickenedHyperplane_iff.1 hx_thick
      exact hidx_not_excl (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hidx_sub, x, hx_cube, a, hH_sub ha_hyp, hxa⟩))
    · rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hinter := (Set.nonempty_iff_ne_empty.2 hne).mono
        (Set.inter_subset_inter_right _ (thickenedHyperplane_subset_gridCube t M 1 idx' _))
      exact hidx_not_excl (Finset.mem_union_left _
        (mem_boundarySubcubes_of_subset_inter_ne ht hM1 hj_ge1 hj_le_ℓ₁ hidx_j_sub hidx_sub h_eq
          hinter))
  refine ⟨idx, hidx_surv, ((gridCube_subset_gridCube_iff ht hM1 hj_le_ℓ₁).2 hidx_sub).trans
    (gridCube_subset_ball_of_mem hpq_idx_j hside_j_lt), ?_⟩
  have hr_le1 : (q : ℝ) ^ (-(1 + τ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hq_pos) (neg_nonpos.2 h1τ_pos.le)
  rw [volume_ball_pi (ratPoint p q) hr_pos, volume_gridCube, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht_cancel : (t : ℝ) ^ d * (t : ℝ) ^ (-(d : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.2 ht.ne'))]
  have hN_cancel : ((M ^ d : ℕ) : ℝ) ^ (ℓ₁ * (d + 1)) *
      ((M ^ d : ℕ) : ℝ) ^ (-((ℓ₁ * (d + 1) : ℕ) : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hNR.ne')]
  rw [show ((2 : ℝ) ^ d * (t : ℝ) ^ d * ((M ^ d : ℕ) : ℝ) ^ (ℓ₁ * (d + 1))) *
      ((t : ℝ) ^ (-(d : ℤ)) * ((M ^ d : ℕ) : ℝ) ^ (-((ℓ₁ * (d + 1) : ℕ) : ℤ))) =
      (2 : ℝ) ^ d * ((t : ℝ) ^ d * (t : ℝ) ^ (-(d : ℤ))) *
        (((M ^ d : ℕ) : ℝ) ^ (ℓ₁ * (d + 1)) *
          ((M ^ d : ℕ) : ℝ) ^ (-((ℓ₁ * (d + 1) : ℕ) : ℤ))) by ring,
    ht_cancel, hN_cancel, mul_one, mul_one, mul_pow]
  simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_le1 d)
    (pow_nonneg zero_le_two d)

/-- Uniform surviving-cube nesting inside leading-rational $\tau$-balls: under `1 ≤ d`, `0 < t`,
`d! < t^d`, `2 ≤ M`, `3 < u`, and `τ > 1 / d`, there exists a uniform constant `C > 0` such that
for every `(p, q) ∈ leadingRationals d t M u τ`, there exist `k ≥ 1` and a surviving cube
`idx ∈ survivingCubes d t M u τ k` with
`gridCube t M (pruningLayer d u τ k) idx ⊆ Metric.ball (ratPoint p q) (q ^ (-(1 + τ)))` and
`volume (Metric.ball (ratPoint p q) (q ^ (-(1 + τ)))) ≤ ENNReal.ofReal C * volume I`. -/
theorem exists_survivingCube_subset_ball {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) :
    ∃ C > 0, ∀ (p : Fin d → ℤ) (q : ℕ),
      (p, q) ∈ leadingRationals d t M u τ →
      ∃ (k : ℕ) (idx : Fin d → Fin (gridCount d t M (pruningLayer d u τ k))),
        1 ≤ k ∧ idx ∈ survivingCubes d t M u τ k ∧
        gridCube t M (pruningLayer d u τ k) idx ⊆
          Metric.ball (ratPoint p q) ((q : ℝ) ^ (-(1 + τ))) ∧
        volume (Metric.ball (ratPoint p q) ((q : ℝ) ^ (-(1 + τ)))) ≤
          ENNReal.ofReal C * volume (gridCube t M (pruningLayer d u τ k) idx) := by
  have ht2 : 2 ≤ t := two_le_of_factorial_lt_pow ht_fac
  have hN2 : 2 ≤ M ^ d := two_le_pow_of_two_le hd hM
  let C₁ : ℝ :=
    (2 : ℝ) ^ d * (t : ℝ) ^ d * ((M ^ d : ℕ) : ℝ) ^ (pruningLayer d u τ 1 * (d + 1))
  let C : ℝ := max (nestingConst d t M u τ) C₁
  have hC_pos : 0 < C := lt_of_lt_of_le (nestingConst_pos ht (by omega) u τ) (le_max_left _ _)
  refine ⟨C, hC_pos, fun p q hpq ↦ ?_⟩
  by_cases hge : M ^ d ≤ q
  · obtain ⟨idx, hsurv, hsub, hvol⟩ :=
      exists_survivingCube_subset_ball_of_ge hd ht2 hM hu hτ hpq hge
    have hk_pos : 1 ≤ Nat.log (M ^ d) q := Nat.le_log_of_pow_le hN2 (by simpa using hge)
    refine ⟨Nat.log (M ^ d) q, idx, hk_pos, hsurv, hsub, hvol.trans ?_⟩
    gcongr; exact le_max_left _ _
  · obtain ⟨idx, hsurv, hsub, hvol⟩ :=
      exists_survivingCube_subset_ball_of_lt hd ht ht_fac hM hu hτ hpq (not_le.1 hge)
    refine ⟨1, idx, le_rfl, hsurv, hsub, hvol.trans ?_⟩
    gcongr; exact le_max_right _ _

end Lemma6

end Papers.arxiv_2310_01947
