module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Kozlov, Alexander G. Tatashev,
   Marina V. Yashina, "Sufficient Loading Conditions for Self-organization in the
   $n$-dimensional Version of BML Model with Stochastic Direction Choice", arXiv:2310.02291
   (v1), https://arxiv.org/abs/2310.02291. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2310_02291.Model

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonals, Phase Coordinates, and Zero-Cluster Monotonicity

This module formalizes the diagonal phase coordinate and cyclic zero-cluster machinery for the
$n$-dimensional BML traffic model on a discrete torus $N_1 \times \dots \times N_n$ with
$d = \gcd(N_1, \dots, N_n)$.

## Main declarations

* `latticeGcd`, `latticeGcd_dvd`, `latticeGcd_pos`, `latticeGcd_le`,
  `card_torus_gt_of_two_mul_le`: greatest common divisor $d = \gcd(N_1, \dots, N_n)$ of the
  torus side lengths and torus cardinality bound for $2m \le d$.
* `diagonal`, `diagonal_unitStep`: diagonal homomorphism $\mathrm{Torus}(N) \to+ \mathbb{Z}/d$
  mapping $x \mapsto \sum_j x_j \bmod d$.
* `statePhi`, `diagVec`: time-shifted diagonal phase coordinate $\phi_s(t) = \mathrm{diag}(x_s) - t$
  and binary diagonal occupancy vector $X(t) \in \{0, 1\}^{\mathbb{Z}/d}$.
* `lemma1_statePhi_of_moves`, `lemma1_statePhi_of_not_moves`, `lemma1_statePhi_cases`,
  `exists_other_phi_of_not_moves`, `exists_moves_of_diagVec_succ_eq_zero`: one-step phase update
  laws and guaranteed forward motion before an empty diagonal.
* `lemma2_zero_cluster_step`: one-step evolution of contiguous zero blocks in $X(t)$.
* `IsZeroCluster`, `HasZeroClusterLtTwo`, `zeroClusterGeTwoLeftLimits`, `numZeroClustersGeTwo`,
  `lemma3_leftLimits_subset`, `lemma3_zeroCluster_correspondence`,
  `lemma3_numZeroClustersGeTwo_le`, `lemma3_leftLimits_eq_of_num_eq`: cyclic zero clusters of
  length at least $2$ and non-increase of their count and left-limit set along transitions.
* `exists_zeroClusterGeTwo_of_two_mul_lt`,
  `alternating_of_two_mul_eq_of_numZeroClustersGeTwo_eq_zero`,
  `isFreeMovement_of_numZeroClustersGeTwo_eq_zero`, `isFreeMovement_of_no_zeroClusterGeTwo_at`:
  pigeonhole existence of long zero clusters for $2m < d$ and free-movement criterion when no
  zero cluster of length at least $2$ is present for $2m \le d$.

## Source correspondence

* Section 4 (`KTYA_01.tex`): diagonal index modulo $d = \gcd(N_1, \dots, N_n)$, phase coordinate
  $\phi_s(t)$, occupancy vector $X(t)$, Lemmas 1--3, and the alternating free-movement criterion
  used in Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2310_02291

/-! ### Lattice GCD and diagonals -/

/-- Greatest common divisor `d = gcd(N 0, ..., N (n - 1))` of the torus side lengths. -/
def latticeGcd {n : ℕ} (N : Fin n → ℕ) : ℕ :=
  Finset.univ.gcd N

/-- Unfolding lemma for `latticeGcd`. -/
theorem latticeGcd_def {n : ℕ} (N : Fin n → ℕ) :
    latticeGcd N = Finset.univ.gcd N := rfl

/-- `latticeGcd N` divides every torus side length `N j`. -/
theorem latticeGcd_dvd {n : ℕ} (N : Fin n → ℕ) (j : Fin n) : latticeGcd N ∣ N j :=
  Finset.gcd_dvd (Finset.mem_univ j)

/-- When `0 < n` and every side length `N j` is positive, `latticeGcd N` is positive. -/
theorem latticeGcd_pos {n : ℕ} {N : Fin n → ℕ} (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j) :
    0 < latticeGcd N := by
  rw [Nat.pos_iff_ne_zero, latticeGcd, Finset.gcd_ne_zero_iff]
  exact ⟨⟨0, hn⟩, Finset.mem_univ _, (hN ⟨0, hn⟩).ne'⟩

/-- `latticeGcd N` is bounded above by every positive side length `N j`. -/
theorem latticeGcd_le {n : ℕ} (N : Fin n → ℕ) {j : Fin n} (hNj : 0 < N j) :
    latticeGcd N ≤ N j :=
  Nat.le_of_dvd hNj (latticeGcd_dvd N j)

/-- When `0 < n`, every side length is positive, and `2 * m ≤ latticeGcd N`, the torus contains
strictly more than `m` cells. -/
theorem card_torus_gt_of_two_mul_le {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j) (hm : 2 * m ≤ latticeGcd N) :
    m < ∏ j : Fin n, N j := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hle : latticeGcd N ≤ N j₀ := latticeGcd_le N (hN j₀)
  have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase j₀, N j :=
    Finset.prod_pos fun j _ ↦ hN j
  have hprod_eq : ∏ j : Fin n, N j = N j₀ * ∏ j ∈ Finset.univ.erase j₀, N j :=
    (Finset.mul_prod_erase Finset.univ N (Finset.mem_univ j₀)).symm
  have hNj₀_le : N j₀ ≤ ∏ j : Fin n, N j := by
    rw [hprod_eq]
    exact Nat.le_mul_of_pos_right (N j₀) hprod_pos
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact lt_of_lt_of_le (hN j₀) hNj₀_le
  · omega

/-- Additive homomorphism mapping a torus cell `x : Torus N` to its diagonal index
`∑ j, x j` modulo `latticeGcd N`. -/
def diagonal {n : ℕ} (N : Fin n → ℕ) : Torus N →+ ZMod (latticeGcd N) where
  toFun x := ∑ j : Fin n, ZMod.castHom (latticeGcd_dvd N j) (ZMod (latticeGcd N)) (x j)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem diagonal_apply {n : ℕ} (N : Fin n → ℕ) (x : Torus N) :
    diagonal N x = ∑ j : Fin n, ZMod.castHom (latticeGcd_dvd N j) (ZMod (latticeGcd N)) (x j) :=
  rfl

/-- Every coordinate unit step advances the diagonal index by `1` modulo `latticeGcd N`. -/
@[simp]
theorem diagonal_unitStep {n : ℕ} (N : Fin n → ℕ) (i : Fin n) :
    diagonal N (unitStep N i) = 1 := by
  rw [diagonal_apply, Finset.sum_eq_single i]
  · rw [unitStep_apply_self, map_one]
  · intro j _ hij
    rw [unitStep_apply_ne N hij, map_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### Diagonal phase coordinates and occupancy vector -/

/-- Time-shifted diagonal phase coordinate `ϕ_s(t) = diagonal N (σ.pos s) - t` in
`ZMod (latticeGcd N)`. -/
def statePhi {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m) (t : ℕ) (s : Fin m) :
    ZMod (latticeGcd N) :=
  diagonal N (σ.pos s) - (t : ZMod (latticeGcd N))

/-- Unfolding lemma for `statePhi`. -/
theorem statePhi_def {n : ℕ} {N : Fin n → ℕ} {m : ℕ} (σ : BMLState N m) (t : ℕ) (s : Fin m) :
    statePhi σ t s = diagonal N (σ.pos s) - (t : ZMod (latticeGcd N)) := rfl

/-- Advancing time by `1` at fixed state subtracts `1` from `statePhi`. -/
@[simp]
theorem statePhi_succ_time {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (σ : BMLState N m) (t : ℕ) (s : Fin m) :
    statePhi σ (t + 1) s = statePhi σ t s - 1 := by
  simp only [statePhi, Nat.cast_add, Nat.cast_one]
  ring

/-- Binary diagonal occupancy vector `X(t)` indexed by `a : ZMod (latticeGcd N)`: equals `1` if
some particle `s` satisfies `statePhi σ t s = a`, and `0` otherwise. -/
noncomputable def diagVec {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (σ : BMLState N m) (t : ℕ) (a : ZMod (latticeGcd N)) : Fin 2 := by
  classical
  exact if ∃ s : Fin m, statePhi σ t s = a then 1 else 0

@[simp]
theorem diagVec_eq_one_iff {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (σ : BMLState N m) (t : ℕ) (a : ZMod (latticeGcd N)) :
    diagVec σ t a = 1 ↔ ∃ s : Fin m, statePhi σ t s = a := by
  classical
  dsimp only [diagVec]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

@[simp]
theorem diagVec_eq_zero_iff {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (σ : BMLState N m) (t : ℕ) (a : ZMod (latticeGcd N)) :
    diagVec σ t a = 0 ↔ ∀ s : Fin m, statePhi σ t s ≠ a := by
  classical
  dsimp only [diagVec]
  split_ifs with h
  · exact iff_of_false (by decide) (not_forall_not.mpr h)
  · exact iff_of_true rfl (not_exists.mp h)

theorem diagVec_ne_one_iff {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (σ : BMLState N m) (t : ℕ) (a : ZMod (latticeGcd N)) :
    diagVec σ t a ≠ 1 ↔ diagVec σ t a = 0 := by
  rw [← not_iff_not, not_not, diagVec_eq_one_iff, diagVec_eq_zero_iff]
  simp

theorem diagVec_ne_zero_iff {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (σ : BMLState N m) (t : ℕ) (a : ZMod (latticeGcd N)) :
    diagVec σ t a ≠ 0 ↔ diagVec σ t a = 1 := by
  rw [← not_iff_not, not_not, diagVec_eq_zero_iff, diagVec_eq_one_iff]
  simp

/-! ### Phase update law and blocking-diagonal lemmas -/

/-- If particle `s` moves during the step from `σ` to `σ'`, its phase `ϕ_s` is preserved from
`t` to `t + 1`. -/
theorem lemma1_statePhi_of_moves {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    {σ σ' : BMLState N m} {t : ℕ} {s : Fin m}
    (hpos : σ'.pos = movePos σ) (hs : Moves σ s) :
    statePhi σ' (t + 1) s = statePhi σ t s := by
  simp only [statePhi, hpos, movePos_apply_of_moves σ hs, map_add, diagonal_unitStep,
    Nat.cast_add, Nat.cast_one]
  ring

/-- If particle `s` does not move during the step from `σ` to `σ'`, its phase `ϕ_s` decreases
by `1` modulo `latticeGcd N` from `t` to `t + 1`. -/
theorem lemma1_statePhi_of_not_moves {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    {σ σ' : BMLState N m} {t : ℕ} {s : Fin m}
    (hpos : σ'.pos = movePos σ) (hs : ¬ Moves σ s) :
    statePhi σ' (t + 1) s = statePhi σ t s - 1 := by
  simp only [statePhi, hpos, movePos_apply_of_not_moves σ hs, Nat.cast_add, Nat.cast_one]
  ring

/-- In a single step from `σ` to `σ'`, each particle's phase `ϕ_s` either remains unchanged or
decreases by `1` modulo `latticeGcd N`. -/
theorem lemma1_statePhi_cases {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    {σ σ' : BMLState N m} (t : ℕ) (s : Fin m) (hpos : σ'.pos = movePos σ) :
    statePhi σ' (t + 1) s = statePhi σ t s ∨
      statePhi σ' (t + 1) s = statePhi σ t s - 1 := by
  by_cases hs : Moves σ s
  · exact Or.inl (lemma1_statePhi_of_moves hpos hs)
  · exact Or.inr (lemma1_statePhi_of_not_moves hpos hs)

/-- When `2 ≤ latticeGcd N`, any blocked particle `s` is blocked either by a particle `s'` of
strictly smaller direction index on the same phase `statePhi σ t s`, or by a particle `s'` on
the next phase `statePhi σ t s + 1`. -/
theorem exists_other_phi_of_not_moves {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hN : ∀ j : Fin n, 0 < N j) (hd : 2 ≤ latticeGcd N)
    (σ : BMLState N m) (t : ℕ) {s : Fin m} (hs : ¬ Moves σ s) :
    ∃ s' : Fin m, s' ≠ s ∧
      ((σ.dir s' < σ.dir s ∧ statePhi σ t s' = statePhi σ t s) ∨
        statePhi σ t s' = statePhi σ t s + 1) := by
  have hNdir : 1 < N (σ.dir s) :=
    lt_of_lt_of_le (by omega) (hd.trans (latticeGcd_le N (hN (σ.dir s))))
  obtain ⟨s', hs'ne, hblock⟩ := exists_other_blocking_particle_of_not_moves σ hNdir hs
  refine ⟨s', hs'ne, ?_⟩
  rcases hblock with hpos_eq | ⟨hdir_lt, _, hpos_add⟩
  · right
    simp only [statePhi, hpos_eq, map_add, diagonal_unitStep]
    ring
  · left
    refine ⟨hdir_lt, ?_⟩
    have hdiag := congrArg (diagonal N) hpos_add
    simp only [map_add, diagonal_unitStep, add_right_cancel_iff] at hdiag
    simp only [statePhi, hdiag]

private theorem two_le_latticeGcd_of_diagVec_one_zero {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hN : ∀ j : Fin n, 0 < N j) (σ : BMLState N m) (t : ℕ) (a : ZMod (latticeGcd N))
    (ha : diagVec σ t a = 1) (ha1 : diagVec σ t (a + 1) = 0) :
    2 ≤ latticeGcd N := by
  obtain ⟨s₀, _⟩ := (diagVec_eq_one_iff σ t a).mp ha
  have hd_pos : 0 < latticeGcd N := latticeGcd_pos (σ.dir s₀).pos hN
  by_contra hd_lt
  have hd_eq : latticeGcd N = 1 := by omega
  have h10 : (1 : ZMod (latticeGcd N)) = 0 := by
    rw [← Nat.cast_one, ← hd_eq, ZMod.natCast_self]
  have ha_eq : a + 1 = a := by rw [h10, add_zero]
  rw [ha_eq, ha] at ha1
  exact absurd ha1 (by decide)

/-- If diagonal `a` is occupied at time `t` and diagonal `a + 1` is empty at time `t`, then at
least one particle on diagonal `a` moves during the step at time `t`. -/
theorem exists_moves_of_diagVec_succ_eq_zero {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hN : ∀ j : Fin n, 0 < N j) (σ : BMLState N m) (t : ℕ) (a : ZMod (latticeGcd N))
    (ha : diagVec σ t a = 1) (ha1 : diagVec σ t (a + 1) = 0) :
    ∃ s : Fin m, statePhi σ t s = a ∧ Moves σ s := by
  classical
  have hd : 2 ≤ latticeGcd N := two_le_latticeGcd_of_diagVec_one_zero hN σ t a ha ha1
  obtain ⟨s₀, hs₀⟩ := (diagVec_eq_one_iff σ t a).mp ha
  let S : Finset (Fin m) := Finset.univ.filter (fun s : Fin m ↦ statePhi σ t s = a)
  have hs₀S : s₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀⟩
  obtain ⟨s, hsS, hs_min⟩ := Finset.exists_min_image S (fun s : Fin m ↦ (σ.dir s).1) ⟨s₀, hs₀S⟩
  have hsa : statePhi σ t s = a := (Finset.mem_filter.mp hsS).2
  refine ⟨s, hsa, ?_⟩
  by_contra hnot
  obtain ⟨s', _, hcase⟩ := exists_other_phi_of_not_moves hN hd σ t hnot
  rcases hcase with ⟨hdir, hphi⟩ | hphi
  · have hs'S : s' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s', hphi.trans hsa⟩
    have hle := hs_min s' hs'S
    have hlt : (σ.dir s').1 < (σ.dir s).1 := hdir
    omega
  · have ha1' : diagVec σ t (a + 1) = 1 :=
      (diagVec_eq_one_iff σ t (a + 1)).mpr ⟨s', hphi.trans (by rw [hsa])⟩
    rw [ha1] at ha1'
    exact absurd ha1' (by decide)

/-- Corollary: if `diagVec σ t a = 1` and `diagVec σ t (a + 1) = 0`, then `diagVec σ' (t + 1) a = 1`
whenever `σ'.pos = movePos σ`. -/
theorem diagVec_succ_time_eq_one_of_diagVec_succ_eq_zero {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hN : ∀ j : Fin n, 0 < N j) {σ σ' : BMLState N m} (hpos : σ'.pos = movePos σ)
    (t : ℕ) (a : ZMod (latticeGcd N))
    (ha : diagVec σ t a = 1) (ha1 : diagVec σ t (a + 1) = 0) :
    diagVec σ' (t + 1) a = 1 := by
  obtain ⟨s, hsa, hmoves⟩ := exists_moves_of_diagVec_succ_eq_zero hN σ t a ha ha1
  exact (diagVec_eq_one_iff σ' (t + 1) a).mpr
    ⟨s, (lemma1_statePhi_of_moves hpos hmoves).trans hsa⟩

/-! ### Evolution of zero clusters -/

/-- If at time `t` diagonal `a - 1` is occupied and the `l + 1` consecutive diagonals
`a, a + 1, ..., a + l` (`1 ≤ l`) are empty, then at time `t + 1` diagonal `a - 1` remains
occupied and the `l` consecutive diagonals `a, a + 1, ..., a + (l - 1)` remain empty. -/
theorem lemma2_zero_cluster_step {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hN : ∀ j : Fin n, 0 < N j) {σ σ' : BMLState N m} (hpos : σ'.pos = movePos σ)
    (t : ℕ) (a : ZMod (latticeGcd N)) {l : ℕ} (hl : 1 ≤ l)
    (hprev : diagVec σ t (a - 1) = 1)
    (hzeros : ∀ k : ℕ, k ≤ l → diagVec σ t (a + k) = 0) :
    diagVec σ' (t + 1) (a - 1) = 1 ∧
      ∀ k : ℕ, k ≤ l - 1 → diagVec σ' (t + 1) (a + k) = 0 := by
  refine ⟨?_, ?_⟩
  · have ha0 : diagVec σ t ((a - 1) + 1) = 0 := by
      have h0 := hzeros 0 (Nat.zero_le l)
      simpa using h0
    exact diagVec_succ_time_eq_one_of_diagVec_succ_eq_zero hN hpos t (a - 1) hprev ha0
  · intro k hk
    rw [diagVec_eq_zero_iff]
    intro s hs
    rcases lemma1_statePhi_cases t s hpos with hstay | hdec
    · have hzk := (diagVec_eq_zero_iff σ t (a + k)).mp (hzeros k (by omega)) s
      exact hzk (hstay.symm.trans hs)
    · have hk1 : k + 1 ≤ l := by omega
      have hzk1 := (diagVec_eq_zero_iff σ t (a + ((k + 1 : ℕ) : ZMod (latticeGcd N)))).mp
        (hzeros (k + 1) hk1) s
      apply hzk1
      have hsub : statePhi σ t s - 1 = a + k := hdec.symm.trans hs
      calc
        statePhi σ t s = (statePhi σ t s - 1) + 1 := (sub_add_cancel _ _).symm
        _ = (a + k) + 1 := by rw [hsub]
        _ = a + ((k + 1 : ℕ) : ZMod (latticeGcd N)) := by push_cast; ring

/-! ### Cyclic zero clusters and monotonicity -/

/-- A cyclic zero cluster of length `L` starting at left limit `a` in `v : ZMod d → Fin 2`:
`1 ≤ L < d`, `v (a - 1) = 1`, `v (a + k) = 0` for all `k < L`, and `v (a + L) = 1`. -/
def IsZeroCluster {d : ℕ} (v : ZMod d → Fin 2) (a : ZMod d) (L : ℕ) : Prop :=
  1 ≤ L ∧ L < d ∧ v (a - 1) = 1 ∧ (∀ k : ℕ, k < L → v (a + k) = 0) ∧ v (a + L) = 1

/-- Unfolding lemma for `IsZeroCluster`. -/
theorem isZeroCluster_def {d : ℕ} (v : ZMod d → Fin 2) (a : ZMod d) (L : ℕ) :
    IsZeroCluster v a L ↔
      1 ≤ L ∧ L < d ∧ v (a - 1) = 1 ∧ (∀ k : ℕ, k < L → v (a + k) = 0) ∧ v (a + L) = 1 :=
  Iff.rfl

/-- The length of a cyclic zero cluster with a given left limit `a` is unique. -/
theorem isZeroCluster_unique_length {d : ℕ} {v : ZMod d → Fin 2} {a : ZMod d} {L₁ L₂ : ℕ}
    (h₁ : IsZeroCluster v a L₁) (h₂ : IsZeroCluster v a L₂) : L₁ = L₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 := h₂.2.2.2.1 L₁ hlt
    rw [h₁.2.2.2.2] at h0
    exact absurd h0 (by decide)
  · have h0 := h₁.2.2.2.1 L₂ hgt
    rw [h₂.2.2.2.2] at h0
    exact absurd h0 (by decide)

/-- Predicate asserting that `v : ZMod d → Fin 2` contains a cyclic zero cluster of length `< 2`
(i.e. length `1`). -/
def HasZeroClusterLtTwo {d : ℕ} (v : ZMod d → Fin 2) : Prop :=
  ∃ (a : ZMod d) (L : ℕ), L < 2 ∧ IsZeroCluster v a L

/-- Unfolding lemma for `HasZeroClusterLtTwo`. -/
theorem hasZeroClusterLtTwo_def {d : ℕ} (v : ZMod d → Fin 2) :
    HasZeroClusterLtTwo v ↔ ∃ (a : ZMod d) (L : ℕ), L < 2 ∧ IsZeroCluster v a L :=
  Iff.rfl

/-- Finite set of left limits `a : ZMod d` at which `v` has a cyclic zero cluster of length
at least `2`. -/
noncomputable def zeroClusterGeTwoLeftLimits {d : ℕ} (v : ZMod d → Fin 2) : Finset (ZMod d) := by
  classical
  exact if hd : 0 < d then
    let _ : NeZero d := ⟨hd.ne'⟩
    Finset.univ.filter (fun a : ZMod d ↦ ∃ L : ℕ, 2 ≤ L ∧ IsZeroCluster v a L)
  else ∅

@[simp]
theorem mem_zeroClusterGeTwoLeftLimits {d : ℕ} (v : ZMod d → Fin 2) (a : ZMod d) :
    a ∈ zeroClusterGeTwoLeftLimits v ↔ ∃ L : ℕ, 2 ≤ L ∧ IsZeroCluster v a L := by
  classical
  dsimp only [zeroClusterGeTwoLeftLimits]
  split_ifs with hd
  · simp
  · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    intro L _ hL
    have hlt : L < d := hL.2.1
    omega

/-- Number of cyclic zero clusters of length at least `2` in `v : ZMod d → Fin 2`, including the
all-zero cycle of length `d ≥ 2` when `v` is identically `0`. -/
noncomputable def numZeroClustersGeTwo (d : ℕ) (v : ZMod d → Fin 2) : ℕ := by
  classical
  exact if ∃ x : ZMod d, v x = 1 then (zeroClusterGeTwoLeftLimits v).card
  else if 2 ≤ d then 1 else 0

private theorem diagVec_prev_zeros_of_zeroCluster_succ {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hN : ∀ j : Fin n, 0 < N j) {σ σ' : BMLState N m} (hpos : σ'.pos = movePos σ)
    (t : ℕ) (a : ZMod (latticeGcd N)) {L' : ℕ} (hL' : 2 ≤ L')
    (hc' : IsZeroCluster (diagVec σ' (t + 1)) a L') :
    ∀ k : ℕ, k < L' → diagVec σ t (a + k) = 0 := by
  classical
  have hL'lt : L' < latticeGcd N := hc'.2.1
  have hd : 2 ≤ latticeGcd N := by omega
  have h1 : diagVec σ t (a + 1) = 0 := by
    rw [diagVec_eq_zero_iff]
    intro s hs
    rcases lemma1_statePhi_cases t s hpos with hstay | hdec
    · have hv1 := (diagVec_eq_zero_iff σ' (t + 1) (a + 1)).mp
        (by simpa using hc'.2.2.2.1 1 (by omega)) s
      exact hv1 (hstay.trans hs)
    · have hv0 := (diagVec_eq_zero_iff σ' (t + 1) a).mp
        (by simpa using hc'.2.2.2.1 0 (by omega)) s
      apply hv0
      rw [hdec, hs, add_sub_cancel_right]
  have h0 : diagVec σ t a = 0 := by
    by_contra ha_ne
    obtain ⟨s₀, hs₀⟩ := (diagVec_eq_one_iff σ t a).mp ((diagVec_ne_zero_iff σ t a).mp ha_ne)
    let S : Finset (Fin m) := Finset.univ.filter (fun s : Fin m ↦ statePhi σ t s = a)
    have hs₀S : s₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀⟩
    obtain ⟨s, hsS, hs_min⟩ := Finset.exists_min_image S (fun s : Fin m ↦ (σ.dir s).1) ⟨s₀, hs₀S⟩
    have hsa : statePhi σ t s = a := (Finset.mem_filter.mp hsS).2
    by_cases hmoves : Moves σ s
    · have hv0 := (diagVec_eq_zero_iff σ' (t + 1) a).mp
        (by simpa using hc'.2.2.2.1 0 (by omega)) s
      exact hv0 ((lemma1_statePhi_of_moves hpos hmoves).trans hsa)
    · obtain ⟨s', _, hcase⟩ := exists_other_phi_of_not_moves hN hd σ t hmoves
      rcases hcase with ⟨hdir, hphi⟩ | hphi
      · have hs'S : s' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s', hphi.trans hsa⟩
        have hle := hs_min s' hs'S
        have hlt : (σ.dir s').1 < (σ.dir s).1 := hdir
        omega
      · have hne1 := (diagVec_eq_zero_iff σ t (a + 1)).mp h1 s'
        exact hne1 (hphi.trans (by rw [hsa]))
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using h0
  · rw [diagVec_eq_zero_iff]
    intro s hs
    rcases lemma1_statePhi_cases t s hpos with hstay | hdec
    · have hvk := (diagVec_eq_zero_iff σ' (t + 1) (a + k)).mp (hc'.2.2.2.1 k hk) s
      exact hvk (hstay.trans hs)
    · have hk1 : k - 1 < L' := by omega
      have hvk1 := (diagVec_eq_zero_iff σ' (t + 1) (a + ((k - 1 : ℕ) : ZMod (latticeGcd N)))).mp
        (hc'.2.2.2.1 (k - 1) hk1) s
      apply hvk1
      rw [hdec, hs]
      have hk_eq : (k : ZMod (latticeGcd N)) = ((k - 1 : ℕ) : ZMod (latticeGcd N)) + 1 := by
        have hnat : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
        conv_lhs => rw [hnat]
        push_cast
        ring
      rw [hk_eq]
      ring

/-- Every cyclic zero cluster of length `L' ≥ 2` at time `t + 1` corresponds to a cyclic zero
cluster of length `L ≥ L'` with the same left limit `a` at time `t`. -/
theorem lemma3_zeroCluster_correspondence {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hN : ∀ j : Fin n, 0 < N j) {σ σ' : BMLState N m} (hpos : σ'.pos = movePos σ)
    (t : ℕ) (a : ZMod (latticeGcd N)) {L' : ℕ} (hL' : 2 ≤ L')
    (hc' : IsZeroCluster (diagVec σ' (t + 1)) a L') :
    ∃ L : ℕ, L' ≤ L ∧ IsZeroCluster (diagVec σ t) a L := by
  have hL'lt : L' < latticeGcd N := hc'.2.1
  have hzeros := diagVec_prev_zeros_of_zeroCluster_succ hN hpos t a hL' hc'
  have ha0 : diagVec σ t a = 0 := by simpa using hzeros 0 (by omega)
  have hprev : diagVec σ t (a - 1) = 1 := by
    obtain ⟨s₁, hs₁⟩ := (diagVec_eq_one_iff σ' (t + 1) (a - 1)).mp hc'.2.2.1
    rcases lemma1_statePhi_cases t s₁ hpos with hstay | hdec
    · exact (diagVec_eq_one_iff σ t (a - 1)).mpr ⟨s₁, hstay.symm.trans hs₁⟩
    · have ha_eq : statePhi σ t s₁ = a := by
        have hsub : statePhi σ t s₁ - 1 = a - 1 := hdec.symm.trans hs₁
        exact sub_left_inj.mp hsub
      have ha1 : diagVec σ t a = 1 := (diagVec_eq_one_iff σ t a).mpr ⟨s₁, ha_eq⟩
      rw [ha0] at ha1
      exact absurd ha1 (by decide)
  by_cases hL'_one : diagVec σ t (a + L') = 1
  · exact ⟨L', le_rfl, by omega, hc'.2.1, hprev, hzeros, hL'_one⟩
  · have hL'_zero : diagVec σ t (a + L') = 0 :=
      (diagVec_ne_one_iff σ t (a + L')).mp hL'_one
    obtain ⟨s₂, hs₂⟩ := (diagVec_eq_one_iff σ' (t + 1) (a + L')).mp hc'.2.2.2.2
    have hs₂_eq : statePhi σ t s₂ = a + ((L' + 1 : ℕ) : ZMod (latticeGcd N)) := by
      rcases lemma1_statePhi_cases t s₂ hpos with hstay | hdec
      · have hne := (diagVec_eq_zero_iff σ t (a + L')).mp hL'_zero s₂
        exact absurd (hstay.symm.trans hs₂) hne
      · have hsub : statePhi σ t s₂ - 1 = a + L' := hdec.symm.trans hs₂
        calc
          statePhi σ t s₂ = (statePhi σ t s₂ - 1) + 1 := (sub_add_cancel _ _).symm
          _ = (a + L') + 1 := by rw [hsub]
          _ = a + ((L' + 1 : ℕ) : ZMod (latticeGcd N)) := by push_cast; ring
    have hL'1_lt : L' + 1 < latticeGcd N := by
      by_contra hge
      have hEq : L' + 1 = latticeGcd N := by omega
      have hcast : ((L' + 1 : ℕ) : ZMod (latticeGcd N)) = 0 := by
        rw [hEq, ZMod.natCast_self]
      have ha1 : diagVec σ t a = 1 :=
        (diagVec_eq_one_iff σ t a).mpr ⟨s₂, by simpa [hcast] using hs₂_eq⟩
      rw [ha0] at ha1
      exact absurd ha1 (by decide)
    refine ⟨L' + 1, Nat.le_succ L', by omega, hL'1_lt, hprev, ?_,
      (diagVec_eq_one_iff σ t (a + ((L' + 1 : ℕ) : ZMod (latticeGcd N)))).mpr ⟨s₂, hs₂_eq⟩⟩
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact hzeros k hlt
    · exact hL'_zero

/-- The set of left limits of cyclic zero clusters of length at least `2` at time `t + 1` is a
subset of that at time `t`. -/
theorem lemma3_leftLimits_subset {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hN : ∀ j : Fin n, 0 < N j) {σ σ' : BMLState N m} (hpos : σ'.pos = movePos σ) (t : ℕ) :
    zeroClusterGeTwoLeftLimits (diagVec σ' (t + 1)) ⊆
      zeroClusterGeTwoLeftLimits (diagVec σ t) := by
  intro a ha
  rw [mem_zeroClusterGeTwoLeftLimits] at ha ⊢
  obtain ⟨L', hL', hc'⟩ := ha
  obtain ⟨L, hLL', hc⟩ := lemma3_zeroCluster_correspondence hN hpos t a hL' hc'
  exact ⟨L, hL'.trans hLL', hc⟩

private theorem exists_diagVec_eq_one_iff_nonempty {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (σ : BMLState N m) (t : ℕ) :
    (∃ x : ZMod (latticeGcd N), diagVec σ t x = 1) ↔ Nonempty (Fin m) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, _⟩ := (diagVec_eq_one_iff σ t x).mp hx
    exact ⟨s⟩
  · rintro ⟨s⟩
    exact ⟨statePhi σ t s, (diagVec_eq_one_iff σ t (statePhi σ t s)).mpr ⟨s, rfl⟩⟩

/-- When `v` takes the value `1` at some index, `numZeroClustersGeTwo d v` equals the number of
left limits of cyclic zero clusters of length at least `2`. -/
theorem numZeroClustersGeTwo_of_exists {d : ℕ} (v : ZMod d → Fin 2)
    (h : ∃ x : ZMod d, v x = 1) :
    numZeroClustersGeTwo d v = (zeroClusterGeTwoLeftLimits v).card := by
  classical
  dsimp only [numZeroClustersGeTwo]
  split_ifs with h'
  · rfl
  · exact absurd h h'

/-- When `v` is identically `0`, `numZeroClustersGeTwo d v` is `1` if `2 ≤ d` and `0`
otherwise. -/
theorem numZeroClustersGeTwo_of_not_exists {d : ℕ} (v : ZMod d → Fin 2)
    (h : ¬ ∃ x : ZMod d, v x = 1) :
    numZeroClustersGeTwo d v = if 2 ≤ d then 1 else 0 := by
  classical
  dsimp only [numZeroClustersGeTwo]
  split_ifs with h1 h2
  · exact absurd h1 h
  · exact absurd h1 h
  · rfl
  · rfl

private theorem numZeroClustersGeTwo_of_not_exists_pos {d : ℕ} (hd : 0 < d)
    (v : ZMod d → Fin 2) (h : ¬ ∃ x : ZMod d, v x = 1) :
    numZeroClustersGeTwo d v = if 2 ≤ d then 1 else 0 := by
  classical
  dsimp only [numZeroClustersGeTwo]
  split_ifs with h1 h2
  · exact absurd h1 h
  · exact absurd h1 h
  · rfl
  · have hd1 : d = 1 := by omega
    subst hd1
    rfl

private theorem zeroClusterGeTwoLeftLimits_eq_empty_of_not_exists {d : ℕ} (hd : 0 < d)
    (v : ZMod d → Fin 2) (h : ¬ ∃ x : ZMod d, v x = 1) :
    zeroClusterGeTwoLeftLimits v = ∅ := by
  classical
  dsimp only [zeroClusterGeTwoLeftLimits]
  split_ifs
  rw [Finset.filter_eq_empty_iff]
  rintro a _ ⟨L, _, hL⟩
  exact h ⟨a - 1, hL.2.2.1⟩

/-- The number of cyclic zero clusters of length at least `2` does not increase along any
transition step. -/
theorem lemma3_numZeroClustersGeTwo_le {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j) {σ σ' : BMLState N m}
    (hpos : σ'.pos = movePos σ) (t : ℕ) :
    numZeroClustersGeTwo (latticeGcd N) (diagVec σ' (t + 1)) ≤
      numZeroClustersGeTwo (latticeGcd N) (diagVec σ t) := by
  by_cases hm : Nonempty (Fin m)
  · have h1 : ∃ x : ZMod (latticeGcd N), diagVec σ' (t + 1) x = 1 :=
      (exists_diagVec_eq_one_iff_nonempty σ' (t + 1)).mpr hm
    have h2 : ∃ x : ZMod (latticeGcd N), diagVec σ t x = 1 :=
      (exists_diagVec_eq_one_iff_nonempty σ t).mpr hm
    rw [numZeroClustersGeTwo_of_exists _ h1, numZeroClustersGeTwo_of_exists _ h2]
    exact Finset.card_le_card (lemma3_leftLimits_subset hN hpos t)
  · have hd_pos : 0 < latticeGcd N := latticeGcd_pos hn hN
    have h1 : ¬ ∃ x : ZMod (latticeGcd N), diagVec σ' (t + 1) x = 1 :=
      fun h ↦ hm ((exists_diagVec_eq_one_iff_nonempty σ' (t + 1)).mp h)
    have h2 : ¬ ∃ x : ZMod (latticeGcd N), diagVec σ t x = 1 :=
      fun h ↦ hm ((exists_diagVec_eq_one_iff_nonempty σ t).mp h)
    rw [numZeroClustersGeTwo_of_not_exists_pos hd_pos _ h1,
      numZeroClustersGeTwo_of_not_exists_pos hd_pos _ h2]

/-- When the number of cyclic zero clusters of length at least `2` is preserved across a step,
the set of left limits of such clusters is unchanged. -/
theorem lemma3_leftLimits_eq_of_num_eq {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j) {σ σ' : BMLState N m}
    (hpos : σ'.pos = movePos σ) (t : ℕ)
    (hcard : numZeroClustersGeTwo (latticeGcd N) (diagVec σ' (t + 1)) =
      numZeroClustersGeTwo (latticeGcd N) (diagVec σ t)) :
    zeroClusterGeTwoLeftLimits (diagVec σ' (t + 1)) =
      zeroClusterGeTwoLeftLimits (diagVec σ t) := by
  by_cases hm : Nonempty (Fin m)
  · have h1 : ∃ x : ZMod (latticeGcd N), diagVec σ' (t + 1) x = 1 :=
      (exists_diagVec_eq_one_iff_nonempty σ' (t + 1)).mpr hm
    have h2 : ∃ x : ZMod (latticeGcd N), diagVec σ t x = 1 :=
      (exists_diagVec_eq_one_iff_nonempty σ t).mpr hm
    rw [numZeroClustersGeTwo_of_exists _ h1, numZeroClustersGeTwo_of_exists _ h2] at hcard
    exact Finset.eq_of_subset_of_card_le (lemma3_leftLimits_subset hN hpos t) hcard.ge
  · have hd_pos : 0 < latticeGcd N := latticeGcd_pos hn hN
    have h1 : ¬ ∃ x : ZMod (latticeGcd N), diagVec σ' (t + 1) x = 1 :=
      fun h ↦ hm ((exists_diagVec_eq_one_iff_nonempty σ' (t + 1)).mp h)
    have h2 : ¬ ∃ x : ZMod (latticeGcd N), diagVec σ t x = 1 :=
      fun h ↦ hm ((exists_diagVec_eq_one_iff_nonempty σ t).mp h)
    rw [zeroClusterGeTwoLeftLimits_eq_empty_of_not_exists hd_pos _ h1,
      zeroClusterGeTwoLeftLimits_eq_empty_of_not_exists hd_pos _ h2]

/-! ### Pigeonhole bound and alternating free-movement criterion -/

private theorem exists_gap_le_two_of_leftLimits_empty {d : ℕ} (hd : 0 < d)
    (v : ZMod d → Fin 2) (hempty : zeroClusterGeTwoLeftLimits v = ∅)
    {x : ZMod d} (hx : v x = 1) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 ∧ v (x + (r : ZMod d)) = 1 := by
  classical
  have hex : ∃ r : ℕ, 1 ≤ r ∧ v (x + (r : ZMod d)) = 1 :=
    ⟨d, hd, by simpa [ZMod.natCast_self] using hx⟩
  let r := Nat.find hex
  have hr_spec : 1 ≤ r ∧ v (x + (r : ZMod d)) = 1 := Nat.find_spec hex
  have hr_le_d : r ≤ d := Nat.find_min' hex ⟨hd, by simpa [ZMod.natCast_self] using hx⟩
  refine ⟨r, hr_spec.1, ?_, hr_spec.2⟩
  by_contra hr_gt
  have hr3 : 3 ≤ r := by omega
  have hcluster : IsZeroCluster v (x + 1) (r - 1) := by
    refine ⟨by omega, by omega, by simpa using hx, ?_, ?_⟩
    · intro k hk
      have hk_spec := Nat.find_min hex (show k + 1 < r by omega)
      have hne1 : v (x + ((k + 1 : ℕ) : ZMod d)) ≠ 1 := fun h1 ↦ hk_spec ⟨by omega, h1⟩
      have heq0 : v (x + ((k + 1 : ℕ) : ZMod d)) = 0 := by
        ext
        have hlt : (v (x + ((k + 1 : ℕ) : ZMod d))).1 < 2 := (v _).isLt
        have hne_val : (v (x + ((k + 1 : ℕ) : ZMod d))).1 ≠ 1 :=
          fun h ↦ hne1 (Fin.ext h)
        omega
      have harg : (x + 1) + (k : ZMod d) = x + ((k + 1 : ℕ) : ZMod d) := by
        push_cast
        ring
      rwa [harg]
    · have harg : (x + 1) + ((r - 1 : ℕ) : ZMod d) = x + (r : ZMod d) := by
        have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_spec.1).symm
        conv_rhs => rw [hr_eq]
        push_cast
        ring
      rw [harg]
      exact hr_spec.2
  have hmem : x + 1 ∈ zeroClusterGeTwoLeftLimits v :=
    (mem_zeroClusterGeTwoLeftLimits v (x + 1)).mpr ⟨r - 1, by omega, hcluster⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty (x + 1) hmem

private theorem surjective_add_finTwo_of_leftLimits_empty {d : ℕ} (hd : 0 < d) [NeZero d]
    (v : ZMod d → Fin 2) (hempty : zeroClusterGeTwoLeftLimits v = ∅)
    {a₀ : ZMod d} (ha₀ : v a₀ = 1) :
    Function.Surjective (fun p : {x : ZMod d // v x = 1} × Fin 2 ↦
      p.1.1 + (p.2.1 : ZMod d)) := by
  classical
  intro y
  let q := (y - a₀).val
  have hq_eq : a₀ + (q : ZMod d) = y := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  let B : Finset ℕ := (Finset.range (q + 1)).filter (fun j : ℕ ↦ v (a₀ + (j : ZMod d)) = 1)
  have h0B : 0 ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ q), by simpa using ha₀⟩
  let j_max := B.max' ⟨0, h0B⟩
  have hj_mem : j_max ∈ B := Finset.max'_mem B ⟨0, h0B⟩
  have hj_le : j_max ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
  have hx_ones : v (a₀ + (j_max : ZMod d)) = 1 := (Finset.mem_filter.mp hj_mem).2
  obtain ⟨r, hr1, hr2, hxr⟩ := exists_gap_le_two_of_leftLimits_empty hd v hempty hx_ones
  have hdiff_lt : q - j_max < 2 := by
    by_contra hdiff_ge
    have hjr_le : j_max + r ≤ q := by omega
    have hjr_mem : j_max + r ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjr_le), ?_⟩
      have harg : a₀ + ((j_max + r : ℕ) : ZMod d) = (a₀ + (j_max : ZMod d)) + (r : ZMod d) := by
        push_cast
        ring
      rwa [harg]
    have hle_max : j_max + r ≤ j_max := Finset.le_max' B (j_max + r) hjr_mem
    omega
  refine ⟨(⟨a₀ + (j_max : ZMod d), hx_ones⟩, ⟨q - j_max, hdiff_lt⟩), ?_⟩
  have hsum : (j_max : ZMod d) + ((q - j_max : ℕ) : ZMod d) = (q : ZMod d) := by
    have hnat : j_max + (q - j_max) = q := Nat.add_sub_of_le hj_le
    conv_rhs => rw [← hnat]
    push_cast
    ring
  calc
    (a₀ + (j_max : ZMod d)) + ((q - j_max : ℕ) : ZMod d)
        = a₀ + ((j_max : ZMod d) + ((q - j_max : ℕ) : ZMod d)) := add_assoc _ _ _
    _ = a₀ + (q : ZMod d) := by rw [hsum]
    _ = y := hq_eq

/-- When `1 ≤ m` and `2 * m < latticeGcd N`, every state at any time `t` has at least one cyclic
zero cluster of length at least `2`. -/
theorem exists_zeroClusterGeTwo_of_two_mul_lt {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j) (hm1 : 1 ≤ m) (hmd : 2 * m < latticeGcd N)
    (σ : BMLState N m) (t : ℕ) :
    1 ≤ numZeroClustersGeTwo (latticeGcd N) (diagVec σ t) := by
  classical
  have hd_pos : 0 < latticeGcd N := latticeGcd_pos hn hN
  let _ : NeZero (latticeGcd N) := ⟨hd_pos.ne'⟩
  let s₀ : Fin m := ⟨0, hm1⟩
  have ha₀ : diagVec σ t (statePhi σ t s₀) = 1 :=
    (diagVec_eq_one_iff σ t (statePhi σ t s₀)).mpr ⟨s₀, rfl⟩
  have hex_one : ∃ x : ZMod (latticeGcd N), diagVec σ t x = 1 := ⟨statePhi σ t s₀, ha₀⟩
  rw [numZeroClustersGeTwo_of_exists _ hex_one]
  by_contra hlt
  have hempty : zeroClusterGeTwoLeftLimits (diagVec σ t) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have hsurj := surjective_add_finTwo_of_leftLimits_empty hd_pos (diagVec σ t) hempty ha₀
  have hcard_le := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fin, ZMod.card] at hcard_le
  have hsub : Finset.univ.filter (fun x : ZMod (latticeGcd N) ↦ diagVec σ t x = 1) ⊆
      Finset.univ.image (statePhi σ t) := by
    intro x hx
    obtain ⟨s, hs⟩ := (diagVec_eq_one_iff σ t x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩
  have hones_le : (Finset.univ.filter (fun x : ZMod (latticeGcd N) ↦ diagVec σ t x = 1)).card ≤ m :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  omega

/-- When `2 * m = latticeGcd N` and `diagVec σ t` contains no cyclic zero cluster of length at
least `2`, the phase map `statePhi σ t` is injective and occupied diagonals alternate with empty
diagonals (`diagVec σ t a = 1 → diagVec σ t (a + 1) = 0`). -/
theorem alternating_of_two_mul_eq_of_numZeroClustersGeTwo_eq_zero
    {n : ℕ} {N : Fin n → ℕ} {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j) (hmd : 2 * m = latticeGcd N)
    (σ : BMLState N m) (t : ℕ)
    (h0 : numZeroClustersGeTwo (latticeGcd N) (diagVec σ t) = 0) :
    Function.Injective (statePhi σ t) ∧
      ∀ a : ZMod (latticeGcd N), diagVec σ t a = 1 → diagVec σ t (a + 1) = 0 := by
  classical
  have hd_pos : 0 < latticeGcd N := latticeGcd_pos hn hN
  let _ : NeZero (latticeGcd N) := ⟨hd_pos.ne'⟩
  have hm1 : 1 ≤ m := by omega
  let s₀ : Fin m := ⟨0, hm1⟩
  have ha₀ : diagVec σ t (statePhi σ t s₀) = 1 :=
    (diagVec_eq_one_iff σ t (statePhi σ t s₀)).mpr ⟨s₀, rfl⟩
  have hex_one : ∃ x : ZMod (latticeGcd N), diagVec σ t x = 1 := ⟨statePhi σ t s₀, ha₀⟩
  rw [numZeroClustersGeTwo_of_exists _ hex_one] at h0
  have hempty : zeroClusterGeTwoLeftLimits (diagVec σ t) = ∅ := Finset.card_eq_zero.mp h0
  let f : {x : ZMod (latticeGcd N) // diagVec σ t x = 1} × Fin 2 → ZMod (latticeGcd N) :=
    fun p ↦ p.1.1 + (p.2.1 : ZMod (latticeGcd N))
  have hsurj : Function.Surjective f :=
    surjective_add_finTwo_of_leftLimits_empty hd_pos (diagVec σ t) hempty ha₀
  have hcard_le := Fintype.card_le_of_surjective f hsurj
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fin, ZMod.card] at hcard_le
  have himg_eq : Finset.univ.image (statePhi σ t) =
      Finset.univ.filter (fun x : ZMod (latticeGcd N) ↦ diagVec σ t x = 1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      diagVec_eq_one_iff]
  have himg_card : (Finset.univ.image (statePhi σ t)).card = m := by
    have hle : (Finset.univ.image (statePhi σ t)).card ≤ m :=
      Finset.card_image_le.trans (by simp)
    rw [himg_eq] at hle
    rw [himg_eq]
    omega
  have hinj_phi : Function.Injective (statePhi σ t) := by
    rw [← Set.injOn_univ, ← Finset.coe_univ, ← Finset.card_image_iff]
    simpa [Fintype.card_fin] using himg_card
  have hcard_eq : Fintype.card ({x : ZMod (latticeGcd N) // diagVec σ t x = 1} × Fin 2) =
      Fintype.card (ZMod (latticeGcd N)) := by
    rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fin, ZMod.card, ← himg_eq, himg_card]
    omega
  have hinj_f : Function.Injective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩ |>.1
  refine ⟨hinj_phi, fun a ha ↦ ?_⟩
  by_contra ha1_ne
  have ha1 : diagVec σ t (a + 1) = 1 := (diagVec_ne_zero_iff σ t (a + 1)).mp ha1_ne
  have hfeq : f (⟨a, ha⟩, (1 : Fin 2)) = f (⟨a + 1, ha1⟩, (0 : Fin 2)) := by
    simp [f]
  have hpair := hinj_f hfeq
  have h2 : (1 : Fin 2) = (0 : Fin 2) := congrArg Prod.snd hpair
  exact absurd h2 (by decide)

/-- If `2 * m ≤ latticeGcd N` and the initial state `σ` has `numZeroClustersGeTwo = 0` at `t = 0`,
then `σ` is a state of free movement for any direction-change probability `q ∈ [0, 1]`. -/
theorem isFreeMovement_of_numZeroClustersGeTwo_eq_zero
    {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j) (hm : 2 * m ≤ latticeGcd N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : BMLState N m)
    (h0 : numZeroClustersGeTwo (latticeGcd N) (diagVec σ 0) = 0) :
    IsFreeMovement N m q hq0 hq1 σ := by
  rw [isFreeMovement_iff_forall_reaches]
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · intro σ' _ s
    exact Fin.elim0 s
  · have hmd : 2 * m = latticeGcd N := by
      by_contra hne
      have hlt : 2 * m < latticeGcd N := lt_of_le_of_ne hm hne
      have hge1 := exists_zeroClusterGeTwo_of_two_mul_lt hn hN hm1 hlt σ 0
      omega
    let κ := bmlKernel N m q hq0 hq1
    have h_inv : ∀ (t : ℕ) (σ' : BMLState N m), 0 < (κ ^ t) σ {σ'} →
        numZeroClustersGeTwo (latticeGcd N) (diagVec σ' t) = 0 := by
      intro t
      induction t with
      | zero =>
          intro σ' hpos
          by_cases hσ' : σ' = σ
          · subst hσ'
            exact h0
          · rw [pow_zero, ProbabilityTheory.Kernel.one_def, ProbabilityTheory.Kernel.id_apply,
              MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _),
              Set.indicator_of_notMem
                (fun (h : σ ∈ ({σ'} : Set (BMLState N m))) ↦ hσ' h.symm)] at hpos
            exact False.elim (lt_irrefl 0 hpos)
      | succ t ih =>
          intro σ' hpos
          rw [ProbabilityTheory.Kernel.pow_add_apply_singleton, pow_one] at hpos
          have hex : ∃ σ₁ : BMLState N m, 0 < (κ ^ t) σ {σ₁} ∧ 0 < κ σ₁ {σ'} := by
            by_contra hnone
            have hzero : ∀ σ₁ : BMLState N m, (κ ^ t) σ {σ₁} * κ σ₁ {σ'} = 0 := by
              intro σ₁
              rcases eq_zero_or_pos ((κ ^ t) σ {σ₁}) with h1 | h1
              · simp [h1]
              · have h2 : κ σ₁ {σ'} = 0 :=
                  le_antisymm (not_lt.mp fun hgt ↦ hnone ⟨σ₁, h1, hgt⟩) bot_le
                simp [h2]
            simp only [hzero, tsum_zero, lt_self_iff_false] at hpos
          obtain ⟨σ₁, hσ₁_t, hσ₁_step⟩ := hex
          rw [bmlKernel_apply_singleton] at hσ₁_step
          have hpos_eq : σ'.pos = movePos σ₁ := pos_of_bmlStepPMF_pos hσ₁_step
          have hle := lemma3_numZeroClustersGeTwo_le hn hN hpos_eq t
          rw [ih σ₁ hσ₁_t] at hle
          exact Nat.eq_zero_of_le_zero hle
    intro σ' hreach s
    obtain ⟨t, ht⟩ := (ProbabilityTheory.Kernel.reaches_def σ σ').mp hreach
    obtain ⟨hinj, halt⟩ := alternating_of_two_mul_eq_of_numZeroClustersGeTwo_eq_zero
      hn hN hmd σ' t (h_inv t σ' ht)
    have ha : diagVec σ' t (statePhi σ' t s) = 1 :=
      (diagVec_eq_one_iff σ' t (statePhi σ' t s)).mpr ⟨s, rfl⟩
    obtain ⟨s₀, hs₀, hmoves⟩ :=
      exists_moves_of_diagVec_succ_eq_zero hN σ' t (statePhi σ' t s) ha (halt _ ha)
    rwa [← hinj hs₀]

private theorem isZeroCluster_shift_iff {d : ℕ} (v : ZMod d → Fin 2) (c a : ZMod d) (L : ℕ) :
    IsZeroCluster (fun x ↦ v (x - c)) a L ↔ IsZeroCluster v (a - c) L := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have h1 : (a - 1) - c = (a - c) - 1 := by ring
  have h2 : ∀ k : ℕ, (a + (k : ZMod d)) - c = (a - c) + (k : ZMod d) := fun k ↦ by ring
  simp only [h1, h2]

private theorem numZeroClustersGeTwo_shift {d : ℕ} (v : ZMod d → Fin 2) (c : ZMod d) :
    numZeroClustersGeTwo d (fun x ↦ v (x - c)) = numZeroClustersGeTwo d v := by
  have hex : (∃ x : ZMod d, v (x - c) = 1) ↔ (∃ x : ZMod d, v x = 1) :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x - c, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x + c, by simpa using hx⟩⟩
  by_cases h : ∃ x : ZMod d, v x = 1
  · rw [numZeroClustersGeTwo_of_exists _ (hex.mpr h), numZeroClustersGeTwo_of_exists _ h]
    refine Finset.card_bij (fun a _ ↦ a - c) ?_ ?_ ?_
    · intro a ha
      rw [mem_zeroClusterGeTwoLeftLimits] at ha ⊢
      obtain ⟨L, hL, hc⟩ := ha
      exact ⟨L, hL, (isZeroCluster_shift_iff v c a L).mp hc⟩
    · intro a₁ _ a₂ _ heq
      exact sub_left_inj.mp heq
    · intro b hb
      rw [mem_zeroClusterGeTwoLeftLimits] at hb
      obtain ⟨L, hL, hc⟩ := hb
      refine ⟨b + c, (mem_zeroClusterGeTwoLeftLimits _ _).mpr ⟨L, hL, ?_⟩, add_sub_cancel_right b c⟩
      rw [isZeroCluster_shift_iff, add_sub_cancel_right]
      exact hc
  · rw [numZeroClustersGeTwo_of_not_exists _ (fun h' ↦ h (hex.mp h')),
      numZeroClustersGeTwo_of_not_exists _ h]

/-- If `2 * m ≤ latticeGcd N` and `numZeroClustersGeTwo (latticeGcd N) (diagVec σ t) = 0` holds
at any time `t : ℕ`, then `σ` is a state of free movement for any direction-change probability
`q ∈ [0, 1]`. -/
theorem isFreeMovement_of_no_zeroClusterGeTwo_at
    {n : ℕ} {N : Fin n → ℕ} [∀ j, NeZero (N j)] {m : ℕ}
    (hn : 0 < n) (hN : ∀ j : Fin n, 0 < N j) (hm : 2 * m ≤ latticeGcd N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : BMLState N m) (t : ℕ)
    (ht : numZeroClustersGeTwo (latticeGcd N) (diagVec σ t) = 0) :
    IsFreeMovement N m q hq0 hq1 σ := by
  have hshift : diagVec σ t = fun x ↦ diagVec σ 0 (x - (-(t : ZMod (latticeGcd N)))) := by
    ext x
    classical
    simp only [diagVec, statePhi, Nat.cast_zero, sub_zero, sub_neg_eq_add, sub_eq_iff_eq_add]
  have h0 : numZeroClustersGeTwo (latticeGcd N) (diagVec σ 0) = 0 := by
    rw [hshift, numZeroClustersGeTwo_shift] at ht
    exact ht
  exact isFreeMovement_of_numZeroClustersGeTwo_eq_zero hn hN hm hq0 hq1 σ h0

end Papers.arxiv_2310_02291

end
