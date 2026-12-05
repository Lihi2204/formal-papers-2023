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

public import Papers.arxiv_2310_02291.Diagonals

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to the Literal Wording of Lemma 4

This module constructs two explicit counterexamples on genuine `BMLState` configurations satisfying
all standing assumptions of `KTYA_01.tex`, refuting the literal wording of Lemma 4 in Section 4.

## Main declarations

* `threeByThreeCounterState`: deterministic ($q = 0$) $2$-particle configuration on the
  $3 \times 3$ torus with particles at $(0, 0)$ and $(0, 1)$ both moving in direction $1$.
* `lemma4_literal_lt_two_counterexample`: refutes the literal phrase "does not contain clusters
  of length less than 2" in Lemma 4 (a polarity slip for clusters of zeros of length at least $2$),
  showing that `threeByThreeCounterState` satisfies all standing assumptions, never enters free
  movement, and has a cyclic zero cluster of length $1 < 2$ at every time $t \in \mathbb{N}$.
* `fiveByFiveToroidalN`, `not_isFreeMovement_fiveByFive`: proves that on the $5 \times 5$ torus
  with $m = 3 < 25$ particles and direction-change probability $q = 1/2$, no configuration is a
  state of free movement.
* `lemma4_all_realizations_counterexample`: constructs an explicit positive-probability trajectory
  on the $5 \times 5$ torus with $m = 3$ and $q = 1/2$ that never enters free movement and retains
  a cyclic zero cluster of length $2 \ge 2$ at every time $t \in \mathbb{N}$, refuting the
  universal "for any realization of the stochastic process" quantifier in Lemma 4 (the intended
  statement holds almost surely rather than for every positive-probability trajectory).

## Source correspondence

* Section 4 (`KTYA_01.tex`), Lemma 4: literally claims that if the system never enters free
  movement, then for any realization of the stochastic process there exists $t_0$ such that for
  all $t \ge t_0$, $X(t)$ contains no clusters of length less than $2$.

## Formalization Notes

1. **Polarity slip ("length less than 2")**: In `KTYA_01.tex` (Section 4, Lemma 4), "clusters of
   length less than 2" is a polarity slip for "clusters of zeros of length not less than 2"
   ($\ge 2$), as shown by `lemma4_literal_lt_two_counterexample` on `threeByThreeCounterState`.
2. **Universal quantifier over realizations**: Even with cluster length $\ge 2$, Lemma 4 holds
   almost surely rather than for every positive-probability trajectory, as shown by
   `not_isFreeMovement_fiveByFive` and `lemma4_all_realizations_counterexample` on the
   $5 \times 5$ torus with $m = 3$ and $q = 1/2$.
-/

public section

open ProbabilityTheory

namespace Papers.arxiv_2310_02291

/-- Coordinatewise `NeZero` instance for `2`-dimensional torus side lengths `![a, b]`. -/
scoped instance instNeZeroVecTwo {a b : ℕ} [NeZero a] [NeZero b] :
    ∀ j : Fin 2, NeZero ((![a, b] : Fin 2 → ℕ) j)
  | ⟨0, _⟩ => inferInstanceAs (NeZero a)
  | ⟨1, _⟩ => inferInstanceAs (NeZero b)

/-! ### Two-dimensional torus and priority-step helpers -/

private theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ s : Fin 2, P s
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ s : Fin 3, P s
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private theorem moves_of_dir_zero_of_vacant {N : Fin 2 → ℕ} {m : ℕ}
    (σ : BMLState N m) {s : Fin m} (hs : σ.dir s = 0)
    (hvac : σ.pos s + unitStep N 0 ∉ Set.range σ.pos) :
    Moves σ s := by
  by_contra hnot
  obtain ⟨s', hs' | ⟨hlt, _, _⟩⟩ := exists_blocking_particle_of_not_moves σ hnot
  · rw [hs] at hs'
    exact hvac ⟨s', hs'⟩
  · rw [hs] at hlt
    exact Nat.not_lt_zero _ hlt

private theorem moves_of_dir_one_of_vacant {N : Fin 2 → ℕ} {m : ℕ}
    (σ : BMLState N m) {s : Fin m} (hs : σ.dir s = 1)
    (hvac : σ.pos s + unitStep N 1 ∉ Set.range σ.pos)
    (hprio : ∀ s' : Fin m, σ.dir s' = 0 →
      σ.pos s' + unitStep N 0 ≠ σ.pos s + unitStep N 1) :
    Moves σ s := by
  by_contra hnot
  obtain ⟨s', hs' | ⟨hlt, _, hsum⟩⟩ := exists_blocking_particle_of_not_moves σ hnot
  · rw [hs] at hs'
    exact hvac ⟨s', hs'⟩
  · rw [hs] at hlt hsum
    have hs'0 : σ.dir s' = 0 := Fin.ext (by omega)
    rw [hs'0] at hsum
    exact hprio s' hs'0 hsum

private theorem not_moves_dir_zero_fin3 {N : Fin 2 → ℕ} (p : Fin 3 ↪ Torus N)
    (d : Fin 3 → Fin 2) {s : Fin 3} (hs : d s = 0)
    (hocc : p s + unitStep N 0 ∈ Set.range p) : ¬ Moves ⟨p, d⟩ s := by
  have hd : d = Function.update d s 0 := (Function.update_eq_self_iff.mpr hs.symm).symm
  rw [hd]
  induction s using fin3_cases <;> exact fun hmov => hmov hocc

private theorem not_moves_dir_one_fin2 {N : Fin 2 → ℕ} (σ : BMLState N 2)
    (hdir : ∀ s : Fin 2, σ.dir s = 1) {s s' : Fin 2}
    (hocc : σ.pos s' = σ.pos s + unitStep N 1) : ¬ Moves σ s := by
  have hd : σ.dir = fun _ => 1 := funext hdir
  have hσ : σ = ⟨σ.pos, fun _ => 1⟩ := BMLState.ext rfl hd
  rw [hσ]
  rw [hσ] at hocc
  have hsub : subStep N (fun _ => (1 : Fin 2)) 0 σ.pos = σ.pos := by
    classical
    ext x j
    rw [subStep_apply]
    have hcond : ¬ ((1 : Fin 2) = 0 ∧ σ.pos x + unitStep N 0 ∉ Set.range σ.pos) :=
      fun h => absurd h.1 (by decide)
    exact congrFun (ite_eq_right hcond) j
  have hocc' : subStep N (fun _ => (1 : Fin 2)) 0 σ.pos s' =
      subStep N (fun _ => (1 : Fin 2)) 0 σ.pos s + unitStep N 1 := by
    simpa [hsub] using hocc
  induction s using fin2_cases <;> exact fun hmov => hmov ⟨s', hocc'⟩

/-! ### Counterexample 1: Literal "clusters of length less than 2" phrasing -/

/-- Deterministic $2$-particle configuration on the $3 \times 3$ torus with particle `0` at
`(0, 0)` of direction `1` and particle `1` at `(0, 1)` of direction `1`. -/
@[expose] def threeByThreeCounterState : BMLState ![3, 3] 2 where
  pos :=
    ⟨![0, unitStep ![3, 3] 1], by
      intro s₁ s₂ h
      induction s₁ using fin2_cases <;> induction s₂ using fin2_cases
      · rfl
      · have h1 := congrFun h 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
          unitStep_apply_self] at h1
        have h01 : (0 : ZMod 3) = 1 := h1
        exact absurd h01 (by decide)
      · have h1 := congrFun h 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, unitStep_apply_self,
          Pi.zero_apply] at h1
        have h10 : (1 : ZMod 3) = 0 := h1
        exact absurd h10 (by decide)
      · rfl⟩
  dir := fun _ => 1

@[simp]
theorem threeByThreeCounterState_pos_zero :
    threeByThreeCounterState.pos 0 = 0 := rfl

@[simp]
theorem threeByThreeCounterState_pos_one :
    threeByThreeCounterState.pos 1 = unitStep ![3, 3] 1 := rfl

@[simp]
theorem threeByThreeCounterState_dir (s : Fin 2) :
    threeByThreeCounterState.dir s = 1 := rfl

private theorem latticeGcd_threeByThree : latticeGcd ![3, 3] = 3 := by
  rw [latticeGcd_def]
  decide

private theorem three_cast_threeByThree :
    ((3 : ℕ) : ZMod (latticeGcd ![3, 3])) = 0 :=
  (ZMod.natCast_eq_zero_iff 3 (latticeGcd ![3, 3])).mpr (latticeGcd_dvd ![3, 3] 0)

private theorem threeByThree_gcd_ne_zero {a : ℕ} (ha0 : 0 < a) (ha3 : a < 3) :
    ((a : ℕ) : ZMod (latticeGcd ![3, 3])) ≠ 0 := by
  intro h
  have hdvd : latticeGcd ![3, 3] ∣ a := (ZMod.natCast_eq_zero_iff a (latticeGcd ![3, 3])).mp h
  have hle : latticeGcd ![3, 3] ≤ a := Nat.le_of_dvd ha0 hdvd
  have hd3 : latticeGcd ![3, 3] = 3 := latticeGcd_threeByThree
  omega

private theorem threeByThree_det_dir (t : ℕ) (s : Fin 2) :
    (bmlDetStep^[t] threeByThreeCounterState).dir s = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply', bmlDetStep_dir]
      exact ih

private theorem threeByThree_step_even (k : ℕ)
    (h0 : (bmlDetStep^[2 * k] threeByThreeCounterState).pos 0 =
      k • unitStep ![3, 3] 1)
    (h1 : (bmlDetStep^[2 * k] threeByThreeCounterState).pos 1 =
      (k + 1) • unitStep ![3, 3] 1) :
    ¬ Moves (bmlDetStep^[2 * k] threeByThreeCounterState) 0 ∧
      (bmlDetStep^[2 * k + 1] threeByThreeCounterState).pos 0 =
        k • unitStep ![3, 3] 1 ∧
      (bmlDetStep^[2 * k + 1] threeByThreeCounterState).pos 1 =
        (k + 2) • unitStep ![3, 3] 1 := by
  set σ := bmlDetStep^[2 * k] threeByThreeCounterState
  have hdir : ∀ s : Fin 2, σ.dir s = 1 := threeByThree_det_dir (2 * k)
  have hnot0 : ¬ Moves σ 0 :=
    not_moves_dir_one_fin2 σ hdir (s := 0) (s' := 1) (by rw [h0, h1, succ_nsmul])
  have hmov1 : Moves σ 1 := by
    refine moves_of_dir_one_of_vacant σ (hdir 1) ?_
      (fun s' hs' => absurd ((hdir s').symm.trans hs') (by decide))
    rintro ⟨s, hs⟩
    have hs1 := congrFun hs 1
    induction s using fin2_cases
    · rw [h0, h1] at hs1
      simp_rw [Pi.add_apply, Pi.smul_apply, unitStep_apply_self, nsmul_eq_mul, mul_one] at hs1
      have hs1' : (k : ZMod 3) = ((k + 1 : ℕ) : ZMod 3) + 1 := hs1
      push_cast at hs1'
      have h20 : (2 : ZMod 3) = 0 := by linear_combination -hs1'
      exact absurd h20 (by decide)
    · rw [h1] at hs1
      simp_rw [Pi.add_apply, Pi.smul_apply, unitStep_apply_self, nsmul_eq_mul, mul_one] at hs1
      have hs1' : ((k + 1 : ℕ) : ZMod 3) = ((k + 1 : ℕ) : ZMod 3) + 1 := hs1
      have h10 : (1 : ZMod 3) = 0 := by linear_combination -hs1'
      exact absurd h10 (by decide)
  refine ⟨hnot0, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', bmlDetStep_pos, movePos_apply_of_not_moves σ hnot0, h0]
  · rw [Function.iterate_succ_apply', bmlDetStep_pos, movePos_apply_of_moves σ hmov1, h1,
      hdir 1, ← succ_nsmul]

private theorem threeByThree_step_odd (k : ℕ)
    (h0 : (bmlDetStep^[2 * k + 1] threeByThreeCounterState).pos 0 =
      k • unitStep ![3, 3] 1)
    (h1 : (bmlDetStep^[2 * k + 1] threeByThreeCounterState).pos 1 =
      (k + 2) • unitStep ![3, 3] 1) :
    ¬ Moves (bmlDetStep^[2 * k + 1] threeByThreeCounterState) 1 ∧
      (bmlDetStep^[2 * (k + 1)] threeByThreeCounterState).pos 0 =
        (k + 1) • unitStep ![3, 3] 1 ∧
      (bmlDetStep^[2 * (k + 1)] threeByThreeCounterState).pos 1 =
        ((k + 1) + 1) • unitStep ![3, 3] 1 := by
  set σ := bmlDetStep^[2 * k + 1] threeByThreeCounterState
  have hdir : ∀ s : Fin 2, σ.dir s = 1 := threeByThree_det_dir (2 * k + 1)
  have hmov0 : Moves σ 0 := by
    refine moves_of_dir_one_of_vacant σ (hdir 0) ?_
      (fun s' hs' => absurd ((hdir s').symm.trans hs') (by decide))
    rintro ⟨s, hs⟩
    have hs1 := congrFun hs 1
    induction s using fin2_cases
    · rw [h0] at hs1
      simp_rw [Pi.add_apply, Pi.smul_apply, unitStep_apply_self, nsmul_eq_mul, mul_one] at hs1
      have hs1' : (k : ZMod 3) = (k : ZMod 3) + 1 := hs1
      have h10 : (1 : ZMod 3) = 0 := by linear_combination -hs1'
      exact absurd h10 (by decide)
    · rw [h0, h1] at hs1
      simp_rw [Pi.add_apply, Pi.smul_apply, unitStep_apply_self, nsmul_eq_mul, mul_one] at hs1
      have hs1' : ((k + 2 : ℕ) : ZMod 3) = (k : ZMod 3) + 1 := hs1
      push_cast at hs1'
      have h10 : (1 : ZMod 3) = 0 := by linear_combination hs1'
      exact absurd h10 (by decide)
  have hnot1 : ¬ Moves σ 1 := by
    refine not_moves_dir_one_fin2 σ hdir (s := 1) (s' := 0) ?_
    rw [h0, h1, ← succ_nsmul]
    ext j
    induction j using fin2_cases
    · rw [Pi.smul_apply, Pi.smul_apply, unitStep_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        smul_zero, smul_zero]
    · rw [Pi.smul_apply, Pi.smul_apply, unitStep_apply_self, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, mul_one]
      change (k : ZMod 3) = ((k + 2 + 1 : ℕ) : ZMod 3)
      have h3 : (3 : ZMod 3) = 0 := rfl
      push_cast
      linear_combination -h3
  have hsucc : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  refine ⟨hnot1, ?_, ?_⟩
  · rw [hsucc, Function.iterate_succ_apply', bmlDetStep_pos, movePos_apply_of_moves σ hmov0, h0,
      hdir 0, ← succ_nsmul]
  · rw [hsucc, Function.iterate_succ_apply', bmlDetStep_pos, movePos_apply_of_not_moves σ hnot1,
      h1]

private theorem threeByThree_orbit (k : ℕ) :
    ((bmlDetStep^[2 * k] threeByThreeCounterState).pos 0 =
      k • unitStep ![3, 3] 1 ∧
     (bmlDetStep^[2 * k] threeByThreeCounterState).pos 1 =
      (k + 1) • unitStep ![3, 3] 1 ∧
     ¬ Moves (bmlDetStep^[2 * k] threeByThreeCounterState) 0) ∧
    ((bmlDetStep^[2 * k + 1] threeByThreeCounterState).pos 0 =
      k • unitStep ![3, 3] 1 ∧
     (bmlDetStep^[2 * k + 1] threeByThreeCounterState).pos 1 =
      (k + 2) • unitStep ![3, 3] 1 ∧
     ¬ Moves (bmlDetStep^[2 * k + 1] threeByThreeCounterState) 1) := by
  induction k with
  | zero =>
      have h0 : (bmlDetStep^[0] threeByThreeCounterState).pos 0 =
          0 • unitStep ![3, 3] 1 := by
        simp
      have h1 : (bmlDetStep^[0] threeByThreeCounterState).pos 1 =
          (0 + 1) • unitStep ![3, 3] 1 := by
        simp
      obtain ⟨hnot0, h0', h1'⟩ := threeByThree_step_even 0 h0 h1
      obtain ⟨hnot1, _, _⟩ := threeByThree_step_odd 0 h0' h1'
      exact ⟨⟨h0, h1, hnot0⟩, ⟨h0', h1', hnot1⟩⟩
  | succ k ih =>
      obtain ⟨_, ⟨h0o, h1o, _⟩⟩ := ih
      obtain ⟨_, h0e, h1e⟩ := threeByThree_step_odd k h0o h1o
      obtain ⟨hnot0, h0o', h1o'⟩ := threeByThree_step_even (k + 1) h0e h1e
      obtain ⟨hnot1, _, _⟩ := threeByThree_step_odd (k + 1) h0o' h1o'
      exact ⟨⟨h0e, h1e, hnot0⟩, ⟨h0o', h1o', hnot1⟩⟩

private theorem threeByThree_statePhi_eq (s : Fin 2) (a : ℕ)
    {σ : BMLState ![3, 3] 2} (hpos : σ.pos s = a • unitStep ![3, 3] 1) (t : ℕ) :
    statePhi σ t s = (a : ZMod (latticeGcd ![3, 3])) - (t : ZMod (latticeGcd ![3, 3])) := by
  rw [statePhi_def, hpos, map_nsmul, diagonal_unitStep, nsmul_eq_mul, mul_one]

/-- Refutation of the literal "does not contain clusters of length less than 2" conclusion on
the deterministic $3 \times 3$ torus with $m = 2 < 9$ particles. -/
theorem lemma4_literal_lt_two_counterexample :
    0 < 2 ∧
      (∀ j : Fin 2, 0 < (![3, 3] : Fin 2 → ℕ) j) ∧
      2 < ∏ j : Fin 2, (![3, 3] : Fin 2 → ℕ) j ∧
      (∀ t : ℕ, ¬ IsFreeMovement ![3, 3] 2 0 le_rfl zero_le_one
        (bmlDetStep^[t] threeByThreeCounterState)) ∧
      (∀ t : ℕ, HasZeroClusterLtTwo (diagVec (bmlDetStep^[t] threeByThreeCounterState) t)) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro j
    induction j using fin2_cases <;> decide
  · decide
  · intro t hfree
    rw [isFreeMovement_zero_iff] at hfree
    have hmov := hfree 0
    rw [Function.iterate_zero_apply] at hmov
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul] at hmov
      exact (threeByThree_orbit k).1.2.2 (hmov 0)
    · exact (threeByThree_orbit k).2.2.2 (hmov 1)
  · intro t
    rw [hasZeroClusterLtTwo_def]
    let d := latticeGcd ![3, 3]
    let a : ZMod d := 2 + (t : ZMod d)
    have ha : a = 2 + (t : ZMod d) := rfl
    refine ⟨a, 1, by omega, ?_⟩
    rw [isZeroCluster_def]
    have hd3 : d = 3 := latticeGcd_threeByThree
    have h3 : (3 : ZMod d) = 0 := by simpa using three_cast_threeByThree
    refine ⟨le_rfl, by omega, ?_, ?_, ?_⟩
    · rw [diagVec_eq_one_iff]
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]
        refine ⟨1, ?_⟩
        rw [threeByThree_statePhi_eq 1 (k + 1) (threeByThree_orbit k).1.2.1 (2 * k), ha]
        push_cast
        linear_combination -(k : ZMod d) * h3
      · refine ⟨0, ?_⟩
        rw [threeByThree_statePhi_eq 0 k (threeByThree_orbit k).2.1 (2 * k + 1), ha]
        push_cast
        linear_combination -(k + 1 : ZMod d) * h3
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [Nat.cast_zero, add_zero, diagVec_eq_zero_iff]
      intro s hs
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul] at hs
        induction s using fin2_cases
        · rw [threeByThree_statePhi_eq 0 k (threeByThree_orbit k).1.1 (2 * k), ha] at hs
          have h2 : ((2 : ℕ) : ZMod d) = 0 := by
            push_cast at hs ⊢
            linear_combination -hs - (k : ZMod d) * h3
          exact threeByThree_gcd_ne_zero (by omega) (by omega) h2
        · rw [threeByThree_statePhi_eq 1 (k + 1) (threeByThree_orbit k).1.2.1 (2 * k), ha] at hs
          have h1 : ((1 : ℕ) : ZMod d) = 0 := by
            push_cast at hs ⊢
            linear_combination -hs - (k : ZMod d) * h3
          exact threeByThree_gcd_ne_zero (by omega) (by omega) h1
      · induction s using fin2_cases
        · rw [threeByThree_statePhi_eq 0 k (threeByThree_orbit k).2.1 (2 * k + 1), ha] at hs
          have h1 : ((1 : ℕ) : ZMod d) = 0 := by
            push_cast at hs ⊢
            linear_combination -hs - (k + 1 : ZMod d) * h3
          exact threeByThree_gcd_ne_zero (by omega) (by omega) h1
        · rw [threeByThree_statePhi_eq 1 (k + 2) (threeByThree_orbit k).2.2.1 (2 * k + 1), ha] at hs
          have h2 : ((2 : ℕ) : ZMod d) = 0 := by
            push_cast at hs ⊢
            linear_combination -hs - (k : ZMod d) * h3
          exact threeByThree_gcd_ne_zero (by omega) (by omega) h2
    · rw [Nat.cast_one, diagVec_eq_one_iff]
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]
        refine ⟨0, ?_⟩
        rw [threeByThree_statePhi_eq 0 k (threeByThree_orbit k).1.1 (2 * k), ha]
        push_cast
        linear_combination -(k + 1 : ZMod d) * h3
      · refine ⟨1, ?_⟩
        rw [threeByThree_statePhi_eq 1 (k + 2) (threeByThree_orbit k).2.2.1 (2 * k + 1), ha]
        push_cast
        linear_combination -(k + 1 : ZMod d) * h3

/-! ### Counterexample 2: Universal quantifier over realizations on the 5 x 5 torus -/

/-- Side lengths `![5, 5]` of the $5 \times 5$ two-dimensional discrete torus. -/
abbrev fiveByFiveToroidalN : Fin 2 → ℕ := ![5, 5]

private def zmod5OfZero (a : ZMod ((![5, 5] : Fin 2 → ℕ) 0)) : ZMod 5 := a

private def zmod5OfOne (a : ZMod ((![5, 5] : Fin 2 → ℕ) 1)) : ZMod 5 := a

private def coord5 (x : Torus ![5, 5]) : Fin 2 → ZMod 5
  | ⟨0, _⟩ => zmod5OfZero (x 0)
  | ⟨1, _⟩ => zmod5OfOne (x 1)

private theorem torus5_eq_iff (x y : Torus ![5, 5]) :
    x = y ↔ coord5 x 0 = coord5 y 0 ∧ coord5 x 1 = coord5 y 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext j
    induction j using fin2_cases
    · exact h0
    · exact h1

private theorem coord5_add (x y : Torus ![5, 5]) (j : Fin 2) :
    coord5 (x + y) j = coord5 x j + coord5 y j := by
  induction j using fin2_cases <;> rfl

private theorem coord5_nsmul (k : ℕ) (x : Torus ![5, 5]) (j : Fin 2) :
    coord5 (k • x) j = (k : ZMod 5) * coord5 x j := by
  induction j using fin2_cases
  · exact nsmul_eq_mul k (zmod5OfZero (x 0))
  · exact nsmul_eq_mul k (zmod5OfOne (x 1))

private theorem coord5_unitStep_zero_zero :
    coord5 (unitStep ![5, 5] 0) 0 = 1 :=
  unitStep_apply_self ![5, 5] 0

private theorem coord5_unitStep_zero_one :
    coord5 (unitStep ![5, 5] 0) 1 = 0 :=
  unitStep_apply_ne ![5, 5] (by decide : (1 : Fin 2) ≠ 0)

private theorem coord5_unitStep_one_zero :
    coord5 (unitStep ![5, 5] 1) 0 = 0 :=
  unitStep_apply_ne ![5, 5] (by decide : (0 : Fin 2) ≠ 1)

private theorem coord5_unitStep_one_one :
    coord5 (unitStep ![5, 5] 1) 1 = 1 :=
  unitStep_apply_self ![5, 5] 1

private def GoodFreePos (p : Fin 3 ↪ Torus ![5, 5]) : Prop :=
  ∀ d : Fin 3 → Fin 2, ∀ s : Fin 3, Moves ⟨p, d⟩ s

private theorem goodFreePos_ne_add_zero {p : Fin 3 ↪ Torus ![5, 5]} (hp : GoodFreePos p)
    {a b : Fin 3} (_hab : a ≠ b) :
    p b ≠ p a + unitStep ![5, 5] 0 := by
  intro h
  exact not_moves_dir_zero_fin3 p (fun _ => 0) rfl ⟨b, h⟩ (hp (fun _ => 0) a)

private theorem goodFreePos_ne_cross {p : Fin 3 ↪ Torus ![5, 5]} (hp : GoodFreePos p)
    {a b : Fin 3} (hab : a ≠ b) :
    p a + unitStep ![5, 5] 0 ≠ p b + unitStep ![5, 5] 1 := by
  intro h
  let d : Fin 3 → Fin 2 := fun s => if s = a then 0 else 1
  have hda : d a = 0 := ite_eq_left_iff.mpr fun hne => absurd rfl hne
  have hdb : d b = 1 := ite_eq_right_iff.mpr fun heq => absurd heq.symm hab
  have hma : Moves ⟨p, d⟩ a := hp d a
  have hmb : Moves ⟨p, d⟩ b := hp d b
  have hpos_a : movePos ⟨p, d⟩ a = p a + unitStep ![5, 5] 0 := by
    have h1 := movePos_apply_of_moves ⟨p, d⟩ hma
    dsimp only at h1
    rw [hda] at h1
    exact h1
  have hpos_b : movePos ⟨p, d⟩ b = p b + unitStep ![5, 5] 1 := by
    have h1 := movePos_apply_of_moves ⟨p, d⟩ hmb
    dsimp only at h1
    rw [hdb] at h1
    exact h1
  have heq : movePos ⟨p, d⟩ a = movePos ⟨p, d⟩ b := hpos_a.trans (h.trans hpos_b.symm)
  exact hab ((movePos ⟨p, d⟩).injective heq)

private def ReachableMovedPos (σ : BMLState ![5, 5] 3) (p : Fin 3 ↪ Torus ![5, 5]) : Prop :=
  ∃ τ : BMLState ![5, 5] 3,
    (bmlKernel ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num)).Reaches σ τ ∧
      movePos τ = p

private theorem reaches_step_of_movePos {σ τ : BMLState ![5, 5] 3}
    (hreach : (bmlKernel ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num)).Reaches σ τ)
    (d : Fin 3 → Fin 2) :
    (bmlKernel ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num)).Reaches σ ⟨movePos τ, d⟩ := by
  let τ' : BMLState ![5, 5] 3 := ⟨movePos τ, d⟩
  have hpmf : 0 < bmlStepPMF ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num) τ τ' :=
    bmlStepPMF_pos_of_pos_of_lt_one ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) rfl
  have hker : 0 < bmlKernel ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num) τ {τ'} := by
    rw [bmlKernel_apply_singleton]
    exact hpmf
  have hstep : (bmlKernel ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num)).Reaches τ τ' :=
    (Kernel.reaches_def τ τ').mpr ⟨1, by simpa using hker⟩
  exact hreach.trans hstep

private theorem goodFreePos_of_reachable {σ : BMLState ![5, 5] 3}
    (hfree : IsFreeMovement ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num) σ)
    {p : Fin 3 ↪ Torus ![5, 5]} (hp : ReachableMovedPos σ p) :
    GoodFreePos p := by
  obtain ⟨τ, hreach, rfl⟩ := hp
  intro d s
  exact (isFreeMovement_iff_forall_reaches ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num) σ).mp
    hfree ⟨movePos τ, d⟩ (reaches_step_of_movePos hreach d) s

private noncomputable def shiftStepPos (p : Fin 3 ↪ Torus ![5, 5]) (d : Fin 3 → Fin 2) :
    Fin 3 ↪ Torus ![5, 5] :=
  movePos ⟨p, d⟩

private theorem reachableMovedPos_shiftStep {σ : BMLState ![5, 5] 3}
    {p : Fin 3 ↪ Torus ![5, 5]} (hp : ReachableMovedPos σ p) (d : Fin 3 → Fin 2) :
    ReachableMovedPos σ (shiftStepPos p d) := by
  obtain ⟨τ, hreach, rfl⟩ := hp
  exact ⟨⟨movePos τ, d⟩, reaches_step_of_movePos hreach d, rfl⟩

private theorem shiftSeq_spec {σ : BMLState ![5, 5] 3}
    (hfree : IsFreeMovement ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num) σ)
    (d : Fin 3 → Fin 2) (k : ℕ) :
    ReachableMovedPos σ ((fun p => shiftStepPos p d)^[k] (movePos σ)) ∧
      ∀ s : Fin 3, ((fun p => shiftStepPos p d)^[k] (movePos σ)) s =
        movePos σ s + k • unitStep ![5, 5] (d s) := by
  induction k with
  | zero =>
      refine ⟨⟨σ, Kernel.Reaches.refl σ, rfl⟩, fun s => ?_⟩
      simp
  | succ k ih =>
      obtain ⟨hreach_k, hpos_k⟩ := ih
      have hreach_succ :
          ReachableMovedPos σ ((fun p => shiftStepPos p d)^[k + 1] (movePos σ)) := by
        rw [Function.iterate_succ_apply']
        exact reachableMovedPos_shiftStep hreach_k d
      refine ⟨hreach_succ, fun s => ?_⟩
      rw [Function.iterate_succ_apply']
      have hmov : Moves ⟨(fun p => shiftStepPos p d)^[k] (movePos σ), d⟩ s :=
        goodFreePos_of_reachable hfree hreach_k d s
      change movePos ⟨(fun p => shiftStepPos p d)^[k] (movePos σ), d⟩ s = _
      rw [movePos_apply_of_moves _ hmov]
      dsimp only
      rw [hpos_k s, succ_nsmul, add_assoc]

private theorem diag_diff_restricted {σ : BMLState ![5, 5] 3}
    (hfree : IsFreeMovement ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num) σ)
    {a b : Fin 3} (hab : a ≠ b) :
    let Δ : ZMod 5 :=
      (coord5 (movePos σ b) 0 - coord5 (movePos σ a) 0) +
      (coord5 (movePos σ b) 1 - coord5 (movePos σ a) 1)
    Δ ≠ 0 ∧ Δ ≠ 1 ∧ Δ ≠ 4 := by
  intro Δ
  let d : Fin 3 → Fin 2 := fun s => if s = a then 0 else 1
  have hda : d a = 0 := ite_eq_left_iff.mpr fun hne => absurd rfl hne
  have hdb : d b = 1 := ite_eq_right_iff.mpr fun heq => absurd heq.symm hab
  let seq : ℕ → Fin 3 ↪ Torus ![5, 5] := fun k => (fun p => shiftStepPos p d)^[k] (movePos σ)
  have hgood : ∀ k : ℕ, GoodFreePos (seq k) :=
    fun k => goodFreePos_of_reachable hfree (shiftSeq_spec hfree d k).1
  have ha0 : ∀ k : ℕ, coord5 (seq k a) 0 = coord5 (movePos σ a) 0 + (k : ZMod 5) := by
    intro k
    rw [(shiftSeq_spec hfree d k).2 a, hda, coord5_add, coord5_nsmul, coord5_unitStep_zero_zero,
      mul_one]
  have ha1 : ∀ k : ℕ, coord5 (seq k a) 1 = coord5 (movePos σ a) 1 := by
    intro k
    rw [(shiftSeq_spec hfree d k).2 a, hda, coord5_add, coord5_nsmul, coord5_unitStep_zero_one,
      mul_zero, add_zero]
  have hb0 : ∀ k : ℕ, coord5 (seq k b) 0 = coord5 (movePos σ b) 0 := by
    intro k
    rw [(shiftSeq_spec hfree d k).2 b, hdb, coord5_add, coord5_nsmul, coord5_unitStep_one_zero,
      mul_zero, add_zero]
  have hb1 : ∀ k : ℕ, coord5 (seq k b) 1 = coord5 (movePos σ b) 1 + (k : ZMod 5) := by
    intro k
    rw [(shiftSeq_spec hfree d k).2 b, hdb, coord5_add, coord5_nsmul, coord5_unitStep_one_one,
      mul_one]
  set dx : ZMod 5 := coord5 (movePos σ b) 0 - coord5 (movePos σ a) 0
  set dy : ZMod 5 := coord5 (movePos σ b) 1 - coord5 (movePos σ a) 1
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    let k := (dx - 1).val
    have hk : (k : ZMod 5) = dx - 1 := ZMod.natCast_zmod_val (dx - 1)
    apply goodFreePos_ne_cross (hgood k) hab
    simp only [torus5_eq_iff, coord5_add, coord5_unitStep_zero_zero,
      coord5_unitStep_one_zero, coord5_unitStep_zero_one, coord5_unitStep_one_one,
      ha0 k, hb0 k, ha1 k, hb1 k, hk]
    refine ⟨?_, ?_⟩
    · dsimp only [dx]
      ring
    · have hdy : dy = -dx := eq_neg_of_add_eq_zero_right h0
      have hsub : coord5 (movePos σ b) 1 = coord5 (movePos σ a) 1 + dy :=
        (add_sub_cancel _ _).symm
      rw [hsub, hdy]
      ring
  · intro h1
    let k := (dx - 1).val
    have hk : (k : ZMod 5) = dx - 1 := ZMod.natCast_zmod_val (dx - 1)
    apply goodFreePos_ne_add_zero (hgood k) hab
    simp only [torus5_eq_iff, coord5_add, coord5_unitStep_zero_zero, coord5_unitStep_zero_one,
      ha0 k, hb0 k, ha1 k, hb1 k, hk]
    refine ⟨?_, ?_⟩
    · dsimp only [dx]
      ring
    · have hdy : dy = 1 - dx := eq_sub_of_add_eq' h1
      have hsub : coord5 (movePos σ b) 1 = coord5 (movePos σ a) 1 + dy :=
        (add_sub_cancel _ _).symm
      rw [hsub, hdy]
      ring
  · intro h4
    let k := (dx + 1).val
    have hk : (k : ZMod 5) = dx + 1 := ZMod.natCast_zmod_val (dx + 1)
    apply goodFreePos_ne_add_zero (hgood k) hab.symm
    simp only [torus5_eq_iff, coord5_add, coord5_unitStep_zero_zero, coord5_unitStep_zero_one,
      ha0 k, hb0 k, ha1 k, hb1 k, hk]
    refine ⟨?_, ?_⟩
    · dsimp only [dx]
      ring
    · have h5 : (4 : ZMod 5) + 1 = 0 := by decide
      have hsub : coord5 (movePos σ b) 1 = coord5 (movePos σ a) 1 + dy :=
        (add_sub_cancel _ _).symm
      rw [hsub]
      simp only [add_zero]
      calc
        coord5 (movePos σ a) 1 =
            coord5 (movePos σ a) 1 + (dx + dy + 1) - (dx + dy + 1) := by ring
        _ = coord5 (movePos σ a) 1 + (4 + 1) - (dx + dy + 1) := by rw [← h4]
        _ = coord5 (movePos σ a) 1 + 0 - (dx + dy + 1) := by rw [h5]
        _ = coord5 (movePos σ a) 1 + dy + (dx + 1) - 2 * (dx + dy + 1) := by ring
        _ = coord5 (movePos σ a) 1 + dy + (dx + 1) - 2 * (4 + 1) := by rw [← h4]
        _ = coord5 (movePos σ a) 1 + dy + (dx + 1) - 2 * 0 := by rw [h5]
        _ = coord5 (movePos σ a) 1 + dy + (dx + 1) := by ring

private theorem zmod5_pair_impossible :
    ∀ p : ZMod 5 × ZMod 5,
      ¬ ((p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.1 ≠ 4) ∧
         (p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.2 ≠ 4) ∧
         (p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ 1 ∧ p.1 + p.2 ≠ 4)) := by
  decide

/-- On the $5 \times 5$ torus with $m = 3$ particles and direction-change probability $q = 1/2$,
no configuration is a state of free movement. -/
theorem not_isFreeMovement_fiveByFive :
    ∀ σ : BMLState ![5, 5] 3,
      ¬ IsFreeMovement ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num) σ := by
  intro σ hfree
  have h01 := diag_diff_restricted hfree (by decide : (0 : Fin 3) ≠ 1)
  have h12 := diag_diff_restricted hfree (by decide : (1 : Fin 3) ≠ 2)
  have h02 := diag_diff_restricted hfree (by decide : (0 : Fin 3) ≠ 2)
  let u : ZMod 5 :=
    (coord5 (movePos σ 1) 0 - coord5 (movePos σ 0) 0) +
    (coord5 (movePos σ 1) 1 - coord5 (movePos σ 0) 1)
  let v : ZMod 5 :=
    (coord5 (movePos σ 2) 0 - coord5 (movePos σ 1) 0) +
    (coord5 (movePos σ 2) 1 - coord5 (movePos σ 1) 1)
  have huv : u + v =
      (coord5 (movePos σ 2) 0 - coord5 (movePos σ 0) 0) +
      (coord5 (movePos σ 2) 1 - coord5 (movePos σ 0) 1) := by
    dsimp only [u, v]
    ring
  rw [← huv] at h02
  exact zmod5_pair_impossible (u, v) ⟨h01, h12, h02⟩

private def torusPt5 (x y : ZMod 5) : Torus ![5, 5]
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

@[simp]
private theorem coord5_torusPt5_zero (x y : ZMod 5) :
    coord5 (torusPt5 x y) 0 = x := rfl

@[simp]
private theorem coord5_torusPt5_one (x y : ZMod 5) :
    coord5 (torusPt5 x y) 1 = y := rfl

private theorem torusPt5_eq_iff (x₁ y₁ x₂ y₂ : ZMod 5) :
    torusPt5 x₁ y₁ = torusPt5 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [torus5_eq_iff, coord5_torusPt5_zero, coord5_torusPt5_zero,
    coord5_torusPt5_one, coord5_torusPt5_one]

private theorem torusPt5_add_zero (x y : ZMod 5) :
    torusPt5 x y + unitStep ![5, 5] 0 = torusPt5 (x + 1) y := by
  rw [torus5_eq_iff, coord5_add, coord5_add, coord5_torusPt5_zero, coord5_torusPt5_one,
    coord5_unitStep_zero_zero, coord5_unitStep_zero_one, add_zero]
  exact ⟨rfl, rfl⟩

private theorem torusPt5_add_one (x y : ZMod 5) :
    torusPt5 x y + unitStep ![5, 5] 1 = torusPt5 x (y + 1) := by
  rw [torus5_eq_iff, coord5_add, coord5_add, coord5_torusPt5_zero, coord5_torusPt5_one,
    coord5_unitStep_one_zero, coord5_unitStep_one_one, add_zero]
  exact ⟨rfl, rfl⟩

private theorem torusPt5_natCast (a b : ℕ) :
    torusPt5 (a : ZMod 5) (b : ZMod 5) =
      a • unitStep ![5, 5] 0 + b • unitStep ![5, 5] 1 := by
  rw [torus5_eq_iff, coord5_add, coord5_add, coord5_nsmul, coord5_nsmul,
    coord5_nsmul, coord5_nsmul, coord5_unitStep_zero_zero, coord5_unitStep_zero_one,
    coord5_unitStep_one_zero, coord5_unitStep_one_one]
  simp

private def fiveByFiveEvenPosFun (k : ℕ) : Fin 3 → Torus ![5, 5]
  | ⟨0, _⟩ => torusPt5 k k
  | ⟨1, _⟩ => torusPt5 k (k + 1)
  | ⟨2, _⟩ => torusPt5 (k + 4) (k + 3)

private theorem fiveByFiveEvenPosFun_injective (k : ℕ) :
    Function.Injective (fiveByFiveEvenPosFun k) := by
  intro s₁ s₂ h
  induction s₁ using fin3_cases <;> induction s₂ using fin3_cases <;>
    simp only [fiveByFiveEvenPosFun, torusPt5_eq_iff] at h ⊢
  · exact absurd (by linear_combination h.2 : (0 : ZMod 5) = 1) (by decide)
  · exact absurd (by linear_combination h.1 : (0 : ZMod 5) = 4) (by decide)
  · exact absurd (by linear_combination h.2 : (1 : ZMod 5) = 0) (by decide)
  · exact absurd (by linear_combination h.1 : (0 : ZMod 5) = 4) (by decide)
  · exact absurd (by linear_combination h.1 : (4 : ZMod 5) = 0) (by decide)
  · exact absurd (by linear_combination h.1 : (4 : ZMod 5) = 0) (by decide)

private def fiveByFiveOddPosFun (k : ℕ) : Fin 3 → Torus ![5, 5]
  | ⟨0, _⟩ => torusPt5 (k + 1) k
  | ⟨1, _⟩ => torusPt5 k (k + 2)
  | ⟨2, _⟩ => torusPt5 k (k + 3)

private theorem fiveByFiveOddPosFun_injective (k : ℕ) :
    Function.Injective (fiveByFiveOddPosFun k) := by
  intro s₁ s₂ h
  induction s₁ using fin3_cases <;> induction s₂ using fin3_cases <;>
    simp only [fiveByFiveOddPosFun, torusPt5_eq_iff] at h ⊢
  · exact absurd (by linear_combination h.1 : (1 : ZMod 5) = 0) (by decide)
  · exact absurd (by linear_combination h.1 : (1 : ZMod 5) = 0) (by decide)
  · exact absurd (by linear_combination h.1 : (0 : ZMod 5) = 1) (by decide)
  · exact absurd (by linear_combination h.2 : (2 : ZMod 5) = 3) (by decide)
  · exact absurd (by linear_combination h.1 : (0 : ZMod 5) = 1) (by decide)
  · exact absurd (by linear_combination h.2 : (3 : ZMod 5) = 2) (by decide)

private def fiveByFiveEvenState (k : ℕ) : BMLState ![5, 5] 3 where
  pos := ⟨fiveByFiveEvenPosFun k, fiveByFiveEvenPosFun_injective k⟩
  dir := ![0, 1, 0]

private def fiveByFiveOddState (k : ℕ) : BMLState ![5, 5] 3 where
  pos := ⟨fiveByFiveOddPosFun k, fiveByFiveOddPosFun_injective k⟩
  dir := ![1, 0, 1]

@[simp]
private theorem fiveByFiveEvenState_pos (k : ℕ) (s : Fin 3) :
    (fiveByFiveEvenState k).pos s = fiveByFiveEvenPosFun k s := rfl

@[simp]
private theorem fiveByFiveOddState_pos (k : ℕ) (s : Fin 3) :
    (fiveByFiveOddState k).pos s = fiveByFiveOddPosFun k s := rfl

@[simp]
private theorem fiveByFiveEvenState_dir (k : ℕ) :
    (fiveByFiveEvenState k).dir = ![0, 1, 0] := rfl

@[simp]
private theorem fiveByFiveOddState_dir (k : ℕ) :
    (fiveByFiveOddState k).dir = ![1, 0, 1] := rfl

private def fiveByFiveRealization (t : ℕ) : BMLState ![5, 5] 3 :=
  if t % 2 = 0 then fiveByFiveEvenState (t / 2) else fiveByFiveOddState (t / 2)

private theorem fiveByFiveEvenState_movePos (k : ℕ) :
    (fiveByFiveOddState k).pos = movePos (fiveByFiveEvenState k) := by
  set σ := fiveByFiveEvenState k
  have hm0 : Moves σ 0 := by
    refine moves_of_dir_zero_of_vacant σ rfl ?_
    rintro ⟨s, hs⟩
    induction s using fin3_cases <;>
      simp only [σ, fiveByFiveEvenState_pos, fiveByFiveEvenPosFun,
        torusPt5_add_zero, torusPt5_eq_iff] at hs
    · exact absurd (by linear_combination hs.1 : (0 : ZMod 5) = 1) (by decide)
    · exact absurd (by linear_combination hs.1 : (0 : ZMod 5) = 1) (by decide)
    · exact absurd (by linear_combination hs.1 : (4 : ZMod 5) = 1) (by decide)
  have hm2 : Moves σ 2 := by
    refine moves_of_dir_zero_of_vacant σ rfl ?_
    rintro ⟨s, hs⟩
    induction s using fin3_cases <;>
      simp only [σ, fiveByFiveEvenState_pos, fiveByFiveEvenPosFun,
        torusPt5_add_zero, torusPt5_eq_iff] at hs
    · exact absurd (by linear_combination hs.2 : (0 : ZMod 5) = 3) (by decide)
    · exact absurd (by linear_combination hs.2 : (1 : ZMod 5) = 3) (by decide)
    · exact absurd (by linear_combination hs.1 : (0 : ZMod 5) = 1) (by decide)
  have hm1 : Moves σ 1 := by
    refine moves_of_dir_one_of_vacant σ rfl ?_ ?_
    · rintro ⟨s, hs⟩
      induction s using fin3_cases <;>
        simp only [σ, fiveByFiveEvenState_pos, fiveByFiveEvenPosFun,
          torusPt5_add_one, torusPt5_eq_iff] at hs
      · exact absurd (by linear_combination hs.2 : (0 : ZMod 5) = 2) (by decide)
      · exact absurd (by linear_combination hs.2 : (1 : ZMod 5) = 2) (by decide)
      · exact absurd (by linear_combination hs.1 : (4 : ZMod 5) = 0) (by decide)
    · intro s' hs' h
      induction s' using fin3_cases
      · simp only [σ, fiveByFiveEvenState_pos, fiveByFiveEvenPosFun,
          torusPt5_add_zero, torusPt5_add_one, torusPt5_eq_iff] at h
        exact absurd (by linear_combination h.1 : (1 : ZMod 5) = 0) (by decide)
      · simp [σ] at hs'
      · simp only [σ, fiveByFiveEvenState_pos, fiveByFiveEvenPosFun,
          torusPt5_add_zero, torusPt5_add_one, torusPt5_eq_iff] at h
        exact absurd (by linear_combination h.2 : (3 : ZMod 5) = 2) (by decide)
  apply Function.Embedding.ext
  intro s
  induction s using fin3_cases
  · change fiveByFiveOddPosFun k 0 = movePos σ 0
    rw [movePos_apply_of_moves σ hm0]
    exact (torusPt5_add_zero k k).symm
  · change fiveByFiveOddPosFun k 1 = movePos σ 1
    rw [movePos_apply_of_moves σ hm1]
    have hdir1 : σ.dir 1 = 1 := rfl
    rw [hdir1]
    dsimp only [σ, fiveByFiveOddPosFun, fiveByFiveEvenState_pos, fiveByFiveEvenPosFun]
    rw [torusPt5_add_one, torusPt5_eq_iff]
    constructor <;> ring
  · change fiveByFiveOddPosFun k 2 = movePos σ 2
    rw [movePos_apply_of_moves σ hm2]
    have hdir2 : σ.dir 2 = 0 := rfl
    rw [hdir2]
    dsimp only [σ, fiveByFiveOddPosFun, fiveByFiveEvenState_pos, fiveByFiveEvenPosFun]
    rw [torusPt5_add_zero]
    have h41 : ((k : ZMod 5) + 4) + 1 = k := by
      have h5 : (4 : ZMod 5) + 1 = 0 := by decide
      rw [add_assoc, h5, add_zero]
    rw [h41]

private theorem fiveByFiveOddState_movePos (k : ℕ) :
    (fiveByFiveEvenState (k + 1)).pos = movePos (fiveByFiveOddState k) := by
  set σ := fiveByFiveOddState k
  have hm1 : Moves σ 1 := by
    refine moves_of_dir_zero_of_vacant σ rfl ?_
    rintro ⟨s, hs⟩
    induction s using fin3_cases <;>
      simp only [σ, fiveByFiveOddState_pos, fiveByFiveOddPosFun,
        torusPt5_add_zero, torusPt5_eq_iff] at hs
    · exact absurd (by linear_combination hs.2 : (0 : ZMod 5) = 2) (by decide)
    · exact absurd (by linear_combination hs.1 : (0 : ZMod 5) = 1) (by decide)
    · exact absurd (by linear_combination hs.1 : (0 : ZMod 5) = 1) (by decide)
  have hm0 : Moves σ 0 := by
    refine moves_of_dir_one_of_vacant σ rfl ?_ ?_
    · rintro ⟨s, hs⟩
      induction s using fin3_cases <;>
        simp only [σ, fiveByFiveOddState_pos, fiveByFiveOddPosFun,
          torusPt5_add_one, torusPt5_eq_iff] at hs
      · exact absurd (by linear_combination hs.2 : (0 : ZMod 5) = 1) (by decide)
      · exact absurd (by linear_combination hs.2 : (2 : ZMod 5) = 1) (by decide)
      · exact absurd (by linear_combination hs.1 : (0 : ZMod 5) = 1) (by decide)
    · intro s' hs' h
      induction s' using fin3_cases
      · simp [σ] at hs'
      · simp only [σ, fiveByFiveOddState_pos, fiveByFiveOddPosFun,
          torusPt5_add_zero, torusPt5_add_one, torusPt5_eq_iff] at h
        exact absurd (by linear_combination h.2 : (2 : ZMod 5) = 1) (by decide)
      · simp [σ] at hs'
  have hm2 : Moves σ 2 := by
    refine moves_of_dir_one_of_vacant σ rfl ?_ ?_
    · rintro ⟨s, hs⟩
      induction s using fin3_cases <;>
        simp only [σ, fiveByFiveOddState_pos, fiveByFiveOddPosFun,
          torusPt5_add_one, torusPt5_eq_iff] at hs
      · exact absurd (by linear_combination hs.1 : (1 : ZMod 5) = 0) (by decide)
      · exact absurd (by linear_combination hs.2 : (2 : ZMod 5) = 4) (by decide)
      · exact absurd (by linear_combination hs.2 : (3 : ZMod 5) = 4) (by decide)
    · intro s' hs' h
      induction s' using fin3_cases
      · simp [σ] at hs'
      · simp only [σ, fiveByFiveOddState_pos, fiveByFiveOddPosFun,
          torusPt5_add_zero, torusPt5_add_one, torusPt5_eq_iff] at h
        exact absurd (by linear_combination h.1 : (1 : ZMod 5) = 0) (by decide)
      · simp [σ] at hs'
  apply Function.Embedding.ext
  intro s
  induction s using fin3_cases
  · change fiveByFiveEvenPosFun (k + 1) 0 = movePos σ 0
    rw [movePos_apply_of_moves σ hm0]
    dsimp only [σ, fiveByFiveEvenPosFun, fiveByFiveOddState_pos, fiveByFiveOddPosFun,
      fiveByFiveOddState_dir, Matrix.cons_val_zero]
    rw [torusPt5_add_one, Nat.cast_add, Nat.cast_one]
  · change fiveByFiveEvenPosFun (k + 1) 1 = movePos σ 1
    rw [movePos_apply_of_moves σ hm1]
    have hdir1 : σ.dir 1 = 0 := rfl
    rw [hdir1]
    dsimp only [σ, fiveByFiveEvenPosFun, fiveByFiveOddState_pos, fiveByFiveOddPosFun]
    rw [torusPt5_add_zero, Nat.cast_add, Nat.cast_one, torusPt5_eq_iff]
    constructor <;> ring
  · change fiveByFiveEvenPosFun (k + 1) 2 = movePos σ 2
    rw [movePos_apply_of_moves σ hm2]
    have hdir2 : σ.dir 2 = 1 := rfl
    rw [hdir2]
    dsimp only [σ, fiveByFiveEvenPosFun, fiveByFiveOddState_pos, fiveByFiveOddPosFun]
    rw [torusPt5_add_one, Nat.cast_add, Nat.cast_one, torusPt5_eq_iff]
    constructor
    · have h5 : (1 : ZMod 5) + 4 = 0 := by decide
      rw [add_assoc, h5, add_zero]
    · ring

private theorem fiveByFiveRealization_pos_succ (t : ℕ) :
    (fiveByFiveRealization (t + 1)).pos = movePos (fiveByFiveRealization t) := by
  dsimp only [fiveByFiveRealization]
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) % 2 = 0 := by omega
    have h2 : (k + k + 1) % 2 ≠ 0 := by omega
    have hdiv1 : (k + k) / 2 = k := by omega
    have hdiv2 : (k + k + 1) / 2 = k := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
      ite_eq_right_iff.mpr (fun h => absurd h h2), hdiv1, hdiv2]
    exact fiveByFiveEvenState_movePos k
  · have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hdiv1 : (2 * k + 1) / 2 = k := by omega
    have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
      ite_eq_left_iff.mpr (fun h => absurd h2 h), hdiv1, hdiv2]
    exact fiveByFiveOddState_movePos k

private theorem latticeGcd_fiveByFive : latticeGcd ![5, 5] = 5 := by
  rw [latticeGcd_def]
  decide

private theorem five_cast_fiveByFive :
    ((5 : ℕ) : ZMod (latticeGcd ![5, 5])) = 0 :=
  (ZMod.natCast_eq_zero_iff 5 (latticeGcd ![5, 5])).mpr (latticeGcd_dvd ![5, 5] 0)

private theorem fiveByFive_gcd_ne_zero {a : ℕ} (ha0 : 0 < a) (ha5 : a < 5) :
    ((a : ℕ) : ZMod (latticeGcd ![5, 5])) ≠ 0 := by
  intro h
  have hdvd : latticeGcd ![5, 5] ∣ a := (ZMod.natCast_eq_zero_iff a (latticeGcd ![5, 5])).mp h
  have hle : latticeGcd ![5, 5] ≤ a := Nat.le_of_dvd ha0 hdvd
  have hd5 : latticeGcd ![5, 5] = 5 := latticeGcd_fiveByFive
  omega

private theorem fiveByFive_natCast_ne {a b : ℕ} (ha : a < 3) (hb0 : 3 ≤ b) (hb1 : b ≤ 4)
    (h : ((a : ℕ) : ZMod (latticeGcd ![5, 5])) = b) : False := by
  have hsub : ((b - a : ℕ) : ZMod (latticeGcd ![5, 5])) = 0 := by
    have hab : a ≤ b := by omega
    rw [Nat.cast_sub hab, h, sub_self]
  exact fiveByFive_gcd_ne_zero (by omega) (by omega) hsub

private theorem diagonal_torusPt5 (a b : ℕ) :
    diagonal ![5, 5] (torusPt5 (a : ZMod 5) (b : ZMod 5)) =
      ((a + b : ℕ) : ZMod (latticeGcd ![5, 5])) := by
  rw [torusPt5_natCast, map_add, map_nsmul, map_nsmul, diagonal_unitStep, diagonal_unitStep,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, Nat.cast_add]

private theorem fiveByFiveRealization_statePhi (t : ℕ) (s : Fin 3) :
    statePhi (fiveByFiveRealization t) t s = (s.1 : ZMod (latticeGcd ![5, 5])) := by
  let d := latticeGcd ![5, 5]
  have h5 : (5 : ZMod d) = 0 := by simpa using five_cast_fiveByFive
  dsimp only [fiveByFiveRealization]
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) % 2 = 0 := by omega
    have hdiv : (k + k) / 2 = k := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), hdiv, statePhi_def, fiveByFiveEvenState_pos]
    induction s using fin3_cases <;>
      dsimp only [fiveByFiveEvenPosFun] <;>
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
    · rw [diagonal_torusPt5 k k]
      push_cast
      ring
    · rw [← Nat.cast_one, ← Nat.cast_add, diagonal_torusPt5 k (k + 1)]
      push_cast
      ring
    · have h4 : (4 : ZMod 5) = ((4 : ℕ) : ZMod 5) := rfl
      have h3 : (3 : ZMod 5) = ((3 : ℕ) : ZMod 5) := rfl
      rw [h4, h3, ← Nat.cast_add, ← Nat.cast_add, diagonal_torusPt5 (k + 4) (k + 3)]
      push_cast
      linear_combination h5
  · have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1), hdiv, statePhi_def, fiveByFiveOddState_pos]
    induction s using fin3_cases <;>
      dsimp only [fiveByFiveOddPosFun] <;>
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
    · rw [← Nat.cast_one, ← Nat.cast_add, diagonal_torusPt5 (k + 1) k]
      push_cast
      ring
    · have h2 : (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) := rfl
      rw [h2, ← Nat.cast_add, diagonal_torusPt5 k (k + 2)]
      push_cast
      ring
    · have h3 : (3 : ZMod 5) = ((3 : ℕ) : ZMod 5) := rfl
      rw [h3, ← Nat.cast_add, diagonal_torusPt5 k (k + 3)]
      push_cast
      ring

private theorem fiveByFiveRealization_isZeroCluster (t : ℕ) :
    IsZeroCluster (diagVec (fiveByFiveRealization t) t) 3 2 := by
  let d := latticeGcd ![5, 5]
  have hlt : 2 < latticeGcd ![5, 5] := by
    rw [latticeGcd_fiveByFive]
    decide
  have h5 : (5 : ZMod d) = 0 := by simpa using five_cast_fiveByFive
  rw [isZeroCluster_def]
  refine ⟨by omega, hlt, ?_, ?_, ?_⟩
  · rw [diagVec_eq_one_iff]
    refine ⟨2, ?_⟩
    rw [fiveByFiveRealization_statePhi t 2]
    simp only [Fin.val_two]
    push_cast
    ring
  · intro j hj
    rw [diagVec_eq_zero_iff]
    intro s hs
    rw [fiveByFiveRealization_statePhi t s] at hs
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · rw [Nat.cast_zero, add_zero] at hs
      exact fiveByFive_natCast_ne (b := 3) s.isLt (by omega) (by omega) hs
    · rw [Nat.cast_one] at hs
      have hs4 : ((s.1 : ℕ) : ZMod d) = ((4 : ℕ) : ZMod d) := by
        push_cast
        exact hs
      exact fiveByFive_natCast_ne (b := 4) s.isLt (by omega) (by omega) hs4
  · rw [diagVec_eq_one_iff]
    refine ⟨0, ?_⟩
    rw [fiveByFiveRealization_statePhi t 0]
    simp only [Fin.val_zero]
    push_cast
    linear_combination -h5

/-- Refutation of the universal quantifier over all stochastic realizations on the $5 \times 5$
torus with $m = 3 < 25$ particles and $q = 1/2$. -/
theorem lemma4_all_realizations_counterexample :
    ∃ ω : ℕ → BMLState ![5, 5] 3,
      (∀ t : ℕ, 0 < bmlStepPMF ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num)
        (ω t) (ω (t + 1))) ∧
      (∀ t : ℕ, ¬ IsFreeMovement ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num) (ω t)) ∧
      (∀ t : ℕ, 1 ≤ numZeroClustersGeTwo (latticeGcd ![5, 5]) (diagVec (ω t) t)) := by
  refine ⟨fiveByFiveRealization, ?_, ?_, ?_⟩
  · intro t
    exact bmlStepPMF_pos_of_pos_of_lt_one ![5, 5] 3 (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fiveByFiveRealization_pos_succ t)
  · intro t
    exact not_isFreeMovement_fiveByFive (fiveByFiveRealization t)
  · intro t
    have hex : ∃ x : ZMod (latticeGcd ![5, 5]), diagVec (fiveByFiveRealization t) t x = 1 :=
      ⟨0, (diagVec_eq_one_iff (fiveByFiveRealization t) t 0).mpr
        ⟨0, by simpa using fiveByFiveRealization_statePhi t 0⟩⟩
    rw [numZeroClustersGeTwo_of_exists _ hex]
    exact Finset.card_pos.mpr ⟨3, (mem_zeroClusterGeTwoLeftLimits _ 3).mpr
      ⟨2, le_rfl, fiveByFiveRealization_isZeroCluster t⟩⟩

end Papers.arxiv_2310_02291

end
