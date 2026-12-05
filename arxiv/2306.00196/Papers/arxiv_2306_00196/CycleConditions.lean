module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v1), https://arxiv.org/abs/2306.00196v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.SufficientConditions

/-!
# Cycle-Based and Positive-Kernel Sufficient Conditions for Finite Synchronization Time

This module formalizes Appendix C.3 (cycle definitions and Propositions 6–7,
`\label{prop:two-cycles-imply-synchronization}` and `\label{prop:one-cycle-imply-synchronization}`),
their all-zero policy and Appendix D unichain-relaxed counterparts (`unichain-neurips23f.tex`),
and the strictly positive transition-kernel synchronization criterion from Appendix G.1
(`simulation_details-neurips23f.tex`) of `arXiv:2306.00196v1`:

1. **Cycle definitions and multi-step walk lemmas (Appendix C.3)**: `IsCycleUnderPolicy`,
   `IsCycleUnderAnyPolicy`, `isCycleUnderAnyPolicy_iff_forall_isStochasticMatrix`,
   `IsCycleUnderPolicy.pow_pos_mod`, `IsCycleUnderPolicy.pow_mul_length_pos`,
   `IsCycleUnderAnyPolicy.pow_const_action_pos_mod`, and
   `IsCycleUnderAnyPolicy.pow_const_action_mul_length_pos`.
2. **Two-cycle synchronization criterion (Proposition 6)**: `exists_mul_length_eq_mul_length_add`
   (Bézout lap-matching lemma), `reflTransGen_lfStep_cycle_const_action_of_pow_pos`,
   `reflTransGen_lfStep_of_isCycleUnderAnyPolicy_of_pow_pos`,
   `hasFiniteSyncTime_of_two_cycles_const_action`, `hasFiniteSyncTime_of_two_cycles`,
   `hasFiniteSyncTime_of_two_cycles_isUnichainMDP`,
   `hasFiniteSyncTime_of_two_cycles_allZeroPolicy`, and
   `hasFiniteSyncTime_of_two_cycles_isUnichainMDP_allZeroPolicy`.
3. **One-cycle aperiodic synchronization criterion (Proposition 7)**:
   `hasFiniteSyncTime_of_one_cycle_const_action`, `hasFiniteSyncTime_of_one_cycle`,
   `hasFiniteSyncTime_of_one_cycle_isUnichainMDP`,
   `hasFiniteSyncTime_of_one_cycle_allZeroPolicy`, and
   `hasFiniteSyncTime_of_one_cycle_isUnichainMDP_allZeroPolicy`.
4. **Strictly positive transition-kernel criterion (Appendix G.1)**: `isUnichainMDP_of_pos` and
   `hasFiniteSyncTime_of_pos`.

## Main declarations

* `Papers.arxiv_2306_00196.IsCycleUnderPolicy`,
  `Papers.arxiv_2306_00196.IsCycleUnderAnyPolicy`,
  `Papers.arxiv_2306_00196.isCycleUnderAnyPolicy_iff_forall_isStochasticMatrix`
* `Papers.arxiv_2306_00196.IsCycleUnderPolicy.pow_pos_mod`,
  `Papers.arxiv_2306_00196.IsCycleUnderPolicy.pow_mul_length_pos`,
  `Papers.arxiv_2306_00196.IsCycleUnderAnyPolicy.pow_const_action_pos_mod`,
  `Papers.arxiv_2306_00196.IsCycleUnderAnyPolicy.pow_const_action_mul_length_pos`
* `Papers.arxiv_2306_00196.exists_mul_length_eq_mul_length_add`,
  `Papers.arxiv_2306_00196.reflTransGen_lfStep_cycle_const_action_of_pow_pos`,
  `Papers.arxiv_2306_00196.reflTransGen_lfStep_of_isCycleUnderAnyPolicy_of_pow_pos`
* `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_two_cycles_const_action`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_two_cycles`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_two_cycles_isUnichainMDP`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_two_cycles_allZeroPolicy`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_two_cycles_isUnichainMDP_allZeroPolicy`
* `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_one_cycle_const_action`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_one_cycle`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_one_cycle_isUnichainMDP`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_one_cycle_allZeroPolicy`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_one_cycle_isUnichainMDP_allZeroPolicy`
* `Papers.arxiv_2306_00196.isUnichainMDP_of_pos`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_pos`

## Source correspondence

* `sufficient-conditions-neurips23f.tex`: Appendix C.3.
* `unichain-neurips23f.tex`: Appendix D (unichain-relaxed
  synchronization conditions).
* `simulation_details-neurips23f.tex`: Appendix G.1 (strictly
  positive transition kernel).

## Formalization notes

This module formalizes the sharp action-consistent repairs of Propositions 6 and 7 requiring
positive transition probability under the constant action (`0 < P C[i] a₀ C[(i + 1) % C.length]`)
along the leader cycle, and weakens aperiodicity of `allOnePolicy S` / `allZeroPolicy S` in
Proposition 7 from global `Matrix.IsAperiodic` (which fails whenever transient states exist) to
aperiodicity on `uniqueClosedClass`. See `CycleCounterexample.lean` for finite unichain MDP
counterexamples refuting the literal statements of Propositions 6 and 7 without action-consistent
leader-cycle transitions.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Cycles Under a Policy and Under Any Policy -/

section CycleDefinitions

/-- An ordered nonempty list of states `C : List S` of length `L = C.length ≥ 1` is a cycle under
the Markovian policy `π` if every cyclic transition `C[i] → C[(i + 1) % C.length]` has positive
probability under `mdpPolicyTransitionMatrix P π`. -/
def IsCycleUnderPolicy {S : Type*} (P : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ) (C : List S) : Prop :=
  C ≠ [] ∧ ∀ i : Fin C.length,
    0 < mdpPolicyTransitionMatrix P π C[i.val] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos))

lemma isCycleUnderPolicy_def {S : Type*} (P : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ) (C : List S) :
    IsCycleUnderPolicy P π C =
      (C ≠ [] ∧ ∀ i : Fin C.length,
        0 < mdpPolicyTransitionMatrix P π C[i.val]
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos))) := rfl

@[simp, grind =]
lemma isCycleUnderPolicy_iff {S : Type*} (P : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ) (C : List S) :
    IsCycleUnderPolicy P π C ↔
      C ≠ [] ∧ ∀ i : Fin C.length,
        0 < mdpPolicyTransitionMatrix P π C[i.val]
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos)) := Iff.rfl

/-- An ordered nonempty list of states `C : List S` of length `L = C.length ≥ 1` is a cycle under
any policy if every cyclic transition `C[i] → C[(i + 1) % C.length]` has positive probability
`0 < P C[i] a C[(i + 1) % C.length]` under every action `a : Fin 2`. -/
def IsCycleUnderAnyPolicy {S : Type*} (P : S → Fin 2 → S → ℝ) (C : List S) : Prop :=
  C ≠ [] ∧ ∀ (a : Fin 2) (i : Fin C.length),
    0 < P C[i.val] a (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos))

lemma isCycleUnderAnyPolicy_def {S : Type*} (P : S → Fin 2 → S → ℝ) (C : List S) :
    IsCycleUnderAnyPolicy P C =
      (C ≠ [] ∧ ∀ (a : Fin 2) (i : Fin C.length),
        0 < P C[i.val] a (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos))) := rfl

@[simp, grind =]
lemma isCycleUnderAnyPolicy_iff {S : Type*} (P : S → Fin 2 → S → ℝ) (C : List S) :
    IsCycleUnderAnyPolicy P C ↔
      C ≠ [] ∧ ∀ (a : Fin 2) (i : Fin C.length),
        0 < P C[i.val] a (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos)) := Iff.rfl

/-- A cycle under a policy is nonempty and has positive length. -/
theorem IsCycleUnderPolicy.length_pos {S : Type*} {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {C : List S} (hC : IsCycleUnderPolicy P π C) : 0 < C.length :=
  List.length_pos_of_ne_nil hC.1

/-- A cycle under any policy is nonempty and has positive length. -/
theorem IsCycleUnderAnyPolicy.length_pos {S : Type*} {P : S → Fin 2 → S → ℝ} {C : List S}
    (hC : IsCycleUnderAnyPolicy P C) : 0 < C.length :=
  List.length_pos_of_ne_nil hC.1

/-- Any cycle under any policy is in particular a cycle under every row-stochastic policy `π`. -/
theorem IsCycleUnderAnyPolicy.isCycleUnderPolicy {S : Type*} [Fintype S]
    {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {C : List S} (hC : IsCycleUnderAnyPolicy P C) :
    IsCycleUnderPolicy P π C := by
  refine ⟨hC.1, fun i ↦ ?_⟩
  rw [mdpPolicyTransitionMatrix_apply]
  obtain ⟨a, ha⟩ := exists_action_pos_of_isStochasticMatrix hπ C[i.val]
  exact lt_of_lt_of_le (mul_pos (hC.2 a i) ha)
    (Finset.single_le_sum
      (fun a' _ ↦ mul_nonneg
        (hP.nonneg C[i.val] a' (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos)))
        (hπ.nonneg C[i.val] a'))
      (Finset.mem_univ a))

/-- `IsCycleUnderAnyPolicy P C` holds if and only if `C` is a cycle under every row-stochastic
Markovian policy `π`. -/
theorem isCycleUnderAnyPolicy_iff_forall_isStochasticMatrix {S : Type*} [Fintype S]
    {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P) (C : List S) :
    IsCycleUnderAnyPolicy P C ↔ ∀ π : Matrix S (Fin 2) ℝ, IsStochasticMatrix π →
      IsCycleUnderPolicy P π C := by
  refine ⟨fun hC _ hπ ↦ hC.isCycleUnderPolicy hP hπ, fun hall ↦ ?_⟩
  have h0 := hall (allZeroPolicy S) (isStochasticMatrix_allZeroPolicy S)
  have h1 := hall (allOnePolicy S) (isStochasticMatrix_allOnePolicy S)
  refine ⟨h0.1, fun a i ↦ ?_⟩
  fin_cases a
  · simpa [mdpPolicyTransitionMatrix_allZeroPolicy_apply] using h0.2 i
  · simpa [mdpPolicyTransitionMatrix_allOnePolicy_apply] using h1.2 i

/-- A cycle under any policy is a cycle under every constant-action policy. -/
theorem IsCycleUnderAnyPolicy.isCycleUnderPolicy_deterministicPolicyMatrix {S : Type*}
    {P : S → Fin 2 → S → ℝ} {C : List S} (hC : IsCycleUnderAnyPolicy P C) (a₀ : Fin 2) :
    IsCycleUnderPolicy P (deterministicPolicyMatrix (fun _ : S ↦ a₀)) C := by
  refine ⟨hC.1, fun i ↦ ?_⟩
  rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  exact hC.2 a₀ i

private lemma pow_mul_pos_of_pos_of_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {M : Matrix Ω Ω ℝ} (hM : IsStochasticMatrix M) {x y z : Ω} {m : ℕ}
    (hxy : 0 < (M ^ m) x y) (hyz : 0 < M y z) : 0 < (M ^ (m + 1)) x z := by
  have hpow_nn (a b : Ω) : 0 ≤ (M ^ m) a b :=
    (IsStochasticMatrix.coe_toRowStochastic_pow_apply hM m a b) ▸ NNReal.coe_nonneg _
  rw [pow_succ, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hxy hyz)
    (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hpow_nn x w) (hM.nonneg w z))
      (Finset.mem_univ y))

private lemma mod_succ_mod_eq (i m L : ℕ) : ((i + m) % L + 1) % L = (i + (m + 1)) % L := by
  simp [Nat.add_assoc]

/-- Walking `m` steps along a cycle `C` under policy `π` starting at `C[i]` reaches
`C[(i + m) % C.length]` with positive `m`-step transition probability. -/
theorem IsCycleUnderPolicy.pow_pos_mod {S : Type*} [Fintype S] [DecidableEq S]
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P)
    (hπ : IsStochasticMatrix π) {C : List S} (hC : IsCycleUnderPolicy P π C)
    (i : Fin C.length) (m : ℕ) :
    0 < (mdpPolicyTransitionMatrix P π ^ m) C[i.val]
      (C[(i.val + m) % C.length]'(Nat.mod_lt _ i.pos)) := by
  induction m with
  | zero =>
    have hidx : (i.val + 0) % C.length = i.val := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    simp only [hidx, pow_zero, Matrix.one_apply_eq, zero_lt_one]
  | succ m ih =>
    let j : Fin C.length := ⟨(i.val + m) % C.length, Nat.mod_lt _ hC.length_pos⟩
    have hstep := pow_mul_pos_of_pos_of_pos (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ)
      ih (hC.2 j)
    have hidx : (j.val + 1) % C.length = (i.val + (m + 1)) % C.length :=
      mod_succ_mod_eq i.val m C.length
    simpa only [j, hidx] using hstep

/-- Taking `c` full laps (`c * C.length` steps) around a cycle `C` under policy `π` starting at
`C[i]` returns to `C[i]` with positive probability. -/
theorem IsCycleUnderPolicy.pow_mul_length_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P)
    (hπ : IsStochasticMatrix π) {C : List S} (hC : IsCycleUnderPolicy P π C)
    (i : Fin C.length) (c : ℕ) :
    0 < (mdpPolicyTransitionMatrix P π ^ (c * C.length)) C[i.val] C[i.val] := by
  have hidx : (i.val + c * C.length) % C.length = i.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  simpa only [hidx] using hC.pow_pos_mod hP hπ i (c * C.length)

/-- Walking `m` steps along an all-policy cycle `C` under the constant-`a₀` policy reaches
`C[(i + m) % C.length]` with positive `m`-step transition probability. -/
theorem IsCycleUnderAnyPolicy.pow_const_action_pos_mod {S : Type*} [Fintype S] [DecidableEq S]
    {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P) {C : List S}
    (hC : IsCycleUnderAnyPolicy P C) (a₀ : Fin 2) (i : Fin C.length) (m : ℕ) :
    0 < (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix (fun _ : S ↦ a₀)) ^ m)
      C[i.val] (C[(i.val + m) % C.length]'(Nat.mod_lt _ i.pos)) :=
  (hC.isCycleUnderPolicy_deterministicPolicyMatrix a₀).pow_pos_mod hP
    (isStochasticMatrix_deterministicPolicyMatrix _) i m

/-- Taking `c` full laps (`c * C.length` steps) around an all-policy cycle `C` under the
constant-`a₀` policy returns to `C[i]` with positive probability. -/
theorem IsCycleUnderAnyPolicy.pow_const_action_mul_length_pos {S : Type*} [Fintype S]
    [DecidableEq S]
    {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P) {C : List S}
    (hC : IsCycleUnderAnyPolicy P C) (a₀ : Fin 2) (i : Fin C.length) (c : ℕ) :
    0 < (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix (fun _ : S ↦ a₀)) ^ (c * C.length))
      C[i.val] C[i.val] :=
  (hC.isCycleUnderPolicy_deterministicPolicyMatrix a₀).pow_mul_length_pos hP
    (isStochasticMatrix_deterministicPolicyMatrix _) i c

end CycleDefinitions

/-! ### Part 2: Two-Cycle Synchronization Criterion (Proposition 6) -/

section TwoCycleSynchronization

/-- Bézout lap-matching lemma: for positive coprime cycle lengths `La` and `Lb` and any
transition duration `t₃ : ℕ`, there exist positive lap counts `c, d : ℕ` such that
`d * Lb = c * La + t₃`. -/
theorem exists_mul_length_eq_mul_length_add {La Lb : ℕ} (hLa : 0 < La) (hLb : 0 < Lb)
    (hcop : Nat.Coprime La Lb) (t₃ : ℕ) :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ d * Lb = c * La + t₃ := by
  have hbez : (1 : ℤ) = (La : ℤ) * Nat.gcdA La Lb + (Lb : ℤ) * Nat.gcdB La Lb := by
    have h := Nat.gcd_eq_gcd_ab La Lb
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  let u₀ : ℤ := -((t₃ : ℤ) * Nat.gcdA La Lb)
  let v₀ : ℤ := (t₃ : ℤ) * Nat.gcdB La Lb
  have huv₀ : v₀ * (Lb : ℤ) = u₀ * (La : ℤ) + (t₃ : ℤ) := by
    have hmul := congrArg (fun z : ℤ ↦ (t₃ : ℤ) * z) hbez
    dsimp only [u₀, v₀]
    linarith
  let k : ℤ := (Int.natAbs u₀ + Int.natAbs v₀ + 1 : ℕ)
  have hk_pos : (0 : ℤ) < k := by positivity
  have hLa_ge : (1 : ℤ) ≤ (La : ℤ) := by exact_mod_cast hLa
  have hLb_ge : (1 : ℤ) ≤ (Lb : ℤ) := by exact_mod_cast hLb
  have hu_bound : -(Int.natAbs u₀ : ℤ) ≤ u₀ := by
    rw [Int.natCast_natAbs]; exact neg_abs_le u₀
  have hv_bound : -(Int.natAbs v₀ : ℤ) ≤ v₀ := by
    rw [Int.natCast_natAbs]; exact neg_abs_le v₀
  have hu_pos : 0 < u₀ + k * (Lb : ℤ) := by
    have hkLb : k ≤ k * (Lb : ℤ) := le_mul_of_one_le_right hk_pos.le hLb_ge
    have hk_eq : k = (Int.natAbs u₀ : ℤ) + (Int.natAbs v₀ : ℤ) + 1 := by
      dsimp only [k]; push_cast; rfl
    linarith
  have hv_pos : 0 < v₀ + k * (La : ℤ) := by
    have hkLa : k ≤ k * (La : ℤ) := le_mul_of_one_le_right hk_pos.le hLa_ge
    have hk_eq : k = (Int.natAbs u₀ : ℤ) + (Int.natAbs v₀ : ℤ) + 1 := by
      dsimp only [k]; push_cast; rfl
    linarith
  refine ⟨(u₀ + k * (Lb : ℤ)).toNat, (v₀ + k * (La : ℤ)).toNat,
    Int.lt_toNat.mpr hu_pos, Int.lt_toNat.mpr hv_pos, ?_⟩
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_add,
    Int.toNat_of_nonneg hu_pos.le, Int.toNat_of_nonneg hv_pos.le]
  linarith

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Leader-cycle path lifting: if every cyclic step along `C` has positive probability under
action `a₀` and `0 < π C[i] a₀`, then while the follower follows any positive-probability
`t`-step path of the constant-`a₀` policy from `s` to `s'`, the leader can walk `t` steps
around `C` from `C[i]` to `C[(i + t) % C.length]` playing action `a₀`. -/
theorem reflTransGen_lfStep_cycle_const_action_of_pow_pos {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (a₀ : Fin 2) {C : List S}
    (hC_ne : C ≠ [])
    (hC_act : ∀ i : Fin C.length,
      0 < π C[i.val] a₀ ∧
        0 < P C[i.val] a₀ (C[(i.val + 1) % C.length]'(Nat.mod_lt _ i.pos)))
    (i : Fin C.length) {t : ℕ} {s s' : S}
    (hpos :
      0 < (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix (fun _ : S ↦ a₀)) ^ t) s s') :
    Relation.ReflTransGen (LFStep P π) (s, C[i.val])
      (s', C[(i.val + t) % C.length]'(Nat.mod_lt _ i.pos)) := by
  have hL_pos : 0 < C.length := List.length_pos_of_ne_nil hC_ne
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix hP
    (isStochasticMatrix_deterministicPolicyMatrix (fun _ : S ↦ a₀))
  induction t generalizing s' with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hpos
    by_cases heq : s = s'
    · subst heq
      have hidx : (i.val + 0) % C.length = i.val := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      simpa only [hidx] using Relation.ReflTransGen.refl
    · simp [heq] at hpos
  | succ t ih =>
    obtain ⟨w, htw, hwv⟩ := exists_mid_of_pow_succ_pos hStoch hpos
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hwv
    let j : Fin C.length := ⟨(i.val + t) % C.length, Nat.mod_lt _ hL_pos⟩
    obtain ⟨hπ_j, hP_j⟩ := hC_act j
    have hidx : (j.val + 1) % C.length = (i.val + (t + 1)) % C.length :=
      mod_succ_mod_eq i.val t C.length
    have hstep : LFStep P π (w, C[j.val])
        (s', C[(i.val + (t + 1)) % C.length]'(Nat.mod_lt _ i.pos)) := by
      rw [lfStep_iff]
      refine ⟨a₀, hπ_j, hwv, ?_⟩
      simpa only [j, hidx] using hP_j
    exact (ih htw).tail hstep

/-- Follower-cycle path lifting: if `Cb` is a cycle under any policy, then while the leader
follows any positive-probability `t`-step path under `π` from `sHat` to `sHat'`, the follower
can walk `t` steps around `Cb` from `Cb[j]` to `Cb[(j + t) % Cb.length]`. -/
theorem reflTransGen_lfStep_of_isCycleUnderAnyPolicy_of_pow_pos {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    {Cb : List S} (hCb : IsCycleUnderAnyPolicy P Cb) (j : Fin Cb.length)
    {t : ℕ} {sHat sHat' : S}
    (hpos : 0 < (mdpPolicyTransitionMatrix P π ^ t) sHat sHat') :
    Relation.ReflTransGen (LFStep P π) (Cb[j.val], sHat)
      (Cb[(j.val + t) % Cb.length]'(Nat.mod_lt _ j.pos), sHat') := by
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  induction t generalizing sHat' with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hpos
    by_cases heq : sHat = sHat'
    · subst heq
      have hidx : (j.val + 0) % Cb.length = j.val := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
      simpa only [hidx] using Relation.ReflTransGen.refl
    · simp [heq] at hpos
  | succ t ih =>
    obtain ⟨w, htw, hwv⟩ := exists_mid_of_pow_succ_pos hStoch hpos
    obtain ⟨a, ha_π, ha_P⟩ := exists_action_of_mdpPolicyTransitionMatrix_pos hP hπ hwv
    let k : Fin Cb.length := ⟨(j.val + t) % Cb.length, Nat.mod_lt _ hCb.length_pos⟩
    have hidx : (k.val + 1) % Cb.length = (j.val + (t + 1)) % Cb.length :=
      mod_succ_mod_eq j.val t Cb.length
    have hstep : LFStep P π (Cb[k.val], w)
        (Cb[(j.val + (t + 1)) % Cb.length]'(Nat.mod_lt _ j.pos), sHat') := by
      rw [lfStep_iff]
      refine ⟨a, ha_π, ?_, ha_P⟩
      simpa only [k, hidx] using hCb.2 a k
    exact (ih htw).tail hstep

private lemma pow_add_pos_of_pow_pos_of_pow_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {M : Matrix Ω Ω ℝ} (hM : IsStochasticMatrix M) {x y z : Ω} {m n : ℕ}
    (hxy : 0 < (M ^ m) x y) (hyz : 0 < (M ^ n) y z) : 0 < (M ^ (m + n)) x z := by
  have hpow_nn (k : ℕ) (a b : Ω) : 0 ≤ (M ^ k) a b :=
    (IsStochasticMatrix.coe_toRowStochastic_pow_apply hM k a b) ▸ NNReal.coe_nonneg _
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hxy hyz)
    (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hpow_nn m x w) (hpow_nn n w z))
      (Finset.mem_univ y))

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Two-cycle synchronization criterion for a general constant-action policy `π_{a₀}` (covering
both unichain MDPs and the Appendix D relaxation where only `P^π` and `P^{π_{a₀}}` are unichain):
if `Ca` is a cycle in `hU_π.uniqueClosedClass` traversed under action `a₀` with `0 < π u a₀`,
`Cb` is an all-policy cycle in `hU_π.uniqueClosedClass ∩ hU_a.uniqueClosedClass`, and
`Nat.Coprime Ca.length Cb.length`, then `HasFiniteSyncTime hP hπ` holds. -/
theorem hasFiniteSyncTime_of_two_cycles_const_action {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain) (a₀ : Fin 2)
    (hU_a : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix (fun _ : S ↦ a₀))).IsUnichain)
    {Ca Cb : List S} (hCa : IsCycleUnderPolicy P π Ca)
    (hCa_sub : ∀ s ∈ Ca, s ∈ hU_π.uniqueClosedClass)
    (hCa_act : ∀ i : Fin Ca.length,
      0 < π Ca[i.val] a₀ ∧
        0 < P Ca[i.val] a₀ (Ca[(i.val + 1) % Ca.length]'(Nat.mod_lt _ i.pos)))
    (hCb : IsCycleUnderAnyPolicy P Cb)
    (hCb_sub : ∀ s ∈ Cb, s ∈ hU_π.uniqueClosedClass ∩ hU_a.uniqueClosedClass)
    (hcop : Nat.Coprime Ca.length Cb.length) : HasFiniteSyncTime hP hπ := by
  have hLa : 0 < Ca.length := hCa.length_pos
  have hLb : 0 < Cb.length := hCb.length_pos
  let i₀ : Fin Ca.length := ⟨0, hLa⟩
  let j₀ : Fin Cb.length := ⟨0, hLb⟩
  let sb : S := Cb[j₀.val]
  have hsb_mem : sb ∈ Cb := List.getElem_mem j₀.isLt
  have hsb_π : sb ∈ hU_π.uniqueClosedClass := (hCb_sub sb hsb_mem).1
  have hsb_a : sb ∈ hU_a.uniqueClosedClass := (hCb_sub sb hsb_mem).2
  have hCa0_π : Ca[i₀.val] ∈ hU_π.uniqueClosedClass := hCa_sub _ (List.getElem_mem i₀.isLt)
  refine hasFiniteSyncTime_of_forall_reflTransGen_lfStep hP hπ fun s sHat ↦ ⟨sb, ?_⟩
  obtain ⟨t₁, ht₁⟩ := hU_π.forall_pow_pos_of_mem_uniqueClosedClass sHat hCa0_π
  obtain ⟨s₁, hpath₁⟩ := exists_reflTransGen_lfStep_of_pow_policy_pos hP hπ ht₁ s
  obtain ⟨t₂, ht₂⟩ := hU_a.forall_pow_pos_of_mem_uniqueClosedClass s₁ hsb_a
  have hpath₂ := reflTransGen_lfStep_cycle_const_action_of_pow_pos hP a₀ hCa.1 hCa_act i₀ ht₂
  let ia : Fin Ca.length := ⟨(i₀.val + t₂) % Ca.length, Nat.mod_lt _ hLa⟩
  let sa : S := Ca[ia.val]
  obtain ⟨t₃, ht₃⟩ := hU_π.forall_pow_pos_of_mem_uniqueClosedClass sa hsb_π
  obtain ⟨c, d, _, _, hbez⟩ := exists_mul_length_eq_mul_length_add hLa hLb hcop t₃
  have hlap : 0 < (mdpPolicyTransitionMatrix P π ^ (c * Ca.length)) sa sa :=
    hCa.pow_mul_length_pos hP hπ ia c
  have hwalk : 0 < (mdpPolicyTransitionMatrix P π ^ (c * Ca.length + t₃)) sa sb :=
    pow_add_pos_of_pow_pos_of_pow_pos
      (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ) hlap ht₃
  have hpath₃_raw := reflTransGen_lfStep_of_isCycleUnderAnyPolicy_of_pow_pos hP hπ hCb j₀ hwalk
  have hidx_b : (j₀.val + (c * Ca.length + t₃)) % Cb.length = j₀.val := by
    rw [← hbez, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.isLt]
  have hpath₃ : Relation.ReflTransGen (LFStep P π) (sb, sa) (sb, sb) := by
    simpa only [j₀, sb, sa, hidx_b] using hpath₃_raw
  exact (hpath₁.trans hpath₂).trans hpath₃

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma deterministicPolicyMatrix_const_one_eq_allOnePolicy :
    deterministicPolicyMatrix (fun _ : S ↦ (1 : Fin 2)) = allOnePolicy S := by
  ext s a
  fin_cases a <;> simp [deterministicPolicyMatrix_apply, allOnePolicy_apply]

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma deterministicPolicyMatrix_const_zero_eq_allZeroPolicy :
    deterministicPolicyMatrix (fun _ : S ↦ (0 : Fin 2)) = allZeroPolicy S := by
  ext s a
  fin_cases a <;> simp [deterministicPolicyMatrix_apply, allZeroPolicy_apply]

/-- Two-cycle synchronization criterion stated for `π` and `allOnePolicy S` when both chains
are unichain (Appendix D unichain-relaxed version). -/
theorem hasFiniteSyncTime_of_two_cycles {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hU_1 : (mdpPolicyTransitionMatrix P (allOnePolicy S)).IsUnichain)
    {Ca Cb : List S} (hCa : IsCycleUnderPolicy P π Ca)
    (hCa_sub : ∀ s ∈ Ca, s ∈ hU_π.uniqueClosedClass)
    (hCa_act : ∀ i : Fin Ca.length,
      0 < π Ca[i.val] 1 ∧
        0 < P Ca[i.val] 1 (Ca[(i.val + 1) % Ca.length]'(Nat.mod_lt _ i.pos)))
    (hCb : IsCycleUnderAnyPolicy P Cb)
    (hCb_sub : ∀ s ∈ Cb, s ∈ hU_π.uniqueClosedClass ∩ hU_1.uniqueClosedClass)
    (hcop : Nat.Coprime Ca.length Cb.length) : HasFiniteSyncTime hP hπ := by
  have hU_1' :
      (mdpPolicyTransitionMatrix P
        (deterministicPolicyMatrix (fun _ : S ↦ (1 : Fin 2)))).IsUnichain := by
    simpa only [deterministicPolicyMatrix_const_one_eq_allOnePolicy] using hU_1
  have hCb_sub' : ∀ s ∈ Cb, s ∈ hU_π.uniqueClosedClass ∩ hU_1'.uniqueClosedClass := by
    simpa only [deterministicPolicyMatrix_const_one_eq_allOnePolicy] using hCb_sub
  exact hasFiniteSyncTime_of_two_cycles_const_action hP hπ hU_π 1 hU_1' hCa hCa_sub hCa_act hCb
    hCb_sub' hcop

/-- Two-cycle synchronization criterion in a unichain MDP `P` (Proposition 6). -/
theorem hasFiniteSyncTime_of_two_cycles_isUnichainMDP {P : S → Fin 2 → S → ℝ}
    (hU : IsUnichainMDP P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {Ca Cb : List S} (hCa : IsCycleUnderPolicy P π Ca)
    (hCa_sub : ∀ s ∈ Ca, s ∈ (hU.isUnichain_stochastic hπ).uniqueClosedClass)
    (hCa_act : ∀ i : Fin Ca.length,
      0 < π Ca[i.val] 1 ∧
        0 < P Ca[i.val] 1 (Ca[(i.val + 1) % Ca.length]'(Nat.mod_lt _ i.pos)))
    (hCb : IsCycleUnderAnyPolicy P Cb)
    (hCb_sub : ∀ s ∈ Cb, s ∈ (hU.isUnichain_stochastic hπ).uniqueClosedClass ∩
      (hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy S)).uniqueClosedClass)
    (hcop : Nat.Coprime Ca.length Cb.length) : HasFiniteSyncTime hU.isMDPTransitionKernel hπ :=
  hasFiniteSyncTime_of_two_cycles hU.isMDPTransitionKernel hπ
    (hU.isUnichain_stochastic hπ)
    (hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy S))
    hCa hCa_sub hCa_act hCb hCb_sub hcop

/-- Two-cycle synchronization criterion stated with respect to `allZeroPolicy S` when both
chains are unichain. -/
theorem hasFiniteSyncTime_of_two_cycles_allZeroPolicy {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hU_0 : (mdpPolicyTransitionMatrix P (allZeroPolicy S)).IsUnichain)
    {Ca Cb : List S} (hCa : IsCycleUnderPolicy P π Ca)
    (hCa_sub : ∀ s ∈ Ca, s ∈ hU_π.uniqueClosedClass)
    (hCa_act : ∀ i : Fin Ca.length,
      0 < π Ca[i.val] 0 ∧
        0 < P Ca[i.val] 0 (Ca[(i.val + 1) % Ca.length]'(Nat.mod_lt _ i.pos)))
    (hCb : IsCycleUnderAnyPolicy P Cb)
    (hCb_sub : ∀ s ∈ Cb, s ∈ hU_π.uniqueClosedClass ∩ hU_0.uniqueClosedClass)
    (hcop : Nat.Coprime Ca.length Cb.length) : HasFiniteSyncTime hP hπ := by
  have hU_0' :
      (mdpPolicyTransitionMatrix P
        (deterministicPolicyMatrix (fun _ : S ↦ (0 : Fin 2)))).IsUnichain := by
    simpa only [deterministicPolicyMatrix_const_zero_eq_allZeroPolicy] using hU_0
  have hCb_sub' : ∀ s ∈ Cb, s ∈ hU_π.uniqueClosedClass ∩ hU_0'.uniqueClosedClass := by
    simpa only [deterministicPolicyMatrix_const_zero_eq_allZeroPolicy] using hCb_sub
  exact hasFiniteSyncTime_of_two_cycles_const_action hP hπ hU_π 0 hU_0' hCa hCa_sub hCa_act hCb
    hCb_sub' hcop

/-- Two-cycle synchronization criterion in a unichain MDP `P` stated with respect to
`allZeroPolicy S`. -/
theorem hasFiniteSyncTime_of_two_cycles_isUnichainMDP_allZeroPolicy {P : S → Fin 2 → S → ℝ}
    (hU : IsUnichainMDP P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {Ca Cb : List S} (hCa : IsCycleUnderPolicy P π Ca)
    (hCa_sub : ∀ s ∈ Ca, s ∈ (hU.isUnichain_stochastic hπ).uniqueClosedClass)
    (hCa_act : ∀ i : Fin Ca.length,
      0 < π Ca[i.val] 0 ∧
        0 < P Ca[i.val] 0 (Ca[(i.val + 1) % Ca.length]'(Nat.mod_lt _ i.pos)))
    (hCb : IsCycleUnderAnyPolicy P Cb)
    (hCb_sub : ∀ s ∈ Cb, s ∈ (hU.isUnichain_stochastic hπ).uniqueClosedClass ∩
      (hU.isUnichain_stochastic (isStochasticMatrix_allZeroPolicy S)).uniqueClosedClass)
    (hcop : Nat.Coprime Ca.length Cb.length) : HasFiniteSyncTime hU.isMDPTransitionKernel hπ :=
  hasFiniteSyncTime_of_two_cycles_allZeroPolicy hU.isMDPTransitionKernel hπ
    (hU.isUnichain_stochastic hπ)
    (hU.isUnichain_stochastic (isStochasticMatrix_allZeroPolicy S))
    hCa hCa_sub hCa_act hCb hCb_sub hcop

end TwoCycleSynchronization

/-! ### Part 3: One-Cycle Aperiodic Synchronization Criterion (Proposition 7) -/

section OneCycleSynchronization
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- One-cycle synchronization criterion for a general constant-action policy `π_{a₀}` (covering
both unichain MDPs and the Appendix D relaxation): if `P^π` and `P^{π_{a₀}}` are unichain,
`P^{π_{a₀}}` is aperiodic on its recurrent class, and `CStar` is a cycle in
`hU_π.uniqueClosedClass ∩ hU_a.uniqueClosedClass` traversed under action `a₀` with
`0 < π u a₀`, then `HasFiniteSyncTime hP hπ` holds. -/
theorem hasFiniteSyncTime_of_one_cycle_const_action {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain) (a₀ : Fin 2)
    (hU_a : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix (fun _ : S ↦ a₀))).IsUnichain)
    (hAp : ∀ x ∈ hU_a.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      0 < (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix (fun _ : S ↦ a₀)) ^ k) x x)
    {CStar : List S} (hCStar : IsCycleUnderPolicy P π CStar)
    (hCStar_sub : ∀ s ∈ CStar, s ∈ hU_π.uniqueClosedClass ∩ hU_a.uniqueClosedClass)
    (hCStar_act : ∀ i : Fin CStar.length,
      0 < π CStar[i.val] a₀ ∧
        0 < P CStar[i.val] a₀ (CStar[(i.val + 1) % CStar.length]'(Nat.mod_lt _ i.pos))) :
    HasFiniteSyncTime hP hπ := by
  have hL : 0 < CStar.length := hCStar.length_pos
  let i₀ : Fin CStar.length := ⟨0, hL⟩
  let s₀ : S := CStar[i₀.val]
  have hs₀_mem : s₀ ∈ CStar := List.getElem_mem i₀.isLt
  have hs₀_π : s₀ ∈ hU_π.uniqueClosedClass := (hCStar_sub s₀ hs₀_mem).1
  have hs₀_a : s₀ ∈ hU_a.uniqueClosedClass := (hCStar_sub s₀ hs₀_mem).2
  have hstat_pos : 0 < hU_a.stationary s₀ :=
    (hU_a.stationary_pos_iff_mem_uniqueClosedClass s₀).mpr hs₀_a
  refine hasFiniteSyncTime_of_forall_reflTransGen_lfStep hP hπ fun s sHat ↦ ⟨s₀, ?_⟩
  obtain ⟨t₁, ht₁⟩ := hU_π.forall_pow_pos_of_mem_uniqueClosedClass sHat hs₀_π
  obtain ⟨s₁, hpath₁⟩ := exists_reflTransGen_lfStep_of_pow_policy_pos hP hπ ht₁ s
  have htendsto := hU_a.tendsto_pow_of_isAperiodic_on_closedClass hAp s₁ s₀
  obtain ⟨N, hN⟩ := (htendsto.eventually (Ioi_mem_nhds hstat_pos)).exists_forall_of_atTop
  have hm_ge : N ≤ N * CStar.length := Nat.le_mul_of_pos_right N hL
  have hpath₂_raw :=
    reflTransGen_lfStep_cycle_const_action_of_pow_pos hP a₀ hCStar.1 hCStar_act i₀ (hN _ hm_ge)
  have hidx : (i₀.val + N * CStar.length) % CStar.length = i₀.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₀.isLt]
  have hpath₂ : Relation.ReflTransGen (LFStep P π) (s₁, s₀) (s₀, s₀) := by
    simpa only [i₀, s₀, hidx] using hpath₂_raw
  exact hpath₁.trans hpath₂

/-- One-cycle aperiodic synchronization criterion for `π` and `allOnePolicy S` when both chains
are unichain and `P^{π_1}` is aperiodic on its unique recurrent class (Appendix D
unichain-relaxed version). -/
theorem hasFiniteSyncTime_of_one_cycle {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hU_1 : (mdpPolicyTransitionMatrix P (allOnePolicy S)).IsUnichain)
    (hAp : ∀ x ∈ hU_1.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      0 < (mdpPolicyTransitionMatrix P (allOnePolicy S) ^ k) x x)
    {CStar : List S} (hCStar : IsCycleUnderPolicy P π CStar)
    (hCStar_sub : ∀ s ∈ CStar, s ∈ hU_π.uniqueClosedClass ∩ hU_1.uniqueClosedClass)
    (hCStar_act : ∀ i : Fin CStar.length,
      0 < π CStar[i.val] 1 ∧
        0 < P CStar[i.val] 1 (CStar[(i.val + 1) % CStar.length]'(Nat.mod_lt _ i.pos))) :
    HasFiniteSyncTime hP hπ := by
  have hU_1' :
      (mdpPolicyTransitionMatrix P
        (deterministicPolicyMatrix (fun _ : S ↦ (1 : Fin 2)))).IsUnichain := by
    simpa only [deterministicPolicyMatrix_const_one_eq_allOnePolicy] using hU_1
  have hAp' : ∀ x ∈ hU_1'.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      0 < (mdpPolicyTransitionMatrix P
        (deterministicPolicyMatrix (fun _ : S ↦ (1 : Fin 2))) ^ k) x x := by
    simpa only [deterministicPolicyMatrix_const_one_eq_allOnePolicy] using hAp
  have hCStar_sub' : ∀ s ∈ CStar, s ∈ hU_π.uniqueClosedClass ∩ hU_1'.uniqueClosedClass := by
    simpa only [deterministicPolicyMatrix_const_one_eq_allOnePolicy] using hCStar_sub
  exact hasFiniteSyncTime_of_one_cycle_const_action hP hπ hU_π 1 hU_1' hAp' hCStar hCStar_sub'
    hCStar_act

/-- One-cycle aperiodic synchronization criterion in a unichain MDP `P` with `P^{π_1}` aperiodic on
its unique recurrent class (Proposition 7). -/
theorem hasFiniteSyncTime_of_one_cycle_isUnichainMDP {P : S → Fin 2 → S → ℝ}
    (hU : IsUnichainMDP P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (hAp : ∀ x ∈
      (hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy S)).uniqueClosedClass,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        0 < (mdpPolicyTransitionMatrix P (allOnePolicy S) ^ k) x x)
    {CStar : List S} (hCStar : IsCycleUnderPolicy P π CStar)
    (hCStar_sub : ∀ s ∈ CStar, s ∈ (hU.isUnichain_stochastic hπ).uniqueClosedClass ∩
      (hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy S)).uniqueClosedClass)
    (hCStar_act : ∀ i : Fin CStar.length,
      0 < π CStar[i.val] 1 ∧
        0 < P CStar[i.val] 1 (CStar[(i.val + 1) % CStar.length]'(Nat.mod_lt _ i.pos))) :
    HasFiniteSyncTime hU.isMDPTransitionKernel hπ :=
  hasFiniteSyncTime_of_one_cycle hU.isMDPTransitionKernel hπ
    (hU.isUnichain_stochastic hπ)
    (hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy S))
    hAp hCStar hCStar_sub hCStar_act

/-- One-cycle aperiodic synchronization criterion stated with respect to `allZeroPolicy S` when
both chains are unichain and `P^{π_0}` is aperiodic on its unique recurrent class. -/
theorem hasFiniteSyncTime_of_one_cycle_allZeroPolicy {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hU_0 : (mdpPolicyTransitionMatrix P (allZeroPolicy S)).IsUnichain)
    (hAp : ∀ x ∈ hU_0.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      0 < (mdpPolicyTransitionMatrix P (allZeroPolicy S) ^ k) x x)
    {CStar : List S} (hCStar : IsCycleUnderPolicy P π CStar)
    (hCStar_sub : ∀ s ∈ CStar, s ∈ hU_π.uniqueClosedClass ∩ hU_0.uniqueClosedClass)
    (hCStar_act : ∀ i : Fin CStar.length,
      0 < π CStar[i.val] 0 ∧
        0 < P CStar[i.val] 0 (CStar[(i.val + 1) % CStar.length]'(Nat.mod_lt _ i.pos))) :
    HasFiniteSyncTime hP hπ := by
  have hU_0' :
      (mdpPolicyTransitionMatrix P
        (deterministicPolicyMatrix (fun _ : S ↦ (0 : Fin 2)))).IsUnichain := by
    simpa only [deterministicPolicyMatrix_const_zero_eq_allZeroPolicy] using hU_0
  have hAp' : ∀ x ∈ hU_0'.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      0 < (mdpPolicyTransitionMatrix P
        (deterministicPolicyMatrix (fun _ : S ↦ (0 : Fin 2))) ^ k) x x := by
    simpa only [deterministicPolicyMatrix_const_zero_eq_allZeroPolicy] using hAp
  have hCStar_sub' : ∀ s ∈ CStar, s ∈ hU_π.uniqueClosedClass ∩ hU_0'.uniqueClosedClass := by
    simpa only [deterministicPolicyMatrix_const_zero_eq_allZeroPolicy] using hCStar_sub
  exact hasFiniteSyncTime_of_one_cycle_const_action hP hπ hU_π 0 hU_0' hAp' hCStar hCStar_sub'
    hCStar_act

/-- One-cycle aperiodic synchronization criterion in a unichain MDP `P` stated with respect to
`allZeroPolicy S` with `P^{π_0}` aperiodic on its unique recurrent class. -/
theorem hasFiniteSyncTime_of_one_cycle_isUnichainMDP_allZeroPolicy {P : S → Fin 2 → S → ℝ}
    (hU : IsUnichainMDP P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (hAp : ∀ x ∈
      (hU.isUnichain_stochastic (isStochasticMatrix_allZeroPolicy S)).uniqueClosedClass,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        0 < (mdpPolicyTransitionMatrix P (allZeroPolicy S) ^ k) x x)
    {CStar : List S} (hCStar : IsCycleUnderPolicy P π CStar)
    (hCStar_sub : ∀ s ∈ CStar, s ∈ (hU.isUnichain_stochastic hπ).uniqueClosedClass ∩
      (hU.isUnichain_stochastic (isStochasticMatrix_allZeroPolicy S)).uniqueClosedClass)
    (hCStar_act : ∀ i : Fin CStar.length,
      0 < π CStar[i.val] 0 ∧
        0 < P CStar[i.val] 0 (CStar[(i.val + 1) % CStar.length]'(Nat.mod_lt _ i.pos))) :
    HasFiniteSyncTime hU.isMDPTransitionKernel hπ :=
  hasFiniteSyncTime_of_one_cycle_allZeroPolicy hU.isMDPTransitionKernel hπ
    (hU.isUnichain_stochastic hπ)
    (hU.isUnichain_stochastic (isStochasticMatrix_allZeroPolicy S))
    hAp hCStar hCStar_sub hCStar_act

end OneCycleSynchronization

/-! ### Part 4: Strictly Positive Transition Kernel (Appendix G.1) -/

section PositiveKernelSynchronization

/-- Any MDP transition kernel on a nonempty finite state space with strictly positive entries
`0 < P s a s'` for all `s, a, s'` is a unichain MDP. -/
theorem isUnichainMDP_of_pos {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P)
    (hpos : ∀ (s : S) (a : Fin 2) (s' : S), 0 < P s a s') : IsUnichainMDP P := by
  rw [isUnichainMDP_iff]
  refine ⟨hP, fun d ↦ ?_⟩
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix hP
    (isStochasticMatrix_deterministicPolicyMatrix d)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨Classical.arbitrary S, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  exact hpos x (d x) (Classical.arbitrary S)

/-- Strictly positive transition-kernel synchronization criterion: if `0 < P s a s'` for all
`s, a, s'`, then two arms from any initial pair `(s, sHat)` synchronize in a single step with
positive probability, so `HasFiniteSyncTime hP hπ` holds for every stochastic policy `π`. -/
theorem hasFiniteSyncTime_of_pos {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hpos : ∀ (s : S) (a : Fin 2) (s' : S), 0 < P s a s') : HasFiniteSyncTime hP hπ := by
  refine hasFiniteSyncTime_of_forall_reflTransGen_lfStep hP hπ fun s sHat ↦ ⟨s, ?_⟩
  obtain ⟨a, ha⟩ := exists_action_pos_of_isStochasticMatrix hπ sHat
  exact Relation.ReflTransGen.single ((lfStep_iff _ _ _ _).mpr ⟨a, ha, hpos s a s, hpos sHat a s⟩)

end PositiveKernelSynchronization

end Papers.arxiv_2306_00196
