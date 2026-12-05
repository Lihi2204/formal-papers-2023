module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Preserving Sparsity and Privacy in
   Straggler-Resilient Distributed Matrix Computations", arXiv:2308.04331 (v1),
   https://arxiv.org/abs/2308.04331. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04331.WeightBound
public import Papers.arxiv_2308_04331.SparseScheme

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled Source Discrepancies and Repaired Bounds

Formalization under standard Lean axioms of concrete counterexamples and repaired bounds for
the compiled source discrepancies in `arXiv:2308.04331v1` (`Submission.tex` and
`matrixvector_n_6_new.tex`).

## Main declarations

* `Papers.«arxiv-2308.04331».w0CyclicSupport`: cyclic block-column support assignment on the first
  worker partition $\mathcal{W}_0$.
* `Papers.«arxiv-2308.04331».eq_m1_counterexample_m0_zero`: explicit counterexample at $k_A = 4$,
  $s = 2$, $U_0 = \emptyset$ ($m_0 = 0$) to the unguarded cyclic union lower bound
  $|\mathcal{A}_0| \ge \min(m_0 + \omega_A - 1, k_A)$.
* `Papers.«arxiv-2308.04331».eq_m1_equality_counterexample_noncontiguous`: explicit counterexample
  at $k_A = 4$, $s = 2$, $U_0 = \{0, 2\}$ showing strict inequality $|\mathcal{A}_0| = 4 > 3$
  on non-contiguous subsets.
* `Papers.«arxiv-2308.04331».eq_m1_repaired_and_lemma1_m0_zero`: repaired cyclic union lower bound
  for $m_0 \ge 1$ together with the single-worker union lower bound handling $m_0 = 0$ and
  $1 \le m_1 \le \hat{\omega}_A - 1$.
* `Papers.«arxiv-2308.04331».fig1WorkerSupport`,
  `Papers.«arxiv-2308.04331».fig1_ne_alg1_at_w4_w5`,
  `Papers.«arxiv-2308.04331».alg1_and_fig1_both_hall_resilient`: support assignment depicted in
  the $n = 6, k_A = 4, s = 2$ diagram, its discrepancy at workers $W_4$ and $W_5$ against the
  general block-partition rule, and proof that both assignments satisfy Hall's condition and admit
  homogeneous weight-$2$ encoding matrices resilient to $s = 2$ stragglers.
* `Papers.«arxiv-2308.04331».appendix_claim1_step_counterexample`,
  `Papers.«arxiv-2308.04331».appendix_claim1_repaired_inequality`: counterexample showing that
  $s - m_1 < s - \lfloor \rho \rfloor$ alone does not force intersection without
  $s - m_1 < \lfloor \rho \rfloor$, and the repaired pigeonhole inequality
  $s + 1 - \hat{\omega}_A \le \lfloor s \hat{\omega}_A / k_A \rfloor$.

## Source correspondence

* `arXiv:2308.04331v1` (`Submission.tex` & `matrixvector_n_6_new.tex`):
  * Section IV-A, Eq. `\eqref{eq:m1}` and Lemma 1 (`\label{lem:hall}`): `w0CyclicSupport`,
    `eq_m1_counterexample_m0_zero`, `eq_m1_equality_counterexample_noncontiguous`,
    `eq_m1_repaired_and_lemma1_m0_zero`.
  * Section III, Figure 1 (`\label{matvec6_new}`) vs Section IV, Algorithm 1
    (`\label{Alg:New_matvec}`) & Example 2: `fig1WorkerSupport`, `fig1_ne_alg1_at_w4_w5`,
    `alg1_and_fig1_both_hall_resilient`.
  * Appendix A (`\label{app:proofclaim1}`): `appendix_claim1_step_counterexample`,
    `appendix_claim1_repaired_inequality`.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2308_04331

private lemma optWeight_4_2 : optWeight 4 2 = 2 := by
  rw [optWeight_eq_div (by decide)]

private lemma alg1Support_4_2_eq (w : Fin 6) :
    alg1Support 4 2 w =
      (Finset.range 2).image (fun j ↦
        ⟨((if (w : ℕ) < 4 then (w : ℕ) else (w : ℕ) * 2) + j) % 4,
          Nat.mod_lt _ (by decide)⟩) := by
  rw [alg1Support_def, dite_eq_left_of_eq_true (eq_true (by decide : 0 < 4)), optWeight_4_2]

/-! ### Discrepancy 1: Cyclic union lower bound at empty and non-contiguous subsets -/

/-- Block-column support assigned to worker `i` in the first worker partition `Fin k_A` under
the cyclic-and-block sparse coding scheme. -/
def w0CyclicSupport (k_A s : ℕ) (i : Fin k_A) : Finset (Fin k_A) :=
  alg1Support k_A s ⟨i.1, by omega⟩

/-- Defining equation for `w0CyclicSupport`. -/
theorem w0CyclicSupport_def (k_A s : ℕ) (i : Fin k_A) :
    w0CyclicSupport k_A s i = alg1Support k_A s ⟨i.1, by omega⟩ := rfl

/-- Membership characterization for `w0CyclicSupport` when `1 ≤ k_A`. -/
@[simp, grind =]
theorem mem_w0CyclicSupport_iff {k_A s : ℕ} (hk : 1 ≤ k_A) (i q : Fin k_A) :
    q ∈ w0CyclicSupport k_A s i ↔
      ∃ j < optWeight k_A s, (i.1 + j) % k_A = q.1 :=
  mem_alg1Support_left_iff hk i q

private lemma w0CyclicSupport_4_2_eq (i : Fin 4) :
    w0CyclicSupport 4 2 i =
      (Finset.range 2).image (fun j ↦ ⟨(i.1 + j) % 4, Nat.mod_lt _ (by decide)⟩) := by
  rw [w0CyclicSupport_def, alg1Support_4_2_eq]
  have hi : (⟨i.1, by omega⟩ : Fin 6).1 < 4 := i.isLt
  simp [hi]

/-- Counterexample at `k_A = 4`, `s = 2` (so `optWeight 4 2 = 2`) and `U₀ = ∅` (`#U₀ = 0`,
corresponding to choosing `m = 1` worker `{W_4}` from the second partition with
`m_1 = 1 ≤ optWeight 4 2 - 1`): the union of supports over `U₀` has cardinality `0`, whereas
`min (#U₀ + optWeight 4 2 - 1) 4 = 1`. -/
theorem eq_m1_counterexample_m0_zero :
    let U₀ : Finset (Fin 4) := ∅
    #(U₀.biUnion (w0CyclicSupport 4 2)) = 0 ∧
      min (#U₀ + optWeight 4 2 - 1) 4 = 1 ∧
      ¬ (min (#U₀ + optWeight 4 2 - 1) 4 ≤ #(U₀.biUnion (w0CyclicSupport 4 2))) := by
  dsimp only
  rw [optWeight_4_2]
  simp

/-- Counterexample at `k_A = 4`, `s = 2` and non-contiguous subset `U₀ = {0, 2}` (`#U₀ = 2`):
the union of cyclic supports covers all `4` block-columns, whereas
`min (#U₀ + optWeight 4 2 - 1) 4 = 3`, refuting equality on non-contiguous subsets. -/
theorem eq_m1_equality_counterexample_noncontiguous :
    let U₀ : Finset (Fin 4) := {0, 2}
    #(U₀.biUnion (w0CyclicSupport 4 2)) = 4 ∧
      min (#U₀ + optWeight 4 2 - 1) 4 = 3 ∧
      #(U₀.biUnion (w0CyclicSupport 4 2)) ≠ min (#U₀ + optWeight 4 2 - 1) 4 := by
  dsimp only
  have hbi :
      (({0, 2} : Finset (Fin 4)).biUnion (w0CyclicSupport 4 2)) =
        ({0, 2} : Finset (Fin 4)).biUnion (fun i ↦
          (Finset.range 2).image (fun j ↦ ⟨(i.1 + j) % 4, Nat.mod_lt _ (by decide)⟩)) :=
    Finset.biUnion_congr rfl fun i _ ↦ w0CyclicSupport_4_2_eq i
  rw [hbi, optWeight_4_2]
  decide

/-- Repaired cyclic union lower bound and empty-first-part Hall step: for `1 ≤ k_A`, every
nonempty subset `U₀` of `Fin k_A` satisfies
`min (#U₀ + optWeight k_A s - 1) k_A ≤ #(U₀.biUnion (w0CyclicSupport k_A s))`, while when
`#U₀ = 0` and `1 ≤ #U₁ ≤ optWeight k_A s - 1`, we have `#U₀ + #U₁ < optWeight k_A s` and a single
worker in `U₁` already covers `optWeight k_A s` block-columns. -/
theorem eq_m1_repaired_and_lemma1_m0_zero {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ) :
    (∀ U₀ : Finset (Fin k_A), 1 ≤ #U₀ →
      min (#U₀ + optWeight k_A s - 1) k_A ≤ #(U₀.biUnion (w0CyclicSupport k_A s))) ∧
    (∀ (U₀ : Finset (Fin k_A)) (U₁ : Finset (Fin s)),
      #U₀ = 0 → 1 ≤ #U₁ → #U₁ ≤ optWeight k_A s - 1 →
        #U₀ + #U₁ < optWeight k_A s ∧
        #U₁ < optWeight k_A s ∧
        optWeight k_A s ≤
          #(U₁.biUnion fun r : Fin s ↦ alg1Support k_A s ⟨k_A + r.1, by omega⟩)) := by
  refine ⟨fun U₀ hU₀ ↦ ?_, fun U₀ U₁ hU₀ hU₁_pos hU₁_le ↦ ?_⟩
  · have hW0 := card_biUnion_W0_ge_of_pos hk (one_le_optWeight hk s) (optWeight_le_left hk s) hU₀
    have hbi :
        (U₀.biUnion fun i ↦
          (Finset.range (optWeight k_A s)).image
            (fun j ↦ (⟨(i.1 + j) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A))) =
          U₀.biUnion (w0CyclicSupport k_A s) := by
      refine Finset.biUnion_congr rfl fun i _ ↦ ?_
      rw [w0CyclicSupport_def, alg1Support_def,
        dite_eq_left_of_eq_true (eq_true (by omega : 0 < k_A))]
      have hi : (⟨i.1, by omega⟩ : Fin (k_A + s)).1 < k_A := i.isLt
      simp [hi]
    rwa [hbi] at hW0
  · have hω1 : 1 ≤ optWeight k_A s := one_le_optWeight hk s
    obtain ⟨r, hr⟩ : U₁.Nonempty := Finset.card_pos.mp hU₁_pos
    have hsub : alg1Support k_A s ⟨k_A + r.1, by omega⟩ ⊆
        U₁.biUnion fun r' : Fin s ↦ alg1Support k_A s ⟨k_A + r'.1, by omega⟩ :=
      Finset.subset_biUnion_of_mem
        (fun r' : Fin s ↦ alg1Support k_A s ⟨k_A + r'.1, by omega⟩) hr
    have hcard : optWeight k_A s ≤
        #(U₁.biUnion fun r' : Fin s ↦ alg1Support k_A s ⟨k_A + r'.1, by omega⟩) :=
      (card_alg1Support hk s ⟨k_A + r.1, by omega⟩).symm.trans_le (Finset.card_le_card hsub)
    exact ⟨by omega, by omega, hcard⟩

/-! ### Discrepancy 2: Six-worker diagram support vs general block-partition formula -/

/-- Block-column support assignment depicted in the `n = 6`, `k_A = 4`, `s = 2` diagram:
`0 ↦ {0, 1}`, `1 ↦ {1, 2}`, `2 ↦ {2, 3}`, `3 ↦ {3, 0}`, `4 ↦ {0, 2}`, and `5 ↦ {1, 3}`. -/
def fig1WorkerSupport (w : Fin 6) : Finset (Fin 4) :=
  match w with
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {1, 2}
  | ⟨2, _⟩ => {2, 3}
  | ⟨3, _⟩ => {3, 0}
  | ⟨4, _⟩ => {0, 2}
  | ⟨5, _⟩ => {1, 3}

/-- Defining equation for `fig1WorkerSupport`. -/
theorem fig1WorkerSupport_def (w : Fin 6) :
    fig1WorkerSupport w =
      match w with
      | ⟨0, _⟩ => {0, 1}
      | ⟨1, _⟩ => {1, 2}
      | ⟨2, _⟩ => {2, 3}
      | ⟨3, _⟩ => {3, 0}
      | ⟨4, _⟩ => {0, 2}
      | ⟨5, _⟩ => {1, 3} := rfl

/-- Every worker in `fig1WorkerSupport` combines exactly `2` block-columns. -/
@[simp, grind =]
theorem card_fig1WorkerSupport (w : Fin 6) : #(fig1WorkerSupport w) = 2 := by
  fin_cases w <;> decide

/-- Membership characterization for `fig1WorkerSupport`. -/
@[simp, grind =]
theorem mem_fig1WorkerSupport_iff (w : Fin 6) (q : Fin 4) :
    q ∈ fig1WorkerSupport w ↔
      (w.1 < 4 ∧ (q.1 = w.1 ∨ q.1 = (w.1 + 1) % 4)) ∨
        (w.1 = 4 ∧ (q.1 = 0 ∨ q.1 = 2)) ∨
        (w.1 = 5 ∧ (q.1 = 1 ∨ q.1 = 3)) := by
  fin_cases w <;> fin_cases q <;> decide

/-- At `k_A = 4` and `s = 2`, the general cyclic-and-block rule `alg1Support 4 2` assigns
`{0, 1}` to `W_4` and `{2, 3}` to `W_5`, whereas the six-worker diagram assigns `{0, 2}` to `W_4`
and `{1, 3}` to `W_5`. -/
theorem fig1_ne_alg1_at_w4_w5 :
    (alg1Support 4 2 ⟨4, by decide⟩ = {0, 1} ∧
      fig1WorkerSupport ⟨4, by decide⟩ = {0, 2} ∧
      alg1Support 4 2 ⟨4, by decide⟩ ≠ fig1WorkerSupport ⟨4, by decide⟩) ∧
    (alg1Support 4 2 ⟨5, by decide⟩ = {2, 3} ∧
      fig1WorkerSupport ⟨5, by decide⟩ = {1, 3} ∧
      alg1Support 4 2 ⟨5, by decide⟩ ≠ fig1WorkerSupport ⟨5, by decide⟩) := by
  have h4 : alg1Support 4 2 ⟨4, by decide⟩ = {0, 1} := by
    rw [alg1Support_4_2_eq]
    decide
  have h5 : alg1Support 4 2 ⟨5, by decide⟩ = {2, 3} := by
    rw [alg1Support_4_2_eq]
    decide
  rw [h4, h5]
  decide

/-- Both `alg1Support 4 2` and `fig1WorkerSupport` satisfy Hall's marriage condition on every subset
of at most `4` workers and admit homogeneous weight-`2` encoding matrices over any infinite field
`F` that are resilient to `s = 2` stragglers. -/
theorem alg1_and_fig1_both_hall_resilient
    {F : Type*} [Field F] [Infinite F] (t c : ℕ) :
    (∀ U : Finset (Fin 6), #U ≤ 4 → #U ≤ #(U.biUnion (alg1Support 4 2))) ∧
    (∀ U : Finset (Fin 6), #U ≤ 4 → #U ≤ #(U.biUnion fig1WorkerSupport)) ∧
    (∃ C : Matrix (Fin 6) (Fin 4) F,
      (∀ w, workerSupport C w = alg1Support 4 2 w) ∧
      HasHomogeneousWeight C 2 ∧
      IsStragglerResilient F t c 4 6 C 2) ∧
    (∃ C : Matrix (Fin 6) (Fin 4) F,
      (∀ w, workerSupport C w = fig1WorkerSupport w) ∧
      HasHomogeneousWeight C 2 ∧
      IsStragglerResilient F t c 4 6 C 2) := by
  have hhall_alg1 : ∀ U : Finset (Fin 6), #U ≤ 4 → #U ≤ #(U.biUnion (alg1Support 4 2)) :=
    alg1_hall_condition (by decide : 1 ≤ 4) 2
  have hhall_fig1 : ∀ U : Finset (Fin 6), #U ≤ 4 → #U ≤ #(U.biUnion fig1WorkerSupport) := by
    decide
  refine ⟨hhall_alg1, hhall_fig1, ?_, ?_⟩
  · obtain ⟨C, hsupp, hwt, hres⟩ :=
      exists_alg1_isStragglerResilient (F := F) t c (by decide : 1 ≤ 4) 2
    rw [optWeight_4_2] at hwt
    exact ⟨C, hsupp, hwt, hres⟩
  · obtain ⟨C, hsupp, hres⟩ := exists_matrixOfSupport_isStragglerResilient F t c
      (by decide : 4 ≤ 6) fig1WorkerSupport
      (fun I hI U hUI ↦ hhall_fig1 U ((Finset.card_le_card hUI).trans_eq hI))
    refine ⟨C, hsupp, ?_, hres⟩
    rw [hasHomogeneousWeight_iff]
    intro w
    rw [hsupp w, card_fig1WorkerSupport w]

/-! ### Discrepancy 3: Pigeonhole inequality in the second-partition coverage proof -/

/-- Counterexample showing that `s - m_1 < s - floor_rho` alone does not force a subset `U₁` of
size `m_1` to intersect a participating set `F_q` of size at least `floor_rho` inside `Fin s`:
for `s = 5`, `floor_rho = 2`, `m_1 = 3`, `F_q = {0, 1}`, and `U₁ = {2, 3, 4}`, we have
`s - m_1 = 2 < 3 = s - floor_rho`, yet `¬ (s - m_1 < floor_rho)` and `F_q` is disjoint from `U₁`. -/
theorem appendix_claim1_step_counterexample :
    let s : ℕ := 5
    let floor_rho : ℕ := 2
    let m_1 : ℕ := 3
    let F_q : Finset (Fin 5) := {0, 1}
    let U₁ : Finset (Fin 5) := {2, 3, 4}
    #F_q = 2 ∧
      floor_rho ≤ #F_q ∧
      #U₁ = m_1 ∧
      s - m_1 < s - floor_rho ∧
      ¬ (s - m_1 < floor_rho) ∧
      Disjoint F_q U₁ ∧
      #(F_q ∩ U₁) = 0 := by
  decide

/-- Repaired pigeonhole inequality for the second worker partition: for all `1 ≤ k_A` and `s : ℕ`,
setting `ω := optWeight k_A s`, we have `s + 1 - ω ≤ (s * ω) / k_A`, and consequently
`s + 1 ≤ (s * ω) / k_A + m_1` and `s < (s * ω) / k_A + m_1` whenever `ω ≤ m_1`. -/
theorem appendix_claim1_repaired_inequality {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ) :
    let ω := optWeight k_A s
    s + 1 - ω ≤ (s * ω) / k_A ∧
      ∀ m_1 : ℕ, ω ≤ m_1 → s + 1 ≤ (s * ω) / k_A + m_1 ∧ s < (s * ω) / k_A + m_1 := by
  dsimp only
  set ω := optWeight k_A s
  have hceil_mul : k_A * (s + 1) ≤ ω * (k_A + s) := by
    have hq_le : ((k_A * (s + 1) : ℚ)) / (k_A + s) ≤ ω := Nat.le_ceil _
    have hk_pos : (0 : ℚ) < k_A := by exact_mod_cast hk
    have hden : (0 : ℚ) < k_A + s := by positivity
    rw [div_le_iff₀ hden] at hq_le
    exact_mod_cast hq_le
  have hdiv : s + 1 - ω ≤ (s * ω) / k_A := by
    by_cases hsw : s + 1 ≤ ω
    · rw [Nat.sub_eq_zero_of_le hsw]
      exact Nat.zero_le _
    · have hsub_mul : (s + 1 - ω) * k_A ≤ s * ω := by
        rw [Nat.sub_mul]
        have hmul_eq : (s + 1) * k_A = k_A * (s + 1) := mul_comm _ _
        have hmul_eq2 : ω * (k_A + s) = ω * k_A + s * ω := by ring
        have hle' : (s + 1) * k_A ≤ ω * k_A + s * ω := by linarith
        omega
      exact (Nat.le_div_iff_mul_le hk).2 hsub_mul
  exact ⟨hdiv, fun m_1 hm ↦ ⟨by omega, by omega⟩⟩

end Papers.arxiv_2308_04331

end
