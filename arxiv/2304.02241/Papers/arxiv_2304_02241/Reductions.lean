module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Ting Lin, "A Note on Quantum Phase
   Estimation", arXiv:2304.02241, https://arxiv.org/abs/2304.02241. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02241.MainTheorem
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Reductions and Phase Estimation Query Lower Bounds

This module formalizes the reductions between phase estimation, average-input phase estimation,
and phase distinguishing, together with all query lower bound corollaries of Yao-Ting Lin,
*A Note on Quantum Phase Estimation* (`arXiv:2304.02241`):

* **Lemma 2.6 (`lem:red_1`, `main.tex:940-942`)**: `avgEstimatesPhase_of_estimatesPhase` (and
  `lemma_red_1_floor` for `N = ⌊1 / (2ε)⌋₊` when `0 < ε ≤ 1 / 2`).
* **Lemma 2.7 (`lem:red_2`, `main.tex:944-946`)**:
  - `lem_red_2_literal_counterexample`: public standard-Lean-axioms counterexample showing that the
    literal statement with `N = ⌊1 / (2ε)⌋₊` fails when `1 / (2ε) ∈ ℤ_{≥ 2}` (specifically at
    `ε = 1 / 4`, `N = 2`, `p = 1`, `q = 0`, where outputting `1 / 4` succeeds on both `θ₀ = 0` and
    `θ₁ = 1 / 2` with probability `1`, whereas no `0`-query algorithm can `1`-solve `PD_2`).
  - `solvesPD_of_avgEstimatesPhase`: sharp repair requiring `ε < 1 / (2N)`, rounding the output
    via `roundPhase N est = (⌊N * est + 1 / 2⌋ : ℤ)`.
  - `solvesPD_phaseGridSize_of_avgEstimatesPhase` (`N = ⌈1 / (2ε)⌉₊ - 1` for all `0 < ε < 1 / 2`)
    and `solvesPD_floor_of_avgEstimatesPhase` (`N = ⌊1 / (2ε)⌋₊` when `1 / (2ε) ∉ ℕ`).
* **Corollary 3.4 (`cor:AvPE`, `main.tex:1026-1028`)**: `cor_avPE_tradeoff` and `cor_avPE_omega`.
* **Corollary 3.3 (`cor:PE`, `main.tex:1022-1024`) & Intro Theorems 1.1–1.2
  (`thm:main:restated:1`, `main.tex:796-806`)**: `cor_PE_tradeoff`, `cor_PE_omega`, and
  `thm_tradeoff_pos`.
* **Theorem 3.1 (`thm:PE_lower`, `main.tex:1008-1010`, Nayak–Wu 1999)**: `thm_PE_lower_nayak_wu`,
  derived directly from `cor_PE_tradeoff`.

## Main definitions

* `Papers.arxiv_2304_02241.roundPhase`: rounding `est ↦ (⌊N * est + 1 / 2⌋ : ZMod N)`.
* `Papers.arxiv_2304_02241.phaseGridSize`: repaired grid size `⌈1 / (2ε)⌉₊ - 1`.

## Main results

* `Papers.arxiv_2304_02241.avgEstimatesPhase_of_estimatesPhase`: Lemma 2.6 (`lem:red_1`).
* `Papers.arxiv_2304_02241.lem_red_2_literal_counterexample`: counterexample to the literal
  `N = ⌊1 / (2ε)⌋₊` statement of Lemma 2.7 (`lem:red_2`).
* `Papers.arxiv_2304_02241.solvesPD_of_avgEstimatesPhase`: sharp repaired Lemma 2.7.
* `Papers.arxiv_2304_02241.cor_avPE_tradeoff`, `Papers.arxiv_2304_02241.cor_avPE_omega`:
  Corollary 3.4 (`cor:AvPE`).
* `Papers.arxiv_2304_02241.cor_PE_tradeoff`, `Papers.arxiv_2304_02241.cor_PE_omega`,
  `Papers.arxiv_2304_02241.thm_tradeoff_pos`: Corollary 3.3 (`cor:PE`) and Theorems 1.1–1.2.
* `Papers.arxiv_2304_02241.thm_PE_lower_nayak_wu`: Theorem 3.1 (`thm:PE_lower`).
-/

public section

namespace Papers.arxiv_2304_02241

open Finset Cslib.Quantum

section Rounding

/-- Round a real phase estimate `est` to the nearest `y / N` in `ZMod N` via
`⌊N * est + 1 / 2⌋ mod N` (`main.tex:939`). -/
noncomputable def roundPhase (N : ℕ) (est : ℝ) : ZMod N :=
  ((⌊(N : ℝ) * est + 1 / 2⌋ : ℤ) : ZMod N)

/-- If `|est - y / N| < 1 / (2N)`, then `roundPhase N est = y` (`main.tex:939`). -/
theorem roundPhase_eq_of_abs_sub_lt {N : ℕ} [NeZero N] {y : ZMod N} {est : ℝ}
    (h : |est - (y.val : ℝ) / N| < 1 / (2 * (N : ℝ))) :
    roundPhase N est = y := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  rw [abs_lt] at h
  have hmul_lo : -(1 / 2 : ℝ) < (N : ℝ) * (est - (y.val : ℝ) / N) := by
    have := mul_lt_mul_of_pos_left h.1 hNpos
    have hrhs : (N : ℝ) * -(1 / (2 * (N : ℝ))) = -(1 / 2 : ℝ) := by field_simp [hNne]
    linarith
  have hmul_hi : (N : ℝ) * (est - (y.val : ℝ) / N) < 1 / 2 := by
    have := mul_lt_mul_of_pos_left h.2 hNpos
    have hrhs : (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 / 2 := by field_simp [hNne]
    linarith
  have hexp : (N : ℝ) * (est - (y.val : ℝ) / N) = (N : ℝ) * est - (y.val : ℝ) := by
    field_simp [hNne]
  have hfloor : ⌊(N : ℝ) * est + 1 / 2⌋ = (y.val : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  unfold roundPhase
  rw [hfloor, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Repaired phase-distinguishing grid size `⌈1 / (2ε)⌉₊ - 1`, which satisfies
`1 ≤ N < 1 / (2ε)` and `1 / (4ε) ≤ N` for every `0 < ε < 1 / 2`. -/
noncomputable def phaseGridSize (ε : ℝ) : ℕ :=
  ⌈(1 : ℝ) / (2 * ε)⌉₊ - 1

/-- For `0 < ε < 1 / 2`, `1 ≤ phaseGridSize ε`. -/
theorem one_le_phaseGridSize {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    1 ≤ phaseGridSize ε := by
  have hgt : (1 : ℝ) < 1 / (2 * ε) := by
    rw [one_lt_div (by positivity)]
    linarith
  have hceil : 1 < ⌈(1 : ℝ) / (2 * ε)⌉₊ := Nat.lt_ceil.mpr (by simpa using hgt)
  unfold phaseGridSize
  omega

/-- For `0 < ε < 1 / 2`, `ε < 1 / (2 * phaseGridSize ε)`. -/
theorem lt_inv_two_mul_phaseGridSize {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ε < 1 / (2 * (phaseGridSize ε : ℝ)) := by
  have h1 : 1 ≤ phaseGridSize ε := one_le_phaseGridSize hε0 hε
  have hNpos : (0 : ℝ) < (phaseGridSize ε : ℝ) := by exact_mod_cast (by omega : 0 < phaseGridSize ε)
  have hceil_pos : 1 ≤ ⌈(1 : ℝ) / (2 * ε)⌉₊ := by
    unfold phaseGridSize at h1
    omega
  have hceil_lt : (⌈(1 : ℝ) / (2 * ε)⌉₊ : ℝ) < 1 / (2 * ε) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hNlt : (phaseGridSize ε : ℝ) < 1 / (2 * ε) := by
    unfold phaseGridSize
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith
  rw [lt_div_iff₀ (by positivity)]
  have hmul := mul_lt_mul_of_pos_right hNlt (show (0 : ℝ) < 2 * ε by positivity)
  have hcancel : (1 / (2 * ε)) * (2 * ε) = 1 := by field_simp [ne_of_gt hε0]
  linarith

/-- For `0 < ε < 1 / 2`, `1 / (4ε) ≤ phaseGridSize ε`. -/
theorem inv_four_mul_le_phaseGridSize {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    1 / (4 * ε) ≤ (phaseGridSize ε : ℝ) := by
  have h1 : 1 ≤ phaseGridSize ε := one_le_phaseGridSize hε0 hε
  have hceil_pos : 1 ≤ ⌈(1 : ℝ) / (2 * ε)⌉₊ := by
    unfold phaseGridSize at h1
    omega
  have hle_ceil : (1 : ℝ) / (2 * ε) ≤ (⌈(1 : ℝ) / (2 * ε)⌉₊ : ℝ) := Nat.le_ceil _
  have hcast : (phaseGridSize ε : ℝ) = (⌈(1 : ℝ) / (2 * ε)⌉₊ : ℝ) - 1 := by
    unfold phaseGridSize
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
  by_cases hle2 : (1 : ℝ) / (2 * ε) ≤ 2
  · have hq : 1 / (4 * ε) ≤ 1 := by
      have : 1 / (4 * ε) = (1 / (2 * ε)) / 2 := by ring
      linarith
    have h1r : (1 : ℝ) ≤ (phaseGridSize ε : ℝ) := by exact_mod_cast h1
    linarith
  · push Not at hle2
    have hhalf : 1 / (4 * ε) = (1 / (2 * ε)) / 2 := by ring
    linarith

end Rounding

section Reductions

variable {τ ω : Type*} [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]

/-- **Lemma 2.6 (`lem:red_1`, `main.tex:940-942`)**: if `alg` with input-state preparation `init`
`(ε, p)`-estimates the phase, then `alg` `(ε, p)`-average estimates the phase under
`uniformPhaseDist N u hu` for every `N ≥ 1`. -/
theorem avgEstimatesPhase_of_estimatesPhase {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (init : (v : EuclideanSpace ℂ τ) → ‖v‖ = 1 → EuclideanSpace ℂ ((Bool × τ) × ω))
    (hinit : ‖init u hu‖ = 1) {ε p : ℝ} (hest : EstimatesPhase alg init ε p) :
    AvgEstimatesPhase (uniformPhaseDist N u hu) u alg (init u hu) hinit ε p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [avgEstimatesPhase_iff, avgEstProb_uniformPhaseDist]
  rw [estimatesPhase_iff] at hest
  have hpoint : ∀ y : ZMod N,
      p ≤ alg.probEvent (phaseUnitary N u hu y) (init u hu)
        (fun est => |est - (y.val : ℝ) / N| ≤ ε) := fun y =>
    hest (phaseUnitary N u hu y) u ((y.val : ℝ) / N) (phaseUnitary_isPhaseEigenstate N u hu y)
  calc p = (N : ℝ)⁻¹ * ∑ _y : ZMod N, p := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
    _ ≤ (N : ℝ)⁻¹ * ∑ y : ZMod N,
          alg.probEvent (phaseUnitary N u hu y) (init u hu)
            (fun est => |est - (y.val : ℝ) / N| ≤ ε) := by
          gcongr with y _
          exact hpoint y

/-- For `0 < ε ≤ 1 / 2`, `⌊1 / (2ε)⌋₊` is nonzero. -/
theorem neZero_floor_inv_two_mul {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    NeZero ⌊(1 : ℝ) / (2 * ε)⌋₊ := by
  have h1 : (1 : ℝ) ≤ 1 / (2 * ε) := by
    rw [one_le_div (by positivity)]
    linarith
  have hpos : 1 ≤ ⌊(1 : ℝ) / (2 * ε)⌋₊ := Nat.le_floor (by simpa using h1)
  exact ⟨by omega⟩

/-- For `0 < ε < 1 / 2`, `phaseGridSize ε` is nonzero. -/
theorem neZero_phaseGridSize {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    NeZero (phaseGridSize ε) := by
  have h1 : 1 ≤ phaseGridSize ε := one_le_phaseGridSize hε0 hε
  exact ⟨by omega⟩

/-- Specialization of Lemma 2.6 (`lem:red_1`, `main.tex:940-942`) to `N = ⌊1 / (2ε)⌋₊` for
`0 < ε ≤ 1 / 2`. -/
theorem lemma_red_1_floor {q : ℕ} {ε p : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (init : (v : EuclideanSpace ℂ τ) → ‖v‖ = 1 → EuclideanSpace ℂ ((Bool × τ) × ω))
    (hinit : ‖init u hu‖ = 1) (hest : EstimatesPhase alg init ε p) :
    ∃ (N : ℕ) (_ : NeZero N), N = ⌊(1 : ℝ) / (2 * ε)⌋₊ ∧
      AvgEstimatesPhase (uniformPhaseDist N u hu) u alg (init u hu) hinit ε p := by
  have : NeZero ⌊(1 : ℝ) / (2 * ε)⌋₊ := neZero_floor_inv_two_mul hε0 hε
  exact ⟨⌊(1 : ℝ) / (2 * ε)⌋₊, inferInstance, rfl,
    avgEstimatesPhase_of_estimatesPhase ⌊(1 : ℝ) / (2 * ε)⌋₊ u hu alg init hinit hest⟩

/-- **Sharp Repaired Lemma 2.7 (`lem:red_2`, `main.tex:944-946`)**: for any `N ≥ 1` and tolerance
`ε < 1 / (2N)`, if a `q`-query algorithm `alg` `(ε, p)`-average estimates the phase under
`uniformPhaseDist N u hu`, then the `q`-query algorithm `alg.mapReadout (roundPhase N)` obtained
by rounding its estimate to the closest `y / N` `p`-solves `PD_N`. -/
theorem solvesPD_of_avgEstimatesPhase {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) {ε p : ℝ}
    (hεN : ε < 1 / (2 * (N : ℝ)))
    (havg : AvgEstimatesPhase (uniformPhaseDist N u hu) u alg φ₀ hφ₀ ε p) :
    SolvesPD N u hu (alg.mapReadout (roundPhase N)) φ₀ p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [solvesPD_iff, pdSuccessProb_eq_avg]
  rw [avgEstimatesPhase_iff, avgEstProb_uniformPhaseDist] at havg
  refine havg.trans ?_
  gcongr with y _
  rw [alg.mapReadout_probEvent]
  refine alg.probEvent_mono _ _ fun est hest => ?_
  exact roundPhase_eq_of_abs_sub_lt (lt_of_le_of_lt hest hεN)

/-- Instantiation of repaired Lemma 2.7 (`lem:red_2`) at `N = phaseGridSize ε = ⌈1 / (2ε)⌉₊ - 1`
for every `0 < ε < 1 / 2` (with `NeZero N` witnessed by `neZero_phaseGridSize`). -/
theorem solvesPD_phaseGridSize_of_avgEstimatesPhase {q N : ℕ} [NeZero N] {ε p : ℝ} (hε0 : 0 < ε)
    (hε : ε < 1 / 2) (hN : N = phaseGridSize ε) (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω ℝ q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (hφ₀ : ‖φ₀‖ = 1)
    (havg : AvgEstimatesPhase (uniformPhaseDist N u hu) u alg φ₀ hφ₀ ε p) :
    SolvesPD N u hu (alg.mapReadout (roundPhase N)) φ₀ p := by
  have hεN : ε < 1 / (2 * (N : ℝ)) := by
    rw [hN]
    exact lt_inv_two_mul_phaseGridSize hε0 hε
  exact solvesPD_of_avgEstimatesPhase N u hu alg φ₀ hφ₀ hεN havg

/-- Instantiation of Lemma 2.7 (`lem:red_2`) at the paper's exact floor `N = ⌊1 / (2ε)⌋₊`
whenever `0 < ε < 1 / 2` and `1 / (2ε)` is not an integer. -/
theorem solvesPD_floor_of_avgEstimatesPhase {q N : ℕ} [NeZero N] {ε p : ℝ} (hε0 : 0 < ε)
    (hN : N = ⌊(1 : ℝ) / (2 * ε)⌋₊) (hnonint : ∀ k : ℕ, (1 : ℝ) / (2 * ε) ≠ k)
    (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω ℝ q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (hφ₀ : ‖φ₀‖ = 1)
    (havg : AvgEstimatesPhase (uniformPhaseDist N u hu) u alg φ₀ hφ₀ ε p) :
    SolvesPD N u hu (alg.mapReadout (roundPhase N)) φ₀ p := by
  have hfle : (N : ℝ) ≤ 1 / (2 * ε) := by
    rw [hN]
    exact Nat.floor_le (by positivity)
  have hflt : (N : ℝ) < 1 / (2 * ε) := lt_of_le_of_ne hfle (Ne.symm (hnonint N))
  have hεN : ε < 1 / (2 * (N : ℝ)) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    rw [lt_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hflt (show (0 : ℝ) < 2 * ε by positivity)
    have hcancel : (1 / (2 * ε)) * (2 * ε) = 1 := by field_simp [ne_of_gt hε0]
    linarith
  exact solvesPD_of_avgEstimatesPhase N u hu alg φ₀ hφ₀ hεN havg

end Reductions

section Counterexample

/-- **Counterexample to the literal statement of Lemma 2.7 (`lem:red_2`, `main.tex:944-946`,
`arXiv:2304.02241`)**: at `ε = 1 / 4`, `p = 1`, we have `N = ⌊1 / (2ε)⌋₊ = 2` (so `ε = 1 / (2N)`
rather than `ε < 1 / (2N)`). On the 1-qubit system `Fin 1 → Bool` with `|u⟩ = |0⟩`, the `0`-query
algorithm that deterministically outputs `1 / 4` achieves `(1 / 4, 1)`-average phase estimation
under the uniform distribution over `{U_0, U_1}` (since `|1 / 4 - 0| = 1 / 4 = |1 / 4 - 1 / 2|`),
yet no `0`-query algorithm (and in particular no rounding or postprocessing of its output) can
`1`-solve `PD_2` (every `0`-query algorithm achieves success probability at most `1 / 2 < 1`). -/
theorem lem_red_2_literal_counterexample :
    ⌊(1 : ℝ) / (2 * (1 / 4 : ℝ))⌋₊ = 2 ∧
    ∃ (u : EuclideanSpace ℂ (Fin 1 → Bool)) (hu : ‖u‖ = 1)
      (alg : OracleQuantumAlgorithm (Fin 1 → Bool) Unit ℝ 0)
      (φ₀ : EuclideanSpace ℂ ((Bool × (Fin 1 → Bool)) × Unit))
      (hφ₀ : ‖φ₀‖ = 1),
      AvgEstimatesPhase (uniformPhaseDist 2 u hu) u alg φ₀ hφ₀ (1 / 4) 1 ∧
      (∀ {ω' : Type*} [Fintype ω'] [DecidableEq ω']
        (alg' : OracleQuantumAlgorithm (Fin 1 → Bool) ω' (ZMod 2) 0)
        (φ₀' : EuclideanSpace ℂ ((Bool × (Fin 1 → Bool)) × ω')),
        ‖φ₀'‖ = 1 → ¬ SolvesPD 2 u hu alg' φ₀' 1) ∧
      (∀ f : ℝ → ZMod 2, ¬ SolvesPD 2 u hu (alg.mapReadout f) φ₀ 1) := by
  refine ⟨by norm_num, ?_⟩
  let u : EuclideanSpace ℂ (Fin 1 → Bool) := ket (fun _ => false)
  have hu : ‖u‖ = 1 := Cslib.Quantum.norm_ket _
  let alg : OracleQuantumAlgorithm (Fin 1 → Bool) Unit ℝ 0 :=
    { unitaries := fun _ => 1
      readout := fun _ => (1 / 4 : ℝ) }
  let φ₀ : EuclideanSpace ℂ ((Bool × (Fin 1 → Bool)) × Unit) :=
    ket ((false, fun _ => false), ())
  have hφ₀ : ‖φ₀‖ = 1 := Cslib.Quantum.norm_ket _
  refine ⟨u, hu, alg, φ₀, hφ₀, ?_, ?_, ?_⟩
  · rw [avgEstimatesPhase_iff, avgEstProb_uniformPhaseDist]
    have hprob : ∀ y : ZMod 2,
        alg.probEvent (phaseUnitary 2 u hu y) φ₀
          (fun est => |est - (y.val : ℝ) / ((2 : ℕ) : ℝ)| ≤ 1 / 4) = 1 := fun y => by
      refine alg.probEvent_eq_one_of_forall _ _ hφ₀ fun _ => ?_
      change |(1 / 4 : ℝ) - (y.val : ℝ) / ((2 : ℕ) : ℝ)| ≤ 1 / 4
      have hy : y.val = 0 ∨ y.val = 1 := by
        have := ZMod.val_lt y
        omega
      rcases hy with h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl fun y _ => hprob y]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    norm_num
  · intro ω' _ _ alg' φ₀' hφ₀' hsol
    have hle : (1 : ℝ) ≤ ((0 : ℕ) + 1 : ℝ) / (2 : ℕ) :=
      ((solvesPD_iff 2 u hu alg' φ₀' 1).mp hsol).trans (pdSuccessProb_le 2 u hu alg' φ₀' hφ₀')
    norm_num at hle
  · intro f hsol
    have hle : (1 : ℝ) ≤ ((0 : ℕ) + 1 : ℝ) / (2 : ℕ) :=
      ((solvesPD_iff 2 u hu (alg.mapReadout f) φ₀ 1).mp hsol).trans
        (pdSuccessProb_le 2 u hu (alg.mapReadout f) φ₀ hφ₀)
    norm_num at hle

end Counterexample

section Corollaries

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- **Corollary 3.4 (`cor:AvPE`, explicit trade-off form, `main.tex:1026-1028`)**: for any nonempty
target register `τ`, `ε > 0`, and `p : ℝ`, there exist a unit eigenstate `u` and a distribution `μ`
supported on unitaries sharing eigenstate `u` such that every `q`-query algorithm that
`(ε, p)`-average estimates the phase under `μ` satisfies `p / (4ε) ≤ q + 1`. -/
theorem cor_avPE_tradeoff [Nonempty τ] {ε p : ℝ} (hε : 0 < ε) :
    ∃ (u : EuclideanSpace ℂ τ) (_hu : ‖u‖ = 1) (μ : PMF (Matrix.unitaryGroup τ ℂ)),
      IsSupportedOnEigenstate μ u ∧
      ∀ {ω : Type*} [Fintype ω] [DecidableEq ω] {q : ℕ}
        (alg : OracleQuantumAlgorithm τ ω ℝ q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
        (hφ₀ : ‖φ₀‖ = 1),
        AvgEstimatesPhase μ u alg φ₀ hφ₀ ε p → p / (4 * ε) ≤ (q : ℝ) + 1 := by
  let t₀ : τ := Classical.arbitrary τ
  let u : EuclideanSpace ℂ τ := ket t₀
  have hu : ‖u‖ = 1 := Cslib.Quantum.norm_ket t₀
  by_cases hlt : ε < 1 / 2
  · have h1 : 1 ≤ phaseGridSize ε := one_le_phaseGridSize hε hlt
    have : NeZero (phaseGridSize ε) := ⟨by omega⟩
    refine ⟨u, hu, uniformPhaseDist (phaseGridSize ε) u hu,
      isSupportedOnEigenstate_uniformPhaseDist (phaseGridSize ε) u hu, ?_⟩
    intro ω _ _ q alg φ₀ hφ₀ havg
    by_cases hp : 0 ≤ p
    · have hsol := solvesPD_phaseGridSize_of_avgEstimatesPhase hε hlt rfl u hu alg φ₀ hφ₀ havg
      have hq := queries_ge_of_solvesPD (phaseGridSize ε) u hu
        (alg.mapReadout (roundPhase (phaseGridSize ε))) φ₀ hφ₀ hsol
      have hgrid := inv_four_mul_le_phaseGridSize hε hlt
      have hmul : p * (1 / (4 * ε)) ≤ p * (phaseGridSize ε : ℝ) :=
        mul_le_mul_of_nonneg_left hgrid hp
      have hdiv : p / (4 * ε) = p * (1 / (4 * ε)) := by ring
      linarith
    · have hneg : p / (4 * ε) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) q]
  · refine ⟨u, hu, uniformPhaseDist 1 u hu, isSupportedOnEigenstate_uniformPhaseDist 1 u hu, ?_⟩
    intro ω _ _ q alg φ₀ hφ₀ havg
    have hp1 : p ≤ 1 := ((avgEstimatesPhase_iff _ _ _ _ _ _ _).mp havg).trans
      (avgEstProb_le_one _ _ _ _ _ _)
    have h4ε : (2 : ℝ) ≤ 4 * ε := by linarith
    have hdiv : p / (4 * ε) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith [Nat.cast_nonneg (α := ℝ) q]

/-- **Corollary 3.4 (`cor:AvPE`, `Ω(p/ε)` form, `main.tex:1026-1028`)**: for any `ε > 0` and
`p ≥ 0` with `8 ≤ p / ε`, there exists a distribution `μ` over unitaries sharing a common
eigenstate such that every algorithm `(ε, p)`-average estimating the phase under `μ` requires at
least `(1 / 8) * (p / ε)` queries. -/
theorem cor_avPE_omega [Nonempty τ] {ε p : ℝ} (hε : 0 < ε) (hpε : 8 ≤ p / ε) :
    ∃ (u : EuclideanSpace ℂ τ) (_hu : ‖u‖ = 1) (μ : PMF (Matrix.unitaryGroup τ ℂ)),
      IsSupportedOnEigenstate μ u ∧
      ∀ {ω : Type*} [Fintype ω] [DecidableEq ω] {q : ℕ}
        (alg : OracleQuantumAlgorithm τ ω ℝ q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
        (hφ₀ : ‖φ₀‖ = 1),
        AvgEstimatesPhase μ u alg φ₀ hφ₀ ε p → (1 / 8 : ℝ) * (p / ε) ≤ (q : ℝ) := by
  obtain ⟨u, hu, μ, hsupp, hbound⟩ := cor_avPE_tradeoff (τ := τ) (ε := ε) (p := p) hε
  refine ⟨u, hu, μ, hsupp, ?_⟩
  intro ω _ _ q alg φ₀ hφ₀ havg
  have h1 := hbound alg φ₀ hφ₀ havg
  have heq : p / (4 * ε) = (1 / 4 : ℝ) * (p / ε) := by ring
  linarith

/-- **Corollary 3.3 (`cor:PE`, explicit trade-off form, `main.tex:1022-1024`)**: every `q`-query
algorithm that `(ε, p)`-estimates the phase satisfies `p / (4ε) ≤ q + 1`, equivalently
`p / ε ≤ 4 * (q + 1)`. -/
theorem cor_PE_tradeoff [Nonempty τ] {ω : Type*} [Fintype ω] [DecidableEq ω] {q : ℕ}
    {ε p : ℝ} (hε : 0 < ε) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (init : (u : EuclideanSpace ℂ τ) → ‖u‖ = 1 → EuclideanSpace ℂ ((Bool × τ) × ω))
    (hinit : ∀ u hu, ‖init u hu‖ = 1) (hest : EstimatesPhase alg init ε p) :
    p / (4 * ε) ≤ (q : ℝ) + 1 := by
  let t₀ : τ := Classical.arbitrary τ
  let u : EuclideanSpace ℂ τ := ket t₀
  have hu : ‖u‖ = 1 := Cslib.Quantum.norm_ket t₀
  by_cases hlt : ε < 1 / 2
  · have h1 : 1 ≤ phaseGridSize ε := one_le_phaseGridSize hε hlt
    have : NeZero (phaseGridSize ε) := ⟨by omega⟩
    have havg := avgEstimatesPhase_of_estimatesPhase (phaseGridSize ε) u hu alg init (hinit u hu)
      hest
    by_cases hp : 0 ≤ p
    · have hsol := solvesPD_phaseGridSize_of_avgEstimatesPhase hε hlt rfl u hu alg (init u hu)
        (hinit u hu) havg
      have hq := queries_ge_of_solvesPD (phaseGridSize ε) u hu
        (alg.mapReadout (roundPhase (phaseGridSize ε))) (init u hu) (hinit u hu) hsol
      have hgrid := inv_four_mul_le_phaseGridSize hε hlt
      have hmul : p * (1 / (4 * ε)) ≤ p * (phaseGridSize ε : ℝ) :=
        mul_le_mul_of_nonneg_left hgrid hp
      have hdiv : p / (4 * ε) = p * (1 / (4 * ε)) := by ring
      linarith
    · have hneg : p / (4 * ε) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) q]
  · have havg := avgEstimatesPhase_of_estimatesPhase 1 u hu alg init (hinit u hu) hest
    have hp1 : p ≤ 1 := ((avgEstimatesPhase_iff _ _ _ _ _ _ _).mp havg).trans
      (avgEstProb_le_one _ _ _ _ _ _)
    have h4ε : (2 : ℝ) ≤ 4 * ε := by linarith
    have hdiv : p / (4 * ε) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith [Nat.cast_nonneg (α := ℝ) q]

/-- **Corollary 3.3 (`cor:PE`, `main.tex:1022-1024`) & Theorem 1.1 (`thm:main:restated:1`,
`main.tex:796-799`)**: for any `ε > 0` and `p ≥ 0` with `8 ≤ p / ε`, every algorithm that
`(ε, p)`-estimates the phase requires at least `(1 / 8) * (p / ε)` queries (`Ω(p / ε)`). -/
theorem cor_PE_omega [Nonempty τ] {ω : Type*} [Fintype ω] [DecidableEq ω] {q : ℕ}
    {ε p : ℝ} (hε : 0 < ε) (hpε : 8 ≤ p / ε) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (init : (u : EuclideanSpace ℂ τ) → ‖u‖ = 1 → EuclideanSpace ℂ ((Bool × τ) × ω))
    (hinit : ∀ u hu, ‖init u hu‖ = 1) (hest : EstimatesPhase alg init ε p) :
    (1 / 8 : ℝ) * (p / ε) ≤ (q : ℝ) := by
  have h1 := cor_PE_tradeoff hε alg init hinit hest
  have heq : p / (4 * ε) = (1 / 4 : ℝ) * (p / ε) := by ring
  linarith

/-- **Theorem 1.2 (Restated trade-off relation, `main.tex:804-806`)**: for any `q`-query
algorithm `(ε, p)`-estimating the phase, `p / ε ≤ 4 * (q + 1)` for all `q ≥ 0`, and
`p / ε ≤ 8 * q` (`p / ε = O(q)`) for all `q ≥ 1`. -/
theorem thm_tradeoff_pos [Nonempty τ] {ω : Type*} [Fintype ω] [DecidableEq ω] {q : ℕ}
    {ε p : ℝ} (hε : 0 < ε) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (init : (u : EuclideanSpace ℂ τ) → ‖u‖ = 1 → EuclideanSpace ℂ ((Bool × τ) × ω))
    (hinit : ∀ u hu, ‖init u hu‖ = 1) (hest : EstimatesPhase alg init ε p) :
    p / ε ≤ 4 * ((q : ℝ) + 1) ∧ (1 ≤ q → p / ε ≤ 8 * (q : ℝ)) := by
  have h1 := cor_PE_tradeoff hε alg init hinit hest
  have heq : p / (4 * ε) = (p / ε) / 4 := by ring
  have hmain : p / ε ≤ 4 * ((q : ℝ) + 1) := by linarith
  refine ⟨hmain, fun hq => ?_⟩
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  linarith

/-- **Theorem 3.1 (`thm:PE_lower`, `main.tex:1008-1010`, Nayak–Wu 1999)**: for any `ε > 0` and
success probability `p > 1 / 2`, every `q`-query algorithm `(ε, p)`-estimating the phase satisfies
`1 / (8ε) ≤ q + 1`, and for `ε ≤ 1 / 16` requires at least `1 / (16ε)` queries (`Ω(1 / ε)`). -/
theorem thm_PE_lower_nayak_wu [Nonempty τ] {ω : Type*} [Fintype ω] [DecidableEq ω] {q : ℕ}
    {ε p : ℝ} (hε : 0 < ε) (hp : 1 / 2 < p) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (init : (u : EuclideanSpace ℂ τ) → ‖u‖ = 1 → EuclideanSpace ℂ ((Bool × τ) × ω))
    (hinit : ∀ u hu, ‖init u hu‖ = 1) (hest : EstimatesPhase alg init ε p) :
    1 / (8 * ε) ≤ (q : ℝ) + 1 ∧ (ε ≤ 1 / 16 → 1 / (16 * ε) ≤ (q : ℝ)) := by
  have h1 := cor_PE_tradeoff hε alg init hinit hest
  have hstep : 1 / (8 * ε) ≤ p / (4 * ε) := by
    have hlo : (1 / 2 : ℝ) / (4 * ε) ≤ p / (4 * ε) :=
      div_le_div_of_nonneg_right (le_of_lt hp) (by positivity)
    have hsimp : (1 / 2 : ℝ) / (4 * ε) = 1 / (8 * ε) := by ring
    linarith
  have hbase : 1 / (8 * ε) ≤ (q : ℝ) + 1 := hstep.trans h1
  refine ⟨hbase, fun hε16 => ?_⟩
  have hge2 : (2 : ℝ) ≤ 1 / (8 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hhalf : 1 / (16 * ε) = (1 / (8 * ε)) / 2 := by ring
  linarith

end Corollaries

end Papers.arxiv_2304_02241
