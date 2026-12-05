module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihao Mao, Ke Xiong, Yang Lu, Pingyi Fan,
   Zhiguo Ding, "Energy Consumption Minimization in Secure Multi-antenna UAV-assisted MEC
   Networks with Channel Uncertainty", arXiv:2302.09547 (v1), https://arxiv.org/abs/2302.09547v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2302_09547.ProblemStages

/-!
# Interior-Point Complexity Asymptotics and Non-Degenerate 4-Antenna Witness

This module formalizes Section III.3 interior-point computational complexity and a non-degenerate
4-antenna intended-domain witness for Weihao Mao, Ke Xiong, Yang Lu, Pingyi Fan, and Zhiguo Ding,
*"Energy Consumption Minimization in Secure Multi-antenna UAV-assisted MEC Networks with Channel
Uncertainty"*, `arXiv:2302.09547v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_09547.decisionCount`, `Papers.arxiv_2302_09547.perIterComplexityFull`,
  `Papers.arxiv_2302_09547.perIterComplexitySimplified`,
  `Papers.arxiv_2302_09547.totalComplexityFull`,
  `Papers.arxiv_2302_09547.totalComplexitySimplified`: variable count `ι` and interior-point
  complexity expressions.
- `Papers.arxiv_2302_09547.perIterComplexitySimplified_le_full`,
  `Papers.arxiv_2302_09547.perIterComplexityFull_le_const_mul_simplified`,
  `Papers.arxiv_2302_09547.perIterComplexity_isBigO`,
  `Papers.arxiv_2302_09547.perIterComplexity_isTheta`,
  `Papers.arxiv_2302_09547.totalComplexity_isBigO`,
  `Papers.arxiv_2302_09547.totalComplexity_isTheta`: two-sided bounds and `O` / `Θ` asymptotics.
- `Papers.arxiv_2302_09547.concreteNet`, `Papers.arxiv_2302_09547.concreteNet_isPhysical`,
  `Papers.arxiv_2302_09547.concreteTrajectory`,
  `Papers.arxiv_2302_09547.concreteTrajectory_boundary`: physical `2 × 2` UPA network (`K = M =
  N = 2`, positive task sizes, equal noise variances, `Γ_seq < Γ_req`) and discrete trajectory.
- `Papers.arxiv_2302_09547.concreteScheduleP1`, `Papers.arxiv_2302_09547.concreteScheduleP6`,
  and `concreteScheduleP1_isFeasibleP1` through `concreteScheduleP6_isFeasibleP7`: joint
  inhabitation of Problems $\mathbf{P}_1$–$\mathbf{P}_7$ and `IsFixedTimeSlotP1`.

## Source correspondence

Compiled source `UAV_MEC_save.tex` (`arXiv:2302.09547v1`):
- Section III.3 complexity and Eq.  (lines 873–891): `decisionCount`,
  `perIterComplexityFull`, `perIterComplexitySimplified`, `totalComplexityFull`,
  `totalComplexitySimplified`, and asymptotic bounds.
- Intended-domain non-vacuity across Problems $\mathbf{P}_1$–$\mathbf{P}_7$ (lines 142–844,
  895–975, 1015): `concreteNet`, `concreteScheduleP1`, `concreteScheduleP6`, and stage witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09547

open Asymptotics Filter Matrix
open scoped ComplexOrder MatrixOrder RealInnerProductSpace

/-! ### Section III.3 Interior-Point Computational Complexity -/

/-- Real scalar variable count `ι = (K + 2) N_T² + 3 M K + 14 K + M + 12` in $\mathbf{P}_7$. -/
def decisionCount (K M NT : ℕ) : ℕ := (K + 2) * NT ^ 2 + 3 * M * K + 14 * K + M + 12

@[simp] theorem decisionCount_apply (K M NT : ℕ) :
    decisionCount K M NT = (K + 2) * NT ^ 2 + 3 * M * K + 14 * K + M + 12 := by rfl

/-- Strict positivity of the decision variable count `ι`. -/
theorem decisionCount_pos (K M NT : ℕ) : 0 < decisionCount K M NT := by
  rw [decisionCount_apply]; omega

/-- Unsimplified interior-point per-iteration complexity expression for Problem $\mathbf{P}_7$. -/
noncomputable def perIterComplexityFull (K M NT : ℕ) : ℝ :=
  let ι : ℝ := (decisionCount K M NT : ℝ)
  Real.sqrt (3 * (M : ℝ) * K + (K : ℝ) * NT + (M : ℝ) * K * (NT + 1) +
      2 * (2 * (K : ℝ) + M)) * ι *
    (ι * ((K : ℝ) * NT ^ 3 + (M : ℝ) * K * (NT + 1) ^ 3 + 3 * (M : ℝ) * K) +
      ι ^ 2 * ((K : ℝ) * NT ^ 2 + (M : ℝ) * K * (NT + 1) ^ 2 + 3 * (M : ℝ) * K) +
      4 * ι * (2 * (K : ℝ) + M))

@[simp] theorem perIterComplexityFull_apply (K M NT : ℕ) :
    perIterComplexityFull K M NT =
      let ι : ℝ := (decisionCount K M NT : ℝ)
      Real.sqrt (3 * (M : ℝ) * K + (K : ℝ) * NT + (M : ℝ) * K * (NT + 1) +
          2 * (2 * (K : ℝ) + M)) * ι *
        (ι * ((K : ℝ) * NT ^ 3 + (M : ℝ) * K * (NT + 1) ^ 3 + 3 * (M : ℝ) * K) +
          ι ^ 2 * ((K : ℝ) * NT ^ 2 + (M : ℝ) * K * (NT + 1) ^ 2 + 3 * (M : ℝ) * K) +
          4 * ι * (2 * (K : ℝ) + M)) := by rfl

/-- Dominant-term per-iteration complexity `(M K N_T)^{1/2} ι (ι M K N_T³ + ι² M K N_T²)`. -/
noncomputable def perIterComplexitySimplified (K M NT : ℕ) : ℝ :=
  let ι : ℝ := (decisionCount K M NT : ℝ)
  Real.sqrt ((M : ℝ) * K * NT) * ι * (ι * (M : ℝ) * K * NT ^ 3 + ι ^ 2 * (M : ℝ) * K * NT ^ 2)

@[simp] theorem perIterComplexitySimplified_apply (K M NT : ℕ) :
    perIterComplexitySimplified K M NT =
      let ι : ℝ := (decisionCount K M NT : ℝ)
      Real.sqrt ((M : ℝ) * K * NT) * ι *
        (ι * (M : ℝ) * K * NT ^ 3 + ι ^ 2 * (M : ℝ) * K * NT ^ 2) := by rfl

/-- Total unsimplified computational complexity across `I` outer SCA iterations. -/
noncomputable def totalComplexityFull (I K M NT : ℕ) : ℝ := (I : ℝ) * perIterComplexityFull K M NT

@[simp] theorem totalComplexityFull_apply (I K M NT : ℕ) :
    totalComplexityFull I K M NT = (I : ℝ) * perIterComplexityFull K M NT := by rfl

/-- Total dominant-term computational complexity across `I` outer SCA iterations. -/
noncomputable def totalComplexitySimplified (I K M NT : ℕ) : ℝ :=
  (I : ℝ) * perIterComplexitySimplified K M NT

@[simp] theorem totalComplexitySimplified_apply (I K M NT : ℕ) :
    totalComplexitySimplified I K M NT = (I : ℝ) * perIterComplexitySimplified K M NT := by rfl

/-- Nonnegativity of `perIterComplexitySimplified`. -/
theorem perIterComplexitySimplified_nonneg (K M NT : ℕ) :
    0 ≤ perIterComplexitySimplified K M NT := by
  rw [perIterComplexitySimplified_apply]; positivity

/-- Nonnegativity of `perIterComplexityFull`. -/
theorem perIterComplexityFull_nonneg (K M NT : ℕ) :
    0 ≤ perIterComplexityFull K M NT := by
  rw [perIterComplexityFull_apply]; positivity

/-- Strict positivity of `perIterComplexitySimplified` when `1 ≤ K`, `1 ≤ M`, and `1 ≤ NT`. -/
theorem perIterComplexitySimplified_pos {K M NT : ℕ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hNT : 1 ≤ NT) :
    0 < perIterComplexitySimplified K M NT := by
  rw [perIterComplexitySimplified_apply]
  have hK' : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hM' : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hNT' : (0 : ℝ) < NT := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hι : (0 : ℝ) < decisionCount K M NT := by exact_mod_cast decisionCount_pos K M NT
  positivity

/-- Lower bound `perIterComplexitySimplified K M NT ≤ perIterComplexityFull K M NT`. -/
theorem perIterComplexitySimplified_le_full (K M NT : ℕ) :
    perIterComplexitySimplified K M NT ≤ perIterComplexityFull K M NT := by
  rw [perIterComplexitySimplified_apply, perIterComplexityFull_apply]
  set ι : ℝ := (decisionCount K M NT : ℝ)
  have hι : 0 ≤ ι := Nat.cast_nonneg _
  have hsqrt : Real.sqrt ((M : ℝ) * K * NT) ≤
      Real.sqrt (3 * (M : ℝ) * K + (K : ℝ) * NT + (M : ℝ) * K * (NT + 1) +
        2 * (2 * (K : ℝ) + M)) := by
    apply Real.sqrt_le_sqrt
    linarith [show 0 ≤ (M : ℝ) * K by positivity, show 0 ≤ (K : ℝ) * NT by positivity,
      Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) M]
  have hcube : (NT : ℝ) ^ 3 ≤ ((NT : ℝ) + 1) ^ 3 := by gcongr; linarith
  have hsq : (NT : ℝ) ^ 2 ≤ ((NT : ℝ) + 1) ^ 2 := by gcongr; linarith
  have h1 : ι * (M : ℝ) * K * NT ^ 3 ≤ ι * ((M : ℝ) * K * (NT + 1) ^ 3) := by
    have := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ ι * (M : ℝ) * K)
    linarith [show (ι * (M : ℝ) * K) * (NT + 1) ^ 3 = ι * ((M : ℝ) * K * (NT + 1) ^ 3) by ring]
  have h2 : ι ^ 2 * (M : ℝ) * K * NT ^ 2 ≤ ι ^ 2 * ((M : ℝ) * K * (NT + 1) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ι ^ 2 * (M : ℝ) * K)
    linarith [show (ι ^ 2 * (M : ℝ) * K) * (NT + 1) ^ 2 =
      ι ^ 2 * ((M : ℝ) * K * (NT + 1) ^ 2) by ring]
  have h3 : 0 ≤ ι * ((K : ℝ) * NT ^ 3 + 3 * (M : ℝ) * K) +
      ι ^ 2 * ((K : ℝ) * NT ^ 2 + 3 * (M : ℝ) * K) + 4 * ι * (2 * (K : ℝ) + M) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right hsqrt hι) (by linarith)
    (by positivity) (by positivity)

/-- Upper bound `perIterComplexityFull K M NT ≤ (24 * √12) * perIterComplexitySimplified K M NT`
for `1 ≤ K`, `1 ≤ M`, and `1 ≤ NT`. -/
theorem perIterComplexityFull_le_const_mul_simplified {K M NT : ℕ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hNT : 1 ≤ NT) :
    perIterComplexityFull K M NT ≤
      (24 * Real.sqrt 12) * perIterComplexitySimplified K M NT := by
  rw [perIterComplexityFull_apply, perIterComplexitySimplified_apply]
  set ι : ℝ := (decisionCount K M NT : ℝ)
  have hι : 0 ≤ ι := Nat.cast_nonneg _
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn : (1 : ℝ) ≤ NT := by exact_mod_cast hNT
  have hmk_le : (M : ℝ) * K ≤ (M : ℝ) * K * NT := le_mul_of_one_le_right (by positivity) hn
  have hk_mk : (K : ℝ) ≤ (M : ℝ) * K := le_mul_of_one_le_left (by positivity) hm
  have hm_mk : (M : ℝ) ≤ (M : ℝ) * K := le_mul_of_one_le_right (by positivity) hk
  have hsqrt : Real.sqrt (3 * (M : ℝ) * K + (K : ℝ) * NT + (M : ℝ) * K * (NT + 1) +
      2 * (2 * (K : ℝ) + M)) ≤ Real.sqrt 12 * Real.sqrt ((M : ℝ) * K * NT) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
    apply Real.sqrt_le_sqrt
    linarith [mul_le_mul_of_nonneg_right hk_mk (Nat.cast_nonneg (α := ℝ) NT)]
  have hn2 : (1 : ℝ) ≤ (NT : ℝ) ^ 2 := by nlinarith
  have hn3 : (1 : ℝ) ≤ (NT : ℝ) ^ 3 := by nlinarith
  have hnp1_sq : ((NT : ℝ) + 1) ^ 2 ≤ 4 * (NT : ℝ) ^ 2 := by nlinarith
  have hnp1_cube : ((NT : ℝ) + 1) ^ 3 ≤ 8 * (NT : ℝ) ^ 3 := by
    calc ((NT : ℝ) + 1) ^ 3 ≤ (2 * (NT : ℝ)) ^ 3 := by gcongr; linarith
      _ = 8 * (NT : ℝ) ^ 3 := by ring
  have hterm1 : (K : ℝ) * NT ^ 3 + (M : ℝ) * K * (NT + 1) ^ 3 + 3 * (M : ℝ) * K +
      4 * (2 * (K : ℝ) + M) ≤ 24 * ((M : ℝ) * K * NT ^ 3) := by
    linarith [mul_le_mul_of_nonneg_right hk_mk (by positivity : 0 ≤ (NT : ℝ) ^ 3),
      mul_le_mul_of_nonneg_left hnp1_cube (by positivity : 0 ≤ (M : ℝ) * K),
      le_mul_of_one_le_right (by positivity : 0 ≤ (M : ℝ) * K) hn3]
  have hterm2 : (K : ℝ) * NT ^ 2 + (M : ℝ) * K * (NT + 1) ^ 2 + 3 * (M : ℝ) * K ≤
      24 * ((M : ℝ) * K * NT ^ 2) := by
    linarith [mul_le_mul_of_nonneg_right hk_mk (by positivity : 0 ≤ (NT : ℝ) ^ 2),
      mul_le_mul_of_nonneg_left hnp1_sq (by positivity : 0 ≤ (M : ℝ) * K),
      le_mul_of_one_le_right (by positivity : 0 ≤ (M : ℝ) * K) hn2]
  have hbrack : ι * ((K : ℝ) * NT ^ 3 + (M : ℝ) * K * (NT + 1) ^ 3 + 3 * (M : ℝ) * K) +
      ι ^ 2 * ((K : ℝ) * NT ^ 2 + (M : ℝ) * K * (NT + 1) ^ 2 + 3 * (M : ℝ) * K) +
      4 * ι * (2 * (K : ℝ) + M) ≤
      24 * (ι * (M : ℝ) * K * NT ^ 3 + ι ^ 2 * (M : ℝ) * K * NT ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hterm1 hι, mul_le_mul_of_nonneg_left hterm2 (sq_nonneg ι)]
  have hmul := mul_le_mul
    (mul_le_mul_of_nonneg_right hsqrt hι) hbrack (by positivity) (by positivity)
  linarith [show (Real.sqrt 12 * Real.sqrt ((M : ℝ) * K * NT) * ι) *
      (24 * (ι * (M : ℝ) * K * NT ^ 3 + ι ^ 2 * (M : ℝ) * K * NT ^ 2)) =
    (24 * Real.sqrt 12) * (Real.sqrt ((M : ℝ) * K * NT) * ι *
      (ι * (M : ℝ) * K * NT ^ 3 + ι ^ 2 * (M : ℝ) * K * NT ^ 2)) by ring]

/-- Lower bound for `I`-iteration total complexity across all `I, K, M, NT`. -/
theorem totalComplexitySimplified_le_full (I K M NT : ℕ) :
    totalComplexitySimplified I K M NT ≤ totalComplexityFull I K M NT := by
  rw [totalComplexitySimplified_apply, totalComplexityFull_apply]
  exact mul_le_mul_of_nonneg_left (perIterComplexitySimplified_le_full K M NT)
    (Nat.cast_nonneg I)

/-- Constant-factor upper bound for `I`-iteration total complexity when `1 ≤ K, M, NT`. -/
theorem totalComplexityFull_le_const_mul_simplified (I : ℕ) {K M NT : ℕ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hNT : 1 ≤ NT) :
    totalComplexityFull I K M NT ≤
      (24 * Real.sqrt 12) * totalComplexitySimplified I K M NT := by
  rw [totalComplexityFull_apply, totalComplexitySimplified_apply, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (perIterComplexityFull_le_const_mul_simplified hK hM hNT)
    (Nat.cast_nonneg I)

/-- Big-`O` bound showing `perIterComplexityFull = O(perIterComplexitySimplified)` on `atTop`. -/
theorem perIterComplexity_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ perIterComplexityFull p.1 p.2.1 p.2.2) =O[Filter.atTop]
      (fun p : ℕ × ℕ × ℕ ↦ perIterComplexitySimplified p.1 p.2.1 p.2.2) := by
  refine IsBigO.of_bound (24 * Real.sqrt 12) ?_
  filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ), (1 : ℕ))] with p ⟨hK, hM, hNT⟩
  rw [Real.norm_of_nonneg (perIterComplexityFull_nonneg _ _ _),
    Real.norm_of_nonneg (perIterComplexitySimplified_nonneg _ _ _)]
  exact perIterComplexityFull_le_const_mul_simplified hK hM hNT

/-- Tight `Θ`-asymptotic equivalence for per-iteration interior-point complexity on `atTop`. -/
theorem perIterComplexity_isTheta :
    (fun p : ℕ × ℕ × ℕ ↦ perIterComplexityFull p.1 p.2.1 p.2.2) =Θ[Filter.atTop]
      (fun p : ℕ × ℕ × ℕ ↦ perIterComplexitySimplified p.1 p.2.1 p.2.2) := by
  refine ⟨perIterComplexity_isBigO, IsBigO.of_bound 1 ?_⟩
  filter_upwards with p
  rw [one_mul, Real.norm_of_nonneg (perIterComplexitySimplified_nonneg _ _ _),
    Real.norm_of_nonneg (perIterComplexityFull_nonneg _ _ _)]
  exact perIterComplexitySimplified_le_full p.1 p.2.1 p.2.2

private theorem totalComplexityFull_nonneg (I K M NT : ℕ) :
    0 ≤ totalComplexityFull I K M NT := by
  rw [totalComplexityFull_apply]
  exact mul_nonneg (Nat.cast_nonneg I) (perIterComplexityFull_nonneg _ _ _)

private theorem totalComplexitySimplified_nonneg (I K M NT : ℕ) :
    0 ≤ totalComplexitySimplified I K M NT := by
  rw [totalComplexitySimplified_apply]
  exact mul_nonneg (Nat.cast_nonneg I) (perIterComplexitySimplified_nonneg _ _ _)

/-- Big-`O` bound for the `I`-iteration total computational complexity on `Filter.atTop`. -/
theorem totalComplexity_isBigO (I : ℕ) :
    (fun p : ℕ × ℕ × ℕ ↦ totalComplexityFull I p.1 p.2.1 p.2.2) =O[Filter.atTop]
      (fun p : ℕ × ℕ × ℕ ↦ totalComplexitySimplified I p.1 p.2.1 p.2.2) := by
  refine IsBigO.of_bound (24 * Real.sqrt 12) ?_
  filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ), (1 : ℕ))] with p ⟨hK, hM, hNT⟩
  rw [Real.norm_of_nonneg (totalComplexityFull_nonneg _ _ _ _),
    Real.norm_of_nonneg (totalComplexitySimplified_nonneg _ _ _ _)]
  exact totalComplexityFull_le_const_mul_simplified I hK hM hNT

/-- Tight `Θ`-asymptotic equivalence for `I`-iteration total complexity on `Filter.atTop`. -/
theorem totalComplexity_isTheta (I : ℕ) :
    (fun p : ℕ × ℕ × ℕ ↦ totalComplexityFull I p.1 p.2.1 p.2.2) =Θ[Filter.atTop]
      (fun p : ℕ × ℕ × ℕ ↦ totalComplexitySimplified I p.1 p.2.1 p.2.2) := by
  refine ⟨totalComplexity_isBigO I, IsBigO.of_bound 1 ?_⟩
  filter_upwards with p
  rw [one_mul, Real.norm_of_nonneg (totalComplexitySimplified_nonneg _ _ _ _),
    Real.norm_of_nonneg (totalComplexityFull_nonneg _ _ _ _)]
  exact totalComplexitySimplified_le_full I p.1 p.2.1 p.2.2

/-! ### Definitional Equation Bridges for Upstream System and Stage Expressions -/

private theorem numAntennas_two : numAntennas 2 2 = 4 := rfl
private theorem complexVecNormSq_eq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    complexVecNormSq v = ∑ i : ι, Complex.normSq (v i) := rfl
private theorem channelVec_eq {ι : Type*} (h_bar e : ι → ℂ) : channelVec h_bar e = h_bar + e := rfl
private theorem dist3D_eq (H : ℝ) (q u : PlaneCoord) :
    dist3D H q u = Real.sqrt (‖q - u‖ ^ 2 + H ^ 2) := rfl
private theorem horizontalAoD_eq (q u : PlaneCoord) :
    horizontalAoD q u = Real.arccos ((yCoord q - yCoord u) / ‖q - u‖) := rfl
private theorem rankOneBeam_eq {ι : Type*} (w : ι → ℂ) :
    rankOneBeam w = Matrix.vecMulVec w (star w) := rfl
private theorem verticalAoD_eq_arcsin_div_dist3D (H : ℝ) (q u : PlaneCoord) :
    verticalAoD H q u = Real.arcsin (H / dist3D H q u) := by
  change Real.arcsin (H / Real.sqrt (H ^ 2 + ‖q - u‖ ^ 2)) =
    Real.arcsin (H / Real.sqrt (‖q - u‖ ^ 2 + H ^ 2))
  rw [add_comm]
private theorem upaSteeringAt_apply_eq {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_ref u : PlaneCoord) (idx : AntennaIdx Nx Ny) :
    upaSteeringAt net q_ref u idx =
      Complex.exp (-Complex.I * ((2 * Real.pi * net.b_ant * net.f_c / net.c_light *
        Real.sin (verticalAoD net.H q_ref u) * (idx.1.1 : ℝ) *
        Real.cos (horizontalAoD q_ref u) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((2 * Real.pi * net.b_ant * net.f_c / net.c_light *
        Real.sin (verticalAoD net.H q_ref u) * (idx.2.1 : ℝ) *
        Real.sin (horizontalAoD q_ref u) : ℝ) : ℂ)) := rfl
private theorem losChannel_eq {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q u : PlaneCoord) (a : AntennaIdx Nx Ny → ℂ) :
    losChannel net q u a = ((Real.sqrt net.rho / dist3D net.H q u : ℝ) : ℂ) • a := rfl
private theorem X_req_eq {K Nx Ny : ℕ} (Gamma_req : ℝ) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    X_req Gamma_req k W Z = Z + (∑ j ∈ Finset.univ.erase k, W j) - (Gamma_req⁻¹ : ℝ) • W k := rfl
private theorem X_seq_eq {K Nx Ny : ℕ} (Gamma_seq : ℝ) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    X_seq Gamma_seq k W Z = Z + (∑ j ∈ Finset.univ.erase k, W j) - (Gamma_seq⁻¹ : ℝ) • W k := rfl
private theorem expLinearApprox_self (x : ℝ) : expLinearApprox x x = Real.exp x := by
  change Real.exp x + Real.exp x * (x - x) = Real.exp x; ring
private theorem chi1_self (s : ℝ) : chi1 s s = Real.exp s := expLinearApprox_self s
private theorem chi2_self (t r : ℝ) : chi2 t r t r = Real.exp (t + r) :=
  expLinearApprox_self (t + r)
private theorem chi3_self {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (t_a r_a : ℝ) (g : Fin K → ℝ) :
    chi3 net t_a r_a g t_a r_a g =
      Real.exp (t_a + r_a) * net.B + ∑ k : Fin K, Real.exp (g k + t_a) / net.D_cyc k := by
  change expLinearApprox (t_a + r_a) (t_a + r_a) * net.B +
      (∑ k : Fin K, expLinearApprox (g k + t_a) (g k + t_a) / net.D_cyc k) = _
  simp only [expLinearApprox_self]
private theorem chi4_self {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (m : Fin M) (q : PlaneCoord) :
    chi4 net m q q = ‖q - net.u_eve m‖ ^ 2 + net.H ^ 2 := by
  change ‖q - net.u_eve m‖ ^ 2 + net.H ^ 2 + 2 * inner ℝ (q - net.u_eve m) (q - q) = _
  rw [sub_self, inner_zero_right, mul_zero, add_zero]
private theorem chi5_self {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (v2 : ℝ) :
    chi5 net q_prev q v2 q v2 =
      v2 ^ 2 + ‖q - q_prev‖ ^ 2 / (net.v_0 ^ 2 * net.deltaT ^ 2) := by
  change v2 ^ 2 + ‖q - q_prev‖ ^ 2 / (net.v_0 ^ 2 * net.deltaT ^ 2) + 2 * v2 * (v2 - v2) +
    2 * inner ℝ (q - q_prev) (q - q) / (net.v_0 ^ 2 * net.deltaT ^ 2) = _
  rw [sub_self, sub_self, inner_zero_right]; ring

/-! ### Non-Degenerate 4-Antenna UPA Network and Walsh-Hadamard Steering Geometry -/

private def upaVec00 : AntennaIdx 2 2 → ℂ := fun _ ↦ 1
private def upaVec10 : AntennaIdx 2 2 → ℂ := fun idx ↦ if idx.1 = 0 then 1 else -1
private def upaVec01 : AntennaIdx 2 2 → ℂ := fun idx ↦ if idx.2 = 0 then 1 else -1
private theorem sum_antennaIdx_two {M : Type*} [AddCommMonoid M] (f : AntennaIdx 2 2 → M) :
    (∑ idx : AntennaIdx 2 2, f idx) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, add_assoc]
private theorem sqrt_eq_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : Real.sqrt x = y := by
  rw [h, Real.sqrt_sq hy]

/-- Explicit non-degenerate `2 × 2` UPA network (`K = 2` ground users, `M = 2` eavesdroppers,
`N = 2` time slots) with positive task sizes, equal AWGN variances, and `Γ_seq = 1/10 < 1 = Γ_req`.
-/
noncomputable def concreteNet : Network 2 2 2 2 2 :=
  { u_gu := ![mkCoord 0 (Real.sqrt 756), mkCoord (Real.sqrt 756) 0]
    u_eve := ![mkCoord 0 9, mkCoord 9 0], u_a := mkCoord 0 (-Real.sqrt 756)
    q_I := mkCoord 0 0, q_F := mkCoord 0 2, T_period := 2, H := 12, deltaT := 1, t_d := 1 / 2
    P_0 := 1, P_H := 1, U_tip := 1, rho_0 := 1, A_disc := 1, d_0 := 1, s_rot := 1, v_0 := 1
    lambda_c := 4 * Real.pi, b_ant := 1 / 2, c_light := 1, f_c := 5 / 2
    C_gu := fun _ ↦ (1000000 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)
    C_eve := fun _ ↦ (1000000 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)
    C_a := (1000000 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)
    B := 100, I_bits := fun _ ↦ 1, D_cyc := fun _ ↦ 1, v_l := 1, v_u := 1
    sigma_gu_sq := fun _ ↦ 1 / 1000, sigma_eve_sq := fun _ ↦ 1 / 1000, sigma_a_sq := 1 / 1000
    f_l_max := 10, f_u_max := 10, p_l_max := 100, p_u_max := 100
    Gamma_req := 1, Gamma_seq := 1 / 10, V_max := 10, eta := 1 }

private theorem concreteNet_hatDeltaT : concreteNet.hatDeltaT = 1 / 2 := by
  change (1 : ℝ) - 1 / 2 = 1 / 2; norm_num
private theorem concreteNet_slotTaskBits (k : Fin 2) : concreteNet.slotTaskBits k = 1 / 2 := by
  change (1 : ℝ) / (2 : ℕ) = 1 / 2; norm_num
private theorem concreteNet_localBits (k : Fin 2) : localBits concreteNet k (1 / 4) = 1 / 8 := by
  change ((1 / 4 : ℝ) / 1) * ((1 : ℝ) - 1 / 2) = 1 / 8; norm_num
private theorem concreteNet_uavComputeBits (k : Fin 2) :
    uavComputeBits concreteNet k (1 / 2) (1 / 2) = 1 / 8 := by
  change ((1 / 2 : ℝ) / 1) * (1 / 2) * ((1 : ℝ) - 1 / 2) = 1 / 8; norm_num

/-- Physical well-posedness of `concreteNet`. -/
theorem concreteNet_isPhysical : concreteNet.IsPhysical :=
  { N_pos := by decide
    period_eq := by change (2 : ℝ) = (2 : ℕ) * 1; norm_num
    H_pos := by change (0 : ℝ) < 12; norm_num, deltaT_pos := by change (0 : ℝ) < 1; norm_num
    t_d_nonneg := by change (0 : ℝ) ≤ 1 / 2; norm_num
    t_d_lt_deltaT := by change (1 / 2 : ℝ) < 1; norm_num
    P_0_pos := by change (0 : ℝ) < 1; norm_num, P_H_pos := by change (0 : ℝ) < 1; norm_num
    U_tip_pos := by change (0 : ℝ) < 1; norm_num, rho_0_nonneg := by change (0 : ℝ) ≤ 1; norm_num
    A_disc_nonneg := by change (0 : ℝ) ≤ 1; norm_num, d_0_nonneg := by change (0 : ℝ) ≤ 1; norm_num
    s_rot_nonneg := by change (0 : ℝ) ≤ 1; norm_num, v_0_pos := by change (0 : ℝ) < 1; norm_num
    lambda_c_pos := mul_pos (by norm_num) Real.pi_pos
    c_light_pos := by change (0 : ℝ) < 1; norm_num, B_pos := by change (0 : ℝ) < 100; norm_num
    I_bits_nonneg := fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num
    D_cyc_pos := fun _ ↦ by change (0 : ℝ) < 1; norm_num
    v_l_nonneg := by change (0 : ℝ) ≤ 1; norm_num, v_u_nonneg := by change (0 : ℝ) ≤ 1; norm_num
    sigma_gu_sq_pos := fun _ ↦ by change (0 : ℝ) < 1 / 1000; norm_num
    sigma_eve_sq_pos := fun _ ↦ by change (0 : ℝ) < 1 / 1000; norm_num
    sigma_a_sq_pos := by change (0 : ℝ) < 1 / 1000; norm_num
    C_gu_posDef := fun _ ↦ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1000000)
    C_eve_posDef := fun _ ↦ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1000000)
    C_a_posDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1000000)
    f_l_max_nonneg := by change (0 : ℝ) ≤ 10; norm_num
    f_u_max_pos := by change (0 : ℝ) < 10; norm_num
    p_l_max_pos := by change (0 : ℝ) < 100; norm_num
    p_u_max_pos := by change (0 : ℝ) < 100; norm_num
    Gamma_req_pos := by change (0 : ℝ) < 1; norm_num
    Gamma_seq_pos := by change (0 : ℝ) < 1 / 10; norm_num
    V_max_nonneg := by change (0 : ℝ) ≤ 10; norm_num
    eta_pos := by change (0 : ℝ) < 1; norm_num }

/-- Strict positivity of input task bits for every ground user in `concreteNet`. -/
theorem concreteNet_I_bits_pos (k : Fin 2) : 0 < concreteNet.I_bits k := by
  change (0 : ℝ) < 1; norm_num

/-- Equal AWGN variances across all receivers in `concreteNet`, with `Γ_seq < Γ_req`. -/
theorem concreteNet_equal_noise_and_strict_secrecy :
    (∀ k, concreteNet.sigma_gu_sq k = concreteNet.sigma_a_sq) ∧
      (∀ m, concreteNet.sigma_eve_sq m = concreteNet.sigma_a_sq) ∧
      concreteNet.Gamma_seq < concreteNet.Gamma_req :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, by change (1 / 10 : ℝ) < 1; norm_num⟩

/-- Reference path-loss constant `ρ = 1` for `concreteNet`. -/
theorem concreteNet_rho_eq_one : concreteNet.rho = 1 := by
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  change (4 * Real.pi / (4 * Real.pi)) ^ 2 = 1; field_simp [hpi]

/-- Explicit 4-point discrete UAV trajectory from `q_I = (0, 0)` to `q_F = (0, 2)` over `N = 2`. -/
noncomputable def concreteTrajectory : Fin 4 → PlaneCoord :=
  ![mkCoord 0 0, mkCoord 0 0, mkCoord 0 1, mkCoord 0 2]

/-- `concreteTrajectory` satisfies the initial and final trajectory boundary conditions. -/
theorem concreteTrajectory_boundary : IsTrajectoryBoundary concreteNet concreteTrajectory :=
  ⟨rfl, rfl⟩

/-- Per-slot displacement along `concreteTrajectory` satisfies `‖q[n] - q[n-1]‖ ≤ V_max Δ_T`. -/
theorem concreteTrajectory_step_le (i : Fin 3) :
    ‖concreteTrajectory i.succ - concreteTrajectory i.castSucc‖ ≤
      concreteNet.V_max * concreteNet.deltaT := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    show concreteNet.V_max * concreteNet.deltaT = Real.sqrt (10 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]; dsimp only [concreteNet]; norm_num]
  apply Real.sqrt_le_sqrt
  match i with
  | ⟨0, _⟩ => change ‖mkCoord 0 0 - mkCoord 0 0‖ ^ 2 ≤ 10 ^ 2; rw [norm_sq_mkCoord_sub]; norm_num
  | ⟨1, _⟩ => change ‖mkCoord 0 1 - mkCoord 0 0‖ ^ 2 ≤ 10 ^ 2; rw [norm_sq_mkCoord_sub]; norm_num
  | ⟨2, _⟩ => change ‖mkCoord 0 2 - mkCoord 0 1‖ ^ 2 ≤ 10 ^ 2; rw [norm_sq_mkCoord_sub]; norm_num

/-! ### Exact Steering Vector Evaluations on `concreteNet` -/

private theorem norm_mkCoord_zero_sub (x y : ℝ) :
    ‖mkCoord 0 0 - mkCoord x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mkCoord_sub]; ring_nf
private theorem dist3D_gu :
    ∀ k : Fin 2, dist3D concreteNet.H concreteNet.q_I (concreteNet.u_gu k) = 30 := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
  · simp only [dist3D_eq, concreteNet, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply sqrt_eq_of_sq (by norm_num)
    rw [norm_sq_mkCoord_sub, show (0 - Real.sqrt 756) ^ 2 = Real.sqrt 756 ^ 2 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 756)]; norm_num
private theorem dist3D_eve :
    ∀ m : Fin 2, dist3D concreteNet.H concreteNet.q_I (concreteNet.u_eve m) = 15 := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
  · simp only [dist3D_eq, concreteNet, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply sqrt_eq_of_sq (by norm_num); rw [norm_sq_mkCoord_sub]; norm_num
private theorem dist3D_mec : dist3D concreteNet.H concreteNet.q_I concreteNet.u_a = 30 := by
  simp only [dist3D_eq, concreteNet]; apply sqrt_eq_of_sq (by norm_num)
  rw [norm_sq_mkCoord_sub, show (0 - -Real.sqrt 756) ^ 2 = Real.sqrt 756 ^ 2 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 756)]; norm_num
private theorem sin_verticalAoD_gu (k : Fin 2) :
    Real.sin (verticalAoD concreteNet.H concreteNet.q_I (concreteNet.u_gu k)) = 2 / 5 := by
  rw [verticalAoD_eq_arcsin_div_dist3D, dist3D_gu k]
  change Real.sin (Real.arcsin (12 / 30)) = 2 / 5
  rw [show (12 : ℝ) / 30 = 2 / 5 by norm_num]; exact Real.sin_arcsin (by norm_num) (by norm_num)
private theorem sin_verticalAoD_eve (m : Fin 2) :
    Real.sin (verticalAoD concreteNet.H concreteNet.q_I (concreteNet.u_eve m)) = 4 / 5 := by
  rw [verticalAoD_eq_arcsin_div_dist3D, dist3D_eve m]
  change Real.sin (Real.arcsin (12 / 15)) = 4 / 5
  rw [show (12 : ℝ) / 15 = 4 / 5 by norm_num]; exact Real.sin_arcsin (by norm_num) (by norm_num)
private theorem sin_verticalAoD_mec :
    Real.sin (verticalAoD concreteNet.H concreteNet.q_I concreteNet.u_a) = 2 / 5 := by
  rw [verticalAoD_eq_arcsin_div_dist3D, dist3D_mec]
  change Real.sin (Real.arcsin (12 / 30)) = 2 / 5
  rw [show (12 : ℝ) / 30 = 2 / 5 by norm_num]; exact Real.sin_arcsin (by norm_num) (by norm_num)

private theorem horizontalAoD_nodes :
    horizontalAoD concreteNet.q_I (concreteNet.u_gu 0) = Real.pi ∧
    horizontalAoD concreteNet.q_I (concreteNet.u_gu 1) = Real.pi / 2 ∧
    horizontalAoD concreteNet.q_I (concreteNet.u_eve 0) = Real.pi ∧
    horizontalAoD concreteNet.q_I (concreteNet.u_eve 1) = Real.pi / 2 ∧
    horizontalAoD concreteNet.q_I concreteNet.u_a = 0 := by
  have hne : Real.sqrt 756 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [horizontalAoD_eq, concreteNet, Matrix.cons_val_zero, norm_mkCoord_zero_sub,
      yCoord_mkCoord]
    rw [sqrt_eq_of_sq (Real.sqrt_nonneg _) (by ring : (0 : ℝ) ^ 2 + Real.sqrt 756 ^ 2 = _),
      show (0 - Real.sqrt 756) / Real.sqrt 756 = -1 by field_simp; ring, Real.arccos_neg_one]
  · simp only [horizontalAoD_eq, concreteNet, Matrix.cons_val_one, Matrix.cons_val_zero,
      yCoord_mkCoord, sub_self, zero_div, Real.arccos_zero]
  · simp only [horizontalAoD_eq, concreteNet, Matrix.cons_val_zero, norm_mkCoord_zero_sub,
      yCoord_mkCoord]
    rw [sqrt_eq_of_sq (by norm_num) (by ring : (0 : ℝ) ^ 2 + 9 ^ 2 = 9 ^ 2),
      show ((0 : ℝ) - 9) / 9 = -1 by norm_num, Real.arccos_neg_one]
  · simp only [horizontalAoD_eq, concreteNet, Matrix.cons_val_one, Matrix.cons_val_zero,
      yCoord_mkCoord, sub_self, zero_div, Real.arccos_zero]
  · simp only [horizontalAoD_eq, concreteNet, norm_mkCoord_zero_sub, yCoord_mkCoord]
    rw [sqrt_eq_of_sq (Real.sqrt_nonneg _) (by ring : (0 : ℝ) ^ 2 + (-Real.sqrt 756) ^ 2 = _),
      show (0 - -Real.sqrt 756) / Real.sqrt 756 = 1 by field_simp; ring, Real.arccos_one]
private theorem concrete_upa_factor (s c : ℝ) (i : Fin 2) :
    Complex.exp (-Complex.I * ((2 * Real.pi * concreteNet.b_ant * concreteNet.f_c /
        concreteNet.c_light * s * (i.1 : ℝ) * c : ℝ) : ℂ)) =
      if i = 0 then 1 else Complex.exp (-(5 / 2 * (s : ℂ) * c * Real.pi * Complex.I)) := by
  revert i; refine Fin.forall_fin_two.mpr ⟨by simp, ?_⟩
  rw [ite_eq_right_iff.mpr fun h ↦ nomatch h]; congr 1
  change -Complex.I * ((2 * Real.pi * (1 / 2) * (5 / 2) / 1 * s * (1 : ℕ) * c : ℝ) : ℂ) = _
  push_cast; ring
private theorem concrete_exp_phases :
    Complex.exp (-(5 / 2 * ((2 / 5 : ℝ) : ℂ) * (-1 : ℝ) * Real.pi * Complex.I)) = -1 ∧
    Complex.exp (-(5 / 2 * ((2 / 5 : ℝ) : ℂ) * (1 : ℝ) * Real.pi * Complex.I)) = -1 ∧
    Complex.exp (-(5 / 2 * ((4 / 5 : ℝ) : ℂ) * (-1 : ℝ) * Real.pi * Complex.I)) = 1 ∧
    Complex.exp (-(5 / 2 * ((4 / 5 : ℝ) : ℂ) * (1 : ℝ) * Real.pi * Complex.I)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show -(5 / 2 * ((2 / 5 : ℝ) : ℂ) * (-1 : ℝ) * Real.pi * Complex.I) = Real.pi * Complex.I
      by push_cast; ring, Complex.exp_pi_mul_I]
  · rw [show -(5 / 2 * ((2 / 5 : ℝ) : ℂ) * (1 : ℝ) * Real.pi * Complex.I) =
      -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  · rw [show -(5 / 2 * ((4 / 5 : ℝ) : ℂ) * (-1 : ℝ) * Real.pi * Complex.I) =
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  · rw [show -(5 / 2 * ((4 / 5 : ℝ) : ℂ) * (1 : ℝ) * Real.pi * Complex.I) =
      -(2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
private theorem upaSteeringAt_gu_zero :
    upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu 0) = upaVec10 := by
  ext ⟨ix, iy⟩; rw [upaSteeringAt_apply_eq, sin_verticalAoD_gu 0, horizontalAoD_nodes.1,
    Real.cos_pi, Real.sin_pi, concrete_upa_factor, concrete_upa_factor, concrete_exp_phases.1]
  simp [upaVec10]
private theorem upaSteeringAt_gu_one :
    upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu 1) = upaVec01 := by
  ext ⟨ix, iy⟩; rw [upaSteeringAt_apply_eq, sin_verticalAoD_gu 1, horizontalAoD_nodes.2.1,
    Real.cos_pi_div_two, Real.sin_pi_div_two, concrete_upa_factor, concrete_upa_factor,
    concrete_exp_phases.2.1]; simp [upaVec01]
private theorem upaSteeringAt_eve :
    ∀ m : Fin 2, upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_eve m) = upaVec00 := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · ext ⟨ix, iy⟩; rw [upaSteeringAt_apply_eq, sin_verticalAoD_eve 0, horizontalAoD_nodes.2.2.1,
      Real.cos_pi, Real.sin_pi, concrete_upa_factor, concrete_upa_factor,
      concrete_exp_phases.2.2.1]; simp [upaVec00]
  · ext ⟨ix, iy⟩; rw [upaSteeringAt_apply_eq, sin_verticalAoD_eve 1, horizontalAoD_nodes.2.2.2.1,
      Real.cos_pi_div_two, Real.sin_pi_div_two, concrete_upa_factor, concrete_upa_factor,
      concrete_exp_phases.2.2.2]; simp [upaVec00]
private theorem upaSteeringAt_mec :
    upaSteeringAt concreteNet concreteNet.q_I concreteNet.u_a = upaVec10 := by
  ext ⟨ix, iy⟩; rw [upaSteeringAt_apply_eq, sin_verticalAoD_mec, horizontalAoD_nodes.2.2.2.2,
    Real.cos_zero, Real.sin_zero, concrete_upa_factor, concrete_upa_factor,
    concrete_exp_phases.2.1]; simp [upaVec10]

/-! ### Quadratic, Rank-One, and Young Inequality Helpers on `AntennaIdx 2 2` -/

private theorem normSq_star (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
  rw [Complex.star_def, Complex.normSq_conj]
private theorem normSq_star_dot_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Complex.normSq (star u ⬝ᵥ v) = Complex.normSq (star v ⬝ᵥ u) := by
  rw [← normSq_star]; congr 1; simp [dotProduct, mul_comm]
private theorem re_star_real_smul_dot {ι : Type*} [Fintype ι] (r : ℝ) (u x : ι → ℂ) :
    (star (((r : ℝ) : ℂ) • u) ⬝ᵥ x).re = r * (star u ⬝ᵥ x).re := by
  rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
private theorem isHermitian_real_smul {ι : Type*} (r : ℝ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (r • A).IsHermitian := by
  ext i j; have hij : star (A j i) = A i j := congrFun (congrFun hA i) j
  simp [Matrix.conjTranspose_apply, Complex.real_smul, hij]
private theorem rankOneBeam_mulVec {ι : Type*} [Fintype ι] (u x : ι → ℂ) :
    rankOneBeam u *ᵥ x = (star u ⬝ᵥ x) • u := by
  ext i; simp only [mulVec, dotProduct, rankOneBeam_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem re_star_dot_rankOneBeam {ι : Type*} [Fintype ι] (u x : ι → ℂ) :
    (star x ⬝ᵥ rankOneBeam u *ᵥ x).re = Complex.normSq (star u ⬝ᵥ x) := by
  rw [rankOneBeam_mulVec, dotProduct_smul, smul_eq_mul]
  have hstar : star x ⬝ᵥ u = star (star u ⬝ᵥ x) := by simp [dotProduct, mul_comm]
  rw [hstar, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
private theorem trace_rankOneBeam_re {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    (Matrix.trace (rankOneBeam u)).re = complexVecNormSq u := by
  simp only [Matrix.trace, Matrix.diag, rankOneBeam_apply, Complex.re_sum, complexVecNormSq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
private theorem two_mul_re_star_dot_ge {ι : Type*} [Fintype ι]
    (b x : ι → ℂ) {μ : ℝ} (hμ : μ ≠ 0) :
    -(μ ^ 2 * complexVecNormSq x + (μ ^ 2)⁻¹ * complexVecNormSq b) ≤ 2 * (star b ⬝ᵥ x).re := by
  have hnonneg : 0 ≤ ∑ i : ι, Complex.normSq (((μ : ℝ) : ℂ) * x i + ((μ⁻¹ : ℝ) : ℂ) * b i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hexp : (∑ i : ι, Complex.normSq (((μ : ℝ) : ℂ) * x i + ((μ⁻¹ : ℝ) : ℂ) * b i)) =
      μ ^ 2 * complexVecNormSq x + 2 * (star b ⬝ᵥ x).re + (μ ^ 2)⁻¹ * complexVecNormSq b := by
    simp only [complexVecNormSq_eq, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
      Finset.mul_sum]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    field_simp [hμ]; ring
  linarith
private theorem normSq_star_dot_le_of_unit (u x : AntennaIdx 2 2 → ℂ)
    (hu : ∀ idx, Complex.normSq (u idx) = 1) :
    Complex.normSq (star u ⬝ᵥ x) ≤ 4 * complexVecNormSq x := by
  simp only [dotProduct, complexVecNormSq_eq, sum_antennaIdx_two]
  have h4 (z₀ z₁ z₂ z₃ : ℂ) : Complex.normSq (z₀ + z₁ + z₂ + z₃) ≤
      4 * (Complex.normSq z₀ + Complex.normSq z₁ + Complex.normSq z₂ + Complex.normSq z₃) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg (z₀.re - z₁.re), sq_nonneg (z₀.re - z₂.re), sq_nonneg (z₀.re - z₃.re),
      sq_nonneg (z₁.re - z₂.re), sq_nonneg (z₁.re - z₃.re), sq_nonneg (z₂.re - z₃.re),
      sq_nonneg (z₀.im - z₁.im), sq_nonneg (z₀.im - z₂.im), sq_nonneg (z₀.im - z₃.im),
      sq_nonneg (z₁.im - z₂.im), sq_nonneg (z₁.im - z₃.im), sq_nonneg (z₂.im - z₃.im)]
  refine (h4 _ _ _ _).trans ?_
  simp only [Pi.star_apply, map_mul, normSq_star, hu, one_mul, le_refl]
private theorem normSq_dot_star_le_of_unit (u x : AntennaIdx 2 2 → ℂ)
    (hu : ∀ idx, Complex.normSq (u idx) = 1) :
    Complex.normSq (star x ⬝ᵥ u) ≤ 4 * complexVecNormSq x := by
  rw [normSq_star_dot_comm]; exact normSq_star_dot_le_of_unit u x hu
private theorem normSq_add_lower_bound (z δ : ℂ) :
    (3 / 4 : ℝ) * Complex.normSq z - 3 * Complex.normSq δ ≤ Complex.normSq (z + δ) := by
  have h : 0 ≤ Complex.normSq ((1 / 2 : ℂ) * z + (2 : ℂ) * δ) := Complex.normSq_nonneg _
  have hid : Complex.normSq (z + δ) - ((3 / 4 : ℝ) * Complex.normSq z - 3 * Complex.normSq δ) =
      Complex.normSq ((1 / 2 : ℂ) * z + (2 : ℂ) * δ) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num; ring
  linarith
private theorem complexVecNormSq_add_lower {ι : Type*} [Fintype ι] (u e : ι → ℂ) :
    (3 / 4 : ℝ) * complexVecNormSq u - 3 * complexVecNormSq e ≤ complexVecNormSq (u + e) := by
  simp only [complexVecNormSq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ ↦ normSq_add_lower_bound (u i) (e i)
private theorem channelEllipsoid_concrete_le (e : AntennaIdx 2 2 → ℂ)
    (he : e ∈ channelEllipsoid
      ((1000000 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ))) :
    complexVecNormSq e ≤ 1 / 1000000 := by
  rw [mem_channelEllipsoid_iff] at he
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← complexVecNormSq_eq_re_dotProduct] at he
  linarith
private theorem unit_upaVec :
    (∀ idx, Complex.normSq (upaVec00 idx) = 1) ∧ (∀ idx, Complex.normSq (upaVec10 idx) = 1) ∧
    (∀ idx, Complex.normSq (upaVec01 idx) = 1) := by
  refine ⟨fun _ ↦ by simp [upaVec00], fun ⟨ix, _⟩ ↦ ?_, fun ⟨_, iy⟩ ↦ ?_⟩
  · revert ix; exact Fin.forall_fin_two.mpr ⟨by simp [upaVec10], by simp [upaVec10]⟩
  · revert iy; exact Fin.forall_fin_two.mpr ⟨by simp [upaVec01], by simp [upaVec01]⟩
private theorem norm_upaVec :
    complexVecNormSq upaVec00 = 4 ∧ complexVecNormSq upaVec10 = 4 ∧
      complexVecNormSq upaVec01 = 4 := by
  simp only [complexVecNormSq_eq, sum_antennaIdx_two, upaVec00, upaVec10, upaVec01]; norm_num
private theorem orth_upaVec :
    star upaVec00 ⬝ᵥ upaVec00 = 4 ∧ star upaVec10 ⬝ᵥ upaVec10 = 4 ∧
    star upaVec01 ⬝ᵥ upaVec01 = 4 ∧ star upaVec00 ⬝ᵥ upaVec10 = 0 ∧
    star upaVec10 ⬝ᵥ upaVec00 = 0 ∧ star upaVec00 ⬝ᵥ upaVec01 = 0 ∧
    star upaVec01 ⬝ᵥ upaVec00 = 0 ∧ star upaVec10 ⬝ᵥ upaVec01 = 0 ∧
    star upaVec01 ⬝ᵥ upaVec10 = 0 := by
  simp only [dotProduct, sum_antennaIdx_two, upaVec00, upaVec10, upaVec01, Pi.star_apply]; norm_num
private theorem hermitian_los_quad_eq {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ) (a e : ι → ℂ) :
    (star (((c : ℝ) : ℂ) • a + e) ⬝ᵥ H *ᵥ (((c : ℝ) : ℂ) • a + e)).re =
      c ^ 2 * (star a ⬝ᵥ H *ᵥ a).re + 2 * c * (star e ⬝ᵥ H *ᵥ a).re + (star e ⬝ᵥ H *ᵥ e).re := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, add_dotProduct, dotProduct_add,
    star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hsym : (star a ⬝ᵥ H *ᵥ e).re = (star e ⬝ᵥ H *ᵥ a).re := by
    have hconj : star (star e ⬝ᵥ H *ᵥ a) = star a ⬝ᵥ H *ᵥ e := by
      rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [hsym]; ring

/-! ### Concrete Schedules and Joint Inhabitation of $\mathbf{P}_1$–$\mathbf{P}_7$ -/

private def concreteBeamW : Fin 2 → AntennaIdx 2 2 → ℂ := ![upaVec10, upaVec01]
private def concreteBeamWa : AntennaIdx 2 2 → ℂ := (2 : ℂ) • upaVec10
private def concreteANVec : AntennaIdx 2 2 → ℂ := (2 : ℂ) • upaVec00
private theorem erase_fin_two :
    Finset.univ.erase (0 : Fin 2) = {1} ∧ Finset.univ.erase (1 : Fin 2) = {0} :=
  ⟨by decide, by decide⟩
private theorem upaSteeringAt_gu (k : Fin 2) :
    upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k) = concreteBeamW k := by
  revert k; exact Fin.forall_fin_two.mpr ⟨upaSteeringAt_gu_zero, upaSteeringAt_gu_one⟩
private theorem unit_concreteBeamW (k : Fin 2) (idx : AntennaIdx 2 2) :
    Complex.normSq (concreteBeamW k idx) = 1 := by
  revert k; exact Fin.forall_fin_two.mpr ⟨unit_upaVec.2.1 _, unit_upaVec.2.2 _⟩
private theorem orth_concreteBeamW (k : Fin 2) :
    star (concreteBeamW k) ⬝ᵥ concreteBeamW k = 4 ∧
    (∀ j ∈ Finset.univ.erase k, star (concreteBeamW k) ⬝ᵥ concreteBeamW j = 0) ∧
    star upaVec00 ⬝ᵥ concreteBeamW k = 0 := by
  rcases orth_upaVec with ⟨_, h10, h01, h00_10, _, h00_01, _, h10_01, h01_10⟩
  revert k; refine Fin.forall_fin_two.mpr ⟨⟨h10, ?_, h00_10⟩, ⟨h01, ?_, h00_01⟩⟩
  · intro j hj; rw [erase_fin_two.1, Finset.mem_singleton] at hj; subst hj; exact h10_01
  · intro j hj; rw [erase_fin_two.2, Finset.mem_singleton] at hj; subst hj; exact h01_10
private theorem sum_erase_concreteBeamW_le (k : Fin 2) (x : AntennaIdx 2 2 → ℂ) :
    (∑ j ∈ Finset.univ.erase k, Complex.normSq (star (concreteBeamW j) ⬝ᵥ x)) ≤
      4 * complexVecNormSq x := by
  revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [erase_fin_two.1, Finset.sum_singleton]
    exact normSq_star_dot_le_of_unit _ x (unit_concreteBeamW 1)
  · rw [erase_fin_two.2, Finset.sum_singleton]
    exact normSq_star_dot_le_of_unit _ x (unit_concreteBeamW 0)

/-- Concrete schedule for Problem $\mathbf{P}_1$ (and fixed time-slot benchmark) in slot `1`. -/
noncomputable def concreteScheduleP1 : ScheduleP1 2 2 2 :=
  { f_l := fun _ ↦ 1 / 4, f_u := fun _ ↦ 1 / 2, theta := fun _ ↦ 1 / 4, theta_a := 1 / 2
    p := fun _ ↦ 9, w := concreteBeamW, w_a := concreteBeamWa, Z := rankOneBeam concreteANVec
    q := mkCoord 0 0 }

/-- Concrete schedule for Problems $\mathbf{P}_6$ and $\mathbf{P}_7$ on `concreteNet` in slot `1`.
-/
noncomputable def concreteScheduleP6 : ScheduleP6 2 2 2 2 :=
  { f_l := fun _ ↦ 1 / 4, t := fun _ ↦ Real.log (1 / 4), t_a := Real.log (1 / 2)
    g := fun _ ↦ Real.log (1 / 2), p := fun _ ↦ 9, q := mkCoord 0 0
    alpha := fun _ ↦ 1 / 1000, alpha_a := 1 / 1000
    W := fun k ↦ rankOneBeam (concreteBeamW k), W_a := rankOneBeam concreteBeamWa
    Z := rankOneBeam concreteANVec, lam := fun _ ↦ 1 / 1000, lam_a := 1 / 1000
    lam_u := fun _ ↦ 1 / 1000, lam_eve := fun _ _ ↦ 1 / 10000
    beta := fun _ ↦ 18, beta_a := 32, beta_u := fun _ ↦ 8, beta_eve := fun _ _ ↦ 0
    r := fun _ ↦ 0, r_a := 0, gamma := fun _ ↦ Real.log (1 / 500), gamma_a := Real.log (1 / 500)
    gamma_u := fun _ ↦ Real.log (1 / 1000), gamma_eve := fun _ _ ↦ Real.log (1 / 10000)
    s := fun _ ↦ Real.log 900, s_eve := fun _ ↦ Real.log 225, s_a := Real.log 900
    zeta := fun _ ↦ Real.log 9, zeta_a := Real.log 16, v1 := 0, v2 := 1 }

/-- Induced schedule for Problem $\mathbf{P}_5$ projected from `concreteScheduleP6`. -/
noncomputable def concreteScheduleP5 : ScheduleP5 2 2 2 2 := concreteScheduleP6.toScheduleP5
/-- Induced schedule for Problem $\mathbf{P}_4$ projected from `concreteScheduleP6`. -/
noncomputable def concreteScheduleP4 : ScheduleP4 2 2 2 2 := concreteScheduleP5.toScheduleP4
/-- Induced schedule for Problem $\mathbf{P}_3$ mapped from `concreteScheduleP4`. -/
noncomputable def concreteScheduleP3 : ScheduleP3 2 2 2 2 := concreteScheduleP4.toScheduleP3
/-- Induced schedule for Problem $\mathbf{P}_2$ projected from `concreteScheduleP3`. -/
noncomputable def concreteScheduleP2 : ScheduleP2 2 2 2 := concreteScheduleP3.toScheduleP2

/-- All four computing and offloading task-bit components are strictly positive under
`concreteScheduleP1`. -/
theorem concreteScheduleP1_active_computing_and_offloading :
    (∀ k, 0 < localBits concreteNet k (concreteScheduleP1.f_l k)) ∧
      (∀ k, 0 < concreteNet.slotTaskBits k - localBits concreteNet k (concreteScheduleP1.f_l k)) ∧
      (∀ k, 0 < uavComputeBits concreteNet k concreteScheduleP1.theta_a
        (concreteScheduleP1.f_u k)) ∧
      ∀ k, 0 < concreteNet.slotTaskBits k - localBits concreteNet k (concreteScheduleP1.f_l k) -
        uavComputeBits concreteNet k concreteScheduleP1.theta_a (concreteScheduleP1.f_u k) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
  · dsimp only [concreteScheduleP1]
    simp only [concreteNet_localBits, concreteNet_uavComputeBits, concreteNet_slotTaskBits]
    norm_num

/-! ### Direct Proofs of the Four Decoupled Block LMIs on `concreteScheduleP6` -/

private theorem posSemidef_rankOneBeam {ι : Type*} [Finite ι] (w : ι → ℂ) :
    (rankOneBeam w).PosSemidef := by
  rw [rankOneBeam_eq]; exact Matrix.posSemidef_vecMulVec_self_star w

private theorem isHermitian_concrete_Xreq (k : Fin 2) :
    (X_req concreteNet.Gamma_req k concreteScheduleP6.W concreteScheduleP6.Z).IsHermitian := by
  rw [X_req_eq]; dsimp only [concreteNet, concreteScheduleP6]; rw [inv_one, one_smul]
  revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
  · refine ((posSemidef_rankOneBeam _).isHermitian.add ?_).sub
      (posSemidef_rankOneBeam _).isHermitian
    first | rw [erase_fin_two.1, Finset.sum_singleton] | rw [erase_fin_two.2, Finset.sum_singleton]
    exact (posSemidef_rankOneBeam _).isHermitian

private theorem isHermitian_concrete_Xseq (k : Fin 2) :
    (X_seq concreteNet.Gamma_seq k concreteScheduleP6.W concreteScheduleP6.Z).IsHermitian := by
  rw [X_seq_eq]; dsimp only [concreteScheduleP6]
  revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
  · refine ((posSemidef_rankOneBeam _).isHermitian.add ?_).sub
      (isHermitian_real_smul _ (posSemidef_rankOneBeam _).isHermitian)
    first | rw [erase_fin_two.1, Finset.sum_singleton] | rw [erase_fin_two.2, Finset.sum_singleton]
    exact (posSemidef_rankOneBeam _).isHermitian

private theorem re_star_dot_Xreq (k : Fin 2) (x : AntennaIdx 2 2 → ℂ) :
    (star x ⬝ᵥ X_req concreteNet.Gamma_req k concreteScheduleP6.W concreteScheduleP6.Z *ᵥ x).re =
      Complex.normSq (star concreteANVec ⬝ᵥ x) +
        (∑ j ∈ Finset.univ.erase k, Complex.normSq (star (concreteBeamW j) ⬝ᵥ x)) -
        Complex.normSq (star (concreteBeamW k) ⬝ᵥ x) := by
  rw [X_req_eq]; dsimp only [concreteNet, concreteScheduleP6]
  revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
  · first | rw [erase_fin_two.1] | rw [erase_fin_two.2]
    simp only [Finset.sum_singleton, inv_one, one_smul, sub_mulVec, add_mulVec, dotProduct_sub,
      dotProduct_add, Complex.sub_re, Complex.add_re, re_star_dot_rankOneBeam]

private theorem re_star_dot_Xseq (k : Fin 2) (x : AntennaIdx 2 2 → ℂ) :
    (star x ⬝ᵥ X_seq concreteNet.Gamma_seq k concreteScheduleP6.W concreteScheduleP6.Z *ᵥ x).re =
      Complex.normSq (star concreteANVec ⬝ᵥ x) +
        (∑ j ∈ Finset.univ.erase k, Complex.normSq (star (concreteBeamW j) ⬝ᵥ x)) -
        10 * Complex.normSq (star (concreteBeamW k) ⬝ᵥ x) := by
  rw [X_seq_eq]; dsimp only [concreteNet, concreteScheduleP6]
  revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
  · first | rw [erase_fin_two.1] | rw [erase_fin_two.2]
    simp only [Finset.sum_singleton, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, Complex.real_smul, Complex.sub_re, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_star_dot_rankOneBeam]; norm_num

private theorem concrete_lmi_gu_offload (k : Fin 2) :
    (lmiBlockGUOffload concreteNet concreteNet.q_I k
      (concreteScheduleP6.lam k) (concreteScheduleP6.p k)
      (concreteScheduleP6.beta k)).PosSemidef := by
  have hρ : concreteNet.rho = 1 := concreteNet_rho_eq_one
  refine Matrix.complexHomogQuadMatrix_posSemidef_iff.mpr ⟨?_, fun x ↦ ?_⟩
  · dsimp only [concreteNet, concreteScheduleP6]
    have h9 : (((9 : ℝ) : ℂ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)) = (9 : ℝ) • 1 :=
      by ext i j; simp [Complex.real_smul]
    rw [h9]
    exact (isHermitian_real_smul _ (isHermitian_real_smul _ Matrix.isHermitian_one)).add
      (isHermitian_real_smul _ Matrix.isHermitian_one)
  · rw [Matrix.complexInhomogQuad_apply]
    set a_k := upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k)
    have ha_norm : complexVecNormSq a_k = 4 := by
      rw [complexVecNormSq_upaSteeringAt, numAntennas_two]; norm_num
    simp only [hρ, Real.sqrt_one, mul_one, numAntennas_two, Nat.cast_ofNat, concreteScheduleP6,
      re_star_real_smul_dot]
    have hA : (star x ⬝ᵥ ((1 / 1000 : ℝ) • concreteNet.C_gu k +
          (((9 : ℝ) : ℂ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ))) *ᵥ x).re =
        1009 * complexVecNormSq x := by
      simp only [concreteNet, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
        dotProduct_smul, Complex.real_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← complexVecNormSq_eq_re_dotProduct]; ring
    have hyoung := two_mul_re_star_dot_ge a_k x (by positivity : Real.sqrt 2 ≠ 0)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ha_norm] at hyoung
    rw [hA]; linarith [complexVecNormSq_nonneg x]

private theorem concrete_lmi_uav_offload :
    (lmiBlockUAVOffload concreteNet concreteNet.q_I
      concreteScheduleP6.W_a concreteScheduleP6.lam_a
      concreteScheduleP6.beta_a).PosSemidef := by
  have hρ : concreteNet.rho = 1 := concreteNet_rho_eq_one
  have hWa_a : concreteScheduleP6.W_a *ᵥ upaVec10 = ((16 : ℝ) : ℂ) • upaVec10 := by
    simp only [concreteScheduleP6, rankOneBeam_mulVec, concreteBeamWa]
    have hdot : star ((2 : ℂ) • upaVec10) ⬝ᵥ upaVec10 = 8 := by
      rw [star_smul, smul_dotProduct, orth_upaVec.2.1]; norm_num
    rw [hdot]; ext idx; simp; ring
  have ha_Wa_a : (star upaVec10 ⬝ᵥ ((16 : ℝ) : ℂ) • upaVec10).re = 64 := by
    rw [dotProduct_smul, orth_upaVec.2.1]; norm_num
  refine Matrix.complexHomogQuadMatrix_posSemidef_iff.mpr
    ⟨(isHermitian_real_smul _ (isHermitian_real_smul _ Matrix.isHermitian_one)).add
      (posSemidef_rankOneBeam _).isHermitian, fun x ↦ ?_⟩
  rw [Matrix.complexInhomogQuad_apply]
  simp only [upaSteeringAt_mec, hρ, Real.sqrt_one, one_mul, Complex.ofReal_one, one_smul,
    hWa_a, ha_Wa_a, re_star_real_smul_dot]
  have hA : 1000 * complexVecNormSq x ≤
      (star x ⬝ᵥ (concreteScheduleP6.lam_a • concreteNet.C_a +
        concreteScheduleP6.W_a) *ᵥ x).re := by
    simp only [concreteNet, concreteScheduleP6, add_mulVec, smul_mulVec, one_mulVec,
      dotProduct_add, dotProduct_smul, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← complexVecNormSq_eq_re_dotProduct, re_star_dot_rankOneBeam]
    linarith [Complex.normSq_nonneg (star concreteBeamWa ⬝ᵥ x)]
  have hyoung := two_mul_re_star_dot_ge upaVec10 x (by positivity : Real.sqrt 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_upaVec.2.1] at hyoung
  dsimp only [concreteScheduleP6] at hA ⊢; linarith [complexVecNormSq_nonneg x]

private theorem concrete_Xreq_on_ak (k : Fin 2) :
    X_req concreteNet.Gamma_req k concreteScheduleP6.W concreteScheduleP6.Z *ᵥ
      upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k) =
    (-4 : ℂ) • upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k) := by
  rcases orth_upaVec with ⟨_, h10, h01, h00_10, _, h00_01, _, h10_01, h01_10⟩
  revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [upaSteeringAt_gu_zero, X_req_eq, erase_fin_two.1]
    simp only [Finset.sum_singleton, concreteNet, inv_one, one_smul, concreteScheduleP6,
      sub_mulVec, add_mulVec, rankOneBeam_mulVec, concreteBeamW, Matrix.cons_val_zero,
      Matrix.cons_val_one, concreteANVec, star_smul, smul_dotProduct, h00_10, h01_10, h10,
      smul_zero, zero_smul, zero_add]; ext idx; simp
  · rw [upaSteeringAt_gu_one, X_req_eq, erase_fin_two.2]
    simp only [Finset.sum_singleton, concreteNet, inv_one, one_smul, concreteScheduleP6,
      sub_mulVec, add_mulVec, rankOneBeam_mulVec, concreteBeamW, Matrix.cons_val_zero,
      Matrix.cons_val_one, concreteANVec, star_smul, smul_dotProduct, h00_01, h10_01, h01,
      smul_zero, zero_smul, zero_add]; ext idx; simp

private theorem concrete_lmi_gu_down (k : Fin 2) :
    (lmiBlockGUDown concreteNet concreteNet.q_I k
      concreteScheduleP6.W concreteScheduleP6.Z
      (concreteScheduleP6.lam_u k) (concreteScheduleP6.beta_u k)).PosSemidef := by
  refine Matrix.complexHomogQuadMatrix_posSemidef_iff.mpr
    ⟨(isHermitian_real_smul _ (isHermitian_real_smul _ Matrix.isHermitian_one)).sub
      (isHermitian_concrete_Xreq k), fun x ↦ ?_⟩
  rw [Matrix.complexInhomogQuad_apply]
  have hρ : concreteNet.rho = 1 := concreteNet_rho_eq_one
  have hXreq_ak := concrete_Xreq_on_ak k
  set a_k := upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k)
  have ha_norm : complexVecNormSq a_k = 4 := by
    rw [complexVecNormSq_upaSteeringAt, numAntennas_two]; norm_num
  have hak_Xreq : (star a_k ⬝ᵥ
      X_req concreteNet.Gamma_req k concreteScheduleP6.W
        concreteScheduleP6.Z *ᵥ a_k).re = -16 := by
    rw [hXreq_ak, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      ← complexVecNormSq_eq_re_dotProduct, ha_norm]; norm_num
  rw [hak_Xreq, hXreq_ak]; simp only [hρ, Real.sqrt_one, one_mul]
  rw [show ((-1 : ℝ) : ℂ) • ((-4 : ℂ) • a_k) = ((4 : ℝ) : ℂ) • a_k by ext idx; simp,
    re_star_real_smul_dot]
  have hyoung := two_mul_re_star_dot_ge a_k x (by positivity : Real.sqrt 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ha_norm] at hyoung
  have hZ_le : Complex.normSq (star concreteANVec ⬝ᵥ x) ≤ 16 * complexVecNormSq x := by
    have : star concreteANVec ⬝ᵥ x = (2 : ℂ) * (star upaVec00 ⬝ᵥ x) := by
      change star ((2 : ℂ) • upaVec00) ⬝ᵥ x = _
      rw [star_smul, smul_dotProduct, smul_eq_mul]; norm_num
    rw [this, map_mul, show Complex.normSq (2 : ℂ) = 4 by norm_num]
    linarith [normSq_star_dot_le_of_unit upaVec00 x unit_upaVec.1]
  have hA_eq : (star x ⬝ᵥ (concreteScheduleP6.lam_u k • concreteNet.C_gu k -
        X_req concreteNet.Gamma_req k concreteScheduleP6.W concreteScheduleP6.Z) *ᵥ x).re =
      1000 * complexVecNormSq x -
        (star x ⬝ᵥ X_req concreteNet.Gamma_req k concreteScheduleP6.W
          concreteScheduleP6.Z *ᵥ x).re := by
    simp only [sub_mulVec, dotProduct_sub, Complex.sub_re, concreteNet, concreteScheduleP6,
      smul_mulVec, one_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← complexVecNormSq_eq_re_dotProduct]; ring
  rw [hA_eq, re_star_dot_Xreq]; dsimp only [concreteScheduleP6]
  linarith [sum_erase_concreteBeamW_le k x,
    Complex.normSq_nonneg (star (concreteBeamW k) ⬝ᵥ x), complexVecNormSq_nonneg x]

private theorem concrete_Xseq_on_am (m : Fin 2) :
    ∀ k : Fin 2,
      X_seq concreteNet.Gamma_seq k concreteScheduleP6.W concreteScheduleP6.Z *ᵥ
        upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_eve m) =
      ((16 : ℝ) : ℂ) • upaVec00 := by
  rcases orth_upaVec with ⟨h00, _, _, _, h10_00, _, h01_00, _, _⟩
  rw [upaSteeringAt_eve m]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
  · rw [X_seq_eq]
    first | rw [erase_fin_two.1] | rw [erase_fin_two.2]
    simp only [Finset.sum_singleton, concreteScheduleP6, sub_mulVec, add_mulVec, smul_mulVec,
      rankOneBeam_mulVec, concreteBeamW, Matrix.cons_val_zero, Matrix.cons_val_one, h01_00,
      h10_00, zero_smul, smul_zero, add_zero, sub_zero, concreteANVec]
    rw [star_smul, smul_dotProduct, h00]; ext idx; simp; ring

private theorem concrete_lmi_eve_secrecy (m k : Fin 2) :
    (lmiBlockEveSecrecy concreteNet concreteNet.q_I m k
      concreteScheduleP6.W concreteScheduleP6.Z
      (concreteScheduleP6.lam_eve m k) (concreteScheduleP6.beta_eve m k)).PosSemidef := by
  refine Matrix.complexHomogQuadMatrix_posSemidef_iff.mpr
    ⟨(isHermitian_real_smul _ (isHermitian_real_smul _ Matrix.isHermitian_one)).add
      (isHermitian_concrete_Xseq k), fun x ↦ ?_⟩
  rw [Matrix.complexInhomogQuad_apply]
  have hρ : concreteNet.rho = 1 := concreteNet_rho_eq_one
  have hXseq_am := concrete_Xseq_on_am m k
  have ham_Xseq :
      (star (upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_eve m)) ⬝ᵥ
        X_seq concreteNet.Gamma_seq k concreteScheduleP6.W concreteScheduleP6.Z *ᵥ
          upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_eve m)).re = 64 := by
    rw [hXseq_am, upaSteeringAt_eve m, dotProduct_smul, orth_upaVec.1]; norm_num
  rw [ham_Xseq, hXseq_am]
  simp only [hρ, Real.sqrt_one, one_mul, Complex.ofReal_one, one_smul, re_star_real_smul_dot]
  have hyoung := two_mul_re_star_dot_ge upaVec00 x (by norm_num : (1 : ℝ) ≠ 0)
  rw [norm_upaVec.1] at hyoung
  have hA_eq : (star x ⬝ᵥ (concreteScheduleP6.lam_eve m k • concreteNet.C_eve m +
        X_seq concreteNet.Gamma_seq k concreteScheduleP6.W concreteScheduleP6.Z) *ᵥ x).re =
      100 * complexVecNormSq x +
        (star x ⬝ᵥ X_seq concreteNet.Gamma_seq k concreteScheduleP6.W
          concreteScheduleP6.Z *ᵥ x).re := by
    simp only [add_mulVec, dotProduct_add, Complex.add_re, concreteNet, concreteScheduleP6,
      smul_mulVec, one_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← complexVecNormSq_eq_re_dotProduct]; ring
  rw [hA_eq, re_star_dot_Xseq]
  have hWk := normSq_star_dot_le_of_unit _ x (unit_concreteBeamW k)
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, Complex.normSq (star (concreteBeamW j) ⬝ᵥ x) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  dsimp only [concreteScheduleP6]
  linarith [Complex.normSq_nonneg (star concreteANVec ⬝ᵥ x), complexVecNormSq_nonneg x]

/-! ### Feasibility Across $\mathbf{P}_7$, $\mathbf{P}_6$, $\mathbf{P}_5$, $\mathbf{P}_4$, and
$\mathbf{P}_3$ -/

private theorem concrete_rem_dist :
    ‖mkCoord 0 0 - mkCoord 0 2‖ ≤ (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) * 10 * 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    show (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) * 10 * 1 = Real.sqrt (20 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]; norm_num]
  apply Real.sqrt_le_sqrt; rw [norm_sq_mkCoord_sub]; norm_num

private theorem concrete_commonP4Core :
    IsCommonP4Core concreteNet 1 concreteNet.q_I concreteScheduleP4 :=
  { slot_bounds := by decide
    lam_nonneg := by
      refine ⟨fun _ ↦ ?_, ?_, fun _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
        (dsimp only [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6]; norm_num)
    psd_matrices := ⟨posSemidef_rankOneBeam _, fun _ ↦ posSemidef_rankOneBeam _,
      posSemidef_rankOneBeam _⟩
    f_l_bounds := fun _ ↦ by
      dsimp only [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6, concreteNet]
      norm_num
    p_bounds := fun _ ↦ by
      dsimp only [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6, concreteNet]
      norm_num
    step_dist_le := by
      simp [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6, concreteNet]
    rem_dist_le := concrete_rem_dist
    trace_bounds := by
      simp only [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6, trace_rankOneBeam_re,
        Fin.sum_univ_two, concreteBeamWa, concreteBeamW, concreteANVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, concreteNet, complexVecNormSq_eq, sum_antennaIdx_two, upaVec00,
        upaVec10, upaVec01, Pi.smul_apply]; norm_num
    exp_time_sum_le := by
      simp only [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6, Fin.sum_univ_two]
      rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
    exp_task_split_le := fun k ↦ by
      dsimp only [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6]
      rw [concreteNet_hatDeltaT, concreteNet_slotTaskBits k, Real.exp_log (by norm_num)]
      dsimp only [concreteNet]; norm_num
    exp_f_u_sum_le := by
      simp only [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6, concreteNet,
        Fin.sum_univ_two]; rw [Real.exp_log (by norm_num)]; norm_num
    alpha_dom_pos := by
      refine ⟨fun _ ↦ ?_, ?_⟩ <;>
        (dsimp only [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6, concreteNet]
         norm_num)
    lmi_gu_offload := concrete_lmi_gu_offload, lmi_gu_down := concrete_lmi_gu_down
    lmi_uav_offload := concrete_lmi_uav_offload }

private theorem concrete_sq_dists :
    (∀ k, ‖concreteScheduleP6.q - concreteNet.u_gu k‖ ^ 2 + concreteNet.H ^ 2 = 900) ∧
    (∀ m, ‖concreteScheduleP6.q - concreteNet.u_eve m‖ ^ 2 + concreteNet.H ^ 2 = 225) ∧
    ‖concreteScheduleP6.q - concreteNet.u_a‖ ^ 2 + concreteNet.H ^ 2 = 900 := by
  refine ⟨fun k ↦ ?_, fun m ↦ ?_, ?_⟩
  · have h := dist3D_sq concreteNet.H concreteNet.q_I (concreteNet.u_gu k)
    rw [dist3D_gu k] at h; exact h.symm.trans (by norm_num)
  · have h := dist3D_sq concreteNet.H concreteNet.q_I (concreteNet.u_eve m)
    rw [dist3D_eve m] at h; exact h.symm.trans (by norm_num)
  · have h := dist3D_sq concreteNet.H concreteNet.q_I concreteNet.u_a
    rw [dist3D_mec] at h; exact h.symm.trans (by norm_num)

/-- `concreteScheduleP5` is feasible for Problem $\mathbf{P}_5$ on `concreteNet` in time slot `1`.
-/
theorem concreteScheduleP5_isFeasibleP5 :
    IsFeasibleP5 concreteNet 1 concreteNet.q_I concreteScheduleP5 :=
  { toIsCommonP4Core := concrete_commonP4Core
    gamma_bounds :=
      ⟨fun _ ↦ by dsimp only [concreteScheduleP5, concreteScheduleP6]
                  linarith [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 500)],
       by dsimp only [concreteScheduleP5, concreteScheduleP6]
          linarith [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 500)],
       fun _ ↦ by dsimp only [concreteScheduleP5, concreteScheduleP6]
                  linarith [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 1000)],
       fun _ _ ↦ by dsimp only [concreteScheduleP5, concreteScheduleP6]
                    linarith [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 10000)]⟩
    s_bounds :=
      ⟨fun k ↦ by change ‖concreteScheduleP6.q - concreteNet.u_gu k‖ ^ 2 + concreteNet.H ^ 2 ≤ _
                  rw [concrete_sq_dists.1 k]; simp only [concreteScheduleP5, concreteScheduleP6]
                  rw [Real.exp_log (by norm_num)],
       fun m ↦ by change ‖concreteScheduleP6.q - concreteNet.u_eve m‖ ^ 2 + concreteNet.H ^ 2 ≤ _
                  rw [concrete_sq_dists.2.1 m]; simp only [concreteScheduleP5, concreteScheduleP6]
                  rw [Real.exp_log (by norm_num)],
       by change ‖concreteScheduleP6.q - concreteNet.u_a‖ ^ 2 + concreteNet.H ^ 2 ≤ _
          rw [concrete_sq_dists.2.2]; simp only [concreteScheduleP5, concreteScheduleP6]
          rw [Real.exp_log (by norm_num)]⟩
    exp_beta_ge := by
      refine ⟨fun _ ↦ ?_, ?_⟩ <;>
        (simp only [concreteScheduleP5, concreteScheduleP6, Real.exp_add]
         rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num)
    exp_beta_u_ge := fun k ↦ by
      change Real.exp (concreteScheduleP6.gamma_u k + concreteScheduleP6.s k) +
        concreteNet.sigma_gu_sq k * (‖concreteScheduleP6.q - concreteNet.u_gu k‖ ^ 2 +
          concreteNet.H ^ 2) ≤ concreteScheduleP6.beta_u k
      rw [concrete_sq_dists.1 k]; simp only [concreteScheduleP6, concreteNet, Real.exp_add]
      rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
    exp_beta_eve_le := fun m k ↦ by
      change concreteScheduleP6.beta_eve m k +
        Real.exp (concreteScheduleP6.gamma_eve m k + concreteScheduleP6.s_eve m) ≤
        concreteNet.sigma_eve_sq m * (‖concreteScheduleP6.q - concreteNet.u_eve m‖ ^ 2 +
          concreteNet.H ^ 2)
      rw [concrete_sq_dists.2.1 m]; simp only [concreteScheduleP6, concreteNet, Real.exp_add]
      rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
    r_bounds := by
      refine ⟨fun _ ↦ ?_, ?_⟩ <;>
        (simp only [concreteScheduleP5, concreteScheduleP6, concreteNet, Real.exp_zero]
         rw [show (1 : ℝ) + (1 / 1000) / (1 / 1000) = 2 by norm_num,
           Real.logb_self_eq_one (by norm_num)])
    exp_rate_gu_ge := fun k ↦ by
      dsimp only [concreteScheduleP5, concreteScheduleP6]
      rw [concreteNet_hatDeltaT, concreteNet_slotTaskBits k, add_zero, Real.exp_log (by norm_num)]
      dsimp only [concreteNet]; norm_num
    exp_rate_uav_ge := by
      simp only [concreteScheduleP5, concreteScheduleP6, concreteNet_hatDeltaT,
        concreteNet_slotTaskBits, add_zero, Fin.sum_univ_two, Real.exp_add]
      dsimp only [concreteNet]; rw [Real.exp_log (by norm_num)]; norm_num
    lmi_eve_secrecy := concrete_lmi_eve_secrecy }

/-- `concreteScheduleP6` is feasible for Problem $\mathbf{P}_6$ on `concreteNet` in slot `1`. -/
theorem concreteScheduleP6_isFeasibleP6 :
    IsFeasibleP6 concreteNet 1 concreteNet.q_I concreteScheduleP6 :=
  { toIsFeasibleP5 := concreteScheduleP5_isFeasibleP5
    zeta_ge := fun _ ↦ by simp only [concreteScheduleP6]; rw [Real.exp_log (by norm_num)]
    zeta_a_ge := by
      simp only [concreteScheduleP6, trace_rankOneBeam_re, concreteBeamWa, complexVecNormSq_eq,
        sum_antennaIdx_two, upaVec10, Pi.smul_apply]
      rw [Real.exp_log (by norm_num)]; norm_num
    v1_ge := by simp [concreteScheduleP6, concreteNet], v2_ne_zero := by simp [concreteScheduleP6]
    v2_inv_sq_le := by simp [concreteScheduleP6, concreteNet]
    v2_pos := by simp [concreteScheduleP6] }

/-- `concreteScheduleP6` is a fixed-point feasible schedule of $\mathbf{P}_7$ around itself. -/
theorem concreteScheduleP6_isFeasibleP7 :
    IsFeasibleP7 concreteNet 1 concreteNet.q_I concreteScheduleP6 concreteScheduleP6 :=
  let p5 := concreteScheduleP5_isFeasibleP5
  let p6 := concreteScheduleP6_isFeasibleP6
  { toIsCommonP4Core := concrete_commonP4Core, exp_beta_ge := p5.exp_beta_ge
    exp_beta_u_ge := p5.exp_beta_u_ge, r_bounds := p5.r_bounds, v1_ge := p6.v1_ge
    lmi_eve_secrecy := concrete_lmi_eve_secrecy
    lin_gamma_bounds := by simp only [expLinearApprox_self]; exact p5.gamma_bounds
    lin_s_bounds := by simp only [chi1_self, expLinearApprox_self]; exact p5.s_bounds
    lin_rate_gu_ge := fun k ↦ by rw [chi2_self]; exact p5.exp_rate_gu_ge k
    lin_rate_uav_ge := by rw [chi3_self]; exact p5.exp_rate_uav_ge
    lin_beta_eve_le := fun m k ↦ by rw [chi4_self]; exact p5.exp_beta_eve_le m k
    lin_zeta_bounds := by simp only [expLinearApprox_self]; exact ⟨p6.zeta_ge, p6.zeta_a_ge⟩
    v2_ne_zero := p6.v2_ne_zero, lin_v2_inv_sq_le := by rw [chi5_self]; exact p6.v2_inv_sq_le
    v2_pos := p6.v2_pos }

/-- `concreteScheduleP4` is feasible for Problem $\mathbf{P}_4$ on `concreteNet` in slot `1`. -/
theorem concreteScheduleP4_isFeasibleP4 :
    IsFeasibleP4 concreteNet 1 concreteNet.q_I concreteScheduleP4 :=
  { toIsCommonP4Core := concrete_commonP4Core
    exp_offload_gu_ge := fun k ↦ by
      dsimp only [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6]
      rw [concreteNet_hatDeltaT, concreteNet_slotTaskBits k, Real.exp_log (by norm_num)]
      dsimp only [concreteNet]
      rw [show (1 : ℝ) + (1 / 1000) / (1 / 1000) = 2 by norm_num,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    exp_offload_uav_ge := by
      simp only [concreteScheduleP4, concreteScheduleP5, concreteScheduleP6,
        concreteNet_hatDeltaT, concreteNet_slotTaskBits, Fin.sum_univ_two, Real.exp_add]
      dsimp only [concreteNet]
      rw [Real.exp_log (by norm_num), show (1 : ℝ) + (1 / 1000) / (1 / 1000) = 2 by norm_num,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    beta_ge := fun k ↦ by
      change (concreteScheduleP6.alpha k + concreteScheduleP6.lam k) *
        dist3D concreteNet.H concreteNet.q_I (concreteNet.u_gu k) ^ 2 ≤ concreteScheduleP6.beta k
      rw [dist3D_gu k]; dsimp only [concreteScheduleP6]; norm_num
    beta_a_ge := by
      change (concreteScheduleP6.alpha_a + concreteScheduleP6.lam_a) *
        dist3D concreteNet.H concreteNet.q_I concreteNet.u_a ^ 2 ≤ concreteScheduleP6.beta_a
      rw [dist3D_mec]; dsimp only [concreteScheduleP6]; norm_num
    beta_u_ge := fun k ↦ by
      change (concreteScheduleP6.lam_u k + concreteNet.sigma_gu_sq k) *
        dist3D concreteNet.H concreteNet.q_I (concreteNet.u_gu k) ^ 2 ≤
          concreteScheduleP6.beta_u k
      rw [dist3D_gu k]; dsimp only [concreteScheduleP6, concreteNet]; norm_num
    beta_eve_le := fun m k ↦ by
      change concreteScheduleP6.beta_eve m k ≤
        (concreteNet.sigma_eve_sq m - concreteScheduleP6.lam_eve m k) *
          dist3D concreteNet.H concreteNet.q_I (concreteNet.u_eve m) ^ 2
      rw [dist3D_eve m]; dsimp only [concreteScheduleP6, concreteNet]; norm_num
    lmi_eve_secrecy := concrete_lmi_eve_secrecy }

/-- `concreteScheduleP3` is feasible for Problem $\mathbf{P}_3$ on `concreteNet` in slot `1`. -/
theorem concreteScheduleP3_isFeasibleP3 :
    IsFeasibleP3 concreteNet 1 concreteNet.q_I concreteScheduleP3 :=
  let c4 := concrete_commonP4Core
  let p4 := concreteScheduleP4_isFeasibleP4
  { slot_bounds := c4.slot_bounds, lam_nonneg := c4.lam_nonneg, psd_matrices := c4.psd_matrices
    f_l_bounds := c4.f_l_bounds
    p_bounds := c4.p_bounds, f_u_sum_le := c4.exp_f_u_sum_le, step_dist_le := c4.step_dist_le
    rem_dist_le := c4.rem_dist_le, time_sum_le := c4.exp_time_sum_le
    nonneg_vars := ⟨fun _ ↦ (Real.exp_pos _).le, (Real.exp_pos _).le, fun _ ↦ (Real.exp_pos _).le⟩
    task_split_le := c4.exp_task_split_le, trace_bounds := c4.trace_bounds
    alpha_dom_pos := c4.alpha_dom_pos, offload_gu_rate_ge := p4.exp_offload_gu_ge
    offload_uav_rate_ge := by
      change (∑ k : Fin 2, (concreteNet.slotTaskBits k - localBits concreteNet k (1 / 4) -
          uavComputeBits concreteNet k (Real.exp (Real.log (1 / 2)))
            (Real.exp (Real.log (1 / 2))))) ≤
        Real.exp (Real.log (1 / 2)) * concreteNet.hatDeltaT * concreteNet.B *
          Real.logb 2 (1 + (1 / 1000 : ℝ) / concreteNet.sigma_a_sq)
      rw [Real.exp_log (by norm_num)]
      simp only [concreteNet_slotTaskBits, concreteNet_localBits, concreteNet_uavComputeBits,
        concreteNet_hatDeltaT, Fin.sum_univ_two]; dsimp only [concreteNet]
      rw [show (1 : ℝ) + (1 / 1000) / (1 / 1000) = 2 by norm_num,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    beta_ge := p4.beta_ge, beta_a_ge := p4.beta_a_ge, beta_u_ge := p4.beta_u_ge
    beta_eve_le := p4.beta_eve_le, lmi_gu_offload := concrete_lmi_gu_offload
    lmi_gu_down := concrete_lmi_gu_down, lmi_eve_secrecy := concrete_lmi_eve_secrecy
    lmi_uav_offload := concrete_lmi_uav_offload }

/-! ### Worst-Case Channel Error Bounds and Feasibility for $\mathbf{P}_2$ and $\mathbf{P}_1$ -/

private theorem concrete_guOffload_channel_lower (k : Fin 2) (e_k : AntennaIdx 2 2 → ℂ)
    (he : e_k ∈ channelEllipsoid (concreteNet.C_gu k)) :
    (1 / 1000 : ℝ) ≤ 9 * complexVecNormSq
      (channelVec (losChannel concreteNet concreteScheduleP1.q (concreteNet.u_gu k)
        (upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k))) e_k) := by
  have he_le := channelEllipsoid_concrete_le e_k he
  set h_bar := losChannel concreteNet concreteScheduleP1.q (concreteNet.u_gu k)
    (upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k))
  have hbar_norm : complexVecNormSq h_bar = 4 / 900 := by
    have hd : dist3D concreteNet.H concreteScheduleP1.q (concreteNet.u_gu k) = 30 := dist3D_gu k
    have ha := complexVecNormSq_upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k)
    rw [complexVecNormSq_eq, numAntennas_two] at ha
    simp only [h_bar, losChannel_eq, concreteNet_rho_eq_one, Real.sqrt_one, hd,
      complexVecNormSq_eq, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum, ha]; norm_num
  have hlow := complexVecNormSq_add_lower h_bar e_k
  rw [hbar_norm, ← channelVec_eq] at hlow; linarith

private theorem concrete_uavOffload_gain_lower (e_a : AntennaIdx 2 2 → ℂ)
    (he : e_a ∈ channelEllipsoid concreteNet.C_a) :
    (1 / 1000 : ℝ) ≤ Complex.normSq
      (star (channelVec (losChannel concreteNet concreteScheduleP1.q concreteNet.u_a
        (upaSteeringAt concreteNet concreteNet.q_I concreteNet.u_a)) e_a) ⬝ᵥ concreteBeamWa) := by
  have he_le := channelEllipsoid_concrete_le e_a he
  have hd : dist3D concreteNet.H concreteScheduleP1.q concreteNet.u_a = 30 := dist3D_mec
  have hdot : star (channelVec (losChannel concreteNet concreteScheduleP1.q concreteNet.u_a
        (upaSteeringAt concreteNet concreteNet.q_I concreteNet.u_a)) e_a) ⬝ᵥ concreteBeamWa =
      (4 / 15 : ℂ) + (2 : ℂ) * (star e_a ⬝ᵥ upaVec10) := by
    simp only [channelVec_eq, losChannel_eq, concreteNet_rho_eq_one, Real.sqrt_one, hd,
      upaSteeringAt_mec, concreteBeamWa, star_add, add_dotProduct, dotProduct_smul, star_smul,
      smul_dotProduct, orth_upaVec.2.1]; norm_num; ring
  have hcs : Complex.normSq ((2 : ℂ) * (star e_a ⬝ᵥ upaVec10)) ≤ 16 * complexVecNormSq e_a := by
    rw [map_mul, show Complex.normSq (2 : ℂ) = 4 by norm_num]
    linarith [normSq_dot_star_le_of_unit upaVec10 e_a unit_upaVec.2.1]
  have hlow := normSq_add_lower_bound (4 / 15 : ℂ) ((2 : ℂ) * (star e_a ⬝ᵥ upaVec10))
  have hmain : Complex.normSq (4 / 15 : ℂ) = 16 / 225 := by norm_num
  rw [hdot]; linarith

private theorem concrete_sinrGU_ineq (k : Fin 2) (e_k : AntennaIdx 2 2 → ℂ)
    (he : e_k ∈ channelEllipsoid (concreteNet.C_gu k)) :
    let h_k := channelVec (losChannel concreteNet concreteScheduleP1.q (concreteNet.u_gu k)
      (upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k))) e_k
    concreteNet.sigma_gu_sq k +
        (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_k ⬝ᵥ concreteBeamW j)) +
        (star h_k ⬝ᵥ concreteScheduleP1.Z *ᵥ h_k).re ≤
      Complex.normSq (star h_k ⬝ᵥ concreteBeamW k) := by
  intro h_k
  have he_le := channelEllipsoid_concrete_le e_k he
  have hd : dist3D concreteNet.H concreteScheduleP1.q (concreteNet.u_gu k) = 30 := dist3D_gu k
  rcases orth_concreteBeamW k with ⟨hkk, hkj, h00k⟩
  have hd_sig : star h_k ⬝ᵥ concreteBeamW k = (2 / 15 : ℂ) + star e_k ⬝ᵥ concreteBeamW k := by
    simp only [h_k, channelVec_eq, losChannel_eq, concreteNet_rho_eq_one, Real.sqrt_one, hd,
      upaSteeringAt_gu k, star_add, add_dotProduct, star_smul, smul_dotProduct, hkk]; norm_num
  have hd_int : (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_k ⬝ᵥ concreteBeamW j)) ≤
      4 * complexVecNormSq e_k := by
    have hterm (j : Fin 2) (hj : j ∈ Finset.univ.erase k) :
        Complex.normSq (star h_k ⬝ᵥ concreteBeamW j) =
          Complex.normSq (star (concreteBeamW j) ⬝ᵥ e_k) := by
      rw [normSq_star_dot_comm (concreteBeamW j) e_k]; congr 1
      simp only [h_k, channelVec_eq, losChannel_eq, concreteNet_rho_eq_one, Real.sqrt_one, hd,
        upaSteeringAt_gu k, star_add, add_dotProduct, star_smul, smul_dotProduct, hkj j hj,
        smul_zero, zero_add]
    rw [Finset.sum_congr rfl hterm]; exact sum_erase_concreteBeamW_le k e_k
  have hd_an : (star h_k ⬝ᵥ concreteScheduleP1.Z *ᵥ h_k).re =
      4 * Complex.normSq (star e_k ⬝ᵥ upaVec00) := by
    simp only [concreteScheduleP1, re_star_dot_rankOneBeam]
    have : star concreteANVec ⬝ᵥ h_k = (2 : ℂ) * (star upaVec00 ⬝ᵥ e_k) := by
      simp only [concreteANVec, h_k, channelVec_eq, losChannel_eq, concreteNet_rho_eq_one,
        Real.sqrt_one, hd, upaSteeringAt_gu k, star_smul, smul_dotProduct, dotProduct_add,
        dotProduct_smul, h00k, smul_eq_mul]; norm_num
    rw [this, map_mul, normSq_star_dot_comm]; norm_num
  have hmain : Complex.normSq (2 / 15 : ℂ) = 4 / 225 := by norm_num
  rw [hd_sig, hd_an]; dsimp only [concreteNet]
  linarith [normSq_add_lower_bound (2 / 15 : ℂ) (star e_k ⬝ᵥ concreteBeamW k),
    normSq_dot_star_le_of_unit upaVec00 e_k unit_upaVec.1,
    normSq_dot_star_le_of_unit (concreteBeamW k) e_k (unit_concreteBeamW k)]

private theorem concrete_sinrEve_ineq (m : Fin 2) :
    ∀ (k : Fin 2) (e_m : AntennaIdx 2 2 → ℂ),
      e_m ∈ channelEllipsoid (concreteNet.C_eve m) →
      let h_m := channelVec (losChannel concreteNet concreteScheduleP1.q (concreteNet.u_eve m)
        (upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_eve m))) e_m
      10 * Complex.normSq (star h_m ⬝ᵥ concreteBeamW k) ≤
        concreteNet.sigma_eve_sq m +
          (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_m ⬝ᵥ concreteBeamW j)) +
          (star h_m ⬝ᵥ concreteScheduleP1.Z *ᵥ h_m).re := by
  have hd : dist3D concreteNet.H concreteScheduleP1.q (concreteNet.u_eve m) = 15 := dist3D_eve m
  refine Fin.forall_fin_two.mpr ⟨fun e_m he ↦ ?_, fun e_m he ↦ ?_⟩ <;>
  · intro h_m
    have he_le := channelEllipsoid_concrete_le e_m he
    have hd_an : (64 / 225 : ℝ) * (3 / 4) - 48 * complexVecNormSq e_m ≤
        (star h_m ⬝ᵥ concreteScheduleP1.Z *ᵥ h_m).re := by
      simp only [concreteScheduleP1, re_star_dot_rankOneBeam]
      have han : star concreteANVec ⬝ᵥ h_m = (8 / 15 : ℂ) + (2 : ℂ) * (star upaVec00 ⬝ᵥ e_m) := by
        simp only [concreteANVec, h_m, channelVec_eq, losChannel_eq, concreteNet_rho_eq_one,
          Real.sqrt_one, hd, upaSteeringAt_eve m, star_smul, smul_dotProduct,
          dotProduct_add, dotProduct_smul, orth_upaVec.1]; norm_num
      rw [han]
      have hlow := normSq_add_lower_bound (8 / 15 : ℂ) ((2 : ℂ) * (star upaVec00 ⬝ᵥ e_m))
      have hmain : Complex.normSq (8 / 15 : ℂ) = 64 / 225 := by norm_num
      have h2 : Complex.normSq ((2 : ℂ) * (star upaVec00 ⬝ᵥ e_m)) ≤
          16 * complexVecNormSq e_m := by
        rw [map_mul, show Complex.normSq (2 : ℂ) = 4 by norm_num]
        linarith [normSq_star_dot_le_of_unit upaVec00 e_m unit_upaVec.1]
      linarith
    have hint (s : Finset (Fin 2)) : 0 ≤ ∑ j ∈ s, Complex.normSq (star h_m ⬝ᵥ concreteBeamW j) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    first
    | (have hsig : star h_m ⬝ᵥ concreteBeamW 0 = star e_m ⬝ᵥ upaVec10 := by
         simp only [h_m, channelVec_eq, losChannel_eq, concreteNet_rho_eq_one, Real.sqrt_one, hd,
           upaSteeringAt_eve m, concreteBeamW, Matrix.cons_val_zero, star_add, add_dotProduct,
           star_smul, smul_dotProduct, orth_upaVec.2.2.2.1, smul_zero, zero_add]
       rw [hsig]; dsimp only [concreteNet]
       linarith [hint (Finset.univ.erase 0),
         normSq_dot_star_le_of_unit upaVec10 e_m unit_upaVec.2.1])
    | (have hsig : star h_m ⬝ᵥ concreteBeamW 1 = star e_m ⬝ᵥ upaVec01 := by
         simp only [h_m, channelVec_eq, losChannel_eq, concreteNet_rho_eq_one, Real.sqrt_one, hd,
           upaSteeringAt_eve m, concreteBeamW, Matrix.cons_val_one, Matrix.cons_val_zero,
           star_add, add_dotProduct, star_smul, smul_dotProduct, orth_upaVec.2.2.2.2.2.1,
           smul_zero, zero_add]
       rw [hsig]; dsimp only [concreteNet]
       linarith [hint (Finset.univ.erase 1),
         normSq_dot_star_le_of_unit upaVec01 e_m unit_upaVec.2.2])

/-- `concreteScheduleP1` is feasible for Problem $\mathbf{P}_1$ on `concreteNet` in slot `1`. -/
theorem concreteScheduleP1_isFeasibleP1 :
    IsFeasibleP1 concreteNet 1 concreteNet.q_I concreteScheduleP1 :=
  { slot_bounds := by decide
    f_l_bounds := fun _ ↦ by dsimp only [concreteScheduleP1, concreteNet]; norm_num
    f_u_sum_le := by simp only [concreteScheduleP1, concreteNet, Fin.sum_univ_two]; norm_num
    p_bounds := fun _ ↦ by dsimp only [concreteScheduleP1, concreteNet]; norm_num
    w_a_power_le := by
      simp only [concreteScheduleP1, concreteBeamWa, complexVecNormSq_eq, sum_antennaIdx_two,
        upaVec10, concreteNet, Pi.smul_apply]; norm_num
    down_power_le := by
      simp only [concreteScheduleP1, trace_rankOneBeam_re, Fin.sum_univ_two, concreteBeamW,
        concreteANVec, Matrix.cons_val_zero, Matrix.cons_val_one, complexVecNormSq_eq,
        sum_antennaIdx_two, upaVec00, upaVec10, upaVec01, concreteNet, Pi.smul_apply]; norm_num
    sinr_gu_ge := fun k e_k he ↦ by
      have hZ : concreteScheduleP1.Z.PosSemidef := posSemidef_rankOneBeam _
      refine (le_div_iff₀ (sinrGU_denom_pos (concreteNet_isPhysical.sigma_gu_sq_pos k)
        concreteScheduleP1.w hZ _)).mpr ?_
      have hineq := concrete_sinrGU_ineq k e_k he
      dsimp only [concreteNet, concreteScheduleP1] at hineq ⊢; linarith
    sinr_eve_le := fun m k e_m he ↦ by
      have hZ : concreteScheduleP1.Z.PosSemidef := posSemidef_rankOneBeam _
      refine (div_le_iff₀ (sinrEve_denom_pos k (concreteNet_isPhysical.sigma_eve_sq_pos m)
        concreteScheduleP1.w hZ _)).mpr ?_
      have hineq := concrete_sinrEve_ineq m k e_m he
      dsimp only [concreteNet, concreteScheduleP1] at hineq ⊢; linarith
    step_dist_le := by simp [concreteScheduleP1, concreteNet], rem_dist_le := concrete_rem_dist
    nonneg_vars := by
      refine ⟨fun _ ↦ ?_, ?_, fun _ ↦ ?_⟩ <;> (dsimp only [concreteScheduleP1]; norm_num)
    Z_posSemidef := posSemidef_rankOneBeam _
    time_sum_le := by simp only [concreteScheduleP1, Fin.sum_univ_two]; norm_num
    offload_gu_ge := fun k e_k he ↦ by
      have hch := concrete_guOffload_channel_lower k e_k he
      set ch := channelVec (losChannel concreteNet concreteScheduleP1.q (concreteNet.u_gu k)
        (upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k))) e_k
      have hlog : (1 : ℝ) ≤ Real.logb 2 (1 + 9 * complexVecNormSq ch / (1 / 1000)) :=
        (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_le
          (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith))
      change concreteNet.slotTaskBits k - localBits concreteNet k (1 / 4) ≤
        (1 / 4 : ℝ) * concreteNet.hatDeltaT * concreteNet.B *
          Real.logb 2 (1 + 9 * complexVecNormSq ch / (1 / 1000))
      rw [concreteNet_slotTaskBits k, concreteNet_localBits k, concreteNet_hatDeltaT]
      dsimp only [concreteNet]; linarith
    offload_uav_ge := fun e_a he ↦ by
      have hch := concrete_uavOffload_gain_lower e_a he
      set ch := channelVec (losChannel concreteNet concreteScheduleP1.q concreteNet.u_a
        (upaSteeringAt concreteNet concreteNet.q_I concreteNet.u_a)) e_a
      have hlog : (1 : ℝ) ≤
          Real.logb 2 (1 + Complex.normSq (star ch ⬝ᵥ concreteBeamWa) / (1 / 1000)) :=
        (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_le
          (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith))
      change (∑ k : Fin 2, (concreteNet.slotTaskBits k - localBits concreteNet k (1 / 4) -
          uavComputeBits concreteNet k (1 / 2) (1 / 2))) ≤
        (1 / 2 : ℝ) * concreteNet.hatDeltaT * concreteNet.B *
          Real.logb 2 (1 + Complex.normSq (star ch ⬝ᵥ concreteBeamWa) / (1 / 1000))
      simp only [concreteNet_slotTaskBits, concreteNet_localBits, concreteNet_uavComputeBits,
        concreteNet_hatDeltaT, Fin.sum_univ_two]; dsimp only [concreteNet]; linarith
    task_split_le := fun k ↦ by
      dsimp only [concreteScheduleP1]
      rw [concreteNet_localBits k, concreteNet_uavComputeBits k, concreteNet_slotTaskBits k]
      norm_num }

/-- `concreteScheduleP1` also satisfies the fixed time-slot benchmark `IsFixedTimeSlotP1`. -/
theorem concreteScheduleP1_isFixedTimeSlotP1 :
    IsFixedTimeSlotP1 concreteNet 1 concreteNet.q_I concreteScheduleP1 := by
  refine ⟨concreteScheduleP1_isFeasibleP1, rfl, fun _ ↦ ?_⟩
  dsimp only [concreteScheduleP1]; norm_num

private theorem sinr_quad_factor {H : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ}
    (hH : H.IsHermitian) {d : ℝ} (hd : 0 < d) (σ : ℝ) (a e : AntennaIdx 2 2 → ℂ) :
    σ * d ^ 2 + concreteNet.rho * (star a ⬝ᵥ H *ᵥ a).re +
        2 * (star e ⬝ᵥ (((d * Real.sqrt concreteNet.rho : ℝ) : ℂ) • (H *ᵥ a))).re +
        d ^ 2 * (star e ⬝ᵥ H *ᵥ e).re =
      d ^ 2 * (σ + (star (((Real.sqrt concreteNet.rho / d : ℝ) : ℂ) • a + e) ⬝ᵥ
        H *ᵥ (((Real.sqrt concreteNet.rho / d : ℝ) : ℂ) • a + e)).re) := by
  rw [hermitian_los_quad_eq hH (Real.sqrt concreteNet.rho / d) a e, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_pow,
    Real.sq_sqrt concreteNet.rho_nonneg]
  field_simp [hd.ne']; ring

/-- `concreteScheduleP2` is feasible for the SDR Problem $\mathbf{P}_2$ in slot `1`. -/
theorem concreteScheduleP2_isFeasibleP2 :
    IsFeasibleP2 concreteNet 1 concreteNet.q_I concreteScheduleP2 :=
  let c3 := concreteScheduleP3_isFeasibleP3
  { slot_bounds := c3.slot_bounds
    W_a_posSemidef := c3.psd_matrices.1, W_posSemidef := c3.psd_matrices.2.1
    Z_posSemidef := c3.psd_matrices.2.2, f_l_bounds := c3.f_l_bounds, f_u_sum_le := c3.f_u_sum_le
    p_bounds := c3.p_bounds, step_dist_le := c3.step_dist_le, rem_dist_le := c3.rem_dist_le
    nonneg_vars := c3.nonneg_vars, time_sum_le := c3.time_sum_le, task_split_le := c3.task_split_le
    W_a_trace_le := c3.trace_bounds.1, down_trace_le := c3.trace_bounds.2
    alpha_dom_pos := c3.alpha_dom_pos.1, alpha_a_dom_pos := c3.alpha_dom_pos.2
    offload_gu_rate_ge := c3.offload_gu_rate_ge, offload_uav_rate_ge := c3.offload_uav_rate_ge
    alpha_le_quad := fun k e_k he ↦ by
      have hch := concrete_guOffload_channel_lower k e_k he
      set d_k := dist3D concreteNet.H (mkCoord 0 0) (concreteNet.u_gu k)
      set a_k := upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k)
      have ha_k : complexVecNormSq a_k = (numAntennas 2 2 : ℝ) :=
        complexVecNormSq_upaSteeringAt _ _ _
      have hid := hermitian_los_quad_eq
        (Matrix.isHermitian_one (α := ℂ) (n := AntennaIdx 2 2))
        (Real.sqrt concreteNet.rho / d_k) a_k e_k
      simp only [one_mulVec, ← complexVecNormSq_eq_re_dotProduct, div_pow,
        Real.sq_sqrt concreteNet.rho_nonneg, ha_k] at hid
      change (1 / 1000 : ℝ) ≤ 9 * complexVecNormSq
        (((Real.sqrt concreteNet.rho / d_k : ℝ) : ℂ) • a_k + e_k) at hch
      rw [hid] at hch
      change (1 / 1000 : ℝ) ≤ 9 * (concreteNet.rho * (numAntennas 2 2 : ℝ) / d_k ^ 2 +
        2 * (star e_k ⬝ᵥ (((Real.sqrt concreteNet.rho / d_k : ℝ) : ℂ) • a_k)).re +
        (star e_k ⬝ᵥ e_k).re)
      rw [← complexVecNormSq_eq_re_dotProduct, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [show (concreteNet.rho / d_k ^ 2) * (numAntennas 2 2 : ℝ) =
        concreteNet.rho * (numAntennas 2 2 : ℝ) / d_k ^ 2 by ring]
    alpha_a_le_quad := fun e_a he ↦ by
      have hch := concrete_uavOffload_gain_lower e_a he
      set d_a := dist3D concreteNet.H (mkCoord 0 0) concreteNet.u_a
      set a_a := upaSteeringAt concreteNet concreteNet.q_I concreteNet.u_a
      have hid := hermitian_los_quad_eq (posSemidef_rankOneBeam concreteBeamWa).isHermitian
        (Real.sqrt concreteNet.rho / d_a) a_a e_a
      rw [re_star_dot_rankOneBeam] at hid
      change (1 / 1000 : ℝ) ≤ Complex.normSq
        (star (((Real.sqrt concreteNet.rho / d_a : ℝ) : ℂ) • a_a + e_a) ⬝ᵥ concreteBeamWa) at hch
      rw [normSq_star_dot_comm, hid] at hch
      change (1 / 1000 : ℝ) ≤
        concreteNet.rho * (star a_a ⬝ᵥ rankOneBeam concreteBeamWa *ᵥ a_a).re / d_a ^ 2 +
          2 * (star e_a ⬝ᵥ
            (((Real.sqrt concreteNet.rho / d_a : ℝ) : ℂ) •
              (rankOneBeam concreteBeamWa *ᵥ a_a))).re +
          (star e_a ⬝ᵥ rankOneBeam concreteBeamWa *ᵥ e_a).re
      rw [dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      linarith [show (Real.sqrt concreteNet.rho / d_a) ^ 2 *
          (star a_a ⬝ᵥ rankOneBeam concreteBeamWa *ᵥ a_a).re =
        concreteNet.rho * (star a_a ⬝ᵥ rankOneBeam concreteBeamWa *ᵥ a_a).re / d_a ^ 2 by
          rw [div_pow, Real.sq_sqrt concreteNet.rho_nonneg]; ring]
    sinr_gu_quad_nonpos := fun k e_k he ↦ by
      have hineq := concrete_sinrGU_ineq k e_k he
      set d_k := dist3D concreteNet.H (mkCoord 0 0) (concreteNet.u_gu k)
      set a_k := upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_gu k)
      have hd_pos : 0 < d_k := dist3D_pos (by simp [concreteNet]) _ _
      set Xreq := X_req concreteNet.Gamma_req k concreteScheduleP6.W concreteScheduleP6.Z
      set h_k := ((Real.sqrt concreteNet.rho / d_k : ℝ) : ℂ) • a_k + e_k
      change concreteNet.sigma_gu_sq k * d_k ^ 2 +
        concreteNet.rho * (star a_k ⬝ᵥ Xreq *ᵥ a_k).re +
        2 * (star e_k ⬝ᵥ (((d_k * Real.sqrt concreteNet.rho : ℝ) : ℂ) • (Xreq *ᵥ a_k))).re +
        d_k ^ 2 * (star e_k ⬝ᵥ Xreq *ᵥ e_k).re ≤ 0
      rw [sinr_quad_factor (isHermitian_concrete_Xreq k) hd_pos
        (concreteNet.sigma_gu_sq k) a_k e_k]
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      rw [re_star_dot_Xreq]
      change concreteNet.sigma_gu_sq k +
          (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_k ⬝ᵥ concreteBeamW j)) +
          (star h_k ⬝ᵥ rankOneBeam concreteANVec *ᵥ h_k).re ≤
        Complex.normSq (star h_k ⬝ᵥ concreteBeamW k) at hineq
      rw [re_star_dot_rankOneBeam] at hineq
      have hsum : (∑ j ∈ Finset.univ.erase k, Complex.normSq (star (concreteBeamW j) ⬝ᵥ h_k)) =
          ∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_k ⬝ᵥ concreteBeamW j) :=
        Finset.sum_congr rfl fun _ _ ↦ normSq_star_dot_comm _ _
      rw [hsum, normSq_star_dot_comm (concreteBeamW k) h_k]; linarith
    sinr_eve_quad_nonneg := fun m k e_m he ↦ by
      have hineq := concrete_sinrEve_ineq m k e_m he
      set d_m := dist3D concreteNet.H (mkCoord 0 0) (concreteNet.u_eve m)
      set a_m := upaSteeringAt concreteNet concreteNet.q_I (concreteNet.u_eve m)
      have hd_pos : 0 < d_m := dist3D_pos (by simp [concreteNet]) _ _
      set Xseq := X_seq concreteNet.Gamma_seq k concreteScheduleP6.W concreteScheduleP6.Z
      set h_m := ((Real.sqrt concreteNet.rho / d_m : ℝ) : ℂ) • a_m + e_m
      change 0 ≤ concreteNet.sigma_eve_sq m * d_m ^ 2 +
        concreteNet.rho * (star a_m ⬝ᵥ Xseq *ᵥ a_m).re +
        2 * (star e_m ⬝ᵥ (((d_m * Real.sqrt concreteNet.rho : ℝ) : ℂ) • (Xseq *ᵥ a_m))).re +
        d_m ^ 2 * (star e_m ⬝ᵥ Xseq *ᵥ e_m).re
      rw [sinr_quad_factor (isHermitian_concrete_Xseq k) hd_pos
        (concreteNet.sigma_eve_sq m) a_m e_m]
      apply mul_nonneg (sq_nonneg _)
      rw [re_star_dot_Xseq]
      change 10 * Complex.normSq (star h_m ⬝ᵥ concreteBeamW k) ≤
        concreteNet.sigma_eve_sq m +
          (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_m ⬝ᵥ concreteBeamW j)) +
          (star h_m ⬝ᵥ rankOneBeam concreteANVec *ᵥ h_m).re at hineq
      rw [re_star_dot_rankOneBeam] at hineq
      have hsum : (∑ j ∈ Finset.univ.erase k, Complex.normSq (star (concreteBeamW j) ⬝ᵥ h_m)) =
          ∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_m ⬝ᵥ concreteBeamW j) :=
        Finset.sum_congr rfl fun _ _ ↦ normSq_star_dot_comm _ _
      rw [hsum, normSq_star_dot_comm (concreteBeamW k) h_m]; linarith }

end Papers.arxiv_2302_09547
