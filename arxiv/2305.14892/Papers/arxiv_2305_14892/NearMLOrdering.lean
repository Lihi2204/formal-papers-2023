module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Jinhong Yuan, "Segmented
   GRAND: Complexity Reduction through Sub-Pattern Combination", arXiv:2305.14892 (v2),
   https://arxiv.org/abs/2305.14892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14892.Prelims

import Mathlib.Tactic.FinCases

/-!
# Near-ML Ordering of Error Patterns with Logistic Weight

Formalizes Section III of *Segmented GRAND: Complexity Reduction through Sub-Pattern Combination*
(`arXiv:2305.14892v2`, `main_final_arxiv.tex`): squared Euclidean distance `d_E²(z)` as a function
of the reliability-ordered binary error pattern `z`, its increment `d^(+)(z) = d_E²(z) - d_E²(0)`,
the closed-form expression in terms of sorted symbol magnitudes, the equidistant-reliability
model (Assumption 1), and the exact dependence of `d^(+)(z)` on Hamming weight and logistic weight.

## Main declarations
- `sqEuclidDistZ`, `sqEuclidDistZ_eq_dist_sq`, `sqEuclidDistZ_eq_sum_sort`
- `sedIncrease`, `sqEuclidDistZ_eq_zero_add`, `bpskMod_hardDemod_add`
- `sedIncrease_eq_four_sum_abs`, `sedIncrease_eq_four_sum_support`, `sedIncrease_single_eq`
- `sedIncrease_nonneg`, `sqEuclidDistZ_zero_le`, `sqEuclidDistZ_zero_lt`
- `EquidistantReliabilities`, `reliabilitySort_eq_refl_of_monotone`,
  `abs_reliabilitySort_eq_of_monotone`
- `sedIncrease_equidistant`, `sedIncrease_equidistant_rho_zero`
- `prop1_literal_false_of_pos_offset`, `prop1_literal_false`, `prop1_wL_dist_repaired`
- `remark1_strictMono_of_rho_zero`, `remark1_false_of_pos_rho`, `nearML_nonvacuity_witness`

## Source correspondence
- Section III (`main_final_arxiv.tex`): Assumption 1, Eqs. (10)–(15), Proposition 1, and Remark 2.

## Formalization notes
- Proposition 1 assumes Assumption 1 (`ρ ≥ 0`, `δ > 0`), under which
  `d^(+)(z) = 4 * ρ * w_H(z) + 4 * δ * w_L(z)`. It fails when `ρ > 0`
  (`prop1_literal_false_of_pos_offset`). Adding `ρ = 0` yields the repaired identity
  `prop1_wL_dist_repaired`.
- Likewise, strict monotonicity in logistic weight (Remark 2) holds for `ρ = 0`, `δ > 0`
  (`remark1_strictMono_of_rho_zero`, retaining the `remark1_` identifier prefix) and fails for
  `ρ > 0` (`remark1_false_of_pos_rho`).
- Strict positivity `d_E²(z) > d_E²(0)` requires at least one nonzero flipped received coordinate
  (`sqEuclidDistZ_zero_lt`); in general `d_E²(0) ≤ d_E²(z)`.
-/

public section

namespace Papers.arxiv_2305_14892

/-- Squared Euclidean distance `d_E²(z)` between the received vector `r` and the modulated
vector obtained by flipping hard decisions according to the reliability-permuted error pattern
`applyReliabilityPerm r z`. -/
noncomputable def sqEuclidDistZ {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  ∑ j : Fin n, (r j - bpskMod (hardDemod (r j) + applyReliabilityPerm r z j)) ^ 2

/-- Definitional expansion of `sqEuclidDistZ`. -/
theorem sqEuclidDistZ_def {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    sqEuclidDistZ r z =
      ∑ j : Fin n, (r j - bpskMod (hardDemod (r j) + applyReliabilityPerm r z j)) ^ 2 := by
  rw [sqEuclidDistZ]

/-- Applying the reliability permutation to the all-zero error pattern yields zero. -/
@[simp]
theorem applyReliabilityPerm_zero {n : ℕ} (r : Fin n → ℝ) :
    applyReliabilityPerm r 0 = 0 := by
  ext j
  rw [applyReliabilityPerm_def]
  rfl

/-- `sqEuclidDistZ r z` equals the squared `EuclideanSpace ℝ (Fin n)` distance between `r` and
`bpskVec (hardDemodVec r + applyReliabilityPerm r z)`. -/
theorem sqEuclidDistZ_eq_dist_sq {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    sqEuclidDistZ r z =
      dist ((WithLp.equiv 2 (Fin n → ℝ)).symm r)
        (bpskVec (hardDemodVec r + applyReliabilityPerm r z)) ^ 2 := by
  rw [sqEuclidDistZ_def, EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.dist_eq, sq_abs, bpskVec_apply, Pi.add_apply, hardDemodVec_apply]
  rfl

/-- Rewriting `sqEuclidDistZ r z` in reliability-sorted coordinates via `reliabilitySort r`. -/
theorem sqEuclidDistZ_eq_sum_sort {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    sqEuclidDistZ r z =
      ∑ i : Fin n, (r (reliabilitySort r i) -
        bpskMod (hardDemod (r (reliabilitySort r i)) + z i)) ^ 2 := by
  rw [sqEuclidDistZ_def, ← Equiv.sum_comp (reliabilitySort r)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [applyReliabilityPerm_apply]

/-- Baseline squared Euclidean distance `d_E²(0)` at the hard-decision vector. -/
theorem sqEuclidDistZ_zero {n : ℕ} (r : Fin n → ℝ) :
    sqEuclidDistZ r 0 = ∑ j : Fin n, (r j - bipolarSgn (r j)) ^ 2 := by
  rw [sqEuclidDistZ_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [applyReliabilityPerm_zero, Pi.zero_apply, add_zero, bpskMod_hardDemod]

/-- Increment `d^(+)(z) = d_E²(z) - d_E²(0)` of the squared Euclidean distance relative to the
hard-decision baseline. -/
noncomputable def sedIncrease {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  sqEuclidDistZ r z - sqEuclidDistZ r 0

/-- Definitional expansion of `sedIncrease`. -/
theorem sedIncrease_def {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    sedIncrease r z = sqEuclidDistZ r z - sqEuclidDistZ r 0 := by
  rw [sedIncrease]

/-- The squared Euclidean distance increase vanishes at the all-zero error pattern. -/
@[simp]
theorem sedIncrease_zero {n : ℕ} (r : Fin n → ℝ) :
    sedIncrease r 0 = 0 := by
  rw [sedIncrease_def, sub_self]

/-- Additive decomposition `d_E²(z) = d_E²(0) + d^(+)(z)`. -/
theorem sqEuclidDistZ_eq_zero_add {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    sqEuclidDistZ r z = sqEuclidDistZ r 0 + sedIncrease r z := by
  rw [sedIncrease_def]
  ring

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b
  decide

/-- Sign change of hard-decision BPSK modulation when adding `b : ZMod 2`. -/
theorem bpskMod_hardDemod_add (r : ℝ) (b : ZMod 2) :
    bpskMod (hardDemod r + b) = if b = 0 then bipolarSgn r else -bipolarSgn r := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [bpskMod_hardDemod]
  · simp [bpskMod_add_one, bpskMod_hardDemod]

private lemma sq_sub_bpskMod_hardDemod_sub (x : ℝ) (b : ZMod 2) :
    (x - bpskMod (hardDemod x + b)) ^ 2 - (x - bpskMod (hardDemod x)) ^ 2 =
      if b = 1 then 4 * |x| else 0 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp only [ite_true]
    rw [bpskMod_add_one, bpskMod_hardDemod]
    calc
      (x - -bipolarSgn x) ^ 2 - (x - bipolarSgn x) ^ 2 = 4 * (x * bipolarSgn x) := by ring
      _ = 4 * |x| := by rw [mul_bipolarSgn]

private lemma zmod2_eq_one_iff_ne_zero (b : ZMod 2) : b = 1 ↔ b ≠ 0 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-- Closed-form squared Euclidean distance increase `d^(+)(z)` as four times the sum of
reliability-sorted symbol magnitudes on flipped coordinates. -/
theorem sedIncrease_eq_four_sum_abs {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    sedIncrease r z = 4 * ∑ i : Fin n, if z i = 1 then |r (reliabilitySort r i)| else 0 := by
  rw [sedIncrease_def, sqEuclidDistZ_eq_sum_sort, sqEuclidDistZ_eq_sum_sort,
    ← Finset.sum_sub_distrib]
  have hterm :
      (∑ i : Fin n,
        ((r (reliabilitySort r i) -
            bpskMod (hardDemod (r (reliabilitySort r i)) + z i)) ^ 2 -
          (r (reliabilitySort r i) -
            bpskMod (hardDemod (r (reliabilitySort r i)) + (0 : Fin n → ZMod 2) i)) ^ 2)) =
        ∑ i : Fin n, if z i = 1 then 4 * |r (reliabilitySort r i)| else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [Pi.zero_apply, add_zero] using
      sq_sub_bpskMod_hardDemod_sub (r (reliabilitySort r i)) (z i)
  rw [hterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Support-restricted form of `sedIncrease_eq_four_sum_abs` over `supportFinset z`. -/
theorem sedIncrease_eq_four_sum_support {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    sedIncrease r z = 4 * ∑ i ∈ supportFinset z, |r (reliabilitySort r i)| := by
  rw [sedIncrease_eq_four_sum_abs]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  rw [Finset.mem_filter, mem_supportFinset, and_iff_right (Finset.mem_univ i),
    zmod2_eq_one_iff_ne_zero]

/-- Single-bit flip formula for `sedIncrease` at reliability position `i`. -/
theorem sedIncrease_single_eq {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    sedIncrease r (Pi.single i 1) = 4 * |r (reliabilitySort r i)| := by
  rw [sedIncrease_eq_four_sum_abs]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hz : (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j = 0 := Pi.single_eq_of_ne hji 1
    simp [hz]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Nonnegativity of the squared Euclidean distance increase `sedIncrease r z`. -/
theorem sedIncrease_nonneg {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    0 ≤ sedIncrease r z := by
  rw [sedIncrease_eq_four_sum_support]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- The hard-decision pattern `z = 0` minimizes `sqEuclidDistZ r z`. -/
theorem sqEuclidDistZ_zero_le {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    sqEuclidDistZ r 0 ≤ sqEuclidDistZ r z := by
  rw [sqEuclidDistZ_eq_zero_add r z]
  linarith [sedIncrease_nonneg r z]

/-- Strict positivity of `sqEuclidDistZ r z - sqEuclidDistZ r 0` whenever some flipped coordinate
has a nonzero received symbol. -/
theorem sqEuclidDistZ_zero_lt {n : ℕ} {r : Fin n → ℝ} {z : Fin n → ZMod 2}
    (hr : ∃ i ∈ supportFinset z, r (reliabilitySort r i) ≠ 0) :
    sqEuclidDistZ r 0 < sqEuclidDistZ r z := by
  obtain ⟨i₀, hi₀, hr₀⟩ := hr
  have hpos : 0 < sedIncrease r z := by
    rw [sedIncrease_eq_four_sum_support]
    have hle : |r (reliabilitySort r i₀)| ≤
        ∑ i ∈ supportFinset z, |r (reliabilitySort r i)| :=
      Finset.single_le_sum (f := fun i ↦ |r (reliabilitySort r i)|)
        (fun _ _ ↦ abs_nonneg _) hi₀
    have habs : 0 < |r (reliabilitySort r i₀)| := abs_pos.mpr hr₀
    linarith
  rw [sqEuclidDistZ_eq_zero_add r z]
  linarith

/-- Strict inequality `sqEuclidDistZ r 0 < sqEuclidDistZ r z` for any nonzero `z` when all
received symbols are nonzero. -/
theorem sqEuclidDistZ_zero_lt_of_forall_ne_zero {n : ℕ} {r : Fin n → ℝ} {z : Fin n → ZMod 2}
    (hz : z ≠ 0) (hr : ∀ j, r j ≠ 0) :
    sqEuclidDistZ r 0 < sqEuclidDistZ r z := by
  have hne : ∃ i : Fin n, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  obtain ⟨i, hi⟩ := hne
  exact sqEuclidDistZ_zero_lt ⟨i, mem_supportFinset.mpr hi, hr (reliabilitySort r i)⟩

/-- Equidistant reliability assumption (Assumption 1): magnitudes `|r_i|` are nondecreasing and
satisfy `|r_i| = ρ + (i + 1) * δ` (in 0-based indexing) for `ρ ≥ 0` and `δ > 0`. -/
def EquidistantReliabilities {n : ℕ} (r : Fin n → ℝ) (ρ δ : ℝ) : Prop :=
  0 ≤ ρ ∧ 0 < δ ∧ Monotone (fun i ↦ |r i|) ∧
    ∀ i : Fin n, |r i| = ρ + ((i : ℕ) + 1 : ℝ) * δ

/-- Characterization of `EquidistantReliabilities`. -/
@[simp]
theorem equidistantReliabilities_iff {n : ℕ} (r : Fin n → ℝ) (ρ δ : ℝ) :
    EquidistantReliabilities r ρ δ ↔
      0 ≤ ρ ∧ 0 < δ ∧ Monotone (fun i ↦ |r i|) ∧
        ∀ i : Fin n, |r i| = ρ + ((i : ℕ) + 1 : ℝ) * δ := by
  rw [EquidistantReliabilities]

/-- Nonnegativity of the offset `ρ` in `EquidistantReliabilities`. -/
theorem EquidistantReliabilities.rho_nonneg {n : ℕ} {r : Fin n → ℝ} {ρ δ : ℝ}
    (hr : EquidistantReliabilities r ρ δ) : 0 ≤ ρ :=
  (equidistantReliabilities_iff r ρ δ).mp hr |>.1

/-- Positivity of the spacing `δ` in `EquidistantReliabilities`. -/
theorem EquidistantReliabilities.delta_pos {n : ℕ} {r : Fin n → ℝ} {ρ δ : ℝ}
    (hr : EquidistantReliabilities r ρ δ) : 0 < δ :=
  (equidistantReliabilities_iff r ρ δ).mp hr |>.2.1

/-- Nonnegativity of the spacing `δ` in `EquidistantReliabilities`. -/
theorem EquidistantReliabilities.delta_nonneg {n : ℕ} {r : Fin n → ℝ} {ρ δ : ℝ}
    (hr : EquidistantReliabilities r ρ δ) : 0 ≤ δ :=
  hr.delta_pos.le

/-- Monotonicity of symbol magnitudes in `EquidistantReliabilities`. -/
theorem EquidistantReliabilities.monotone_abs {n : ℕ} {r : Fin n → ℝ} {ρ δ : ℝ}
    (hr : EquidistantReliabilities r ρ δ) : Monotone (fun i ↦ |r i|) :=
  (equidistantReliabilities_iff r ρ δ).mp hr |>.2.2.1

/-- Formula for `|r i|` in `EquidistantReliabilities`. -/
theorem EquidistantReliabilities.abs_eq {n : ℕ} {r : Fin n → ℝ} {ρ δ : ℝ}
    (hr : EquidistantReliabilities r ρ δ) (i : Fin n) :
    |r i| = ρ + ((i : ℕ) + 1 : ℝ) * δ :=
  (equidistantReliabilities_iff r ρ δ).mp hr |>.2.2.2 i

/-- When `i ↦ |r i|` is already monotone, `reliabilitySort r` is the identity permutation. -/
theorem reliabilitySort_eq_refl_of_monotone {n : ℕ} {r : Fin n → ℝ}
    (hmono : Monotone fun i ↦ |r i|) :
    reliabilitySort r = Equiv.refl (Fin n) := by
  rw [reliabilitySort_def, Tuple.sort_eq_refl_iff_monotone]
  exact hmono

/-- When `i ↦ |r i|` is monotone, sorting by reliability preserves every magnitude `|r i|`. -/
theorem abs_reliabilitySort_eq_of_monotone {n : ℕ} {r : Fin n → ℝ}
    (hmono : Monotone fun i ↦ |r i|) (i : Fin n) :
    |r (reliabilitySort r i)| = |r i| := by
  rw [reliabilitySort_eq_refl_of_monotone hmono, Equiv.refl_apply]

/-- Exact squared Euclidean distance increase under `EquidistantReliabilities r ρ δ` in terms
of Hamming weight and logistic weight: `d^(+)(z) = 4 * ρ * w_H(z) + (4 * δ) * w_L(z)`. -/
theorem sedIncrease_equidistant {n : ℕ} {r : Fin n → ℝ} {ρ δ : ℝ}
    (hr : EquidistantReliabilities r ρ δ) (z : Fin n → ZMod 2) :
    sedIncrease r z = 4 * ρ * (hammingNorm z : ℝ) + (4 * δ) * (logisticWeight z : ℝ) := by
  rw [sedIncrease_eq_four_sum_support]
  have hsum :
      (∑ i ∈ supportFinset z, |r (reliabilitySort r i)|) =
        (supportFinset z).card * ρ +
          (∑ i ∈ supportFinset z, ((i : ℕ) + 1 : ℝ)) * δ := by
    calc
      (∑ i ∈ supportFinset z, |r (reliabilitySort r i)|)
          = ∑ i ∈ supportFinset z, (ρ + ((i : ℕ) + 1 : ℝ) * δ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_reliabilitySort_eq_of_monotone hr.monotone_abs i, hr.abs_eq i]
      _ = (∑ _ ∈ supportFinset z, ρ) + ∑ i ∈ supportFinset z, ((i : ℕ) + 1 : ℝ) * δ :=
        Finset.sum_add_distrib
      _ = (supportFinset z).card * ρ + (∑ i ∈ supportFinset z, ((i : ℕ) + 1 : ℝ)) * δ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
  have hcard : ((supportFinset z).card : ℝ) = (hammingNorm z : ℝ) := by
    rw [card_supportFinset]
  have hlog : (∑ i ∈ supportFinset z, ((i : ℕ) + 1 : ℝ)) = (logisticWeight z : ℝ) := by
    rw [logisticWeight_eq_sum_support]
    push_cast
    rfl
  rw [hsum, hcard, hlog]
  ring

/-- Simplified formula under `EquidistantReliabilities r 0 δ`: `d^(+)(z) = (4 * δ) * w_L(z)`. -/
theorem sedIncrease_equidistant_rho_zero {n : ℕ} {r : Fin n → ℝ} {δ : ℝ}
    (hr : EquidistantReliabilities r 0 δ) (z : Fin n → ZMod 2) :
    sedIncrease r z = (4 * δ) * (logisticWeight z : ℝ) := by
  rw [sedIncrease_equidistant hr z]
  ring

/-- Counterexample showing the constant-increase claim (`\label{eq:wL_dist}`) fails when the
offset `ρ > 0` (`n = 3`, `r = ![2, 3, 4]`, `ρ = 1`, `δ = 1`, `w_L = 3`). -/
theorem prop1_literal_false_of_pos_offset :
    let r : Fin 3 → ℝ := ![2, 3, 4]
    let I₁ : Finset ℕ := {3}
    let I₂ : Finset ℕ := {1, 2}
    EquidistantReliabilities r 1 1 ∧
      I₁ ∈ distinctPartitionsBounded 3 3 ∧
      I₂ ∈ distinctPartitionsBounded 3 3 ∧
      sedIncrease r (partToErrorVec 3 I₁) = 16 ∧
      sedIncrease r (partToErrorVec 3 I₂) = 20 ∧
      ¬ ∃ Δ > 0,
        sedIncrease r (partToErrorVec 3 I₁) = (3 : ℝ) * Δ ∧
          sedIncrease r (partToErrorVec 3 I₂) = (3 : ℝ) * Δ := by
  intro r I₁ I₂
  have hr : EquidistantReliabilities r 1 1 := by
    rw [equidistantReliabilities_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [r]; norm_num)
    · intro i
      fin_cases i <;> (dsimp [r]; norm_num)
  have hI₁ : I₁ ∈ distinctPartitionsBounded 3 3 :=
    mem_distinctPartitionsBounded.mpr ⟨by decide, by decide⟩
  have hI₂ : I₂ ∈ distinctPartitionsBounded 3 3 :=
    mem_distinctPartitionsBounded.mpr ⟨by decide, by decide⟩
  have hI₁sub : I₁ ⊆ Finset.Icc 1 3 := by decide
  have hI₂sub : I₂ ⊆ Finset.Icc 1 3 := by decide
  have hsed₁ : sedIncrease r (partToErrorVec 3 I₁) = 16 := by
    rw [sedIncrease_equidistant hr, hammingNorm_partToErrorVec hI₁sub,
      logisticWeight_partToErrorVec hI₁sub]
    have hc : I₁.card = 1 := by decide
    have hs : ∑ j ∈ I₁, j = 3 := by decide
    rw [hc, hs]
    norm_num
  have hsed₂ : sedIncrease r (partToErrorVec 3 I₂) = 20 := by
    rw [sedIncrease_equidistant hr, hammingNorm_partToErrorVec hI₂sub,
      logisticWeight_partToErrorVec hI₂sub]
    have hc : I₂.card = 2 := by decide
    have hs : ∑ j ∈ I₂, j = 3 := by decide
    rw [hc, hs]
    norm_num
  refine ⟨hr, hI₁, hI₂, hsed₁, hsed₂, ?_⟩
  rintro ⟨Δ, _, h1, h2⟩
  linarith

/-- Under v2 Assumption 1 (`0 < δ`), the degenerate zero-step case `δ = 0` (`n = 1`, `r = ![0]`,
`ρ = 0`, `δ = 0`, `w_L = 1`) is excluded by `EquidistantReliabilities r 0 0`, and fails
`∃ Δ > 0`. -/
theorem prop1_literal_false_of_zero_step :
    let r : Fin 1 → ℝ := ![0]
    let I : Finset ℕ := {1}
    ¬ EquidistantReliabilities r 0 0 ∧
      I ∈ distinctPartitionsBounded 1 1 ∧
      sedIncrease r (partToErrorVec 1 I) = 0 ∧
      ¬ ∃ Δ > 0, sedIncrease r (partToErrorVec 1 I) = (1 : ℝ) * Δ := by
  intro r I
  have hnot : ¬ EquidistantReliabilities r 0 0 := fun hr ↦ lt_irrefl 0 hr.delta_pos
  have hI : I ∈ distinctPartitionsBounded 1 1 :=
    mem_distinctPartitionsBounded.mpr ⟨by decide, by decide⟩
  have hsed : sedIncrease r (partToErrorVec 1 I) = 0 := by
    rw [sedIncrease_eq_four_sum_support]
    have hr0 : ∀ i : Fin 1, r i = 0 := fun i ↦ by fin_cases i; rfl
    simp [hr0]
  refine ⟨hnot, hI, hsed, ?_⟩
  rintro ⟨Δ, hΔ, h1⟩
  linarith

/-- Negation of the unguarded universal constancy claim across arbitrary equidistant reliabilities
`EquidistantReliabilities r ρ δ`. -/
theorem prop1_literal_false :
    ¬ ∀ (n w_L : ℕ) (r : Fin n → ℝ) (ρ δ : ℝ),
      0 < w_L → EquidistantReliabilities r ρ δ →
        ∃ Δ > 0, ∀ I ∈ distinctPartitionsBounded w_L n,
          sedIncrease r (partToErrorVec n I) = (w_L : ℝ) * Δ := by
  intro h
  obtain ⟨hr, hI₁, hI₂, _, _, hno⟩ := prop1_literal_false_of_pos_offset
  obtain ⟨Δ, hΔ, hall⟩ := h 3 3 ![2, 3, 4] 1 1 (by norm_num) hr
  exact hno ⟨Δ, hΔ, hall {3} hI₁, hall {1, 2} hI₂⟩

/-- Repaired distance constancy theorem (`\label{eq:wL_dist}`): under
`EquidistantReliabilities r 0 δ` with `0 < δ`, setting `Δ = 4 * δ > 0`, every bounded
distinct-part partition `I` of `w_L` satisfies
`d^(+)(partToErrorVec n I) = (∑ j ∈ I, j) * Δ = w_L * Δ`. -/
theorem prop1_wL_dist_repaired {n w_L : ℕ} {r : Fin n → ℝ} {δ : ℝ}
    (hr : EquidistantReliabilities r 0 δ) (hδ : 0 < δ) :
    let Δ : ℝ := 4 * δ
    0 < Δ ∧ ∀ I ∈ distinctPartitionsBounded w_L n,
      sedIncrease r (partToErrorVec n I) = (∑ j ∈ I, (j : ℝ)) * Δ ∧
        sedIncrease r (partToErrorVec n I) = (w_L : ℝ) * Δ := by
  refine ⟨by linarith, fun I hI ↦ ?_⟩
  have hmem := mem_distinctPartitionsBounded.mp hI
  have hIsub : I ⊆ Finset.Icc 1 n := fun j hj ↦
    Finset.Icc_subset_Icc_right (min_le_right w_L n) (hmem.1 hj)
  have hlog : logisticWeight (partToErrorVec n I) = ∑ j ∈ I, j :=
    logisticWeight_partToErrorVec hIsub
  have hsum : (∑ j ∈ I, (j : ℝ)) = (w_L : ℝ) := by
    have hnat : (∑ j ∈ I, j) = w_L := hmem.2
    rw [← hnat]
    push_cast
    rfl
  rw [sedIncrease_equidistant_rho_zero hr, hlog]
  have heq : (4 * δ) * ((∑ j ∈ I, j : ℕ) : ℝ) = (∑ j ∈ I, (j : ℝ)) * (4 * δ) := by
    push_cast
    ring
  refine ⟨heq, ?_⟩
  rw [heq, hsum]

/-- Under `EquidistantReliabilities r 0 δ` with `0 < δ`, strictly larger logistic weight yields
strictly larger squared Euclidean distance. -/
theorem remark1_strictMono_of_rho_zero {n : ℕ} {r : Fin n → ℝ} {δ : ℝ}
    (hr : EquidistantReliabilities r 0 δ) (hδ : 0 < δ)
    {z₁ z₂ : Fin n → ZMod 2} (hw : logisticWeight z₁ < logisticWeight z₂) :
    sqEuclidDistZ r z₁ < sqEuclidDistZ r z₂ := by
  rw [sqEuclidDistZ_eq_zero_add r z₁, sqEuclidDistZ_eq_zero_add r z₂,
    sedIncrease_equidistant_rho_zero hr z₁, sedIncrease_equidistant_rho_zero hr z₂]
  have hwR : (logisticWeight z₁ : ℝ) < (logisticWeight z₂ : ℝ) := Nat.cast_lt.mpr hw
  have h4δ : 0 < 4 * δ := by linarith
  exact add_lt_add_right (mul_lt_mul_of_pos_left hwR h4δ) _

/-- Counterexample showing logistic-weight ordering can reverse squared Euclidean distance when
`ρ > 0` (`n = 4`, `r = ![11, 12, 13, 14]`, `ρ = 10`, `δ = 1`, `I₁ = {1, 2}`, `I₂ = {4}`). -/
theorem remark1_false_of_pos_rho :
    let r : Fin 4 → ℝ := ![11, 12, 13, 14]
    let z₁ : Fin 4 → ZMod 2 := partToErrorVec 4 {1, 2}
    let z₂ : Fin 4 → ZMod 2 := partToErrorVec 4 {4}
    EquidistantReliabilities r 10 1 ∧
      ({1, 2} : Finset ℕ) ∈ distinctPartitionsBounded 3 4 ∧
      ({4} : Finset ℕ) ∈ distinctPartitionsBounded 4 4 ∧
      logisticWeight z₁ = 3 ∧
      logisticWeight z₂ = 4 ∧
      logisticWeight z₁ < logisticWeight z₂ ∧
      sedIncrease r z₁ = 92 ∧
      sedIncrease r z₂ = 56 ∧
      sqEuclidDistZ r z₂ < sqEuclidDistZ r z₁ := by
  intro r z₁ z₂
  have hr : EquidistantReliabilities r 10 1 := by
    rw [equidistantReliabilities_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [r]; norm_num)
    · intro i
      fin_cases i <;> (dsimp [r]; norm_num)
  have hI₁ : ({1, 2} : Finset ℕ) ∈ distinctPartitionsBounded 3 4 :=
    mem_distinctPartitionsBounded.mpr ⟨by decide, by decide⟩
  have hI₂ : ({4} : Finset ℕ) ∈ distinctPartitionsBounded 4 4 :=
    mem_distinctPartitionsBounded.mpr ⟨by decide, by decide⟩
  have hsub₁ : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 4 := by decide
  have hsub₂ : ({4} : Finset ℕ) ⊆ Finset.Icc 1 4 := by decide
  have hw₁ : logisticWeight z₁ = 3 := by
    change logisticWeight (partToErrorVec 4 {1, 2}) = 3
    rw [logisticWeight_partToErrorVec hsub₁]
    decide
  have hw₂ : logisticWeight z₂ = 4 := by
    change logisticWeight (partToErrorVec 4 {4}) = 4
    rw [logisticWeight_partToErrorVec hsub₂]
    decide
  have hhw₁ : hammingNorm z₁ = 2 := by
    change hammingNorm (partToErrorVec 4 {1, 2}) = 2
    rw [hammingNorm_partToErrorVec hsub₁]
    decide
  have hhw₂ : hammingNorm z₂ = 1 := by
    change hammingNorm (partToErrorVec 4 {4}) = 1
    rw [hammingNorm_partToErrorVec hsub₂]
    decide
  have hsed₁ : sedIncrease r z₁ = 92 := by
    rw [sedIncrease_equidistant hr, hhw₁, hw₁]
    norm_num
  have hsed₂ : sedIncrease r z₂ = 56 := by
    rw [sedIncrease_equidistant hr, hhw₂, hw₂]
    norm_num
  have hdist : sqEuclidDistZ r z₂ < sqEuclidDistZ r z₁ := by
    rw [sqEuclidDistZ_eq_zero_add r z₁, sqEuclidDistZ_eq_zero_add r z₂, hsed₁, hsed₂]
    linarith
  refine ⟨hr, hI₁, hI₂, hw₁, hw₂, by omega, hsed₁, hsed₂, hdist⟩

/-- Non-vacuity witness for the repaired near-ML ordering hypotheses: `r = ![-1, 2, -3, 4]` has
mixed signs, satisfies `EquidistantReliabilities r 0 1` with `0 < 1`, and matches
`prop1_wL_dist_repaired`. -/
theorem nearML_nonvacuity_witness :
    let r : Fin 4 → ℝ := ![-1, 2, -3, 4]
    EquidistantReliabilities r 0 1 ∧
      (0 : ℝ) < 1 ∧
      (∃ i j : Fin 4, r i < 0 ∧ 0 < r j) ∧
      ({3} : Finset ℕ) ∈ distinctPartitionsBounded 3 4 ∧
      ({1, 2} : Finset ℕ) ∈ distinctPartitionsBounded 3 4 ∧
      sedIncrease r (partToErrorVec 4 {3}) = 12 ∧
      sedIncrease r (partToErrorVec 4 {1, 2}) = 12 ∧
      ∀ (w_L : ℕ) (I : Finset ℕ), I ∈ distinctPartitionsBounded w_L 4 →
        sedIncrease r (partToErrorVec 4 I) = (w_L : ℝ) * 4 := by
  intro r
  have hr : EquidistantReliabilities r 0 1 := by
    rw [equidistantReliabilities_iff]
    refine ⟨le_rfl, by norm_num, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [r]; norm_num)
    · intro i
      fin_cases i <;> (dsimp [r]; norm_num)
  have hsign : ∃ i j : Fin 4, r i < 0 ∧ 0 < r j :=
    ⟨0, 1, by simp [r], by simp [r]⟩
  have hI₁ : ({3} : Finset ℕ) ∈ distinctPartitionsBounded 3 4 :=
    mem_distinctPartitionsBounded.mpr ⟨by decide, by decide⟩
  have hI₂ : ({1, 2} : Finset ℕ) ∈ distinctPartitionsBounded 3 4 :=
    mem_distinctPartitionsBounded.mpr ⟨by decide, by decide⟩
  have hrep : ∀ (w_L : ℕ) (I : Finset ℕ), I ∈ distinctPartitionsBounded w_L 4 →
      sedIncrease r (partToErrorVec 4 I) = (w_L : ℝ) * 4 := by
    intro w_L I hI
    have h4 := (prop1_wL_dist_repaired hr (by norm_num : (0 : ℝ) < 1)).2 I hI |>.2
    linarith
  refine ⟨hr, by norm_num, hsign, hI₁, hI₂, ?_, ?_, hrep⟩
  · have h := hrep 3 {3} hI₁
    norm_num at h
    exact h
  · have h := hrep 3 {1, 2} hI₂
    norm_num at h
    exact h

end Papers.arxiv_2305_14892

end
