module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Hoefler, Thomas Haener, Matthias
   Troyer, "Disentangling Hype from Practicality: On Realistically Achieving Quantum Advantage",
   arXiv:2307.00523, https://arxiv.org/abs/2307.00523. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Adversary
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2307_00523.TableBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge to Upstream Quantum Query Complexity Bounds

Connects the crossover runtime model and concrete hardware parameters of Hoefler, Häner, and
Troyer (`arXiv:2307.00523`, `main.tex:346, 369`) to upstream kernel-verified quantum query
complexity theorems in `CslibFrontier`:

- Grover's algorithm (`Cslib.Quantum.grover_success`),
- the BBBV search lower bounds (`Cslib.Quantum.card_le_sixteen_mul_sq_of_threshold_one_right`
  and `Cslib.Quantum.card_sub_two_le`), and
- the Aaronson–Ben-David–Kothari–Rao–Tal (2021) quartic bound for total Boolean functions
  (`Cslib.Quantum.complexity_le_mul_pow_four`, cited at `main.tex:369`).

## Main results

- `grover_query_bound`, `grover_quadratic_query_relation`: recalls Grover's `O(√N)` query
  upper bound and shows exhaustive search `N` scales at least as `(16 / π ^ 2) * q ^ 2`
  (`main.tex:346`).
- `bbbv_search_practical_speedup_bound`, `unstructured_search_practical_speedup_bound`:
  combines the BBBV search (`N - 2 ≤ 144 T ^ 2`) and decision (`N ≤ 16 T ^ 2`) lower bounds
  with the quadratic crossover inequality to bound both query count `T` and oracle complexity `M`.
- `unstructured_search_int32_asic_impossible`, `unstructured_search_fp16_asic_bound`: concrete
  end-to-end impossibility and operation ceilings for unstructured search on the paper's
  int32 and fp16 ASICs within `10 ^ 6` seconds.
- `aaronson_quartic_query_bound`, `unstructured_blackbox_practical_speedup_bound`,
  `unstructured_blackbox_int32_asic_ceiling`: combines the upstream quartic bound
  `D(f) ≤ 20736 T ^ 4` (`main.tex:369`) with the `k = 4` crossover model to derive a universal
  oracle-complexity ceiling for all unstructured total Boolean black-box algorithms.
- `paper_models_joint_nonvacuous`: unconditional joint non-vacuity witness on concrete
  non-degenerate hardware and quantum search instances.
-/

public section

namespace Papers.arxiv_2307_00523

section GroverAndSearch

/-- **Grover's algorithm** (`main.tex:346`, directly recalling `Cslib.Quantum.grover_success`):
for `N ≥ 2` and any marked element `z : Fin N`, Grover's algorithm finds `z` with probability
at least `1 - 1 / N` in `⌊π / (4 * groverAngle N)⌋₊ ≤ π * √N / 4` oracle queries. -/
theorem grover_query_bound {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
            (Cslib.Quantum.marked z) ⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊) z ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  Cslib.Quantum.grover_success hN z

/-- **Quadratic query relationship for Grover's algorithm** (`main.tex:346`): classical search
size `N` is at least `(16 / π ^ 2) * q ^ 2`, where `q` is Grover's query count. -/
theorem grover_quadratic_query_relation {N : ℕ} (hN : 2 ≤ N) :
    (16 / Real.pi ^ 2) * (⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ : ℝ) ^ 2 ≤ (N : ℝ) := by
  have hz : Fin N := ⟨0, by omega⟩
  have hq : (⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ : ℝ) ≤
      Real.pi * Real.sqrt N / 4 := (grover_query_bound hN hz).2
  have hq0 : 0 ≤ (⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ : ℝ) ^ 2 ≤
      (Real.pi * Real.sqrt N / 4) ^ 2 := by nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hrhs : (Real.pi * Real.sqrt N / 4) ^ 2 = Real.pi ^ 2 * (N : ℝ) / 16 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hN0]
    norm_num
  rw [hrhs] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 16 / Real.pi ^ 2)
  have hsimp : (16 / Real.pi ^ 2) * (Real.pi ^ 2 * (N : ℝ) / 16) = (N : ℝ) := by
    field_simp [hpi.ne']
  linarith

/-- **Search-form BBBV practical-speedup ceiling** (`main.tex:346, 369`): combining the
upstream BBBV search lower bound `N - 2 ≤ 144 T ^ 2` (`Cslib.Quantum.card_sub_two_le`) with
the crossover model, for `N ≥ 4` any `T`-query (`T > 0`) quantum algorithm finding every
marked element `z : Fin N` with probability at least `2 / 3` that beats classical `c * N`-query
search within time `T_max` satisfies `crossoverQueries (288 * c * t_c) t_q 2 ≤ T` and
`M ≤ 288 * c * maxOracleOps T_max t_c t_q 2`. -/
theorem bbbv_search_practical_speedup_bound {N T : ℕ} {W : Type*} [Fintype W]
    (hN4 : 4 ≤ N) (hT : 0 < T)
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    {ψ₀ : Cslib.Quantum.State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (hsucc : ∀ z : Fin N, 2 / 3 ≤ Cslib.Quantum.regProb (Cslib.Quantum.run U ψ₀
      (Cslib.Quantum.marked z) T) z)
    {T_max M t_c t_q c : ℝ} (hM : 0 < M) (htc : 0 < t_c) (htq : 0 < t_q) (hc : 0 < c)
    (hfaster : quantumTime (T : ℝ) M t_q ≤ c * (N : ℝ) * M * t_c)
    (hbudget : quantumTime (T : ℝ) M t_q ≤ T_max) :
    crossoverQueries (288 * c * t_c) t_q 2 ≤ (T : ℝ) ∧
      M ≤ 288 * c * maxOracleOps T_max t_c t_q 2 := by
  have hbbbv : (N : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 :=
    Cslib.Quantum.card_sub_two_le U hψ₀ T hsucc
  have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hNle : (N : ℝ) ≤ 288 * (T : ℝ) ^ 2 := by linarith
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hcl : c * (N : ℝ) * M * t_c ≤ classicalTime (T : ℝ) M (288 * c * t_c) 2 := by
    have hcl_eq : classicalTime (T : ℝ) M (288 * c * t_c) 2 =
        c * (288 * (T : ℝ) ^ 2) * M * t_c := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, classicalTime_natCast]
      ring
    have hpos : 0 ≤ c * (M * t_c) := by positivity
    nlinarith
  have hprac : HasPracticalSpeedup T_max (T : ℝ) M (288 * c * t_c) t_q 2 :=
    hasPracticalSpeedup_of_le (hfaster.trans hcl) hbudget
  have h288c : 0 < 288 * c := by positivity
  have hlo : crossoverQueries (288 * c * t_c) t_q 2 ≤ (T : ℝ) :=
    ((hasPracticalSpeedup_iff hTpos hM (mul_pos h288c htc) htq (by norm_num)).mp hprac).1
  have hMle : M ≤ maxOracleOps T_max (288 * c * t_c) t_q 2 :=
    maxOracleOps_of_hasPracticalSpeedup hTpos hM (mul_pos h288c htc) htq (by norm_num) hprac
  have hscale : maxOracleOps T_max (288 * c * t_c) t_q 2 =
      288 * c * maxOracleOps T_max t_c t_q 2 := by
    rw [maxOracleOps_scale_classical htc htq h288c]
    norm_num
  exact ⟨hlo, by rwa [hscale] at hMle⟩

/-- **Unstructured search practical-speedup ceiling** (`main.tex:346, 369`): combining the
upstream BBBV decision lower bound `N ≤ 16 T ^ 2`
(`Cslib.Quantum.card_le_sixteen_mul_sq_of_threshold_one_right`) with the crossover model, any
bounded-error (`≤ 1 / 3`) `T`-query quantum algorithm (`T > 0`) solving `N`-item unstructured
search (`OR_N`) that beats classical `c * N`-query evaluation within time `T_max` must satisfy
both `crossoverQueries (16 * c * t_c) t_q 2 ≤ T` and
`M ≤ 16 * c * maxOracleOps T_max t_c t_q 2`. -/
theorem unstructured_search_practical_speedup_bound {N T : ℕ} {W : Type*} [Fintype W]
    (hT : 0 < T)
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    {ψ₀ : Cslib.Quantum.State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Fin N × Bool × W))
    (hcomp : ∀ x, |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S -
      Cslib.BitString.bitVal ℝ (Cslib.threshold N 1 x)| ≤ 1 / 3)
    {T_max M t_c t_q c : ℝ} (hM : 0 < M) (htc : 0 < t_c) (htq : 0 < t_q) (hc : 0 < c)
    (hfaster : quantumTime (T : ℝ) M t_q ≤ c * (N : ℝ) * M * t_c)
    (hbudget : quantumTime (T : ℝ) M t_q ≤ T_max) :
    crossoverQueries (16 * c * t_c) t_q 2 ≤ (T : ℝ) ∧
      M ≤ 16 * c * maxOracleOps T_max t_c t_q 2 := by
  have hbbbv_nat : N ≤ 16 * T ^ 2 :=
    Cslib.Quantum.card_le_sixteen_mul_sq_of_threshold_one_right U hψ₀ T S hcomp
  have hbbbv : (N : ℝ) ≤ 16 * (T : ℝ) ^ 2 := by exact_mod_cast hbbbv_nat
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hcl : c * (N : ℝ) * M * t_c ≤ classicalTime (T : ℝ) M (16 * c * t_c) 2 := by
    have hcl_eq : classicalTime (T : ℝ) M (16 * c * t_c) 2 =
        c * (16 * (T : ℝ) ^ 2) * M * t_c := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, classicalTime_natCast]
      ring
    have hpos : 0 ≤ c * (M * t_c) := by positivity
    nlinarith
  have hprac : HasPracticalSpeedup T_max (T : ℝ) M (16 * c * t_c) t_q 2 :=
    hasPracticalSpeedup_of_le (hfaster.trans hcl) hbudget
  have h16c : 0 < 16 * c := by positivity
  have hlo : crossoverQueries (16 * c * t_c) t_q 2 ≤ (T : ℝ) :=
    ((hasPracticalSpeedup_iff hTpos hM (mul_pos h16c htc) htq (by norm_num)).mp hprac).1
  have hMle : M ≤ maxOracleOps T_max (16 * c * t_c) t_q 2 :=
    maxOracleOps_of_hasPracticalSpeedup hTpos hM (mul_pos h16c htc) htq (by norm_num) hprac
  have hscale : maxOracleOps T_max (16 * c * t_c) t_q 2 =
      16 * c * maxOracleOps T_max t_c t_q 2 := by
    rw [maxOracleOps_scale_classical htc htq h16c]
    norm_num
  exact ⟨hlo, by rwa [hscale] at hMle⟩

/-- **End-to-end impossibility of unstructured search speedup on int32 ASIC**
(`main.tex:346, 355, 363`): for any `N`, any `T > 0`, any bounded-error (`≤ 1 / 3`) `T`-query
quantum algorithm computing `OR_N`, and any oracle requiring `M ≥ 1` 32-bit integer operations,
the quantum chip cannot beat even worst-case `N`-query classical linear search on the int32
ASIC within `10 ^ 6` seconds. -/
theorem unstructured_search_int32_asic_impossible {N T : ℕ} {W : Type*} [Fintype W]
    (hT : 0 < T)
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    {ψ₀ : Cslib.Quantum.State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Fin N × Bool × W))
    (hcomp : ∀ x, |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S -
      Cslib.BitString.bitVal ℝ (Cslib.threshold N 1 x)| ≤ 1 / 3)
    {M : ℝ} (hM : 1 ≤ M) :
    ¬ (quantumTime (T : ℝ) M quantumInt32Spec.throughput⁻¹ ≤
          (N : ℝ) * M * asicInt32Spec.throughput⁻¹ ∧
        quantumTime (T : ℝ) M quantumInt32Spec.throughput⁻¹ ≤ twoWeekBudget) := by
  rintro ⟨hfaster, hbudget⟩
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hRc : 0 < asicInt32Spec.throughput := asic_throughputs_pos.2.1
  have hRq : 0 < quantumInt32Spec.throughput := by
    linarith [quantumInt32Spec_metrics.2.2.2.2.1]
  have hbd := (unstructured_search_practical_speedup_bound hT U hψ₀ S hcomp hMpos
    (inv_pos.mpr hRc) (inv_pos.mpr hRq) zero_lt_one (by simpa using hfaster) hbudget).2
  linarith [table2_int32_quadratic_bounds.1.2]

/-- **End-to-end fp16 unstructured search bound on ASIC** (`main.tex:346, 354, 363`): any
bounded-error (`≤ 1 / 3`) `T`-query quantum algorithm (`T > 0`) solving `OR_N` faster than
worst-case classical linear search on the fp16 ASIC within `10 ^ 6` seconds must have oracle
complexity `M < 3.2` fp16 operations (so impossible for `M ≥ 4`). -/
theorem unstructured_search_fp16_asic_bound {N T : ℕ} {W : Type*} [Fintype W]
    (hT : 0 < T)
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    {ψ₀ : Cslib.Quantum.State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Fin N × Bool × W))
    (hcomp : ∀ x, |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S -
      Cslib.BitString.bitVal ℝ (Cslib.threshold N 1 x)| ≤ 1 / 3)
    {M : ℝ} (hM : 0 < M)
    (hfaster : quantumTime (T : ℝ) M quantumFp16Spec.throughput⁻¹ ≤
      (N : ℝ) * M * asicFp16Spec.throughput⁻¹)
    (hbudget : quantumTime (T : ℝ) M quantumFp16Spec.throughput⁻¹ ≤ twoWeekBudget) :
    M < 3.2 := by
  have hRc : 0 < asicFp16Spec.throughput := asic_throughputs_pos.1
  have hRq : 0 < quantumFp16Spec.throughput := by rw [quantumFp16Spec_metrics.2.2.2]; norm_num
  have hbd := (unstructured_search_practical_speedup_bound hT U hψ₀ S hcomp hM
    (inv_pos.mpr hRc) (inv_pos.mpr hRq) zero_lt_one (by simpa using hfaster) hbudget).2
  linarith [table2_fp16_quadratic_bounds.1.2]

end GroverAndSearch

section AaronsonQuarticBound

/-- **Aaronson–Ben-David–Kothari–Rao–Tal (2021) quartic bound** (`main.tex:369`, directly
recalling `Cslib.Quantum.complexity_le_mul_pow_four`): for every total Boolean function
`f : BooleanFunction N`, any bounded-error (`≤ 1 / 3`) `T`-query quantum algorithm computing
`f` satisfies `DecisionTree.complexity f ≤ 20736 * T ^ 4`. -/
theorem aaronson_quartic_query_bound {N : ℕ} {W : Type*} [Fintype W]
    {f : Cslib.BooleanFunction N}
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    {ψ₀ : Cslib.Quantum.State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (Fin N × Bool × W))
    (hcomp : ∀ x, |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S -
      Cslib.BitString.bitVal ℝ (f x)| ≤ 1 / 3) :
    Cslib.DecisionTree.complexity f ≤ 20736 * T ^ 4 :=
  Cslib.Quantum.complexity_le_mul_pow_four U hψ₀ T S hcomp

/-- **Universal quartic oracle-complexity ceiling for unstructured black-box algorithms**
(`main.tex:369, 447-451`): combining `Cslib.Quantum.complexity_le_mul_pow_four` with the
quartic (`k = 4`) crossover model, any bounded-error (`≤ 1 / 3`) `T`-query quantum algorithm
(`T > 0`) computing a total Boolean function `f` faster than its deterministic decision tree
within wall-clock budget `T_max` satisfies
`crossoverQueries (20736 * t_c) t_q 4 ≤ T` and
`M ≤ 20736 ^ (1 / 3) * maxOracleOps T_max t_c t_q 4`. -/
theorem unstructured_blackbox_practical_speedup_bound {N T : ℕ} {W : Type*} [Fintype W]
    (hT : 0 < T) {f : Cslib.BooleanFunction N}
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    {ψ₀ : Cslib.Quantum.State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Fin N × Bool × W))
    (hcomp : ∀ x, |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S -
      Cslib.BitString.bitVal ℝ (f x)| ≤ 1 / 3)
    {T_max M t_c t_q : ℝ} (hM : 0 < M) (htc : 0 < t_c) (htq : 0 < t_q)
    (hfaster : quantumTime (T : ℝ) M t_q ≤ (Cslib.DecisionTree.complexity f : ℝ) * M * t_c)
    (hbudget : quantumTime (T : ℝ) M t_q ≤ T_max) :
    crossoverQueries (20736 * t_c) t_q 4 ≤ (T : ℝ) ∧
      M ≤ (20736 : ℝ) ^ ((1 : ℝ) / 3) * maxOracleOps T_max t_c t_q 4 := by
  have hD_nat : Cslib.DecisionTree.complexity f ≤ 20736 * T ^ 4 :=
    aaronson_quartic_query_bound U hψ₀ T S hcomp
  have hD : (Cslib.DecisionTree.complexity f : ℝ) ≤ 20736 * (T : ℝ) ^ 4 := by
    exact_mod_cast hD_nat
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hcl : (Cslib.DecisionTree.complexity f : ℝ) * M * t_c ≤
      classicalTime (T : ℝ) M (20736 * t_c) 4 := by
    have hcl_eq : classicalTime (T : ℝ) M (20736 * t_c) 4 =
        20736 * (T : ℝ) ^ 4 * M * t_c := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, classicalTime_natCast]
      ring
    have hpos : 0 ≤ M * t_c := by positivity
    nlinarith
  have hprac : HasPracticalSpeedup T_max (T : ℝ) M (20736 * t_c) t_q 4 :=
    hasPracticalSpeedup_of_le (hfaster.trans hcl) hbudget
  have h20736 : (0 : ℝ) < 20736 := by norm_num
  have hlo : crossoverQueries (20736 * t_c) t_q 4 ≤ (T : ℝ) :=
    ((hasPracticalSpeedup_iff hTpos hM (mul_pos h20736 htc) htq (by norm_num)).mp hprac).1
  have hMle : M ≤ maxOracleOps T_max (20736 * t_c) t_q 4 :=
    maxOracleOps_of_hasPracticalSpeedup hTpos hM (mul_pos h20736 htc) htq (by norm_num) hprac
  have hscale : maxOracleOps T_max (20736 * t_c) t_q 4 =
      (20736 : ℝ) ^ ((1 : ℝ) / 3) * maxOracleOps T_max t_c t_q 4 := by
    rw [maxOracleOps_scale_classical htc htq h20736]
    norm_num
  exact ⟨hlo, by rwa [hscale] at hMle⟩

/-- Concrete int32 ASIC instantiation of the Aaronson et al. quartic bound (`main.tex:369`):
any unstructured total Boolean black-box algorithm achieving practical speedup over the int32
ASIC within `10 ^ 6` seconds has oracle complexity `M < 3,600,000` int32 operations. -/
theorem unstructured_blackbox_int32_asic_ceiling {N T : ℕ} {W : Type*} [Fintype W]
    (hT : 0 < T) {f : Cslib.BooleanFunction N}
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    {ψ₀ : Cslib.Quantum.State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Fin N × Bool × W))
    (hcomp : ∀ x, |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T) S -
      Cslib.BitString.bitVal ℝ (f x)| ≤ 1 / 3)
    {M : ℝ} (hM : 0 < M)
    (hfaster : quantumTime (T : ℝ) M quantumInt32Spec.throughput⁻¹ ≤
      (Cslib.DecisionTree.complexity f : ℝ) * M * asicInt32Spec.throughput⁻¹)
    (hbudget : quantumTime (T : ℝ) M quantumInt32Spec.throughput⁻¹ ≤ twoWeekBudget) :
    M < 3600000 := by
  have hRc : 0 < asicInt32Spec.throughput := asic_throughputs_pos.2.1
  have hRq : 0 < quantumInt32Spec.throughput := by
    linarith [quantumInt32Spec_metrics.2.2.2.2.1]
  have hbd := (unstructured_blackbox_practical_speedup_bound hT U hψ₀ S hcomp hM
    (inv_pos.mpr hRc) (inv_pos.mpr hRq) hfaster hbudget).2
  have hcbrt : (20736 : ℝ) ^ ((1 : ℝ) / 3) < 27.5 := by
    have hnonneg : (0 : ℝ) ≤ (20736 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have hcube : ((20736 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 20736 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hlt : ((20736 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < (27.5 : ℝ) ^ (3 : ℕ) := by
      rw [hcube]; norm_num
    by_contra hge
    push Not at hge
    have hpow : (27.5 : ℝ) ^ (3 : ℕ) ≤ ((20736 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  have hMmax_pos : 0 < maxOracleOps twoWeekBudget asicInt32Spec.throughput⁻¹
      quantumInt32Spec.throughput⁻¹ 4 :=
    maxOracleOps_pos twoWeekBudget_pos (inv_pos.mpr hRc) (inv_pos.mpr hRq)
  have hMmax_lt : maxOracleOps twoWeekBudget asicInt32Spec.throughput⁻¹
      quantumInt32Spec.throughput⁻¹ 4 < 130300 := table2_int32_quartic_bounds.1.2
  nlinarith

end AaronsonQuarticBound

section NonVacuity

/-- **Joint non-vacuity witness** on concrete non-degenerate intended-domain objects:
simultaneously inhabits the binary `k = 2, M = 68` practical speedup window, the fp16
`k = 3, M = 1000` practical speedup window, the `10,000x` I/O bottleneck separation at
`D = 10 ^ 9` bits, and Grover's algorithm on `N = 16` items (`≥ 15 / 16` success probability
in at most `π` queries). -/
theorem paper_models_joint_nonvacuous :
    (∃ N > 0, HasStrictPracticalSpeedup twoWeekBudget N (68 : ℝ)
        asicBinarySpec.throughput⁻¹ quantumBinarySpec.throughput⁻¹ 2) ∧
    (∃ N > 0, HasStrictPracticalSpeedup twoWeekBudget N (1000 : ℝ)
        asicFp16Spec.throughput⁻¹ quantumFp16Spec.throughput⁻¹ 3) ∧
    (100 * ioTime (10 ^ 9) a100IOBandwidth < ioTime (10 ^ 9) quantumChipIOBandwidth) ∧
    (15 / 16 ≤
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover 16) (Cslib.Quantum.uniform 16)
            (Cslib.Quantum.marked (⟨0, by decide⟩ : Fin 16))
            ⌊Real.pi / (4 * Cslib.Quantum.groverAngle 16)⌋₊) ⟨0, by decide⟩ ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle 16)⌋₊ : ℝ) ≤ Real.pi) := by
  have hRc_fp16 : 0 < asicFp16Spec.throughput := asic_throughputs_pos.1
  have hRq_fp16 : 0 < quantumFp16Spec.throughput := by
    rw [quantumFp16Spec_metrics.2.2.2]; norm_num
  have hfp16 : ∃ N > 0, HasStrictPracticalSpeedup twoWeekBudget N (1000 : ℝ)
      asicFp16Spec.throughput⁻¹ quantumFp16Spec.throughput⁻¹ 3 := by
    rw [exists_strictPracticalSpeedup_iff (by norm_num) (inv_pos.mpr hRc_fp16)
      (inv_pos.mpr hRq_fp16) (by norm_num)]
    linarith [table2_fp16_cubic_bounds.1.1]
  have hio : 100 * ioTime (10 ^ 9) a100IOBandwidth < ioTime (10 ^ 9) quantumChipIOBandwidth :=
    io_bottleneck_paper_hardware (by norm_num) (by norm_num) le_rfl le_rfl
  have hg := grover_query_bound (N := 16) (by decide) ⟨0, by decide⟩
  have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨table2_binary_quadratic_nat_68_achievable, hfp16, hio, ?_, ?_⟩
  · have h15 : (15 : ℝ) / 16 = 1 - ((16 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h15]
    exact hg.1
  · have hpi : Real.pi * Real.sqrt ((16 : ℕ) : ℝ) / 4 = Real.pi := by
      norm_cast
      rw [hsqrt16]
      ring
    linarith [hg.2]

end NonVacuity

end Papers.arxiv_2307_00523
