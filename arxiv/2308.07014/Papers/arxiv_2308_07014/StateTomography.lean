module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.PowerIteration

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Pure-State Tomography via Single-Copy MUB Shadows (`arXiv:2308.07014`, Lemma 9)

This module proves **Lemma 9** (`\label{lem:tomography}`, `main.tex:638-640`): an explicit
single-copy Clifford-measurement pure-state tomography algorithm (`tomographyAlgo`) that uses
$O(2^n n \log(1/\delta)\epsilon^{-4})$ copies of an unknown $n$-qubit pure state $|\psi\rangle$
and runs in $O(2^{2n} n^3 \log(1/\delta)\epsilon^{-5})$ time to output a classical representation
of a unit state $|\tilde{\psi}\rangle$ with $D(|\psi\rangle, |\tilde{\psi}\rangle) \le \epsilon$
with probability at least $1 - \delta$.

## Main definitions

* `Papers.arxiv_2308_07014.sampleOneRademacher`, `sampleRademacherAlgo`: classical Rademacher
  seed samplers in `SingleCopyAlgo`.
* `Papers.arxiv_2308_07014.mubMeasureStep`: single-copy MUB Clifford measurement step.
* `Papers.arxiv_2308_07014.tomographySamples`, `tomographyRestarts`, `tomographyIterSteps`,
  `tomographyAlgo`: single-copy Clifford tomography algorithm and explicit parameter schedules.

## Main results

* `Papers.arxiv_2308_07014.tomographyAlgo_correct`: trace-distance recovery guarantee for all
  `n : ℕ`, `0 < ε`, and `0 < δ`.
* `Papers.arxiv_2308_07014.sampleCount_tomographyAlgo_le`, `timeCost_tomographyAlgo_le`:
  explicit sample and runtime bounds.
* `Papers.arxiv_2308_07014.lemma_tomography`: **Lemma 9** (`\label{lem:tomography}`,
  `main.tex:638-640`).
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding Matrix
open scoped BigOperators Matrix InnerProductSpace

public section

/-- Exact product PMF formula for `SingleCopyAlgo.replicate k A`. -/
theorem run_replicate_apply {n : ℕ} {α : Type}
    (k : ℕ) (A : SingleCopyAlgo n α) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1)
    (t : Fin k → α) :
    (SingleCopyAlgo.replicate k A).run ψ hψ t = ∏ i : Fin k, A.run ψ hψ (t i) := by
  classical
  induction k with
  | zero =>
      simp only [SingleCopyAlgo.replicate_zero, SingleCopyAlgo.run_done,
        Finset.univ_eq_empty, Finset.prod_empty]
      have ht : t = Fin.elim0 := Subsingleton.elim t Fin.elim0
      rw [ht, PMF.pure_apply_self]
  | succ k ih =>
      simp only [SingleCopyAlgo.replicate_succ, SingleCopyAlgo.run_bind, SingleCopyAlgo.run_done,
        PMF.bind_apply, Fin.prod_univ_succ]
      rw [tsum_eq_single (t 0)]
      · rw [tsum_eq_single (fun i : Fin k ↦ t i.succ)]
        · have hcons : (Fin.cons (t 0) (fun i : Fin k ↦ t i.succ) : Fin (k + 1) → α) = t := by
            funext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
          rw [ih, hcons, PMF.pure_apply_self, mul_one]
        · intro rest hne
          have hneq : (Fin.cons (t 0) rest : Fin (k + 1) → α) ≠ t :=
            fun h ↦ hne (funext fun j ↦ by simpa using congrFun h j.succ)
          simp [PMF.pure_apply, Ne.symm hneq]
      · intro a ha
        have h0 : (∑' rest : Fin k → α,
            (SingleCopyAlgo.replicate k A).run ψ hψ rest *
              PMF.pure (Fin.cons a rest : Fin (k + 1) → α) t) = 0 :=
          tsum_eq_zero_iff.mpr fun rest ↦ by
            have hneq : (Fin.cons a rest : Fin (k + 1) → α) ≠ t :=
              fun h ↦ ha (by simpa using congrFun h 0)
            simp [PMF.pure_apply, Ne.symm hneq]
        rw [h0, mul_zero]

private noncomputable def rademacherEquiv (n : ℕ) :
    Fin (2 ^ (2 ^ n)) ≃ ((Fin n → ZMod 2) → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin])).symm

/-- Sample one uniform Rademacher sign vector in `SingleCopyAlgo` using `0` quantum copies and
`2^n + 1` classical operations. -/
noncomputable def sampleOneRademacher (n : ℕ) : SingleCopyAlgo n ((Fin n → ZMod 2) → ZMod 2) :=
  .sampleUniform (2 ^ (2 ^ n)) (by positivity) fun idx ↦ .done (rademacherEquiv n idx) 0

private lemma sampleCount_sampleOneRademacher (n : ℕ) :
    (sampleOneRademacher n).sampleCount = 0 := by
  simp [sampleOneRademacher]

private lemma timeCost_sampleOneRademacher (n : ℕ) :
    (sampleOneRademacher n).timeCost = 2 ^ n + 1 := by
  simp [sampleOneRademacher, Nat.log_pow (by norm_num : 1 < 2)]

private lemma run_sampleOneRademacher (n : ℕ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1)
    (b : (Fin n → ZMod 2) → ZMod 2) :
    (sampleOneRademacher n).run ψ hψ b = ((2 ^ (2 ^ n) : ℕ) : ENNReal)⁻¹ := by
  simp only [sampleOneRademacher, SingleCopyAlgo.run_sampleUniform, SingleCopyAlgo.run_done,
    PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single ((rademacherEquiv n).symm b)]
  · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro idx _ hidx
    have hne : rademacherEquiv n idx ≠ b := fun h ↦
      hidx ((rademacherEquiv n).injective (by simpa using h))
    simp [PMF.pure_apply, Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Sample `R` independent uniform Rademacher vectors in `SingleCopyAlgo`. -/
noncomputable def sampleRademacherAlgo (n R : ℕ) :
    SingleCopyAlgo n (Fin R → (Fin n → ZMod 2) → ZMod 2) :=
  SingleCopyAlgo.replicate R (sampleOneRademacher n)

/-- `sampleRademacherAlgo n R` consumes zero copies of the quantum state. -/
theorem sampleCount_sampleRademacherAlgo (n R : ℕ) :
    (sampleRademacherAlgo n R).sampleCount = 0 := by
  have hle := SingleCopyAlgo.sampleCount_replicate_le R (sampleOneRademacher n)
  rw [sampleCount_sampleOneRademacher, mul_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- `sampleRademacherAlgo n R` runs in classical time at most `R * (2^n + 1)`. -/
theorem timeCost_sampleRademacherAlgo_le (n R : ℕ) :
    (sampleRademacherAlgo n R).timeCost ≤ R * (2 ^ n + 1) := by
  simpa [sampleRademacherAlgo, timeCost_sampleOneRademacher] using
    SingleCopyAlgo.timeCost_replicate_le R (sampleOneRademacher n)

/-- The output distribution of `sampleRademacherAlgo n R` is uniform over `R`-tuples of
Rademacher vectors. -/
theorem run_sampleRademacherAlgo (n R : ℕ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1)
    (s : Fin R → (Fin n → ZMod 2) → ZMod 2) :
    (sampleRademacherAlgo n R).run ψ hψ s = ∏ _ : Fin R, ((2 ^ (2 ^ n) : ℕ) : ENNReal)⁻¹ := by
  rw [sampleRademacherAlgo, run_replicate_apply]
  exact Finset.prod_congr rfl fun i _ ↦ run_sampleOneRademacher n ψ hψ (s i)

/-- Single-copy MUB Clifford measurement step returning `(k, y)`. -/
noncomputable def mubMeasureStep (n : ℕ) :
    SingleCopyAlgo n (Fin (2 ^ n + 1) × (Fin n → ZMod 2)) :=
  .sampleUniform (2 ^ n + 1) (Nat.succ_pos _) fun k ↦
    .measureClifford (mubCircuit n k) (decodingCircuitOfGenerators le_rfl (mubGen n k)).ops
      fun y ↦ .done (k, y) 0

/-- `mubMeasureStep n` consumes a single copy of the quantum state. -/
theorem sampleCount_mubMeasureStep (n : ℕ) : (mubMeasureStep n).sampleCount = 1 := by
  simp only [mubMeasureStep, SingleCopyAlgo.sampleCount_sampleUniform,
    SingleCopyAlgo.sampleCount_measureClifford, SingleCopyAlgo.sampleCount_done,
    Finset.sup_const (Finset.univ_nonempty (α := Fin n → ZMod 2)), add_zero,
    Finset.sup_const (Finset.univ_nonempty (α := Fin (2 ^ n + 1)))]

/-- Runtime bound for one MUB Clifford measurement step `mubMeasureStep n`. -/
theorem timeCost_mubMeasureStep_le (n : ℕ) :
    (mubMeasureStep n).timeCost ≤ 14 * n ^ 3 + 3 * n ^ 2 + 11 * n + 2 := by
  simp only [mubMeasureStep, SingleCopyAlgo.timeCost_sampleUniform,
    SingleCopyAlgo.timeCost_measureClifford, SingleCopyAlgo.timeCost_done,
    Finset.sup_const (Finset.univ_nonempty (α := Fin n → ZMod 2)), add_zero]
  have hlog : Nat.log 2 (2 ^ n + 1) ≤ n + 1 := by
    have hlt : 2 ^ n + 1 < 2 ^ (n + 2) := by
      have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    have hne : 2 ^ n + 1 ≠ 0 := Nat.add_one_ne_zero (2 ^ n)
    have h1 : Nat.log 2 (2 ^ n + 1) < n + 2 := Nat.log_lt_of_lt_pow hne hlt
    omega
  have hsup : Finset.univ.sup (fun k : Fin (2 ^ n + 1) ↦
      (decodingCircuitOfGenerators le_rfl (mubGen n k)).ops + (mubCircuit n k).length + n) ≤
      14 * n ^ 3 + 3 * n ^ 2 + 10 * n := by
    refine Finset.sup_le fun k _ ↦ ?_
    have h1 := mubCircuit_ops_le n k
    have h2 := mubCircuit_length_le n k
    linarith
  linarith

/-- The output distribution of `mubMeasureStep n` equals `mubSamplePMF n ψ hψ`. -/
theorem run_mubMeasureStep (n : ℕ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    (mubMeasureStep n).run ψ hψ = mubSamplePMF n ψ hψ := by
  ext ⟨k, y⟩
  rw [mubSamplePMF_apply]
  simp only [mubMeasureStep, SingleCopyAlgo.run_sampleUniform, SingleCopyAlgo.run_measureClifford,
    SingleCopyAlgo.run_done, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single k]
  · rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    congr 1
    rw [Finset.sum_eq_single y]
    · rw [PMF.pure_apply_self, mul_one]
    · intro y' _ hy'y
      have hne : (k, y') ≠ (k, y) := fun h ↦ hy'y (Prod.mk.inj h).2
      simp [PMF.pure_apply, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k' _ hk'k
    have h0 : (∑ y' : Fin n → ZMod 2,
        cliffordMeasure (mubCircuit n k') ψ hψ y' * PMF.pure (k', y') (k, y)) = 0 :=
      Finset.sum_eq_zero fun y' _ ↦ by
        have hne : (k', y') ≠ (k, y) := fun h ↦ hk'k (Prod.mk.inj h).1
        simp [PMF.pure_apply, Ne.symm hne]
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Sample count parameter `M(n, ε, δ)` for MUB shadow tomography (`Lemma 9`). -/
noncomputable def tomographySamples (n : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (2048 * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (4 / δ) + 2) / ε ^ 4) + 1

/-- `tomographySamples n ε δ` is always strictly positive. -/
theorem tomographySamples_pos (n : ℕ) (ε δ : ℝ) : 0 < tomographySamples n ε δ :=
  Nat.succ_pos _

/-- Restart count `R(δ)` for randomized power iteration (`Lemma 9`). -/
noncomputable def tomographyRestarts (δ : ℝ) : ℕ :=
  Nat.ceil (24 * Real.log (2 / δ)) + 1

/-- `tomographyRestarts δ` is always strictly positive. -/
theorem tomographyRestarts_pos (δ : ℝ) : 0 < tomographyRestarts δ :=
  Nat.succ_pos _

/-- Power-iteration depth `T(n, ε)` (`Lemma 9`). -/
noncomputable def tomographyIterSteps (n : ℕ) (ε : ℝ) : ℕ :=
  n + Nat.ceil (1 / ε) + 2

/-- `tomographySamples` is monotone in the qubit count `n` when `0 < δ ≤ 4`. -/
theorem tomographySamples_mono {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {ε δ : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 4) :
    tomographySamples n₁ ε δ ≤ tomographySamples n₂ ε δ := by
  dsimp only [tomographySamples]
  refine Nat.add_le_add_right (Nat.ceil_mono ?_) 1
  have h2m : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) hn
  have hm_r : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
  have hlog_nn : 0 ≤ Real.log (4 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr hδ4)
  exact div_le_div_of_nonneg_right
    (mul_le_mul (by linarith) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) n₁]) (by positivity)) (by positivity)

/-- Upper bound on `tomographySamples n ε δ` in terms of `2^n`, `n`, `log (4/δ)`, and `ε^4`. -/
theorem tomographySamples_le_add_two {n : ℕ} {ε δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 4) :
    (tomographySamples n ε δ : ℝ) ≤
      2048 * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (4 / δ) + 2) / ε ^ 4 + 2 := by
  have hlog_nn : 0 ≤ Real.log (4 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ4)
  have harg_nn : 0 ≤ 2048 * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (4 / δ) + 2) / ε ^ 4 :=
    div_nonneg (mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (by positivity)
  have hceil := Nat.ceil_lt_add_one harg_nn
  dsimp only [tomographySamples]
  push_cast
  linarith

/-- Upper bound on `tomographyRestarts δ` when `0 < δ ≤ 2`. -/
theorem tomographyRestarts_le_add_two {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    (tomographyRestarts δ : ℝ) ≤ 24 * Real.log (2 / δ) + 2 := by
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  have hceil := Nat.ceil_lt_add_one (a := 24 * Real.log (2 / δ)) (by positivity)
  dsimp only [tomographyRestarts]
  push_cast
  linarith

/-- `tomographyIterSteps` is monotone in the qubit count `n`. -/
theorem tomographyIterSteps_mono {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (ε : ℝ) :
    tomographyIterSteps n₁ ε ≤ tomographyIterSteps n₂ ε := by
  dsimp only [tomographyIterSteps]; omega

/-- Upper bound on `tomographyIterSteps n ε` when `0 < ε`. -/
theorem tomographyIterSteps_le_add_three {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (tomographyIterSteps n ε : ℝ) ≤ (n : ℝ) + 1 / ε + 3 := by
  have hceil := Nat.ceil_lt_add_one (a := 1 / ε) (by positivity)
  dsimp only [tomographyIterSteps]
  push_cast
  linarith

/-- Fast single-copy Clifford pure-state tomography algorithm (`Lemma 9`,
`main.tex:638-640`). For `n = 0` or `1 ≤ ε`, returns `|0^n⟩` directly; otherwise performs
`tomographySamples n ε δ` single-copy MUB Clifford measurements followed by classical randomized
power iteration with `tomographyRestarts δ` Rademacher starts and `tomographyIterSteps n ε`
iterations. -/
noncomputable def tomographyAlgo (n : ℕ) (ε δ : ℝ) : SingleCopyAlgo n (QubitHilbert (Fin n)) :=
  @ite _ (n = 0 ∨ 1 ≤ ε) (Classical.propDecidable _)
    (.done (ketZero n) 1)
    (let M := tomographySamples n ε δ
     let R := tomographyRestarts δ
     let T := tomographyIterSteps n ε
     (SingleCopyAlgo.replicate M (mubMeasureStep n)).bind fun f ↦
       (sampleRademacherAlgo n R).bind fun seeds ↦
         .done (tomographyPostProcess n M R T (tomographyRestarts_pos δ) f seeds)
           (tomographyPostProcessOps n M R T))

private lemma nat_sq_le_pow_225 (k : ℕ) : (k : ℝ) ^ 2 ≤ (225 : ℝ) ^ k := by
  have hnat : k ^ 2 ≤ 225 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
        cases k with
        | zero => norm_num
        | succ k =>
            have hstep : (k + 2) ^ 2 ≤ 225 * (k + 1) ^ 2 := by
              have h1 : (k + 2) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
              have h2 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
              omega
            calc (k + 2) ^ 2 ≤ 225 * (k + 1) ^ 2 := hstep
              _ ≤ 225 * 225 ^ (k + 1) := Nat.mul_le_mul_left 225 ih
              _ = 225 ^ (k + 2) := by rw [← pow_succ']
  exact_mod_cast hnat

/-- The iteration count `tomographyIterSteps n ε` satisfies the power-iteration tail bound. -/
theorem tomographyIterSteps_cond {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) :
    2 * (2 ^ n : ℝ) * ((1 / 15 : ℝ) ^ (2 * tomographyIterSteps n ε)) ≤ ε ^ 2 / 32 := by
  set k := Nat.ceil (1 / ε)
  have hT_eq : tomographyIterSteps n ε = n + k + 2 := rfl
  rw [hT_eq, pow_mul]
  have h15 : ((1 / 15 : ℝ) ^ 2) = (225 : ℝ)⁻¹ := by norm_num
  rw [h15, inv_pow, pow_add, pow_add]
  have hk_ge : 1 / ε ≤ (k : ℝ) := Nat.le_ceil (1 / ε)
  have hε_sq : (1 / ε) ^ 2 ≤ (225 : ℝ) ^ k :=
    (pow_le_pow_left₀ (by positivity) hk_ge 2).trans (nat_sq_le_pow_225 k)
  have h2n : (2 ^ n : ℝ) ≤ (225 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hpos_prod : (0 : ℝ) < (225 : ℝ) ^ n * (225 : ℝ) ^ k * (225 : ℝ) ^ 2 := by positivity
  rw [mul_inv_le_iff₀ hpos_prod]
  have h1 : 64 * (2 ^ n : ℝ) ≤ (225 : ℝ) ^ n * (225 : ℝ) ^ 2 := by
    have h225 : (64 : ℝ) ≤ (225 : ℝ) ^ 2 := by norm_num
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]
  have h2 : (1 : ℝ) ≤ ε ^ 2 * (225 : ℝ) ^ k := by
    have hmul := mul_le_mul_of_nonneg_left hε_sq (sq_nonneg ε)
    have hcancel : ε ^ 2 * (1 / ε) ^ 2 = 1 := by field_simp [hε0.ne']
    linarith
  have h3 : (64 * (2 ^ n : ℝ)) * 1 ≤
      ((225 : ℝ) ^ n * (225 : ℝ) ^ 2) * (ε ^ 2 * (225 : ℝ) ^ k) :=
    mul_le_mul h1 h2 (by norm_num) (by positivity)
  linarith

/-- The restart count `tomographyRestarts δ` drives the power-iteration failure below `δ / 2`. -/
theorem tomographyRestarts_cond {δ : ℝ} (hδ0 : 0 < δ) :
    (23 / 24 : ℝ) ^ tomographyRestarts δ ≤ δ / 2 := by
  have hexp1 : (23 / 24 : ℝ) ≤ Real.exp (-(1 / 24 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 24 : ℝ))]
  have hR_ge : 24 * Real.log (2 / δ) ≤ (tomographyRestarts δ : ℝ) := by
    dsimp only [tomographyRestarts]
    push_cast
    linarith [Nat.le_ceil (24 * Real.log (2 / δ))]
  calc (23 / 24 : ℝ) ^ tomographyRestarts δ
      ≤ Real.exp (-(1 / 24 : ℝ)) ^ tomographyRestarts δ :=
        pow_le_pow_left₀ (by norm_num) hexp1 _
    _ = Real.exp (-((tomographyRestarts δ : ℝ) / 24)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- The sample count `tomographySamples n ε δ` drives the Matrix Bernstein tail below `δ / 2`. -/
theorem tomographySamples_cond {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) :
    2 * (2 ^ n : ℝ) * Real.exp (-(tomographySamples n ε δ : ℝ) *
        min ((ε ^ 2 / 16) ^ 2 / (8 * (2 ^ n : ℝ)))
          ((ε ^ 2 / 16) / (2 * ((2 ^ n : ℝ) + 3)))) ≤ δ / 2 := by
  have h2n_ge2 : (2 : ℝ) ≤ (2 ^ n : ℝ) := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  have hmin : min ((ε ^ 2 / 16) ^ 2 / (8 * (2 ^ n : ℝ)))
        ((ε ^ 2 / 16) / (2 * ((2 ^ n : ℝ) + 3))) =
      ε ^ 4 / (2048 * (2 ^ n : ℝ)) := by
    have hl : (ε ^ 2 / 16) ^ 2 / (8 * (2 ^ n : ℝ)) = ε ^ 4 / (2048 * (2 ^ n : ℝ)) := by ring
    rw [hl, min_eq_left]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hε4 : ε ^ 4 ≤ ε ^ 2 := by
      have hsq : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ε]
    have hden : 2 * ((2 ^ n : ℝ) + 3) ≤ 8 * (2 ^ n : ℝ) := by linarith
    have h1 : ε ^ 4 * (2 * ((2 ^ n : ℝ) + 3)) ≤ ε ^ 2 * (8 * (2 ^ n : ℝ)) :=
      mul_le_mul hε4 hden (by positivity) (sq_nonneg ε)
    have h2 : ε ^ 2 * (8 * (2 ^ n : ℝ)) ≤ ε ^ 2 / 16 * (2048 * (2 ^ n : ℝ)) := by
      have hnn : 0 ≤ ε ^ 2 * (2 ^ n : ℝ) := by positivity
      linarith
    linarith
  rw [hmin]
  have hM_ge : 2048 * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (4 / δ) + 2) / ε ^ 4 ≤
      (tomographySamples n ε δ : ℝ) := by
    dsimp only [tomographySamples]
    push_cast
    linarith [Nat.le_ceil (2048 * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (4 / δ) + 2) / ε ^ 4)]
  have hmul : (n : ℝ) + Real.log (4 / δ) + 2 ≤
      (tomographySamples n ε δ : ℝ) * (ε ^ 4 / (2048 * (2 ^ n : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_right hM_ge
      (show (0 : ℝ) ≤ ε ^ 4 / (2048 * (2 ^ n : ℝ)) by positivity)
    have hcancel : (2048 * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (4 / δ) + 2) / ε ^ 4) *
        (ε ^ 4 / (2048 * (2 ^ n : ℝ))) = (n : ℝ) + Real.log (4 / δ) + 2 := by
      have hne1 : ε ^ 4 ≠ 0 := by positivity
      have hne2 : (2 ^ n : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog_bd : Real.log (4 * (2 ^ n : ℝ) / δ) ≤ (n : ℝ) + Real.log (4 / δ) + 2 := by
    have heq : 4 * (2 ^ n : ℝ) / δ = (2 ^ n : ℝ) * (4 / δ) := by ring
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc 2 * (2 ^ n : ℝ) * Real.exp (-(tomographySamples n ε δ : ℝ) *
          (ε ^ 4 / (2048 * (2 ^ n : ℝ))))
      ≤ 2 * (2 ^ n : ℝ) * Real.exp (-Real.log (4 * (2 ^ n : ℝ) / δ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith
    _ = 2 * (2 ^ n : ℝ) * (δ / (4 * (2 ^ n : ℝ))) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    _ = δ / 2 := by
        have hne : (2 ^ n : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        ring

/-- General correctness guarantee of `tomographyAlgo n ε δ` for **all** `n : ℕ`, `0 < ε`, `0 < δ`:
every output is a unit vector, and the trace-distance error exceeds `ε` with probability `≤ δ`. -/
theorem tomographyAlgo_correct {n : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    ((tomographyAlgo n ε δ).run ψ hψ).toOuterMeasure
      {φ : QubitHilbert (Fin n) |
        ‖φ‖ ≠ 1 ∨ ε < Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState φ)} ≤
      ENNReal.ofReal δ := by
  classical
  by_cases htriv : n = 0 ∨ 1 ≤ ε
  · simp only [tomographyAlgo, htriv, ↓reduceIte, SingleCopyAlgo.run_done, pmf_toOuterMeasure_pure]
    have hnot : ketZero n ∉ {φ : QubitHilbert (Fin n) |
        ‖φ‖ ≠ 1 ∨ ε < Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState φ)} := by
      change ¬ (‖ketZero n‖ ≠ 1 ∨
        ε < Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState (ketZero n)))
      push Not
      refine ⟨norm_ketZero n, ?_⟩
      rw [traceDistance_pureState hψ (norm_ketZero n)]
      rcases htriv with rfl | hε1
      · have huniv : (Finset.univ : Finset (Fin 0 → ZMod 2)) = {0} := by
          ext x
          exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim x 0),
            fun _ ↦ Finset.mem_univ x⟩
        have hnorm_ψ : ‖ψ.ofLp 0‖ = 1 := by
          have h1 := hψ
          rw [EuclideanSpace.norm_eq, huniv, Finset.sum_singleton,
            Real.sqrt_sq (norm_nonneg _)] at h1
          exact h1
        have hnorm_k : ‖(ketZero 0).ofLp 0‖ = 1 := by
          have h1 := norm_ketZero 0
          rw [EuclideanSpace.norm_eq, huniv, Finset.sum_singleton,
            Real.sqrt_sq (norm_nonneg _)] at h1
          exact h1
        have hinner : ‖inner ℂ ψ (ketZero 0)‖ = 1 := by
          rw [PiLp.inner_apply, huniv, Finset.sum_singleton, RCLike.inner_apply,
            norm_mul, Complex.norm_conj, hnorm_k, hnorm_ψ, mul_one]
        rw [hinner, one_pow, sub_self, Real.sqrt_zero]
        exact hε.le
      · exact (Real.sqrt_le_one.mpr (by linarith [sq_nonneg ‖inner ℂ ψ (ketZero n)‖])).trans hε1
    rw [Set.indicator_of_notMem hnot]
    exact bot_le
  · have hntriv : ¬ (n = 0 ∨ 1 ≤ ε) := htriv
    push Not at htriv
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr htriv.1
    have hε1 : ε ≤ 1 := htriv.2.le
    simp only [tomographyAlgo, hntriv, ↓reduceIte]
    set M := tomographySamples n ε δ
    set R := tomographyRestarts δ
    set T := tomographyIterSteps n ε
    let hR : 0 < R := tomographyRestarts_pos δ
    let pM := (SingleCopyAlgo.replicate M (mubMeasureStep n)).run ψ hψ
    let pSeeds := (sampleRademacherAlgo n R).run ψ hψ
    let BadOut : Set (QubitHilbert (Fin n)) :=
      {φ | ‖φ‖ ≠ 1 ∨ ε < Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
        (Cslib.Quantum.pureState φ)}
    let η : ℝ := ε ^ 2 / 16
    have hη0 : 0 < η := by dsimp only [η]; positivity
    have hη1 : η ≤ 1 / 16 := by
      dsimp only [η]
      have : ε ^ 2 ≤ 1 := by nlinarith
      linarith
    have hsqrt_le : Real.sqrt (3 * η) ≤ ε := by
      rw [Real.sqrt_le_iff]
      refine ⟨hε.le, ?_⟩
      dsimp only [η]; nlinarith [sq_nonneg ε]
    let GoodF : Set (Fin M → Fin (2 ^ n + 1) × (Fin n → ZMod 2)) :=
      {f | ∀ x : QubitHilbert (Fin n),
        ‖(mubEmpiricalShadow n M f - Cslib.Quantum.pureState ψ).toEuclideanLin x‖ ≤ η * ‖x‖}
    have hBadF_le : pM.toOuterMeasure GoodFᶜ ≤ ENNReal.ofReal (δ / 2) := by
      have hsubF : GoodFᶜ ⊆ {f | ∃ x : QubitHilbert (Fin n), ‖x‖ = 1 ∧
          η ≤ ‖(mubEmpiricalShadow n M f - Cslib.Quantum.pureState ψ).toEuclideanLin x‖} := by
        intro f hf
        change ¬ (∀ x, _) at hf
        push Not at hf
        rcases hf with ⟨x, hx⟩
        have hx0 : x ≠ 0 := by
          intro h0; subst h0; simp at hx
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
        · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_eq_div, le_div_iff₀ hnx]
          linarith
      have hprodM : ∀ f, pM f = ∏ i : Fin M, mubSamplePMF n ψ hψ (f i) := fun f ↦ by
        rw [show pM f = (SingleCopyAlgo.replicate M (mubMeasureStep n)).run ψ hψ f from rfl,
          run_replicate_apply, Finset.prod_congr rfl fun i _ ↦ by rw [run_mubMeasureStep]]
      have hconc := mubShadow_concentrates (n := n) (M := M) (tomographySamples_pos n ε δ)
        hψ pM hprodM hη0
      have hbd := tomographySamples_cond hn1 hε hε1 hδ
      have hle_real : (pM.toOuterMeasure GoodFᶜ).toReal ≤ δ / 2 :=
        (ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pM _))
          (pM.toOuterMeasure.mono hsubF)).trans (hconc.trans hbd)
      have hfin : pM.toOuterMeasure GoodFᶜ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pM _)
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hle_real
    have hSeeds_good : ∀ f ∈ GoodF,
        (pSeeds.bind fun seeds ↦
          PMF.pure (tomographyPostProcess n M R T hR f seeds)).toOuterMeasure
            BadOut ≤ ENNReal.ofReal (δ / 2) := by
      intro f hf
      rw [pmf_toOuterMeasure_bind]
      let SBad : Set (Fin R → (Fin n → ZMod 2) → ZMod 2) :=
        {s | tomographyPostProcess n M R T hR f s ∈ BadOut}
      have hsum_eq :
          (∑' seeds, pSeeds seeds *
              (PMF.pure (tomographyPostProcess n M R T hR f seeds)).toOuterMeasure
                BadOut) = pSeeds.toOuterMeasure SBad := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun s ↦ ?_
        rw [pmf_toOuterMeasure_pure]
        by_cases hs : s ∈ SBad
        · have hs' : tomographyPostProcess n M R T hR f s ∈ BadOut := hs
          rw [Set.indicator_of_mem hs', mul_one, Set.indicator_of_mem hs]
        · have hs' : tomographyPostProcess n M R T hR f s ∉ BadOut := hs
          rw [Set.indicator_of_notMem hs', mul_zero, Set.indicator_of_notMem hs]
      rw [hsum_eq]
      have hsubS : SBad ⊆
          {s | Real.sqrt (3 * η) <
            Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
              (Cslib.Quantum.pureState (tomographyPostProcess n M R T hR f s))} := by
        intro s hs
        rcases hs with hne | hgt
        · exact (hne (norm_tomographyPostProcess n M R T hR f s)).elim
        · exact lt_of_le_of_lt hsqrt_le hgt
      have hTcond : 2 * (2 ^ n : ℝ) * ((1 / 15 : ℝ) ^ (2 * T)) ≤ η / 2 := by
        have h1 := tomographyIterSteps_cond (n := n) hε
        dsimp only [η, T]
        linarith
      have hpg := tomographyPostProcess_good hR hψ f hη0 hη1 hf
        hTcond pSeeds (run_sampleRademacherAlgo n R ψ hψ)
      have hle_real : (pSeeds.toOuterMeasure SBad).toReal ≤ δ / 2 :=
        (ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pSeeds _))
          (pSeeds.toOuterMeasure.mono hsubS)).trans
            (hpg.trans (tomographyRestarts_cond hδ))
      have hfin : pSeeds.toOuterMeasure SBad ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pSeeds _)
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hle_real
    rw [SingleCopyAlgo.run_bind, pmf_toOuterMeasure_bind]
    have hinner_eq : ∀ f,
        (((sampleRademacherAlgo n R).bind fun seeds ↦
          SingleCopyAlgo.done (tomographyPostProcess n M R T hR f seeds)
            (tomographyPostProcessOps n M R T)).run ψ hψ).toOuterMeasure BadOut =
        (pSeeds.bind fun seeds ↦
          PMF.pure (tomographyPostProcess n M R T hR f seeds)).toOuterMeasure
            BadOut := fun f ↦ by
      congr 2
      rw [SingleCopyAlgo.run_bind]
      exact congrArg (PMF.bind pSeeds) (funext fun seeds ↦ SingleCopyAlgo.run_done _ _ ψ hψ)
    have htsum_eq :
        (∑' f, pM f *
          (((sampleRademacherAlgo n R).bind fun seeds ↦
            SingleCopyAlgo.done (tomographyPostProcess n M R T hR f seeds)
              (tomographyPostProcessOps n M R T)).run ψ hψ).toOuterMeasure BadOut) =
        (∑' f, pM f *
          (pSeeds.bind fun seeds ↦
            PMF.pure (tomographyPostProcess n M R T hR f seeds)).toOuterMeasure BadOut) :=
      tsum_congr fun f ↦ by rw [hinner_eq f]
    rw [htsum_eq]
    calc (∑' f, pM f *
            (pSeeds.bind fun seeds ↦
              PMF.pure (tomographyPostProcess n M R T hR f seeds)).toOuterMeasure
                BadOut)
        ≤ ∑' f, (GoodF.indicator (fun x ↦ pM x * ENNReal.ofReal (δ / 2)) f +
            GoodFᶜ.indicator (fun x ↦ pM x) f) := by
          refine tsum_le_tsum fun f ↦ ?_
          by_cases hf : f ∈ GoodF
          · have hfnc : f ∉ GoodFᶜ := fun h ↦ h hf
            rw [Set.indicator_of_mem hf, Set.indicator_of_notMem hfnc, add_zero]
            exact mul_le_mul_right (hSeeds_good f hf) _
          · have hfc : f ∈ GoodFᶜ := hf
            rw [Set.indicator_of_notMem hf, Set.indicator_of_mem hfc, zero_add]
            exact (mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) (pM f)).trans_eq (mul_one _)
      _ = pM.toOuterMeasure GoodF * ENNReal.ofReal (δ / 2) + pM.toOuterMeasure GoodFᶜ := by
          rw [tsum_add, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
            ← ENNReal.tsum_mul_right]
          congr 1
          refine tsum_congr fun f ↦ ?_
          by_cases hf : f ∈ GoodF
          · rw [Set.indicator_of_mem hf, Set.indicator_of_mem hf]
          · rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem hf, zero_mul]
      _ ≤ 1 * ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
          add_le_add (mul_le_mul_left (pmf_toOuterMeasure_le_one _ _) _) hBadF_le
      _ = ENNReal.ofReal δ := by
          rw [one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

private lemma tomographySamples_le_bound {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (tomographySamples n ε δ : ℝ) ≤
      30000 * ((2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / δ) / ε ^ 4) := by
  have h2_le_inv : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by
    have hlog2 := Real.log_le_log (by norm_num) h2_le_inv
    linarith [Real.log_two_gt_d9]
  have hlog4_nn : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog4 : Real.log (4 / δ) ≤ 2 + Real.log (1 / δ) := by
    have h1 : (4 / δ : ℝ) = 2 ^ 2 * (1 / δ) := by ring
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    push_cast; linarith
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n : (2 : ℝ) ≤ (2 ^ n : ℝ) := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  have hε4_le1 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
  have h1_le_unit : (1 : ℝ) ≤ (2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / δ) / ε ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have h2n_n : (2 : ℝ) ≤ (2 ^ n : ℝ) * (n : ℝ) := by nlinarith
    have hprod : (1 : ℝ) ≤ (2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / δ) := by nlinarith
    linarith
  have hlin : (n : ℝ) + Real.log (4 / δ) + 2 ≤ 11 * (n : ℝ) * Real.log (1 / δ) := by nlinarith
  have harg_nn : 0 ≤ 2048 * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (4 / δ) + 2) / ε ^ 4 := by
    refine div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have hceil := Nat.ceil_lt_add_one harg_nn
  have hmul : 2048 * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (4 / δ) + 2) / ε ^ 4 ≤
      22528 * ((2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / δ) / ε ^ 4) := by
    have h1 : 2048 * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (4 / δ) + 2) / ε ^ 4 ≤
        2048 * (2 ^ n : ℝ) * (11 * (n : ℝ) * Real.log (1 / δ)) / ε ^ 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlin (by positivity)) (by positivity)
    have h2 : 2048 * (2 ^ n : ℝ) * (11 * (n : ℝ) * Real.log (1 / δ)) / ε ^ 4 =
        22528 * ((2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / δ) / ε ^ 4) := by ring
    linarith
  dsimp only [tomographySamples]
  push_cast
  have hnn : (0 : ℝ) ≤ (2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / δ) / ε ^ 4 := by positivity
  linarith

/-- Explicit sample-complexity bound `O(2^n n log(1/δ) / ε^4)` for `tomographyAlgo`. -/
theorem sampleCount_tomographyAlgo_le {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ((tomographyAlgo n ε δ).sampleCount : ℝ) ≤
      30000 * ((2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / δ) / ε ^ 4) := by
  have hsc_le : (tomographyAlgo n ε δ).sampleCount ≤ tomographySamples n ε δ := by
    unfold tomographyAlgo
    split_ifs
    · simp
    · refine (SingleCopyAlgo.sampleCount_bind_le _ _ (S := 0) fun _ ↦ ?_).trans ?_
      · exact (SingleCopyAlgo.sampleCount_bind_le _ _ (S := 0) fun _ ↦ by simp).trans
          (by rw [sampleCount_sampleRademacherAlgo])
      · rw [add_zero]
        simpa [sampleCount_mubMeasureStep] using
          SingleCopyAlgo.sampleCount_replicate_le (tomographySamples n ε δ) (mubMeasureStep n)
  exact (Nat.cast_le.mpr hsc_le).trans (tomographySamples_le_bound hn hε0 hε1 hδ0 hδ1)

private lemma tomography_timeCost_arith {n M R T stepCost : ℕ} {ε L : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 / 2 ≤ L)
    (hM_le : (M : ℝ) ≤ 30000 * ((2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4))
    (hR_le : (R : ℝ) ≤ 52 * L)
    (hT_le : (T : ℝ) + 1 ≤ 6 * (n : ℝ) / ε)
    (hstep_le : (stepCost : ℝ) ≤ 30 * (n : ℝ) ^ 3) :
    ((M * stepCost + (R * (2 ^ n + 1) + tomographyPostProcessOps n M R T) + 1 : ℕ) : ℝ) ≤
      20000000 * ((2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L / ε ^ 5) := by
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n_ge2 : (2 : ℝ) ≤ (2 ^ n : ℝ) := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  have h2n_sq : (2 ^ (2 * n) : ℝ) = (2 ^ n : ℝ) * (2 ^ n : ℝ) := by rw [two_mul, pow_add]
  have hε_le1 : ε ^ 5 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hL_pos : 0 < L := by linarith
  set U : ℝ := (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L / ε ^ 5
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have hU_ge1 : (1 : ℝ) ≤ U := by
    dsimp only [U]
    rw [le_div_iff₀ (by positivity)]
    have h2n2 : (4 : ℝ) ≤ (2 ^ (2 * n) : ℝ) := by rw [h2n_sq]; nlinarith
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_r
    have h4n3 : (4 : ℝ) ≤ (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 := by nlinarith
    have hprod : (2 : ℝ) ≤ (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L := by nlinarith
    linarith
  have hinv4_le5 : (1 : ℝ) / ε ^ 4 ≤ 1 / ε ^ 5 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ε ^ 5 ≤ ε ^ 4 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hε1
    linarith
  have hinv1_le5 : (1 : ℝ) / ε ≤ 1 / ε ^ 5 := by
    rw [div_le_div_iff₀ hε0 (by positivity)]
    have : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
    nlinarith
  have hterm1 : (M : ℝ) * (stepCost : ℝ) ≤ 900000 * U := by
    have h1 : (M : ℝ) * (stepCost : ℝ) ≤
        (30000 * ((2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4)) * (30 * (n : ℝ) ^ 3) :=
      mul_le_mul hM_le hstep_le (Nat.cast_nonneg _) (by positivity)
    have h2n_le : (2 ^ n : ℝ) * (n : ℝ) ≤ (2 ^ (2 * n) : ℝ) := by
      rw [h2n_sq]
      have hn_le_2n : (n : ℝ) ≤ (2 ^ n : ℝ) := by
        have : n < 2 ^ n := Nat.lt_two_pow_self
        exact_mod_cast this.le
      exact mul_le_mul_of_nonneg_left hn_le_2n (by positivity)
    have h3 : (2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4 * (n : ℝ) ^ 3 ≤ U := by
      dsimp only [U]
      have hpow : (2 ^ n : ℝ) * (n : ℝ) * (n : ℝ) ^ 3 ≤ (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right h2n_le (by positivity)
      have hstep1 : (2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4 * (n : ℝ) ^ 3 =
          ((2 ^ n : ℝ) * (n : ℝ) * (n : ℝ) ^ 3) * L * (1 / ε ^ 4) := by ring
      have hstep2 : (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L / ε ^ 5 =
          ((2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3) * L * (1 / ε ^ 5) := by ring
      rw [hstep1, hstep2]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right hpow hL_pos.le) hinv4_le5 (by positivity) (by positivity)
    have hrew : (30000 * ((2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4)) * (30 * (n : ℝ) ^ 3) =
        900000 * ((2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4 * (n : ℝ) ^ 3) := by ring
    linarith
  have hterm2 : (R : ℝ) * ((2 ^ n : ℝ) + 1) ≤ 104 * U := by
    have h1 : (R : ℝ) * ((2 ^ n : ℝ) + 1) ≤ (52 * L) * (2 * (2 ^ n : ℝ)) :=
      mul_le_mul hR_le (by linarith) (by positivity) (by positivity)
    have h2 : (2 ^ n : ℝ) * L ≤ U := by
      dsimp only [U]
      have h2n_le : (2 ^ n : ℝ) ≤ (2 ^ (2 * n) : ℝ) := by rw [h2n_sq]; nlinarith
      have h3 : (2 ^ n : ℝ) * 1 * L * 1 ≤ (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L * (1 / ε ^ 5) := by
        have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_r
        have h1e5 : (1 : ℝ) ≤ 1 / ε ^ 5 := by rw [le_div_iff₀ (by positivity)]; linarith
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul h2n_le hn3 (by norm_num) (by positivity))
            hL_pos.le) h1e5 (by norm_num) (by positivity)
      rw [mul_one_div] at h3
      linarith
    have hrew : (52 * L) * (2 * (2 ^ n : ℝ)) = 104 * ((2 ^ n : ℝ) * L) := by ring
    linarith
  have hterm3 : (M : ℝ) * ((n : ℝ) + 1) ≤ 60000 * U := by
    have h1 : (M : ℝ) * ((n : ℝ) + 1) ≤
        (30000 * ((2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4)) * (2 * (n : ℝ)) :=
      mul_le_mul hM_le (by linarith) (by positivity) (by positivity)
    have h2 : (2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4 * (n : ℝ) ≤ U := by
      dsimp only [U]
      have h2n_le : (2 ^ n : ℝ) ≤ (2 ^ (2 * n) : ℝ) := by rw [h2n_sq]; nlinarith
      have hn2_le : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
      have hs1 : (2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4 * (n : ℝ) =
          ((2 ^ n : ℝ) * ((n : ℝ) * (n : ℝ))) * L * (1 / ε ^ 4) := by ring
      have hs2 : (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L / ε ^ 5 =
          ((2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3) * L * (1 / ε ^ 5) := by ring
      rw [hs1, hs2]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul h2n_le hn2_le (by positivity) (by positivity)) hL_pos.le)
        hinv4_le5 (by positivity) (by positivity)
    have hrew : (30000 * ((2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4)) * (2 * (n : ℝ)) =
        60000 * ((2 ^ n : ℝ) * (n : ℝ) * L / ε ^ 4 * (n : ℝ)) := by ring
    linarith
  have hterm4 : (R : ℝ) * ((T : ℝ) + 1) *
      (((2 ^ n : ℝ) + 1) * (6 * (n : ℝ) ^ 2 + 20 * (n : ℝ) + 4) * (2 ^ n : ℝ) + (2 ^ n : ℝ)) ≤
      20000 * U := by
    have hmat : ((2 ^ n : ℝ) + 1) * (6 * (n : ℝ) ^ 2 + 20 * (n : ℝ) + 4) * (2 ^ n : ℝ) +
        (2 ^ n : ℝ) ≤ 61 * (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 2 := by
      have hpoly : 6 * (n : ℝ) ^ 2 + 20 * (n : ℝ) + 4 ≤ 30 * (n : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (n : ℝ)]
      have hmul1 : ((2 ^ n : ℝ) + 1) * (6 * (n : ℝ) ^ 2 + 20 * (n : ℝ) + 4) ≤
          (2 * (2 ^ n : ℝ)) * (30 * (n : ℝ) ^ 2) :=
        mul_le_mul (by linarith) hpoly (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 (show (0 : ℝ) ≤ (2 ^ n : ℝ) by positivity)
      have h2n_le : (2 ^ n : ℝ) ≤ (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 2 := by
        rw [h2n_sq]; nlinarith [sq_nonneg (n : ℝ)]
      rw [h2n_sq] at h2n_le ⊢
      linarith
    have hRT : (R : ℝ) * ((T : ℝ) + 1) ≤ 312 * (n : ℝ) * L / ε := by
      have h := mul_le_mul hR_le hT_le (by positivity) (by positivity)
      have hrew : (52 * L) * (6 * (n : ℝ) / ε) = 312 * (n : ℝ) * L / ε := by ring
      linarith
    have hprod := mul_le_mul hRT hmat (by positivity) (by positivity)
    have hcomb : (312 * (n : ℝ) * L / ε) * (61 * (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 2) ≤ 20000 * U := by
      dsimp only [U]
      have hs1 : (312 * (n : ℝ) * L / ε) * (61 * (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 2) =
          19032 * ((2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L) * (1 / ε) := by ring
      have hs2 : 20000 * ((2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L / ε ^ 5) =
          20000 * ((2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L) * (1 / ε ^ 5) := by ring
      rw [hs1, hs2]
      have h1 := mul_le_mul_of_nonneg_left hinv1_le5
        (show (0 : ℝ) ≤ 19032 * ((2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L) by positivity)
      have hnn2 : 0 ≤ ((2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * L) * (1 / ε ^ 5) := by positivity
      linarith
    exact hprod.trans hcomb
  have hcast :
      ((M * stepCost + (R * (2 ^ n + 1) + tomographyPostProcessOps n M R T) + 1 : ℕ) : ℝ) =
      (M : ℝ) * (stepCost : ℝ) + (R : ℝ) * ((2 ^ n : ℝ) + 1) +
        (M : ℝ) * ((n : ℝ) + 1) +
        (R : ℝ) * ((T : ℝ) + 1) *
          (((2 ^ n : ℝ) + 1) * (6 * (n : ℝ) ^ 2 + 20 * (n : ℝ) + 4) * (2 ^ n : ℝ) +
            (2 ^ n : ℝ)) + 1 := by
    rw [tomographyPostProcessOps_eq]
    push_cast; ring
  rw [hcast]
  linarith

/-- Explicit runtime bound `O(2^{2n} n^3 log(1/δ) / ε^5)` for `tomographyAlgo`. -/
theorem timeCost_tomographyAlgo_le {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ((tomographyAlgo n ε δ).timeCost : ℝ) ≤
      20000000 * ((2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * Real.log (1 / δ) / ε ^ 5) := by
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2_le_inv : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlog2_le_log : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h2_le_inv
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by linarith [Real.log_two_gt_d9]
  have hlog2d_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog2d : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    have h1 : (2 / δ : ℝ) = 2 * (1 / δ) := by ring
    rw [h1, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have htc_le : (tomographyAlgo n ε δ).timeCost ≤
      tomographySamples n ε δ * (mubMeasureStep n).timeCost +
        (tomographyRestarts δ * (2 ^ n + 1) +
          tomographyPostProcessOps n (tomographySamples n ε δ) (tomographyRestarts δ)
            (tomographyIterSteps n ε)) + 1 := by
    unfold tomographyAlgo
    split_ifs
    · simp
    · refine (SingleCopyAlgo.timeCost_bind_le _ _
        (T := tomographyRestarts δ * (2 ^ n + 1) +
          tomographyPostProcessOps n (tomographySamples n ε δ) (tomographyRestarts δ)
            (tomographyIterSteps n ε)) fun _ ↦ ?_).trans ?_
      · exact (SingleCopyAlgo.timeCost_bind_le _ _
          (T := tomographyPostProcessOps n (tomographySamples n ε δ) (tomographyRestarts δ)
            (tomographyIterSteps n ε)) fun _ ↦ by
              simp only [SingleCopyAlgo.timeCost_done]; exact le_rfl).trans
            (Nat.add_le_add_right (timeCost_sampleRademacherAlgo_le n (tomographyRestarts δ)) _)
      · have hrep :=
          SingleCopyAlgo.timeCost_replicate_le (tomographySamples n ε δ) (mubMeasureStep n)
        exact Nat.le_succ_of_le (Nat.add_le_add_right hrep _)
  have hR_le : (tomographyRestarts δ : ℝ) ≤ 52 * Real.log (1 / δ) := by
    dsimp only [tomographyRestarts]
    push_cast
    have hceil := Nat.ceil_lt_add_one (a := 24 * Real.log (2 / δ)) (by positivity)
    linarith
  have hT_le : (tomographyIterSteps n ε : ℝ) + 1 ≤ 6 * (n : ℝ) / ε := by
    dsimp only [tomographyIterSteps]
    push_cast
    have hceil := Nat.ceil_lt_add_one (a := 1 / ε) (by positivity)
    have h1e : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hn_div : (n : ℝ) ≤ (n : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
    have h1e_n : 1 / ε ≤ (n : ℝ) / ε := div_le_div_of_nonneg_right hn_r hε0.le
    have h4_le : (4 : ℝ) ≤ 4 * ((n : ℝ) / ε) := by nlinarith
    have h6 : 6 * (n : ℝ) / ε = 6 * ((n : ℝ) / ε) := by ring
    linarith
  have hstep_le : ((mubMeasureStep n).timeCost : ℝ) ≤ 30 * (n : ℝ) ^ 3 := by
    have h := timeCost_mubMeasureStep_le n
    have h' : ((mubMeasureStep n).timeCost : ℝ) ≤
        14 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 11 * (n : ℝ) + 2 := by exact_mod_cast h
    nlinarith [sq_nonneg (n : ℝ)]
  exact (Nat.cast_le.mpr htc_le).trans
    (tomography_timeCost_arith hn hε0 hε1 hlog_ge
      (tomographySamples_le_bound hn hε0 hε1 hδ0 hδ1) hR_le hT_le hstep_le)

/-- **Lemma 9** (`\label{lem:tomography}`, `main.tex:638-640`, fast state tomography):
There exists a single-copy Clifford-measurement quantum algorithm (`tomographyAlgo`) that for any
unknown `n`-qubit pure state `|ψ⟩` (`n ≥ 1`), precision `0 < ε ≤ 1`, and failure probability
`0 < δ ≤ 1/2`, uses $O(2^n n \log(1/\delta)\epsilon^{-4})$ copies of `|ψ⟩`, runs in time
$O(2^{2n} n^3 \log(1/\delta)\epsilon^{-5})$, and outputs a classical representation of a unit
state `|ψ̃⟩` satisfying $D(|\psi\rangle, |\tilde{\psi}\rangle) \le \epsilon$ with probability at
least `1 - δ`. -/
theorem lemma_tomography {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    ((tomographyAlgo n ε δ).sampleCount : ℝ) ≤
      30000 * ((2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / δ) / ε ^ 4) ∧
    ((tomographyAlgo n ε δ).timeCost : ℝ) ≤
      20000000 * ((2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * Real.log (1 / δ) / ε ^ 5) ∧
    ((tomographyAlgo n ε δ).run ψ hψ).toOuterMeasure
      {φ : QubitHilbert (Fin n) |
        ‖φ‖ ≠ 1 ∨ ε < Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState φ)} ≤
      ENNReal.ofReal δ :=
  ⟨sampleCount_tomographyAlgo_le hn hε0 hε1 hδ0 hδ1,
   timeCost_tomographyAlgo_le hn hε0 hε1 hδ0 hδ1,
   tomographyAlgo_correct hε0 hδ0 hψ⟩

end

end Papers.arxiv_2308_07014
