module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Ablayev, Marat Ablayev, Nailya
   Salikhova, "Hybrid classical-quantum text search based on hashing", arXiv:2311.01213,
   https://arxiv.org/abs/2311.01213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_01213/README.md.
-/

public import Papers.arxiv_2311_01213.PrimeHashing
public import Papers.arxiv_2311_01213.QuantumSearch

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.TotalProbability
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hybrid Classical-Quantum Text Search Algorithms A and A2 (Theorems 1 and 2)

This module formalizes the two hybrid classical-quantum text search algorithms and both headline
theorems from Farid Ablayev, Marat Ablayev, and Nailya Salikhova,
*Hybrid classical-quantum text search based on hashing* (`arXiv:2311.01213`, Sections 3.2, 3.3,
4, and 5):

* **Algorithm `𝒜2`** (Section 5, `main.tex:579-635`): samples a hash function `f ~ seed` from a
  strongly `(n, ε)`-universal family of `(m, l)`-functions, forms the hashed vocabulary
  `V_f = {f(w₀), …, f(w_{n-1})}`, and runs auxiliary quantum procedure `𝒜1` on `|string, f⟩` and
  `f(w)`.
* **Equation `(\ref{error_A})`** (`main.tex:474-477`):
  `Er ≤ Pr_bad + (1 - Pr_bad) * (1 / n) ≤ Pr_bad + 1 / n`.
* **Theorem 2** (`\label{th_a2+}`, `main.tex:638-645`): space complexity `S^{𝒜2} = O(log n + l)`,
  query complexity `Q^{𝒜2} = O(√n)`, and error probability `Er^{𝒜2}(V, w) ≤ ε + 1 / n`.
* **Algorithm `𝒜`** (Section 3.2, `main.tex:318-366`): specialization of `𝒜2` to the Freivalds
  prime-remainder hash family `ℱ = {f₁, …, f_d}` with `d = cnm`.
* **Theorem 1** (`\label{th_a2}`, `main.tex:372-380`): for any `c ≥ 3` and `d = cnm`,
  `S^{𝒜}(n, m) = O(log n + log m)`, `Q^{𝒜}(n, m) = O(√n)`, and `Er^{𝒜}(V, w) ≤ 1/c + 1/n`.
* Concrete non-vacuity witness for `theorem_a_text` on a binary string (`N = 6, m = 3, n = 4`),
  plus a concrete counterexample showing why the literal exact-`n`-subset reading of Definition 1
  (`main.tex:546`) fails Theorem 2 when `n ≥ 2^m`.

## Main definitions

* `Papers.arxiv_2311_01213.algA2Dist`, `Papers.arxiv_2311_01213.algA2ErrorProb`: output
  distribution and error probability of algorithm `𝒜2`.
* `Papers.arxiv_2311_01213.spaceA2`, `Papers.arxiv_2311_01213.queryA2`: qubit count and
  oracle query count of algorithm `𝒜2`.
* `Papers.arxiv_2311_01213.algADist`, `Papers.arxiv_2311_01213.algAErrorProb`,
  `Papers.arxiv_2311_01213.spaceA`, `Papers.arxiv_2311_01213.queryA`: output distribution,
  error probability, qubit count, and oracle query count of algorithm `𝒜`.

## Main results

* `Papers.arxiv_2311_01213.algA2ErrorProb_le_badProb_add`: error decomposition
  `Er ≤ Pr_bad + (1 - Pr_bad) / n ≤ Pr_bad + 1 / n` (`main.tex:474-477`).
* `Papers.arxiv_2311_01213.theorem_a2_plus`, `Papers.arxiv_2311_01213.theorem_a2_plus_text`:
  Theorem 2.
* `Papers.arxiv_2311_01213.theorem_a`, `Papers.arxiv_2311_01213.theorem_a_text`:
  Theorem 1.
* `Papers.arxiv_2311_01213.nonvacuity_theorem_a_text`: unconditional intended-domain witness.
* `Papers.arxiv_2311_01213.exact_card_strongly_universal_counterexample`: counterexample to the
  exact-`n`-subset reading of Definition 1 (`main.tex:546`) when `n ≥ 2^m`.
-/

public section

namespace Papers.arxiv_2311_01213

open Finset Real
open scoped ENNReal

/-! ### Algorithm `𝒜2` and error decomposition (`main.tex:474-477, 579-635`) -/

/-- Output distribution (`PMF (Fin n)`) of hybrid classical-quantum algorithm `𝒜2`
(`main.tex:579-635`): sample `i ~ seed`, hash `V` and `w` via `hash i`, and run procedure `𝒜1`. -/
noncomputable def algA2Dist {ι : Type*} {n m l : ℕ} (seed : PMF ι)
    (hash : ι → Cslib.BitString m → Cslib.BitString l)
    (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m) (hn : 0 < n) : PMF (Fin n) :=
  seed.bind fun i => procA1Dist (fun k => hash i (V k)) (hash i w) hn

/-- Error probability `Er^{𝒜2}(V, w)` (`main.tex:200, 643`): the probability that algorithm `𝒜2`
outputs an index `k` with `V k ≠ w`. -/
noncomputable def algA2ErrorProb {ι : Type*} {n m l : ℕ} (seed : PMF ι)
    (hash : ι → Cslib.BitString m → Cslib.BitString l)
    (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m) (hn : 0 < n) : ℝ :=
  ((algA2Dist seed hash V w hn).toOuterMeasure {k | V k ≠ w}).toReal

/-- Qubit count (space complexity) `S^{𝒜2}(n, l) = ⌈log₂ n⌉ + l + 1` of algorithm `𝒜2`
(`main.tex:186-190, 641`). When `n = 2^q`, this equals `q + l + 1`, matching
`vocabStateEquivQubits`. -/
def spaceA2 (n l : ℕ) : ℕ :=
  Nat.clog 2 n + l + 1

/-- Query complexity `Q^{𝒜2}(n) = groverSteps n` of algorithm `𝒜2` (`main.tex:192-196, 642`). -/
noncomputable def queryA2 (n : ℕ) : ℕ :=
  groverSteps n

/-- Exact qubit count when `n = 2^q`: `spaceA2 (2^q) l = q + l + 1`. -/
theorem spaceA2_two_pow (q l : ℕ) : spaceA2 (2 ^ q) l = q + l + 1 := by
  simp [spaceA2, Nat.clog_pow 2 q (by decide : 1 < 2)]

/-- Explicit space bound `S^{𝒜2}(n, l) ≤ (1 / log 2 + 2) * (log n + l)` for all `n ≥ 2, l ≥ 1`. -/
theorem spaceA2_le {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l) :
    (spaceA2 n l : ℝ) ≤ (1 / Real.log 2 + 2) * (Real.log n + l) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hclog : (Nat.clog 2 n : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
    rw [← primeBitLen_eq_clog]
    exact primeBitLen_le_log_div_add_one (by omega)
  have hspace : (spaceA2 n l : ℝ) = (Nat.clog 2 n : ℝ) + l + 1 := by
    simp [spaceA2]
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hdiv_nonneg : (0 : ℝ) ≤ (1 / Real.log 2) * l := by positivity
  have h4 : Real.log n / Real.log 2 = (1 / Real.log 2) * Real.log n := by ring
  have hexp : (1 / Real.log 2 + 2) * (Real.log n + l) =
      (1 / Real.log 2) * Real.log n + (1 / Real.log 2) * l + 2 * Real.log n + 2 * l := by ring
  linarith

/-- **Equation `(\ref{error_A})`** (`main.tex:474-477`): for any hash family `(seed, hash)` and
any vocabulary `V` of size `n ≥ 2` in which `w` occurs uniquely,
`Er^{𝒜2}(V, w) ≤ Pr_bad + (1 - Pr_bad) / n ≤ Pr_bad + 1 / n`. -/
theorem algA2ErrorProb_le_badProb_add {ι : Type*} {n m l : ℕ} (hn : 2 ≤ n)
    (seed : PMF ι) (hash : ι → Cslib.BitString m → Cslib.BitString l)
    (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m) (huniq : OccursUniquely V w) :
    let pBad : ℝ := (seed.toOuterMeasure (badKeySet hash V w)).toReal
    algA2ErrorProb seed hash V w (by omega) ≤ pBad + (1 - pBad) * (n : ℝ)⁻¹ ∧
      pBad + (1 - pBad) * (n : ℝ)⁻¹ ≤ pBad + (n : ℝ)⁻¹ := by
  intro pBad
  have htot := Cslib.Probability.PMF.toOuterMeasure_bind_toReal_le_mul_add_mul
    seed (fun i => procA1Dist (fun k => hash i (V k)) (hash i w) (by omega))
    (badKeySet hash V w) {k : Fin n | V k ≠ w} (a₁ := 1) (a₂ := (n : ℝ)⁻¹)
    (by norm_num) (by positivity)
    (fun i _ _ => by
      have hle := Cslib.Probability.PMF.toOuterMeasure_le_one
        (procA1Dist (fun k => hash i (V k)) (hash i w) (by omega)) {k : Fin n | V k ≠ w}
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle))
    (fun i _ hgood => by
      have huniq_i : OccursUniquely (fun k => hash i (V k)) (hash i w) := by
        refine occursUniquely_of_unique (uniqueIndex huniq) ?_ ?_
        · simp [vocab_uniqueIndex huniq]
        · intro k hk
          by_contra hne
          have hVw : V k ≠ w := fun h => hne ((eq_uniqueIndex_iff huniq k).mp h)
          exact hgood (mem_badKeySet_iff.mpr ⟨k, hVw, hk⟩)
      have hidx : uniqueIndex huniq_i = uniqueIndex huniq := by
        symm
        exact (eq_uniqueIndex_iff huniq_i (uniqueIndex huniq)).mp
          (by simp [vocab_uniqueIndex huniq])
      have hset : {k : Fin n | V k ≠ w} = {k : Fin n | k ≠ uniqueIndex huniq_i} := by
        ext k
        simp only [Set.mem_ofPred_eq, hidx, ne_eq, eq_uniqueIndex_iff huniq]
      rw [hset, ← procA1ErrorProb_eq]
      exact procA1_error_le hn (fun k => hash i (V k)) (hash i w) huniq_i)
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl seed (badKeySet hash V w)
  have hcomp_eq : (seed.toOuterMeasure (badKeySet hash V w)ᶜ).toReal = 1 - pBad := by
    change (seed.toOuterMeasure (badKeySet hash V w)ᶜ).toReal =
      1 - (seed.toOuterMeasure (badKeySet hash V w)).toReal
    linarith
  have hpBad_nonneg : 0 ≤ pBad := ENNReal.toReal_nonneg
  have hinv_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · change ((algA2Dist seed hash V w (by omega)).toOuterMeasure {k | V k ≠ w}).toReal ≤ _
    rw [algA2Dist]
    rw [hcomp_eq, mul_one] at htot
    exact htot
  · nlinarith

/-! ### Theorem 2 (`\label{th_a2+}`, `main.tex:638-645`) -/

/-- **Theorem 2** (`\label{th_a2+}`, `main.tex:638-645`): for any strongly `(n, ε)`-universal
family of `(m, l)`-functions (`n ≥ 2`, `l ≥ 1`, `0 ≤ ε`), algorithm `𝒜2` solves the unique
substring search problem on any vocabulary `V` of `n` length-`m` words with:
1. Space complexity `S^{𝒜2}(n, l) = O(log n + l)`,
2. Query complexity `Q^{𝒜2}(n) = O(√n)`,
3. Error probability `Er^{𝒜2}(V, w) ≤ ε + 1 / n`. -/
theorem theorem_a2_plus {ι : Type*} {n m l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l)
    (seed : PMF ι) (hash : ι → Cslib.BitString m → Cslib.BitString l) {ε : ℝ} (hε : 0 ≤ ε)
    (hsu : IsStronglyUniversalHash seed hash n (ENNReal.ofReal ε)) :
    (spaceA2 n l : ℝ) ≤ (1 / Real.log 2 + 2) * (Real.log n + l) ∧
      (queryA2 n : ℝ) ≤ Real.pi / 4 * Real.sqrt n ∧
      ∀ (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m), OccursUniquely V w →
        algA2ErrorProb seed hash V w (by omega) ≤ ε + (n : ℝ)⁻¹ := by
  refine ⟨spaceA2_le hn hl, property_pr1_query_bound hn, fun V w huniq => ?_⟩
  have ⟨h1, h2⟩ := algA2ErrorProb_le_badProb_add hn seed hash V w huniq
  have hbad_enn := toOuterMeasure_badKeySet_le hsu V w
  have hbad : (seed.toOuterMeasure (badKeySet hash V w)).toReal ≤ ε :=
    ENNReal.toReal_le_of_le_ofReal hε hbad_enn
  linarith

/-- Text-level specialization of **Theorem 2** for a binary text
`s : BitString N` and pattern `w : BitString m` (`m < N`, `n = N + 1 - m ≥ 2`). -/
theorem theorem_a2_plus_text {ι : Type*} {N m l : ℕ} (hm : m < N) (hl : 1 ≤ l)
    (seed : PMF ι) (hash : ι → Cslib.BitString m → Cslib.BitString l) {ε : ℝ} (hε : 0 ≤ ε)
    (hsu : IsStronglyUniversalHash seed hash (N + 1 - m) (ENNReal.ofReal ε))
    (s : Cslib.BitString N) (w : Cslib.BitString m)
    (huniq : OccursUniquely (vocabOfString s m hm) w) :
    (spaceA2 (N + 1 - m) l : ℝ) ≤ (1 / Real.log 2 + 2) * (Real.log (N + 1 - m : ℕ) + l) ∧
      (queryA2 (N + 1 - m) : ℝ) ≤ Real.pi / 4 * Real.sqrt (N + 1 - m : ℕ) ∧
      algA2ErrorProb seed hash (vocabOfString s m hm) w (by omega) ≤
        ε + ((N + 1 - m : ℕ) : ℝ)⁻¹ := by
  have hn : 2 ≤ N + 1 - m := by omega
  obtain ⟨hS, hQ, hE⟩ := theorem_a2_plus hn hl seed hash hε hsu
  exact ⟨hS, hQ, hE (vocabOfString s m hm) w huniq⟩

/-! ### Algorithm `𝒜` and Theorem 1 (`\label{th_a2}`, `main.tex:318-380`) -/

/-- Output distribution (`PMF (Fin n)`) of hybrid classical-quantum algorithm `𝒜`
(`main.tex:318-366`): algorithm `𝒜2` instantiated with the Freivalds prime-remainder hash family
on the first `d = cnm` primes. -/
noncomputable def algADist (c n m : ℕ) (hd : 0 < c * n * m)
    (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m) (hn : 0 < n) : PMF (Fin n) :=
  algA2Dist (uniformIndex (c * n * m) hd) (freivaldsFamily (c * n * m) m hd) V w hn

/-- Error probability `Er^{𝒜}(V, w)` of algorithm `𝒜` (`main.tex:200, 378`). -/
noncomputable def algAErrorProb (c n m : ℕ) (hd : 0 < c * n * m)
    (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m) (hn : 0 < n) : ℝ :=
  algA2ErrorProb (uniformIndex (c * n * m) hd) (freivaldsFamily (c * n * m) m hd) V w hn

/-- Space complexity (number of qubits) `S^{𝒜}(n, m) = ⌈log₂ n⌉ + freivaldsHashLen (c * n * m) + 1`
of algorithm `𝒜` (`main.tex:186-190, 376, 409-417`). -/
noncomputable def spaceA (c n m : ℕ) : ℕ :=
  spaceA2 n (freivaldsHashLen (c * n * m))

/-- Query complexity `Q^{𝒜}(n) = groverSteps n` of algorithm `𝒜` (`main.tex:192-196, 377`). -/
noncomputable def queryA (n : ℕ) : ℕ :=
  queryA2 n

/-- Uniform space complexity bound for algorithm `𝒜`: for all `c ≥ 3`, `n ≥ 2`, `m ≥ 1`,
`S^{𝒜}(n, m) ≤ 18 * (log c + log n + log m)`. -/
theorem spaceA_le_uniform {c n m : ℕ} (hc : 3 ≤ c) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (spaceA c n m : ℝ) ≤ 18 * (Real.log c + Real.log n + Real.log m) := by
  have hclog : (Nat.clog 2 n : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
    rw [← primeBitLen_eq_clog]
    exact primeBitLen_le_log_div_add_one (by omega)
  have hhash := freivaldsHashLen_le_uniform hc hn hm
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogc_nonneg : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
  have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hdiv_n : Real.log n / Real.log 2 ≤ 2 * Real.log n := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h1_le : (1 : ℝ) ≤ 2 * Real.log n := by linarith
  have hsp : (spaceA c n m : ℝ) = (Nat.clog 2 n : ℝ) + (freivaldsHashLen (c * n * m) : ℝ) + 1 := by
    simp [spaceA, spaceA2]
  linarith

/-- **Theorem 1** (`\label{th_a2}`, `main.tex:372-380`): for an arbitrary integer `c ≥ 3` and
`d = cnm`, algorithm `𝒜` solves the unique substring search problem with:
1. Space complexity `S^{𝒜}(n, m) = O(log n + log m)`,
2. Query complexity `Q^{𝒜}(n, m) = O(√n)`,
3. Error probability `Er^{𝒜}(V, w) ≤ 1 / c + 1 / n`. -/
theorem theorem_a {c : ℕ} (hc : 3 ≤ c) :
    (∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 2 ≤ n → 1 ≤ m →
        (spaceA c n m : ℝ) ≤ C * (Real.log n + Real.log m)) ∧
      (∀ n : ℕ, 2 ≤ n → (queryA n : ℝ) ≤ Real.pi / 4 * Real.sqrt n) ∧
      (∀ {n m : ℕ} (hn : 2 ≤ n), 1 ≤ m → ∀ (V : Fin n → Cslib.BitString m)
        (w : Cslib.BitString m), OccursUniquely V w → ∀ hd : 0 < c * n * m,
          algAErrorProb c n m hd V w (by omega) ≤ (c : ℝ)⁻¹ + (n : ℝ)⁻¹) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc_nonneg : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
  refine ⟨⟨18 * (Real.log c / Real.log 2 + 1), by positivity, fun n m hn hm => ?_⟩,
    fun n hn => property_pr1_query_bound hn, fun {n m} hn hm V w huniq hd => ?_⟩
  · have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
    have hlogc_le : Real.log c ≤ (Real.log c / Real.log 2) * (Real.log n + Real.log m) := by
      calc
        Real.log c = (Real.log c / Real.log 2) * Real.log 2 := by field_simp
        _ ≤ (Real.log c / Real.log 2) * (Real.log n + Real.log m) := by gcongr; linarith
    have hu := spaceA_le_uniform hc hn hm
    linarith
  · have hsu_raw := property_freivalds_hash_universal (by omega : 1 ≤ c) (by omega : 1 ≤ n) hm
    have hofReal : ((c : ℝ≥0∞)⁻¹) = ENNReal.ofReal ((c : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    have hsu : IsStronglyUniversalHash (uniformIndex (c * n * m) hd)
        (freivaldsFamily (c * n * m) m hd) n (ENNReal.ofReal ((c : ℝ)⁻¹)) := by
      simpa only [hofReal] using hsu_raw
    exact (theorem_a2_plus hn (one_le_freivaldsHashLen (c * n * m))
      (uniformIndex (c * n * m) hd) (freivaldsFamily (c * n * m) m hd)
      (by positivity) hsu).2.2 V w huniq

/-- Text-level specialization of **Theorem 1** for a binary text `s : BitString N`
and pattern `w : BitString m` (`1 ≤ m < N`, `n = N + 1 - m ≥ 2`). -/
theorem theorem_a_text {c N m : ℕ} (hc : 3 ≤ c) (hm1 : 1 ≤ m) (hmN : m < N)
    (s : Cslib.BitString N) (w : Cslib.BitString m)
    (huniq : OccursUniquely (vocabOfString s m hmN) w) :
    (spaceA c (N + 1 - m) m : ℝ) ≤
        18 * (Real.log c + Real.log (N + 1 - m : ℕ) + Real.log m) ∧
      (queryA (N + 1 - m) : ℝ) ≤ Real.pi / 4 * Real.sqrt (N + 1 - m : ℕ) ∧
      ∀ hd : 0 < c * (N + 1 - m) * m,
        algAErrorProb c (N + 1 - m) m hd (vocabOfString s m hmN) w (by omega) ≤
          (c : ℝ)⁻¹ + ((N + 1 - m : ℕ) : ℝ)⁻¹ := by
  have hn : 2 ≤ N + 1 - m := by omega
  refine ⟨spaceA_le_uniform hc hn hm1, property_pr1_query_bound hn, fun hd => ?_⟩
  exact (theorem_a hc).2.2 hn hm1 (vocabOfString s m hmN) w huniq hd

/-! ### Non-vacuity witness and Definition 1 counterexample (`main.tex:546`) -/

/-- Unconditional intended-domain joint-hypothesis witness for `theorem_a_text` (and hence
`theorem_a` and `theorem_a2_plus`): on the 6-bit text `000101` (`N = 6`, `m = 3`, `n = 4 = 2^2`,
`c = 3`), the word `000` occurs uniquely at index `0`, and `algAErrorProb ≤ 1/3 + 1/4`. -/
theorem nonvacuity_theorem_a_text :
    ∃ (s : Cslib.BitString 6) (w : Cslib.BitString 3),
      OccursUniquely (vocabOfString s 3 (by decide)) w ∧
        algAErrorProb 3 4 3 (by decide) (vocabOfString s 3 (by decide)) w (by decide) ≤
          (3 : ℝ)⁻¹ + (4 : ℝ)⁻¹ := by
  let s : Cslib.BitString 6 := ![false, false, false, true, false, true]
  let w : Cslib.BitString 3 := ![false, false, false]
  have huniq : OccursUniquely (vocabOfString s 3 (by decide)) w := by
    refine occursUniquely_of_unique (0 : Fin 4) ?_ ?_
    · funext i
      rw [vocabOfString_apply]
      fin_cases i <;> rfl
    · intro k hk
      fin_cases k
      · rfl
      · exfalso
        have h2 := congrFun hk (2 : Fin 3)
        rw [vocabOfString_apply] at h2
        simp [s, w] at h2
      · exfalso
        have h1 := congrFun hk (1 : Fin 3)
        rw [vocabOfString_apply] at h1
        simp [s, w] at h1
      · exfalso
        have h0 := congrFun hk (0 : Fin 3)
        rw [vocabOfString_apply] at h0
        simp [s, w] at h0
  have hbound := (theorem_a_text (c := 3) (N := 6) (m := 3) (by decide) (by decide) (by decide)
    s w huniq).2.2 (by decide)
  exact ⟨s, w, huniq, hbound⟩

/-- Counterexample for the literal exact-`n`-subset reading of Definition 1 (`main.tex:546`) when
`n ≥ 2^m`: on the 5-bit text `00101` (`N = 5`, `m = 2`, `n = 4 = 2^2`), `w = 00` occurs uniquely
at index `0`; the constant hash family vacuously satisfies the exact-`4`-subset condition with
`ε = 0` (since `|{0, 1}² \ {w}| = 3 < 4`), yet `Er^{𝒜2}(V, w) = 3/4 > 0 + 1/4`. -/
theorem exact_card_strongly_universal_counterexample :
    ∃ (s : Cslib.BitString 5) (w : Cslib.BitString 2)
      (constHash : Fin 1 → Cslib.BitString 2 → Cslib.BitString 1),
      OccursUniquely (vocabOfString s 2 (by decide)) w ∧
        (∀ S : Finset (Cslib.BitString 2), S.card = 4 → w ∉ S →
          (uniformIndex 1 (by decide)).toOuterMeasure
            {i | ∃ v ∈ S, constHash i v = constHash i w} ≤ 0) ∧
        algA2ErrorProb (uniformIndex 1 (by decide)) constHash
          (vocabOfString s 2 (by decide)) w (by decide) = 3 / 4 := by
  let s : Cslib.BitString 5 := ![false, false, true, false, true]
  let w : Cslib.BitString 2 := ![false, false]
  let constHash : Fin 1 → Cslib.BitString 2 → Cslib.BitString 1 := fun _ _ _ => false
  have hV0 : vocabOfString s 2 (by decide) 0 = w := by
    funext i
    rw [vocabOfString_apply]
    fin_cases i <;> rfl
  have huniq : OccursUniquely (vocabOfString s 2 (by decide)) w := by
    refine occursUniquely_of_unique (0 : Fin 4) hV0 ?_
    intro k hk
    fin_cases k
    · rfl
    · exfalso
      have h1 := congrFun hk (1 : Fin 2)
      rw [vocabOfString_apply] at h1
      simp [s, w] at h1
    · exfalso
      have h0 := congrFun hk (0 : Fin 2)
      rw [vocabOfString_apply] at h0
      simp [s, w] at h0
    · exfalso
      have h1 := congrFun hk (1 : Fin 2)
      rw [vocabOfString_apply] at h1
      simp [s, w] at h1
  refine ⟨s, w, constHash, huniq, ?_, ?_⟩
  · intro S hcard hwS
    have hsub : S ⊆ Finset.univ.erase w := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hwS (h ▸ hx), Finset.mem_univ x⟩
    have hle : S.card ≤ (Finset.univ.erase w).card := Finset.card_le_card hsub
    have hcard_er : (Finset.univ.erase w).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Cslib.BitString.card]
      norm_num
    omega
  · have hbind : algA2Dist (uniformIndex 1 (by decide)) constHash
        (vocabOfString s 2 (by decide)) w (by decide) =
        procA1Dist (fun k => constHash 0 (vocabOfString s 2 (by decide) k)) (constHash 0 w)
          (by decide) := by
      ext k
      rw [algA2Dist, PMF.bind_apply, tsum_fintype, Fin.sum_univ_one, uniformIndex_apply]
      simp
    have hset : {k : Fin 4 | vocabOfString s 2 (by decide) k ≠ w} = {k : Fin 4 | k ≠ 0} := by
      ext k
      have hidx : uniqueIndex huniq = 0 := ((eq_uniqueIndex_iff huniq 0).mp hV0).symm
      simp only [Set.mem_ofPred_eq, ne_eq, eq_uniqueIndex_iff huniq, hidx]
    rw [algA2ErrorProb, hbind, hset]
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (procA1Dist (fun k => constHash 0 (vocabOfString s 2 (by decide) k))
        (constHash 0 w) (by decide)) {k : Fin 4 | k ≠ 0}
    have hcset : ({k : Fin 4 | k ≠ 0}ᶜ : Set (Fin 4)) = {0} := by
      ext k
      simp
    rw [hcset, PMF.toOuterMeasure_apply_singleton, procA1Dist_apply,
      ENNReal.toReal_ofReal (vocabMeasureProb_nonneg _ _)] at hcompl
    have hp0 : vocabMeasureProb
        (groverIter (fun k => constHash 0 (vocabOfString s 2 (by decide) k))
          (constHash 0 w) (groverSteps 4)) 0 = 1 / 4 := by
      rw [groverIter_eq_embedVocab_run, vocabMeasureProb_embedVocab, Cslib.Quantum.regProb_eq_sum]
      have hconst : (fun k : Fin 4 =>
          decide (constHash 0 (vocabOfString s 2 (by decide) k) = constHash 0 w)) =
          fun _ => true := by
        funext k
        simp [constHash]
      rw [hconst]
      have hwt : Cslib.BitString.weight (fun _ : Fin 4 => true) = 4 := by
        simp [Cslib.BitString.weight]
      rw [groverSteps_four]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, sum_singleton]
      rw [Cslib.Quantum.run_grover_of_weight (by decide : 0 < 4),
        Cslib.Quantum.run_grover_of_weight (by decide : 0 < 4)]
      simp only [Cslib.Quantum.groverControl_mk, Bool.false_eq_true, ite_false, ite_true,
        norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, hwt,
        Cslib.Quantum.searchAngle_self (by decide : 0 < 4)]
      have h3 : (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
      rw [h3, Real.sin_add_pi, Real.sin_pi_div_two]
      have hsq4 : Real.sqrt (4 : ℕ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4]
      norm_num
    linarith

end Papers.arxiv_2311_01213
