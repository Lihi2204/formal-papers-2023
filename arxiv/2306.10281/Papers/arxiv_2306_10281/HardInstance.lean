module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.KWiseChernoff
public import PaperLib.Probability.Independence.KWiseHash
public import Papers.arxiv_2306_10281.SemiObliviousDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hard Formula Distribution and Concentration Properties

This module formalizes Section 3.2 of *Approximate Model Counting: Is SAT Oracle More Powerful than
NP Oracle?* (`arXiv:2306.10281v1`) under standard Lean axioms:

- the level support `levelRange`, hash degree `hashDegree`, seed space `HashSeed`, uniform hash
  distribution `uniformHashPMF`, hard formula family `hardFormula`, and hard input distribution
  `hardDist` (including order reversal `hardDist_eq_bind_seed` and expected counts);
- Lemma 3.3: `prob_sol_hardFormula_approx_ge`;
- the counterexample to the literal exponent `n ^ ((log n) ^ 4)` in Lemma 3.4:
  `conc_ine_exponent_four_counterexample` (the repaired tracewise
  concentration bounds `prob_satisfiesTraceConc_ge` and `prob_satisfiesTraceConc_ge_log_cube`
  are formalized in `HardInstanceConc.lean`).

## Source correspondence

Formalizes Section 3.2 (`mainfile.tex`, lines 515--609) of Diptarka Chakraborty, Sourav
Chakraborty, Gunjan Kumar, and Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle More
Powerful than NP Oracle?* (`arXiv:2306.10281v1`):

- Section 3.2 (`mainfile.tex:519-527, 536, 562-567`): `levelRange`, `hashDegree`, `HashSeed`,
  `uniformHashPMF`, `hardFormula`, `hardDist`, `hardDist_eq_bind_seed`,
  `integral_card_sol_hardFormula`, `integral_card_inter_sol_hardFormula`.
- Lemma `\label{lem:supportofi}` (`mainfile.tex:538-551`): `prob_sol_hardFormula_approx_ge`.
- Lemma `\label{lem:conc-ine}` (`mainfile.tex:573-609`): `conc_ine_exponent_four_counterexample`
  (with repaired bounds in `HardInstanceConc.lean`).

## Formalization Notes

In `mainfile.tex` (`\label{lem:conc-ine}`, lines 573--586), Lemma
3.4 states failure probability bound $2^{O(q^2)} / n^{(\log n)^4}$ with denominator exponent
$(\log n)^4$. At $\mathsf{N}_\ell(U_0) = (\log n)^5$, the Schmidt--Siegel--Srinivasan Chernoff
bound gives $\exp(-\mathsf{N}_\ell(U_0)/12) = n^{-(\log n)^4 / 12} \gg n^{-(\log n)^4}$, and
indeed a $1$-query counterexample violates `SatisfiesTraceConc` with probability exceeding
$C / n^{(\log n)^4}$ for every $C > 0$ (`conc_ine_exponent_four_counterexample`). The repaired bound
holds with denominator $n^{(\log n)^4 / 30}$ and hence $n^{(\log n)^3}$ (see `HardInstanceConc`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2306_10281

/-! ### 1. Hard-Instance Definitions and Expectations -/

section HardInstanceDefs

/-- Level range $\{\lfloor n^{1/4}\rfloor, \dots, \lceil n^{3/4}\rceil\}$ (`mainfile.tex:521`). -/
def levelRange (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊

/-- Definitional unfolding of `levelRange`. -/
lemma levelRange_def (n : ℕ) :
    levelRange n = Finset.Icc ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ := by rfl

/-- For `n ≥ 1`, `levelRange n` is nonempty. -/
lemma levelRange_nonempty {n : ℕ} (hn : 1 ≤ n) : (levelRange n).Nonempty := by
  rw [levelRange_def, Finset.nonempty_Icc, ← Nat.cast_le (α := ℝ)]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Nat.floor_le (by positivity)).trans
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans (Nat.le_ceil _))

/-- Every `ℓ ∈ levelRange n` satisfies `ℓ ≤ n` when `4 ≤ n`. -/
lemma le_of_mem_levelRange {n ℓ : ℕ} (hn : 4 ≤ n) (hℓ : ℓ ∈ levelRange n) : ℓ ≤ n := by
  rw [levelRange_def, Finset.mem_Icc] at hℓ
  refine hℓ.2.trans (Nat.ceil_le.mpr ?_)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans_eq (Real.rpow_one _)

/-- When `16 ≤ n`, every `ℓ ∈ levelRange n` satisfies `4 * ℓ ≤ 3 * n`. -/
lemma four_mul_le_three_mul_of_mem_levelRange {n ℓ : ℕ} (hn : 16 ≤ n) (hℓ : ℓ ∈ levelRange n) :
    4 * ℓ ≤ 3 * n := by
  rw [levelRange_def, Finset.mem_Icc] at hℓ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h2 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    exact h2 ▸ Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hmul : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hceil : ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ ≤ n / 2 + 1 := Nat.ceil_le.mpr (by
    have hdivR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    push_cast; nlinarith)
  omega

/-- Upper bound `(levelRange n).card ≤ n` for `4 ≤ n`. -/
lemma card_levelRange_le {n : ℕ} (hn : 4 ≤ n) : (levelRange n).card ≤ n := by
  have hsub : levelRange n ⊆ Finset.Icc 1 n := fun ℓ hℓ ↦ by
    rw [Finset.mem_Icc]
    refine ⟨?_, le_of_mem_levelRange hn hℓ⟩
    rw [levelRange_def, Finset.mem_Icc] at hℓ
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact (Nat.le_floor (by simpa using Real.one_le_rpow hn1 (by norm_num))).trans hℓ.1
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Lower bound `(n : ℝ) ^ (3 / 4 : ℝ) / 2 ≤ ((levelRange n).card : ℝ)` for `16 ≤ n`. -/
lemma card_levelRange_ge {n : ℕ} (hn : 16 ≤ n) :
    (n : ℝ) ^ (3 / 4 : ℝ) / 2 ≤ ((levelRange n).card : ℝ) := by
  rw [levelRange_def, Nat.card_Icc]
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle_fl_ce : ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Nat.le_ceil _))
  have hcast : ((⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ + 1 - ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) =
      (⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ : ℝ) - (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) + 1 := by
    rw [show ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ + 1 - ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ =
      ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ - ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + 1 by omega]
    push_cast [hle_fl_ce]; ring
  rw [hcast]
  have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h4 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hle : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    linarith
  have hmul : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hfl : (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hce : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  nlinarith [Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ)]

/-- Hash independence degree `k = ⌊(log n)^9⌋₊` (`mainfile.tex:519`). -/
def hashDegree (n : ℕ) : ℕ :=
  ⌊(Real.log (n : ℝ)) ^ (9 : ℕ)⌋₊

/-- Definitional unfolding of `hashDegree`. -/
lemma hashDegree_def (n : ℕ) : hashDegree n = ⌊(Real.log (n : ℝ)) ^ (9 : ℕ)⌋₊ := by rfl

/-- Seed type for `boolKWiseHash n _ (hashDegree n)`. -/
@[ext]
structure HashSeed (n : ℕ) : Type where
  /-- Polynomial coefficient vector over `GaloisField 2 n`. -/
  coeffs : Fin (hashDegree n) → GaloisField 2 n

/-- Canonical equivalence between `HashSeed n` and `Fin (hashDegree n) → GaloisField 2 n`. -/
def hashSeedEquiv (n : ℕ) : HashSeed n ≃ (Fin (hashDegree n) → GaloisField 2 n) where
  toFun c := c.coeffs
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration instance for `HashSeed n`. -/
noncomputable instance instFintypeHashSeed (n : ℕ) : Fintype (HashSeed n) :=
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  Fintype.ofEquiv (Fin (hashDegree n) → GaloisField 2 n) (hashSeedEquiv n).symm

/-- Nonemptiness of `HashSeed n`. -/
instance instNonemptyHashSeed (n : ℕ) : Nonempty (HashSeed n) :=
  ⟨⟨fun _ ↦ 0⟩⟩

/-- Discrete measurable space on `HashSeed n`. -/
instance instMeasurableSpaceHashSeed (n : ℕ) : MeasurableSpace (HashSeed n) := ⊤

/-- Discrete measurable space witness for `HashSeed n`. -/
instance instDiscreteMeasurableSpaceHashSeed (n : ℕ) : DiscreteMeasurableSpace (HashSeed n) :=
  ⟨fun _ ↦ trivial⟩

/-- Uniform `PMF` over `HashSeed n`. -/
def uniformHashPMF (n : ℕ) (_hn : 1 ≤ n) : PMF (HashSeed n) :=
  PMF.uniformFintype (HashSeed n)

/-- Definitional unfolding of `uniformHashPMF`. -/
lemma uniformHashPMF_def (n : ℕ) (hn : 1 ≤ n) :
    uniformHashPMF n hn = PMF.uniformFintype (HashSeed n) := by rfl

instance instIsProbabilityMeasureUniformHashPMF (n : ℕ) (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformHashPMF n hn).toMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Hard formula $\varphi_\ell = h_\ell^{-1}(F^\ell)$ realized canonically via `formulaOfSet`. -/
def hardFormula (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (c : HashSeed n) :
    BooleanCircuit.Formula (Fin n) :=
  formulaOfSet (Finset.univ.filter fun x ↦
    boolKWiseHash n ℓ (hashDegree n) hn hℓ c.coeffs x = fun _ ↦ false)

/-- Definitional unfolding of `hardFormula`. -/
lemma hardFormula_def (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (c : HashSeed n) :
    hardFormula n ℓ hn hℓ c =
      formulaOfSet (Finset.univ.filter fun x ↦
        boolKWiseHash n ℓ (hashDegree n) hn hℓ c.coeffs x = fun _ ↦ false) := by rfl

/-- Solution set of `hardFormula`. -/
@[simp]
lemma sol_hardFormula (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (c : HashSeed n) :
    sol (hardFormula n ℓ hn hℓ c) =
      Finset.univ.filter fun x ↦
        boolKWiseHash n ℓ (hashDegree n) hn hℓ c.coeffs x = fun _ ↦ false := by
  rw [hardFormula_def, sol_formulaOfSet]

/-- Hard formula distribution `Γ` (`mainfile.tex:520-527`): pick `ℓ ∈ levelRange n` uniformly,
then draw `c : HashSeed n` uniformly and output `hardFormula n ℓ ... c`. -/
def hardDist (n : ℕ) (hn : 16 ≤ n) : PMF (BooleanCircuit.Formula (Fin n)) :=
  (uniformFinsetPMF (levelRange n) (levelRange_nonempty (by omega))).bind fun ℓ ↦
    if hℓ : ℓ ∈ levelRange n then
      (uniformHashPMF n (by omega)).map fun c ↦
        hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c
    else PMF.pure .bot

/-- Definitional unfolding of `hardDist`. -/
lemma hardDist_def (n : ℕ) (hn : 16 ≤ n) :
    hardDist n hn =
      (uniformFinsetPMF (levelRange n) (levelRange_nonempty (by omega))).bind fun ℓ ↦
        if hℓ : ℓ ∈ levelRange n then
          (uniformHashPMF n (by omega)).map fun c ↦
            hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c
        else PMF.pure .bot := by rfl

/-- `hardDist n hn` is equivalently obtained by sampling `c` first and then `ℓ`. -/
lemma hardDist_eq_bind_seed (n : ℕ) (hn : 16 ≤ n) :
    hardDist n hn =
      (uniformHashPMF n (by omega)).bind fun c ↦
        (uniformFinsetPMF (levelRange n) (levelRange_nonempty (by omega))).bind fun ℓ ↦
          if hℓ : ℓ ∈ levelRange n then
            PMF.pure (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)
          else PMF.pure .bot := by
  rw [hardDist_def]
  have hinner :
      (fun ℓ : ℕ ↦
        if hℓ : ℓ ∈ levelRange n then
          (uniformHashPMF n (by omega)).map fun c ↦
            hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c
        else PMF.pure .bot) =
      fun ℓ : ℕ ↦
        (uniformHashPMF n (by omega)).bind fun c ↦
          if hℓ : ℓ ∈ levelRange n then
            PMF.pure (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)
          else PMF.pure .bot := by
    funext ℓ; by_cases hℓ : ℓ ∈ levelRange n
    · simp only [dite_eq_left hℓ]; rfl
    · simp only [dite_eq_right hℓ, PMF.bind_const]
  rw [hinner, PMF.bind_comm]

/-- Lower bound `2 ≤ hashDegree n` for `16 ≤ n`. -/
lemma two_le_hashDegree {n : ℕ} (hn : 16 ≤ n) : 2 ≤ hashDegree n := by
  rw [hashDegree_def, Nat.le_floor_iff (by positivity)]
  have hlog2 := Real.log_two_gt_d9
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog16 : 4 * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [show 4 * Real.log 2 = Real.log (2 ^ (4 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ))
  exact (by norm_num : (2 : ℝ) ≤ (2.7 : ℝ) ^ (9 : ℕ)).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith) 9)

/-- Upper bound `hashDegree n ≤ 2 ^ n` for `16 ≤ n`. -/
lemma hashDegree_le_two_pow {n : ℕ} (hn : 16 ≤ n) : hashDegree n ≤ 2 ^ n := by
  rw [hashDegree_def]
  refine Nat.floor_le_of_le ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / 16 + 1.8 := by
    have hdiv : Real.log (n : ℝ) = Real.log ((n : ℝ) / 16) + 4 * Real.log 2 := by
      rw [show (4 : ℝ) * Real.log 2 = Real.log 16 by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num,
        ← Real.log_mul (by positivity) (by norm_num)]
      congr 1; ring
    have hsub := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 16)
    have hlog2 := Real.log_two_lt_d9
    linarith
  push_cast
  by_cases hn24 : n ≤ 24
  · have hlog33 : Real.log (n : ℝ) ≤ 3.3 :=
      hlog_le.trans (by linarith [show (n : ℝ) ≤ 24 by exact_mod_cast hn24])
    exact (pow_le_pow_left₀ hlog_nn hlog33 9).trans
      ((by norm_num : (3.3 : ℝ) ^ (9 : ℕ) ≤ (2 : ℝ) ^ (16 : ℕ)).trans
        (pow_le_pow_right₀ (by norm_num) hn))
  · have hn24' : 24 ≤ n := by omega
    have hlog_q : Real.log (n : ℝ) ≤ (n : ℝ) / 4 :=
      hlog_le.trans (by linarith [show (24 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn24'])
    have hind : ∀ m : ℕ, 24 ≤ m → ((m : ℝ) / 4) ^ (9 : ℕ) < (2 : ℝ) ^ m := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk24 : (24 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hbase : ((k + 1 : ℕ) : ℝ) / 4 ≤ (25 / 24 : ℝ) * ((k : ℝ) / 4) := by push_cast; linarith
        have hstep : (((k + 1 : ℕ) : ℝ) / 4) ^ (9 : ℕ) ≤ 2 * ((k : ℝ) / 4) ^ (9 : ℕ) :=
          (pow_le_pow_left₀ (by positivity) hbase 9).trans (by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        calc (((k + 1 : ℕ) : ℝ) / 4) ^ (9 : ℕ)
            ≤ 2 * ((k : ℝ) / 4) ^ (9 : ℕ) := hstep
          _ < 2 * (2 : ℝ) ^ k := mul_lt_mul_of_pos_left ih (by norm_num)
          _ = (2 : ℝ) ^ (k + 1) := by ring
    exact (pow_le_pow_left₀ hlog_nn hlog_q 9).trans (hind n hn24').le

/-- The hash family `fun c ↦ boolKWiseHash n ℓ (hashDegree n) _ _ c.coeffs` is
`(hashDegree n)`-wise independent under `uniformHashPMF n`. -/
lemma hashFamily_boolKWiseHash {n ℓ : ℕ} (hn : 16 ≤ n) (hℓ : ℓ ≤ n) :
    IsKWiseIndepHashFamily (hashDegree n)
      (fun c : HashSeed n ↦ boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ c.coeffs)
      (uniformHashPMF n (by omega)).toMeasure := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  let _ : MeasurableSpace (Fin (hashDegree n) → GaloisField 2 n) := ⊤
  let e := hashSeedEquiv n
  let μ : Measure (HashSeed n) := (uniformHashPMF n (by omega)).toMeasure
  let ν : Measure (Fin (hashDegree n) → GaloisField 2 n) :=
    @PMF.toMeasure (Fin (hashDegree n) → GaloisField 2 n) ⊤
      (PMF.uniformFintype (Fin (hashDegree n) → GaloisField 2 n))
  have hmeas_e : @Measurable (HashSeed n) (Fin (hashDegree n) → GaloisField 2 n) _ ⊤ e :=
    fun _ _ ↦ trivial
  have hmap : μ.map e = ν := by
    rw [PMF.toMeasure_map (f := e) (p := uniformHashPMF n (by omega)) hmeas_e]
    congr 1
    ext f
    rw [PMF.map_apply,
      tsum_eq_single (e.symm f) (fun c hc ↦ by
        simp [show f ≠ e c from fun h ↦ hc (e.symm_apply_eq.mpr h).symm]),
      Equiv.apply_symm_apply]
    simp [uniformHashPMF_def, PMF.uniformFintype_apply, Fintype.card_congr e]
  have hH₀ := isKWiseIndepHashFamily_boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ
    (le_trans (by decide) (two_le_hashDegree hn))
  rw [isKWiseIndepHashFamily_iff] at hH₀ ⊢
  refine ⟨?_, fun x y ↦ ?_⟩
  · rw [isTuplewiseIndepFun_iff]
    intro s hs
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpre : ∀ T : Set (Fin (hashDegree n) → GaloisField 2 n),
        μ (e ⁻¹' T) = ν T := fun T ↦ by
      rw [← hmap, Measure.map_apply hmeas_e trivial]
    have hinter : (⋂ i ∈ S, (fun c : HashSeed n ↦
        boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ c.coeffs i.1) ⁻¹' sets i) =
        e ⁻¹' (⋂ i ∈ S, (fun f : Fin (hashDegree n) → GaloisField 2 n ↦
          boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ f i.1) ⁻¹' sets i) := by
      ext c; simp [e, hashSeedEquiv]
    have hprod : ∀ i ∈ S, μ ((fun c : HashSeed n ↦
        boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ c.coeffs i.1) ⁻¹' sets i) =
        ν ((fun f : Fin (hashDegree n) → GaloisField 2 n ↦
          boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ f i.1) ⁻¹' sets i) :=
      fun i _ ↦ hpre ((fun f : Fin (hashDegree n) → GaloisField 2 n ↦
        boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ f i.1) ⁻¹' sets i)
    rw [hinter, hpre, Finset.prod_congr rfl hprod]
    exact (hH₀.1.iIndepFun_finset hs).measure_inter_preimage_eq_mul S hsets
  · have heq :
        {c : HashSeed n | boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ c.coeffs x = y} =
        e ⁻¹' {f | boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ f x = y} := rfl
    rw [heq, ← Measure.map_apply hmeas_e trivial, hmap]
    exact hH₀.2 x y

/-- Expected model count of `hardFormula` at level `ℓ` equals `expectedModelCount n ℓ`
(`mainfile.tex:536`). -/
theorem integral_card_sol_hardFormula {n ℓ : ℕ} (hn : 16 ≤ n) (hℓ : ℓ ≤ n) :
    ∫ c, ((sol (hardFormula n ℓ (by omega) hℓ c)).card : ℝ)
      ∂(uniformHashPMF n (by omega)).toMeasure = expectedModelCount n ℓ := by
  have hH := hashFamily_boolKWiseHash hn hℓ
  simp_rw [sol_hardFormula]
  rw [hH.integral_card_preimage (fun _ _ _ ↦ trivial) Finset.univ (fun _ ↦ false),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, expectedModelCount_def]
  push_cast; rfl

/-- Expected count of `S ∩ sol (hardFormula ...)` equals `expectedCount S ℓ`
(`mainfile.tex:562-567`). -/
theorem integral_card_inter_sol_hardFormula {n ℓ : ℕ} (hn : 16 ≤ n) (hℓ : ℓ ≤ n)
    (S : Finset (Fin n → Bool)) :
    ∫ c, ((S ∩ sol (hardFormula n ℓ (by omega) hℓ c)).card : ℝ)
      ∂(uniformHashPMF n (by omega)).toMeasure = expectedCount S ℓ := by
  have hH := hashFamily_boolKWiseHash hn hℓ
  have heq : ∀ c : HashSeed n, (S ∩ sol (hardFormula n ℓ (by omega) hℓ c)).card =
      (S.filter fun x ↦
        boolKWiseHash n ℓ (hashDegree n) (by omega) hℓ c.coeffs x = fun _ ↦ false).card :=
    fun c ↦ congrArg Finset.card (by ext x; simp [sol_hardFormula])
  simp_rw [heq]
  rw [hH.integral_card_preimage (fun _ _ _ ↦ trivial) S (fun _ ↦ false),
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, expectedCount_def]
  push_cast; rfl

end HardInstanceDefs

/-! ### 2. Model-Count Concentration across All Levels -/

section SupportConcentration

/-- Lemma 3.3 (`\label{lem:supportofi}`, `mainfile.tex:538-551`): with probability at least
`1 - n * 2 ^ (-n / 20)` over `c ~ uniformHashPMF n`, every level `ℓ ∈ levelRange n` satisfies
`|(sol (hardFormula n ℓ ... c)).card - expectedModelCount n ℓ| ≤ 2 ^ (-n / 10) * f_ℓ`. -/
theorem prob_sol_hardFormula_approx_ge {n : ℕ} (hn : 16 ≤ n) :
    let μ := (uniformHashPMF n (by omega)).toMeasure
    1 - (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 20) ≤
      μ.real {c : HashSeed n | ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
        |((sol (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)).card : ℝ) -
          expectedModelCount n ℓ| ≤
          (2 : ℝ) ^ (-(n : ℝ) / 10) * expectedModelCount n ℓ} := by
  intro μ
  let bad : ℕ → Set (HashSeed n) := fun ℓ ↦
    if hℓ : ℓ ∈ levelRange n then
      {c : HashSeed n | (2 : ℝ) ^ (-(n : ℝ) / 10) * expectedModelCount n ℓ <
        |((sol (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)).card : ℝ) -
          expectedModelCount n ℓ|}
    else ∅
  have hbad_bound : ∀ ℓ ∈ levelRange n, μ.real (bad ℓ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 20) := by
    intro ℓ hℓ
    have hℓn : ℓ ≤ n := le_of_mem_levelRange (by omega) hℓ
    let X : HashSeed n → ℝ := fun c ↦ ((sol (hardFormula n ℓ (by omega) hℓn c)).card : ℝ)
    have hX_mem : MemLp X 2 μ :=
      MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable ((2 ^ n : ℕ) : ℝ)
        (Filter.Eventually.of_forall fun c ↦ by
          dsimp [X]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (by simp)))
    have hvar : variance X μ ≤ expectedModelCount n ℓ := by
      have hEq : X = fun c ↦ ((Finset.univ.filter fun x ↦
          boolKWiseHash n ℓ (hashDegree n) (by omega) hℓn c.coeffs x =
            fun _ ↦ false).card : ℝ) := by
        funext c; simp [X, sol_hardFormula]
      rw [hEq]
      simpa [expectedModelCount_def] using
        (hashFamily_boolKWiseHash hn hℓn).variance_card_preimage_le
          (fun _ _ _ ↦ trivial) (two_le_hashDegree hn) (by simpa using hashDegree_le_two_pow hn)
          Finset.univ (fun _ ↦ false)
    have hf_pos : 0 < expectedModelCount n ℓ := by rw [expectedModelCount_def]; positivity
    let thr : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 10) * expectedModelCount n ℓ
    have hthr_pos : 0 < thr := by dsimp [thr]; positivity
    have hsub : bad ℓ ⊆ {c : HashSeed n | thr ≤ |X c - μ[X]|} := fun c hc ↦ by
      simp only [bad, dite_eq_left hℓ, Set.mem_ofPred_eq] at hc ⊢
      rw [integral_card_sol_hardFormula hn hℓn]; exact hc.le
    have hreal_le : μ.real (bad ℓ) ≤ variance X μ / thr ^ 2 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
        ((measure_mono hsub).trans (ProbabilityTheory.meas_ge_le_variance_div_sq hX_mem hthr_pos))
    have hthr_sq : thr ^ 2 = (2 : ℝ) ^ (-(n : ℝ) / 5) * (expectedModelCount n ℓ) ^ 2 := by
      dsimp [thr]; rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    have hstep2 : expectedModelCount n ℓ / thr ^ 2 = (2 : ℝ) ^ ((n : ℝ) / 5 + ℓ - n) := by
      rw [hthr_sq, expectedModelCount_def, ← Real.rpow_natCast 2 n, ← Real.rpow_natCast 2 ℓ,
        Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num),
        show -(n : ℝ) / 5 = -((n : ℝ) / 5) by ring, Real.rpow_neg (by norm_num)]
      have h2n : (2 : ℝ) ^ (n : ℝ) ≠ 0 := by positivity
      have h2l : (2 : ℝ) ^ (ℓ : ℝ) ≠ 0 := by positivity
      have h25 : (2 : ℝ) ^ ((n : ℝ) / 5) ≠ 0 := by positivity
      field_simp
    have h4ℓR : 4 * (ℓ : ℝ) ≤ 3 * (n : ℝ) := by
      exact_mod_cast four_mul_le_three_mul_of_mem_levelRange hn hℓ
    exact hreal_le.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans
      (hstep2 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))
  let good : Set (HashSeed n) :=
    {c : HashSeed n | ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
      |((sol (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)).card : ℝ) -
        expectedModelCount n ℓ| ≤
        (2 : ℝ) ^ (-(n : ℝ) / 10) * expectedModelCount n ℓ}
  have hcompl_sub : goodᶜ ⊆ ⋃ ℓ ∈ levelRange n, bad ℓ := fun c hc ↦ by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hc; push Not at hc
    obtain ⟨ℓ, hℓ, hlt⟩ := hc; exact Set.mem_biUnion hℓ (by simpa [bad, hℓ] using hlt)
  have hunion_le : μ.real (⋃ ℓ ∈ levelRange n, bad ℓ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 20) :=
    (measureReal_biUnion_finset_le (levelRange n) bad).trans
      ((Finset.sum_le_sum hbad_bound).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_levelRange_le (by omega))
          (by positivity)))
  have hgood_compl : μ.real goodᶜ ≤ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 20) :=
    (measureReal_mono hcompl_sub (measure_ne_top μ _)).trans hunion_le
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hgood_compl
  linarith

end SupportConcentration

/-! ### 3. Counterexample to the Literal `(log n)^4` Exponent in `\label{lem:conc-ine}` -/

section Counterexample

private lemma descFactorial_ge_sub_pow (a b : ℕ) (hba : b ≤ a) :
    (a - b) ^ b ≤ a.descFactorial b := by
  induction b generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    calc (a - (k + 1)) ^ k * (a - (k + 1))
        ≤ (a - k) ^ k * (a - k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) k) (by omega)
      _ ≤ a.descFactorial k * (a - k) := Nat.mul_le_mul_right _ (ih a (by omega))
      _ = (a - k) * a.descFactorial k := Nat.mul_comm _ _

private lemma mem_levelRange_ceil_sqrt {n : ℕ} (hn : 16 ≤ n) :
    ⌈(n : ℝ) ^ (1 / 2 : ℝ)⌉₊ ∈ levelRange n := by
  rw [levelRange_def, Finset.mem_Icc]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨?_, Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))⟩
  rw [← Nat.cast_le (α := ℝ)]
  exact (Nat.floor_le (by positivity)).trans
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans (Nat.le_ceil _))

private def newtonPoly (f : ℕ → ℝ) (k s : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    (∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * f r) *
      (s.choose j : ℝ)

private lemma binomial_inversion_sum {r s : ℕ} (hrs : r ≤ s) :
    (∑ j ∈ Finset.Icc r s, (-1 : ℝ) ^ (j - r) * (s.choose j : ℝ) * (j.choose r : ℝ)) =
      if r = s then 1 else 0 := by
  have hterm : ∀ j ∈ Finset.Icc r s,
      (-1 : ℝ) ^ (j - r) * (s.choose j : ℝ) * (j.choose r : ℝ) =
        (s.choose r : ℝ) * ((-1 : ℝ) ^ (j - r) * ((s - r).choose (j - r) : ℝ)) := fun j hj ↦ by
    have hmul : (s.choose j : ℝ) * (j.choose r : ℝ) =
        (s.choose r : ℝ) * ((s - r).choose (j - r) : ℝ) := by
      exact_mod_cast Nat.choose_mul (Finset.mem_Icc.mp hj).1
    rw [mul_assoc, hmul]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hshift :
      (∑ j ∈ Finset.Icc r s, (-1 : ℝ) ^ (j - r) * ((s - r).choose (j - r) : ℝ)) =
        ∑ m ∈ Finset.range (s - r + 1), (-1 : ℝ) ^ m * ((s - r).choose m : ℝ) :=
    Finset.sum_bij (fun j _ ↦ j - r)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun m hm ↦ ⟨m + r, Finset.mem_Icc.mpr ⟨by omega, by
        rw [Finset.mem_range] at hm; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  have halt : (∑ m ∈ Finset.range (s - r + 1), (-1 : ℝ) ^ m * ((s - r).choose m : ℝ)) =
      if s - r = 0 then 1 else 0 := by
    have hcast : ((∑ m ∈ Finset.range (s - r + 1),
        ((-1 : ℤ) ^ m * ((s - r).choose m : ℤ)) : ℤ) : ℝ) =
        ((if s - r = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      exact_mod_cast Int.alternating_sum_range_choose (n := s - r)
    simpa [Int.cast_sum] using hcast
  rw [hshift, halt]
  by_cases hEq : r = s
  · subst hEq; simp
  · have hne : s - r ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hEq), mul_zero]

private lemma newtonPoly_eq_of_lt (f : ℕ → ℝ) {k s : ℕ} (hs : s < k) :
    newtonPoly f k s = f s := by
  dsimp [newtonPoly]
  have hsub : ∀ j ∈ Finset.range k,
      (∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * f r) *
        (s.choose j : ℝ) =
      ∑ r ∈ Finset.range k,
        if r ≤ j then (-1 : ℝ) ^ (j - r) * (s.choose j : ℝ) * (j.choose r : ℝ) * f r else 0 :=
    fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [Finset.sum_mul, ← Finset.sum_filter]
      exact Finset.sum_bij (fun r _ ↦ r)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (by rw [Finset.mem_range] at hr; omega), by rw [Finset.mem_range] at hr; omega⟩)
        (fun _ _ _ _ h ↦ h)
        (fun r hr ↦ ⟨r, Finset.mem_range.mpr (by rw [Finset.mem_filter] at hr; omega), rfl⟩)
        (fun _ _ ↦ by ring)
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  have hr_eq : ∀ r ∈ Finset.range k,
      (∑ j ∈ Finset.range k, if r ≤ j then
        (-1 : ℝ) ^ (j - r) * (s.choose j : ℝ) * (j.choose r : ℝ) * f r else 0) =
      if r = s then f s else 0 := fun r _ ↦ by
    by_cases hrs : r ≤ s
    · have hzero : ∀ j ∈ Finset.range k,
          (if r ≤ j then (-1 : ℝ) ^ (j - r) * (s.choose j : ℝ) * (j.choose r : ℝ) * f r else 0) =
          if j ∈ Finset.Icc r s then
            ((-1 : ℝ) ^ (j - r) * (s.choose j : ℝ) * (j.choose r : ℝ)) * f r else 0 := fun j _ ↦ by
        by_cases hj : r ≤ j
        · by_cases hjs : j ≤ s
          · simp [hj, hjs, Finset.mem_Icc]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
              ite_eq_right_iff.mpr (fun h ↦ by rw [Finset.mem_Icc] at h; omega),
              Nat.choose_eq_zero_of_lt (by omega)]; simp
        · simp [hj, Finset.mem_Icc]
      rw [Finset.sum_congr rfl hzero, ← Finset.sum_filter,
        show (Finset.range k).filter (· ∈ Finset.Icc r s) = Finset.Icc r s by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega,
        ← Finset.sum_mul, binomial_inversion_sum hrs]
      split_ifs with heq
      · subst heq; ring
      · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hj
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rfl
  rw [Finset.sum_congr rfl hr_eq]; simp [hs]

private lemma choose_le_choose_mul_choose {j k s : ℕ} (hjk : j ≤ k) (hks : k ≤ s) :
    s.choose j ≤ k.choose j * s.choose k := by
  have h1 : s.choose j * (s - j).choose (k - j) = s.choose k * k.choose j := by
    linarith [Nat.choose_mul hjk (n := s) (k := k)]
  calc s.choose j ≤ s.choose j * (s - j).choose (k - j) :=
        Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
    _ = k.choose j * s.choose k := by linarith

private lemma abs_sub_newtonPoly_le {f : ℕ → ℝ} (hf : ∀ s, |f s| ≤ 1) (k s : ℕ) :
    |f s - newtonPoly f k s| ≤ (4 : ℝ) ^ k * (s.choose k : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa [newtonPoly] using hf s
  · by_cases hsk : s < k
    · rw [newtonPoly_eq_of_lt f hsk, sub_self, abs_zero]; positivity
    · have hks : k ≤ s := by omega
      have hcoeff : ∀ j ∈ Finset.range k,
          |∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * f r| ≤
            (2 : ℝ) ^ j := fun j _ ↦ by
        have hsum_le : ∑ r ∈ Finset.range (j + 1),
            |(-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * f r| ≤
            ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hf r)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (hsum_le.trans (by exact_mod_cast (Nat.sum_range_choose j).le))
      have hpoly : |newtonPoly f k s| ≤
          (∑ j ∈ Finset.range k, (2 : ℝ) ^ j * (k.choose j : ℝ)) * (s.choose k : ℝ) := by
        dsimp [newtonPoly]; rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        rw [abs_mul, mul_assoc,
          abs_of_nonneg (show (0 : ℝ) ≤ (s.choose j : ℝ) from Nat.cast_nonneg _)]
        exact mul_le_mul (hcoeff j hj) (by
          exact_mod_cast choose_le_choose_mul_choose (by rw [Finset.mem_range] at hj; omega) hks)
          (Nat.cast_nonneg _) (by positivity)
      have hbin : ∑ j ∈ Finset.range k, (2 : ℝ) ^ j * (k.choose j : ℝ) ≤ (3 : ℝ) ^ k :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ k))
          fun _ _ _ ↦ by positivity).trans (by
            simpa [one_pow, mul_one, show (2 : ℝ) + 1 = 3 by norm_num] using
              (add_pow (2 : ℝ) (1 : ℝ) k).symm.le)
      have hs_ge1 : (1 : ℝ) ≤ (s.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hks
      have h4pow : 1 + (3 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        clear hk0 hsk hks hcoeff hpoly hbin hs_ge1
        induction k, hk1 using Nat.le_induction with
        | base => norm_num
        | succ m _ ih =>
          have h3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have h3 : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := by ring
          have h4 : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by ring
          linarith
      calc |f s - newtonPoly f k s| ≤ |f s| + |newtonPoly f k s| := abs_sub _ _
        _ ≤ 1 + (3 : ℝ) ^ k * (s.choose k : ℝ) :=
            add_le_add (hf s) (hpoly.trans (mul_le_mul_of_nonneg_right hbin (Nat.cast_nonneg _)))
        _ ≤ (1 + (3 : ℝ) ^ k) * (s.choose k : ℝ) := by nlinarith
        _ ≤ (4 : ℝ) ^ k * (s.choose k : ℝ) :=
            mul_le_mul_of_nonneg_right h4pow (Nat.cast_nonneg (s.choose k))

private lemma integral_choose_sum_indicators {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    (Z : ι → Ω → Bool) (hZ_meas : ∀ x, Measurable (Z x)) (hZ_ind : IsTuplewiseIndepFun k Z μ)
    {p : ℝ} (hp : ∀ x, μ {ω | Z x ω = true} = ENNReal.ofReal p) (hp0 : 0 ≤ p)
    (U : Finset ι) {j : ℕ} (hj : j ≤ k) (hkU : k ≤ U.card) :
    ∫ ω, (((U.filter fun x ↦ Z x ω = true).card).choose j : ℝ) ∂μ =
      (U.card.choose j : ℝ) * p ^ j := by
  classical
  have hsum_eq : ∀ ω : Ω, (((U.filter fun x ↦ Z x ω = true).card).choose j : ℝ) =
      ∑ T ∈ U.powersetCard j, ∏ x ∈ T, (if Z x ω = true then (1 : ℝ) else 0) := fun ω ↦ by
    rw [← Finset.card_powersetCard j (U.filter fun x ↦ Z x ω = true)]
    have hfilt : (U.powersetCard j).filter (fun T ↦ ∀ x ∈ T, Z x ω = true) =
        (U.filter fun x ↦ Z x ω = true).powersetCard j := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
      exact ⟨fun ⟨⟨hTU, hTc⟩, hZ⟩ ↦ ⟨fun x hx ↦ ⟨hTU hx, hZ x hx⟩, hTc⟩,
        fun ⟨hTUZ, hTc⟩ ↦ ⟨⟨fun x hx ↦ (hTUZ hx).1, hTc⟩, fun x hx ↦ (hTUZ hx).2⟩⟩
    rw [← hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hT : ∀ x ∈ T, Z x ω = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hT h), Nat.cast_one]
      exact (Finset.prod_eq_one fun x hx ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (hT x hx) h)).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hT), Nat.cast_zero]
      push Not at hT; obtain ⟨x, hxT, hZx⟩ := hT
      exact (Finset.prod_eq_zero hxT (ite_eq_right_iff.mpr (fun h ↦ absurd h hZx))).symm
  simp_rw [hsum_eq]
  have hint_T : ∀ T ∈ U.powersetCard j,
      Integrable (fun ω ↦ ∏ x ∈ T, (if Z x ω = true then (1 : ℝ) else 0)) μ := fun T _ ↦
    Integrable.of_bound (Finset.measurable_prod T fun x _ ↦
      (measurable_of_countable (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
        (hZ_meas x)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun x _ ↦ by split_ifs <;> norm_num)
  rw [integral_finsetSum (U.powersetCard j) hint_T]
  have hterm : ∀ T ∈ U.powersetCard j,
      ∫ ω, (∏ x ∈ T, (if Z x ω = true then (1 : ℝ) else 0)) ∂μ = p ^ j := fun T hT ↦ by
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq
      (show k - T.card ≤ (U \ T).card by rw [Finset.card_sdiff_of_subset hTsub]; omega)
    have hind_T : iIndepFun (fun x : T ↦ Z x) μ :=
      hZ_ind.iIndepFun_of_subset Finset.subset_union_left
        (by rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hW_sub)]; omega)
    let g : T → Bool → ℝ := fun _ b ↦ if b = true then 1 else 0
    have hprod_eq : (fun ω ↦ ∏ x ∈ T, (if Z x ω = true then (1 : ℝ) else 0)) =
        fun ω ↦ ∏ x : T, (g x ∘ Z x.1) ω := by
      funext ω; exact (Finset.prod_attach T fun x ↦ if Z x ω = true then (1 : ℝ) else 0).symm
    rw [hprod_eq,
      (hind_T.comp g fun _ ↦ measurable_of_countable _).integral_fun_prod_eq_prod_integral
        (fun x ↦ ((measurable_of_countable _).comp (hZ_meas x.1)).aestronglyMeasurable)]
    have heach : ∀ x : T, μ[g x ∘ Z x.1] = p := fun x ↦ by
      have hfn : (g x ∘ Z x.1) = ((Z x.1) ⁻¹' {true}).indicator (fun _ ↦ 1) := by
        funext ω; dsimp [g]; split_ifs with h <;> simp [h]
      rw [hfn, integral_indicator_const _ (hZ_meas x.1 (measurableSet_singleton true)),
        smul_eq_mul, mul_one, Measure.real,
        show (Z x.1 ⁻¹' {true}) = {ω | Z x.1 ω = true} from rfl,
        hp x.1, ENNReal.toReal_ofReal hp0]
    simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hTcard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    mul_comm]

private lemma measurable_card_filter_bool {Ω ι : Type*} [MeasurableSpace Ω]
    (U : Finset ι) (Z : ι → Ω → Bool) (hZ : ∀ x, Measurable (Z x)) :
    Measurable fun ω ↦ (U.filter fun x ↦ Z x ω = true).card := by
  classical
  simp_rw [Finset.card_filter]
  exact Finset.measurable_sum U fun x _ ↦
    (measurable_of_countable (fun b : Bool ↦ if b = true then (1 : ℕ) else 0)).comp (hZ x)

private lemma integrable_comp_nat_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ}
    (S : Ω → ℕ) (hSm : Measurable S) (hSle : ∀ ω, S ω ≤ M)
    (g : ℕ → ℝ) (hB : ∃ B : ℝ, ∀ s ≤ M, |g s| ≤ B) :
    Integrable (fun ω ↦ g (S ω)) μ := by
  obtain ⟨B, hB⟩ := hB
  exact Integrable.of_bound ((measurable_of_countable g).comp hSm).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB _ (hSle ω))

private lemma integral_sub_newtonPoly_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    (Z : ι → Ω → Bool) (hZ_meas : ∀ x, Measurable (Z x))
    (hZ_ind : IsTuplewiseIndepFun k Z μ) {p : ℝ} (hp : ∀ x, μ {ω | Z x ω = true} = ENNReal.ofReal p)
    (hp0 : 0 ≤ p) (U : Finset ι) (hkU : k ≤ U.card) (f : ℕ → ℝ) (hf : ∀ s, |f s| ≤ 1) :
    |∫ ω, f (U.filter fun x ↦ Z x ω = true).card ∂μ -
      ∫ ω, newtonPoly f k (U.filter fun x ↦ Z x ω = true).card ∂μ| ≤
      (4 : ℝ) ^ k * (U.card.choose k : ℝ) * p ^ k := by
  classical
  have hSm := measurable_card_filter_bool U Z hZ_meas
  have hfS := integrable_comp_nat_le (μ := μ) _ hSm (fun _ ↦ Finset.card_filter_le _ _) f
    ⟨1, fun s _ ↦ hf s⟩
  have hPS := integrable_comp_nat_le (μ := μ) _ hSm (fun _ ↦ Finset.card_filter_le _ _)
    (newtonPoly f k)
    ⟨∑ j ∈ Finset.range k,
        |∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * f r| *
          (U.card.choose j : ℝ), fun s hs ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (s.choose j : ℝ) from Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose j hs)
          (abs_nonneg _))⟩
  have hcS := integrable_comp_nat_le (μ := μ) _ hSm (fun _ ↦ Finset.card_filter_le _ _)
    (fun s ↦ (4 : ℝ) ^ k * (s.choose k : ℝ)) ⟨(4 : ℝ) ^ k * (U.card.choose k : ℝ), fun s hs ↦ by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose k hs) (by positivity)⟩
  rw [← integral_sub hfS hPS]
  calc |∫ ω, (f (U.filter fun x ↦ Z x ω = true).card -
          newtonPoly f k (U.filter fun x ↦ Z x ω = true).card) ∂μ|
      ≤ ∫ ω, |f (U.filter fun x ↦ Z x ω = true).card -
          newtonPoly f k (U.filter fun x ↦ Z x ω = true).card| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (4 : ℝ) ^ k * ((U.filter fun x ↦ Z x ω = true).card.choose k : ℝ) ∂μ :=
        integral_mono (hfS.sub hPS).abs hcS fun _ ↦ abs_sub_newtonPoly_le hf k _
    _ = (4 : ℝ) ^ k * ∫ ω, ((U.filter fun x ↦ Z x ω = true).card.choose k : ℝ) ∂μ :=
        integral_const_mul _ _
    _ = (4 : ℝ) ^ k * (U.card.choose k : ℝ) * p ^ k := by
        rw [integral_choose_sum_indicators Z hZ_meas hZ_ind hp hp0 U le_rfl hkU]; ring

private lemma integral_newtonPoly_choose_eq {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {k : ℕ} (Z₁ : ι → Ω₁ → Bool) (Z₂ : ι → Ω₂ → Bool)
    (hZ₁_meas : ∀ x, Measurable (Z₁ x)) (hZ₂_meas : ∀ x, Measurable (Z₂ x))
    (hZ₁_ind : IsTuplewiseIndepFun k Z₁ μ₁) (hZ₂_ind : IsTuplewiseIndepFun k Z₂ μ₂)
    {p : ℝ} (hp₁ : ∀ x, μ₁ {ω | Z₁ x ω = true} = ENNReal.ofReal p)
    (hp₂ : ∀ x, μ₂ {ω | Z₂ x ω = true} = ENNReal.ofReal p) (hp0 : 0 ≤ p)
    (U : Finset ι) (hkU : k ≤ U.card) (f : ℕ → ℝ) (hf : ∀ s, |f s| ≤ 1) :
    |∫ ω₁, f (U.filter fun x ↦ Z₁ x ω₁ = true).card ∂μ₁ -
      ∫ ω₂, f (U.filter fun x ↦ Z₂ x ω₂ = true).card ∂μ₂| ≤
      2 * (4 : ℝ) ^ k * (U.card.choose k : ℝ) * p ^ k := by
  classical
  have hS₁m := measurable_card_filter_bool U Z₁ hZ₁_meas
  have hS₂m := measurable_card_filter_bool U Z₂ hZ₂_meas
  have hB_term : ∀ j : ℕ, ∃ B : ℝ, ∀ s ≤ U.card,
      |(∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * f r) *
        (s.choose j : ℝ)| ≤ B := fun j ↦
    ⟨|∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * f r| *
        (U.card.choose j : ℝ), fun s hs ↦ by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (s.choose j : ℝ) from Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose j hs) (abs_nonneg _)⟩
  have hP_eq :
      ∫ ω₁, newtonPoly f k (U.filter fun x ↦ Z₁ x ω₁ = true).card ∂μ₁ =
        ∫ ω₂, newtonPoly f k (U.filter fun x ↦ Z₂ x ω₂ = true).card ∂μ₂ := by
    dsimp [newtonPoly]
    rw [integral_finsetSum (Finset.range k) (fun j _ ↦
          integrable_comp_nat_le (μ := μ₁) _ hS₁m
            (fun _ ↦ Finset.card_filter_le _ _) _ (hB_term j)),
      integral_finsetSum (Finset.range k) (fun j _ ↦
        integrable_comp_nat_le (μ := μ₂) _ hS₂m
          (fun _ ↦ Finset.card_filter_le _ _) _ (hB_term j))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    have hj_le : j ≤ k := le_of_lt (Finset.mem_range.mp hj)
    rw [integral_choose_sum_indicators Z₁ hZ₁_meas hZ₁_ind hp₁ hp0 U hj_le hkU,
      integral_choose_sum_indicators Z₂ hZ₂_meas hZ₂_ind hp₂ hp0 U hj_le hkU]
  have hdiff₁ := integral_sub_newtonPoly_le Z₁ hZ₁_meas hZ₁_ind hp₁ hp0 U hkU f hf
  have hdiff₂ := integral_sub_newtonPoly_le Z₂ hZ₂_meas hZ₂_ind hp₂ hp0 U hkU f hf
  calc |∫ ω₁, f (U.filter fun x ↦ Z₁ x ω₁ = true).card ∂μ₁ -
          ∫ ω₂, f (U.filter fun x ↦ Z₂ x ω₂ = true).card ∂μ₂|
      = |(∫ ω₁, f (U.filter fun x ↦ Z₁ x ω₁ = true).card ∂μ₁ -
            ∫ ω₁, newtonPoly f k (U.filter fun x ↦ Z₁ x ω₁ = true).card ∂μ₁) -
          (∫ ω₂, f (U.filter fun x ↦ Z₂ x ω₂ = true).card ∂μ₂ -
            ∫ ω₂, newtonPoly f k (U.filter fun x ↦ Z₂ x ω₂ = true).card ∂μ₂)| := by
        rw [hP_eq]; ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hdiff₁ hdiff₂)
    _ = 2 * (4 : ℝ) ^ k * (U.card.choose k : ℝ) * p ^ k := by ring

private lemma iid_exact_count_lower_bound {ι : Type*} [DecidableEq ι] (U : Finset ι) (m ℓ : ℕ)
    (hm_pos : 1 ≤ m) (h2m : 2 * m ≤ U.card) (hU_eq : U.card = m * 2 ^ ℓ) (hℓ_ge : 8 ≤ ℓ) :
    let ν : Measure (↥U → Fin (2 ^ ℓ)) :=
      Measure.pi fun _ ↦ (PMF.uniformFintype (Fin (2 ^ ℓ))).toMeasure
    let S : (↥U → Fin (2 ^ ℓ)) → ℕ := fun ω ↦ (U.filter fun x ↦ ∃ hx : x ∈ U, ω ⟨x, hx⟩ = 0).card
    (1 / (Real.exp 1 * (2 * m : ℝ))) * ((0.48 * Real.exp 1) ^ (2 * m)) *
        Real.exp (-1.1 * (m : ℝ)) ≤
      ν.real {ω | 2 * m ≤ S ω} := by
  intro ν S
  let fiber : Finset ι → Set (↥U → Fin (2 ^ ℓ)) := fun T ↦
    {ω | (U.filter fun x ↦ ∃ hx : x ∈ U, ω ⟨x, hx⟩ = 0) = T}
  have hdisj : Set.PairwiseDisjoint (↑(U.powersetCard (2 * m))) fiber :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsub_union : (⋃ T ∈ U.powersetCard (2 * m), fiber T) ⊆ {ω | 2 * m ≤ S ω} := fun ω hω ↦ by
    obtain ⟨T, hT, hωT⟩ := Set.mem_iUnion₂.mp hω
    rw [Set.mem_ofPred_eq, show S ω = T.card from congrArg Finset.card hωT]
    exact (Finset.mem_powersetCard.mp hT).2.ge
  have hfiber_pi : ∀ T : Finset ι, T ⊆ U → fiber T = Set.univ.pi (fun u : ↥U ↦
      if u.1 ∈ T then ({(0 : Fin (2 ^ ℓ))} : Set (Fin (2 ^ ℓ)))
      else ({(0 : Fin (2 ^ ℓ))}ᶜ : Set (Fin (2 ^ ℓ)))) := fun T hTsub ↦ by
    ext ω; simp only [fiber, Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun hEq u ↦ ?_, fun hpi ↦ by
      ext x; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hxU, _, h0⟩ ↦ ?_, fun hxT ↦ ⟨hTsub hxT, hTsub hxT, ?_⟩⟩
      · have h := hpi ⟨x, hxU⟩; by_contra hxT; rw [ite_eq_right hxT] at h; exact h h0
      · have h := hpi ⟨x, hTsub hxT⟩; rwa [ite_eq_left hxT] at h⟩
    have hu : (∃ _hx : u.1 ∈ U, ω u = 0) ↔ u.1 ∈ T := by
      have hmem : u.1 ∈ U.filter (fun x ↦ ∃ hx : x ∈ U, ω ⟨x, hx⟩ = 0) ↔ u.1 ∈ T := by rw [hEq]
      simpa [u.2] using hmem
    by_cases huT : u.1 ∈ T
    · rw [ite_eq_left huT]; exact (hu.mpr huT).2
    · rw [ite_eq_right huT]; exact fun h0 ↦ huT (hu.mp ⟨u.2, h0⟩)
  have hfiber_meas_set : ∀ T ∈ U.powersetCard (2 * m), MeasurableSet (fiber T) := fun T hT ↦ by
    rw [hfiber_pi T (Finset.mem_powersetCard.mp hT).1]
    exact MeasurableSet.univ_pi fun _ ↦ by
      split_ifs <;> [exact measurableSet_singleton _; exact (measurableSet_singleton _).compl]
  have hfiber_meas : ∀ T ∈ U.powersetCard (2 * m),
      (ν (fiber T)).toReal =
        ((2 ^ ℓ : ℝ)⁻¹) ^ (2 * m) * (1 - (2 ^ ℓ : ℝ)⁻¹) ^ (U.card - 2 * m) := by
    intro T hT; obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    rw [hfiber_pi T hTsub, Measure.pi_pi]
    have hcard_pos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
    have hunif_zero : (PMF.uniformFintype (Fin (2 ^ ℓ))).toMeasure {(0 : Fin (2 ^ ℓ))} =
        (((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
        Fintype.card_fin]
    have hunif_compl : (PMF.uniformFintype (Fin (2 ^ ℓ))).toMeasure ({(0 : Fin (2 ^ ℓ))}ᶜ) =
        1 - (((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹) := by
      rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, hunif_zero]
    have hc1 : (Finset.univ.filter fun u : ↥U ↦ u.1 ∈ T).card = 2 * m := by
      rw [← hTcard]
      exact Finset.card_bij (fun u _ ↦ u.1) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
        (fun x hx ↦ ⟨⟨x, hTsub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    have hc2 : (Finset.univ.filter fun u : ↥U ↦ ¬ u.1 ∈ T).card = U.card - 2 * m := by
      have htot := Finset.card_filter_add_card_filter_not (fun u : ↥U ↦ u.1 ∈ T) (s := Finset.univ)
      rw [Finset.card_univ, Fintype.card_coe] at htot; omega
    have hprod_split :
        ∏ u : ↥U, (PMF.uniformFintype (Fin (2 ^ ℓ))).toMeasure
          (if u.1 ∈ T then ({(0 : Fin (2 ^ ℓ))} : Set (Fin (2 ^ ℓ))) else {(0 : Fin (2 ^ ℓ))}ᶜ) =
        ((((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹) ^ (2 * m)) *
          ((1 - (((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹)) ^ (U.card - 2 * m)) := by
      have hfactor : ∀ u : ↥U,
          (PMF.uniformFintype (Fin (2 ^ ℓ))).toMeasure
            (if u.1 ∈ T then ({(0 : Fin (2 ^ ℓ))} : Set (Fin (2 ^ ℓ))) else {(0 : Fin (2 ^ ℓ))}ᶜ) =
          if u.1 ∈ T then (((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹) else (1 - (((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹)) :=
        fun u ↦ by by_cases hu : u.1 ∈ T <;> simp [hu, hunif_zero, hunif_compl]
      simp_rw [hfactor]; rw [Finset.prod_ite]; simp only [Finset.prod_const, hc1, hc2]
    have hinv_le : (((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹) ≤ 1 := by
      rw [ENNReal.inv_le_one]; exact_mod_cast hcard_pos
    rw [hprod_split, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast; rfl
  have hunion_eq : ν.real (⋃ T ∈ U.powersetCard (2 * m), fiber T) =
      (U.card.choose (2 * m) : ℝ) * ((2 ^ ℓ : ℝ)⁻¹) ^ (2 * m) *
        (1 - (2 ^ ℓ : ℝ)⁻¹) ^ (U.card - 2 * m) := by
    rw [Measure.real, measure_biUnion_finset hdisj hfiber_meas_set,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
      Finset.sum_congr rfl hfiber_meas, Finset.sum_const,
      Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]
  have hp_pos : (0 : ℝ) < (2 ^ ℓ : ℝ)⁻¹ := by positivity
  have hp_small : (2 ^ ℓ : ℝ)⁻¹ ≤ 1 / 256 := by
    have h256 : (256 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      exact_mod_cast (show 256 ≤ 2 ^ ℓ from
        (show 256 ≤ 2 ^ 8 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hℓ_ge))
    exact (inv_anti₀ (by norm_num) h256).trans (by norm_num)
  have hbinom_lb : (1 / (Real.exp 1 * (2 * m : ℝ))) * ((0.48 * Real.exp 1) ^ (2 * m)) ≤
      (U.card.choose (2 * m) : ℝ) * ((2 ^ ℓ : ℝ)⁻¹) ^ (2 * m) := by
    have h256 : 256 * m ≤ U.card := by
      rw [hU_eq, mul_comm m (2 ^ ℓ)]
      exact Nat.mul_le_mul_right m
        ((show 256 ≤ 2 ^ 8 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hℓ_ge))
    have hN_sub : (0.96 : ℝ) * (U.card : ℝ) ≤ ((U.card - 2 * m : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2m]; push_cast
      linarith [show (256 : ℝ) * (m : ℝ) ≤ (U.card : ℝ) from by exact_mod_cast h256]
    have hfac : ((2 * m).factorial : ℝ) ≤
        Real.exp 1 * (2 * m : ℝ) * ((2 * m : ℝ) / Real.exp 1) ^ (2 * m) := by
      simpa using ProbabilityTheory.factorial_le_exp_mul_pow (r := 2 * m) (by omega)
    have hch_eq : (U.card.choose (2 * m) : ℝ) =
        (U.card.descFactorial (2 * m) : ℝ) / ((2 * m).factorial : ℝ) := by
      rw [eq_div_iff (by exact_mod_cast (Nat.factorial_pos (2 * m)).ne')]
      have hnat := (Nat.descFactorial_eq_factorial_mul_choose U.card (2 * m)).symm
      rw [mul_comm] at hnat; exact_mod_cast hnat
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hUp : (U.card : ℝ) * (2 ^ ℓ : ℝ)⁻¹ = (m : ℝ) := by
      rw [hU_eq]; push_cast
      have : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
      field_simp
    have hnum : ((0.96 : ℝ) * (m : ℝ)) ^ (2 * m) ≤
        (U.card.descFactorial (2 * m) : ℝ) * ((2 ^ ℓ : ℝ)⁻¹) ^ (2 * m) := by
      have hdesc : ((U.card - 2 * m : ℕ) : ℝ) ^ (2 * m) ≤ (U.card.descFactorial (2 * m) : ℝ) := by
        exact_mod_cast descFactorial_ge_sub_pow U.card (2 * m) h2m
      calc ((0.96 : ℝ) * (m : ℝ)) ^ (2 * m)
          = ((0.96 : ℝ) * (U.card : ℝ) * (2 ^ ℓ : ℝ)⁻¹) ^ (2 * m) := by rw [mul_assoc, hUp]
        _ ≤ (((U.card - 2 * m : ℕ) : ℝ) * (2 ^ ℓ : ℝ)⁻¹) ^ (2 * m) :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hN_sub hp_pos.le) _
        _ = ((U.card - 2 * m : ℕ) : ℝ) ^ (2 * m) * ((2 ^ ℓ : ℝ)⁻¹) ^ (2 * m) := by ring
        _ ≤ (U.card.descFactorial (2 * m) : ℝ) * ((2 ^ ℓ : ℝ)⁻¹) ^ (2 * m) :=
            mul_le_mul_of_nonneg_right hdesc (by positivity)
    calc (1 / (Real.exp 1 * (2 * m : ℝ))) * ((0.48 * Real.exp 1) ^ (2 * m))
        = ((0.96 : ℝ) * (m : ℝ)) ^ (2 * m) /
            (Real.exp 1 * (2 * m : ℝ) * ((2 * m : ℝ) / Real.exp 1) ^ (2 * m)) := by
          have h048 : (0.48 : ℝ) * Real.exp 1 =
              (0.96 : ℝ) * (m : ℝ) / ((2 * m : ℝ) / Real.exp 1) := by
            field_simp [hm_posR.ne', he_pos.ne']; ring
          rw [h048, div_pow]; field_simp
      _ ≤ (U.card.descFactorial (2 * m) : ℝ) * ((2 ^ ℓ : ℝ)⁻¹) ^ (2 * m) /
            ((2 * m).factorial : ℝ) :=
          div_le_div₀ (by positivity) hnum (by exact_mod_cast Nat.factorial_pos (2 * m)) hfac
      _ = (U.card.choose (2 * m) : ℝ) * ((2 ^ ℓ : ℝ)⁻¹) ^ (2 * m) := by rw [hch_eq]; ring
  have h1mp_lb : Real.exp (-1.1 * (m : ℝ)) ≤ (1 - (2 ^ ℓ : ℝ)⁻¹) ^ (U.card - 2 * m) := by
    have h1mp_pos : 0 < 1 - (2 ^ ℓ : ℝ)⁻¹ := by linarith
    have hlog_inv : Real.log ((1 - (2 ^ ℓ : ℝ)⁻¹)⁻¹) ≤ 1.1 * (2 ^ ℓ : ℝ)⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp_pos)).trans (by
        have hinv : (1 - (2 ^ ℓ : ℝ)⁻¹)⁻¹ ≤ 1 + 1.1 * (2 ^ ℓ : ℝ)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ h1mp_pos]; nlinarith [hp_pos, hp_small]
        linarith)
    rw [Real.log_inv] at hlog_inv
    have hexp_one : Real.exp (-1.1 * (2 ^ ℓ : ℝ)⁻¹) ≤ 1 - (2 ^ ℓ : ℝ)⁻¹ :=
      (Real.le_log_iff_exp_le h1mp_pos).mp (by linarith)
    have heq_m : -1.1 * (2 ^ ℓ : ℝ)⁻¹ * (U.card : ℝ) = -1.1 * (m : ℝ) := by
      rw [hU_eq]; push_cast
      have : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
      field_simp
    have hpow_le : Real.exp (-1.1 * (m : ℝ)) ≤ (1 - (2 ^ ℓ : ℝ)⁻¹) ^ U.card := by
      rw [← heq_m, show -1.1 * (2 ^ ℓ : ℝ)⁻¹ * (U.card : ℝ) =
        (U.card : ℝ) * (-1.1 * (2 ^ ℓ : ℝ)⁻¹) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_one U.card
    exact hpow_le.trans (pow_le_pow_of_le_one h1mp_pos.le (by linarith) (Nat.sub_le _ _))
  exact (mul_le_mul hbinom_lb h1mp_lb (Real.exp_pos _).le (by positivity)).trans
    (hunion_eq ▸ measureReal_mono hsub_union (measure_ne_top ν _))

/-- Lower bound `(2.71 : ℝ) ^ k ≤ Real.exp k` for all `k : ℕ`. -/
lemma exp_pow_ge (k : ℕ) : (2.71 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h1 : (2.71 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le.trans' (by norm_num)
  rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) h1 k

/-- Extracts `a ≤ b ^ (1 / k)` from `a ^ k ≤ b` for `0 ≤ a` and `1 ≤ k`. -/
lemma rpow_inv_nat_le {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : 1 ≤ k) (hab : a ^ k ≤ b) :
    a ≤ b ^ (1 / (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  calc a = (a ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by
        rw [← Real.rpow_mul ha, mul_one_div_cancel hk0, Real.rpow_one]
    _ = (a ^ k) ^ (1 / (k : ℝ)) := by rw [Real.rpow_natCast]
    _ ≤ b ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (pow_nonneg ha k) hab (by positivity)

/-- Upper bound `Real.log n ≤ n ^ (1 / 8)` when `64 ≤ Real.log n`. -/
lemma log_le_rpow_eighth {n : ℕ} (hlog : (64 : ℝ) ≤ Real.log (n : ℝ)) :
    Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have : n = 0 := by
      have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      omega
    simp [this] at hlog; linarith
  have hn_pow : (16 : ℝ) ^ (16 : ℕ) ≤ (n : ℝ) :=
    (by norm_num : (16 : ℝ) ^ (16 : ℕ) ≤ (2.71 : ℝ) ^ (64 : ℕ)).trans
      (((exp_pow_ge 64).trans (Real.exp_le_exp.mpr hlog)).trans (Real.exp_log hn_pos).le)
  have h16 : (16 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    simpa using rpow_inv_nat_le (by norm_num) (by decide) hn_pow
  have hd := Real.log_le_rpow_div hn_pos.le (show (0 : ℝ) < 1 / 16 by norm_num)
  have hsq : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  nlinarith [Real.rpow_nonneg hn_pos.le (1 / 16 : ℝ)]

private lemma counterexample_tail_bounds {n k m : ℕ} {C : ℝ} (hC : 0 < C)
    (hn_pos : 0 < (n : ℝ)) (hlog10 : (10 : ℝ) ≤ Real.log (n : ℝ))
    (hlogC : Real.log (4 * C + 4) ≤ Real.log (n : ℝ))
    (hm_ge : (Real.log (n : ℝ)) ^ (5 : ℕ) ≤ (m : ℝ))
    (hm_le : (m : ℝ) ≤ (Real.log (n : ℝ)) ^ (5 : ℕ) + 1)
    (hk_ge : (Real.log (n : ℝ)) ^ (9 : ℕ) / 2 ≤ (k : ℝ)) :
    2 * ((4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k ≤
        (n : ℝ) ^ (-2 * (Real.log (n : ℝ)) ^ (4 : ℕ)) ∧
      (4 * C + 4) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) ≤
        (1 / (Real.exp 1 * (2 * m : ℝ))) * ((0.48 * Real.exp 1) ^ (2 * m)) *
          Real.exp (-1.1 * (m : ℝ)) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have he1_lb : (2.71 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le.trans' (by norm_num)
  have he1_ub : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlog4_ge : (10000 : ℝ) ≤ (Real.log (n : ℝ)) ^ (4 : ℕ) :=
    (by norm_num : (10000 : ℝ) ≤ (10 : ℝ) ^ (4 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hlog10 4)
  have hpow5_ge : (10 : ℝ) ^ (5 : ℕ) ≤ (Real.log (n : ℝ)) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hlog10 5
  have hm_le2 : (m : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ (5 : ℕ) := by linarith
  have hk_err : 2 * ((4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k ≤
      (n : ℝ) ^ (-2 * (Real.log (n : ℝ)) ^ (4 : ℕ)) := by
    have he2 : (1 / 8 : ℝ) ≤ Real.exp (-2 : ℝ) := by
      rw [Real.exp_neg, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num]
      refine inv_anti₀ (Real.exp_pos 2) ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1_ub 2).trans (by norm_num)
    have hratio : (4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ) ≤ Real.exp (-2) := calc
      (4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)
          ≤ (4 * 2.72 * (2 * (Real.log (n : ℝ)) ^ (5 : ℕ))) /
              ((Real.log (n : ℝ)) ^ (9 : ℕ) / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hk_ge
      _ = 43.52 / (Real.log (n : ℝ)) ^ (4 : ℕ) := by
          have hlne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'; field_simp; ring
      _ ≤ 43.52 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog4_ge
      _ ≤ Real.exp (-2) := (by norm_num : (43.52 : ℝ) / 10000 ≤ 1 / 8).trans he2
    have hpow : ((4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k ≤ Real.exp (-2 * (k : ℝ)) := by
      calc ((4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k ≤ (Real.exp (-2)) ^ k :=
            pow_le_pow_left₀ (by positivity) hratio k
        _ = Real.exp (-2 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have h9 : 10000 * (Real.log (n : ℝ)) ^ (5 : ℕ) ≤ (Real.log (n : ℝ)) ^ (9 : ℕ) := by
      nlinarith [pow_nonneg hlog_pos.le 5]
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    rw [Real.rpow_def_of_pos hn_pos,
      show Real.log (n : ℝ) * (-2 * (Real.log (n : ℝ)) ^ (4 : ℕ)) =
        -2 * (Real.log (n : ℝ)) ^ (5 : ℕ) by ring]
    calc 2 * ((4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k
        ≤ Real.exp (Real.log 2) * Real.exp (-2 * (k : ℝ)) := by
          rw [Real.exp_log (by norm_num)]; exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = Real.exp (Real.log 2 - 2 * (k : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-2 * (Real.log (n : ℝ)) ^ (5 : ℕ)) := Real.exp_le_exp.mpr (by linarith)
  have hiid_big : (4 * C + 4) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) ≤
      (1 / (Real.exp 1 * (2 * m : ℝ))) * ((0.48 * Real.exp 1) ^ (2 * m)) *
        Real.exp (-1.1 * (m : ℝ)) := by
    have he_m11 : (0.33 : ℝ) ≤ Real.exp (-1.1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1.1)]
      have h11 : Real.exp (0.55 : ℝ) ≤ (1.74 : ℝ) := by
        have hb := Real.exp_bound (x := (0.55 : ℝ)) (by norm_num) (n := 4)
        rw [abs_le] at hb
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
        norm_num at hb; linarith
      calc Real.exp (1.1 : ℝ) = Real.exp (0.55 : ℝ) * Real.exp (0.55 : ℝ) := by
            rw [← Real.exp_add]; norm_num
        _ ≤ 1.74 * 1.74 := mul_le_mul h11 h11 (Real.exp_pos _).le (by norm_num)
        _ ≤ (0.33 : ℝ)⁻¹ := by norm_num
    have hm07 : Real.exp (-0.7 : ℝ) ≤ (0.5 : ℝ) := by
      rw [Real.exp_neg, show (0.5 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      have h035 : (1.415 : ℝ) ≤ Real.exp (0.35 : ℝ) := by
        have hb := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.35) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
        norm_num at hb; linarith
      calc (2 : ℝ) ≤ (1.415 : ℝ) * (1.415 : ℝ) := by norm_num
        _ ≤ Real.exp (0.35 : ℝ) * Real.exp (0.35 : ℝ) :=
            mul_le_mul h035 h035 (by norm_num) (Real.exp_pos _).le
        _ = Real.exp (0.7 : ℝ) := by rw [← Real.exp_add]; norm_num
    have h048 : Real.exp (-0.7 : ℝ) ≤ (0.48 * Real.exp 1) ^ (2 : ℕ) * Real.exp (-1.1) := by
      have hnum : (0.5 : ℝ) ≤ (0.48 * 2.71) ^ (2 : ℕ) * 0.33 := by norm_num
      have hmul : (0.48 * 2.71) ^ (2 : ℕ) * 0.33 ≤
          (0.48 * Real.exp 1) ^ (2 : ℕ) * Real.exp (-1.1) :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) 2) he_m11 (by norm_num)
          (by positivity)
      exact hm07.trans (hnum.trans hmul)
    have hpow_m : Real.exp (-0.7 * (m : ℝ)) ≤
        ((0.48 * Real.exp 1) ^ (2 * m)) * Real.exp (-1.1 * (m : ℝ)) := by
      have heq_m : (0.48 * Real.exp 1) ^ (2 * m) * Real.exp (-1.1 * (m : ℝ)) =
          ((0.48 * Real.exp 1) ^ (2 : ℕ) * Real.exp (-1.1)) ^ m := by
        rw [show (0.48 * Real.exp 1) ^ (2 * m) = ((0.48 * Real.exp 1) ^ (2 : ℕ)) ^ m by
            rw [pow_mul],
          show (-1.1 * (m : ℝ)) = (m : ℕ) * (-1.1 : ℝ) by ring, Real.exp_nat_mul, ← mul_pow]
      rw [heq_m, show -0.7 * (m : ℝ) = (m : ℕ) * (-0.7 : ℝ) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h048 m
    have hm_ge1e5 : (10 ^ 5 : ℝ) ≤ (m : ℝ) := hpow5_ge.trans hm_ge
    have hmR : (0 : ℝ) < (m : ℝ) := by linarith
    have hlog_m : Real.log (Real.exp 1 * (2 * m : ℝ)) ≤ 0.05 * (m : ℝ) := by
      have hsub := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 6 * (m : ℝ))
        (by norm_num : (0 : ℝ) < 1 / 2)
      have hsqrt_le : (6 * (m : ℝ)) ^ (1 / 2 : ℝ) ≤ 0.025 * (m : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]; nlinarith [hm_ge1e5]
      exact (Real.log_le_log (by positivity) (by nlinarith)).trans (hsub.trans (by linarith))
    have hpre_lb : Real.exp (-0.05 * (m : ℝ)) ≤ 1 / (Real.exp 1 * (2 * m : ℝ)) := by
      rw [show -0.05 * (m : ℝ) = -(0.05 * (m : ℝ)) by ring, Real.exp_neg, one_div,
        inv_le_inv₀ (Real.exp_pos _) (by positivity)]
      calc Real.exp 1 * (2 * m : ℝ) = Real.exp (Real.log (Real.exp 1 * (2 * m : ℝ))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (0.05 * (m : ℝ)) := Real.exp_le_exp.mpr hlog_m
    have hprod_lb : Real.exp (-0.75 * (m : ℝ)) ≤
        (1 / (Real.exp 1 * (2 * m : ℝ))) * ((0.48 * Real.exp 1) ^ (2 * m)) *
          Real.exp (-1.1 * (m : ℝ)) := calc
      Real.exp (-0.75 * (m : ℝ))
          = Real.exp (-0.05 * (m : ℝ)) * Real.exp (-0.7 * (m : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / (Real.exp 1 * (2 * m : ℝ))) *
            (((0.48 * Real.exp 1) ^ (2 * m)) * Real.exp (-1.1 * (m : ℝ))) :=
          mul_le_mul hpre_lb hpow_m (Real.exp_pos _).le (by positivity)
      _ = (1 / (Real.exp 1 * (2 * m : ℝ))) * ((0.48 * Real.exp 1) ^ (2 * m)) *
            Real.exp (-1.1 * (m : ℝ)) := by ring
    have hexp_cmp : Real.log (4 * C + 4) - (Real.log (n : ℝ)) ^ (5 : ℕ) ≤ -0.75 * (m : ℝ) := by
      have hlog5 : 10 * Real.log (n : ℝ) ≤ 0.25 * (Real.log (n : ℝ)) ^ (5 : ℕ) := by
        nlinarith [pow_nonneg hlog_pos.le 3, hlog4_ge]
      linarith
    have hC_lb : (4 * C + 4) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) ≤
        Real.exp (-0.75 * (m : ℝ)) := by
      rw [div_eq_mul_inv, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg,
        show 4 * C + 4 = Real.exp (Real.log (4 * C + 4)) from (Real.exp_log (by linarith)).symm,
        ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have heq5 : -(Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (4 : ℕ)) =
          -(Real.log (n : ℝ)) ^ (5 : ℕ) := by ring
      linarith
    exact hC_lb.trans hprod_lb
  exact ⟨hk_err, hiid_big⟩

/-- **Errata #3 Counterexample** (`mainfile.tex:573-586`):
For every `C > 0` and all sufficiently large `n`, there exists a deterministic `1`-query
semi-oblivious counter `D` such that `D.SatisfiesTraceConc ℓ (hardFormula ... c)` holds for all
`ℓ ∈ levelRange n` with probability strictly less than `1 - C / n ^ ((log n)^4)`. -/
theorem conc_ine_exponent_four_counterexample :
    ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : N₀ + 16 ≤ n),
      ∃ D : DetSemiObliviousCounter n 1,
        let μ := (uniformHashPMF n (by omega)).toMeasure
        μ.real {c : HashSeed n | ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
          D.SatisfiesTraceConc ℓ
            (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)} <
          1 - C / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) := by
  intro C hC
  let t0 : ℝ := Real.exp (max (Real.log (4 * C + 4)) 100)
  refine ⟨Nat.ceil t0 + 16, fun n hn ↦ ?_⟩
  have h16 : 16 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : Real.log (4 * C + 4) ≤ Real.log (n : ℝ) ∧ (100 : ℝ) ≤ Real.log (n : ℝ) := by
    have hn_t0 : t0 ≤ (n : ℝ) := (Nat.le_ceil t0).trans (by exact_mod_cast (by omega : ⌈t0⌉₊ ≤ n))
    have hlog_t0 : max (Real.log (4 * C + 4)) 100 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (max (Real.log (4 * C + 4)) 100)]
      exact Real.log_le_log (Real.exp_pos _) hn_t0
    exact ⟨(le_max_left _ _).trans hlog_t0, (le_max_right _ _).trans hlog_t0⟩
  have hlogC := hlog_ge.1
  have hlog100 := hlog_ge.2
  have hlog10 : (10 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hexp_n : ∀ a : ℕ, (a : ℝ) ≤ Real.log (n : ℝ) → (2.71 : ℝ) ^ a ≤ (n : ℝ) := fun a ha ↦
    ((exp_pow_ge a).trans (Real.exp_le_exp.mpr ha)).trans (Real.exp_log hn_pos).le
  let ℓ₀ : ℕ := ⌈(n : ℝ) ^ (1 / 2 : ℝ)⌉₊
  have hℓ₀_mem : ℓ₀ ∈ levelRange n := mem_levelRange_ceil_sqrt h16
  have hℓ₀_le_n : ℓ₀ ≤ n := le_of_mem_levelRange (by omega) hℓ₀_mem
  have hℓ₀_ge8 : 8 ≤ ℓ₀ := by
    have hn64 : (8 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) :=
      (by norm_num : (8 : ℝ) ^ (2 : ℕ) ≤ (2.71 : ℝ) ^ (100 : ℕ)).trans (hexp_n 100 hlog100)
    have h8 := rpow_inv_nat_le (by norm_num) (by decide) hn64
    rw [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num] at h8
    exact Nat.le_ceil _ |>.trans' (Nat.ceil_mono h8 |>.trans' (by norm_num))
  let m : ℕ := ⌈(Real.log (n : ℝ)) ^ (5 : ℕ)⌉₊
  let N : ℕ := m * 2 ^ ℓ₀
  have hm_ge : (Real.log (n : ℝ)) ^ (5 : ℕ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have : (m : ℝ) = 0 := by simp [h0]
    linarith [pow_pos hlog_pos 5]
  have hm_le_add1 : (m : ℝ) ≤ (Real.log (n : ℝ)) ^ (5 : ℕ) + 1 :=
    (Nat.ceil_lt_add_one (pow_nonneg hlog_pos.le 5)).le
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := log_le_rpow_eighth (by linarith)
  have hN_le_2n : N ≤ 2 ^ n := by
    rw [← Nat.cast_le (α := ℝ)]
    have hn256 : (256 : ℝ) ≤ (n : ℝ) :=
      (by norm_num : (256 : ℝ) ≤ (2.71 : ℝ) ^ (100 : ℕ)).trans (hexp_n 100 hlog100)
    have hm_le_n : (m : ℝ) ≤ 2 * (n : ℝ) ^ (5 / 8 : ℝ) := by
      have hp5 := pow_le_pow_left₀ hlog_pos.le hlog_rpow 5
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 5, ← Real.rpow_mul hn_pos.le,
        show (1 / 8 : ℝ) * (5 : ℕ) = 5 / 8 by norm_num] at hp5
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 8 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      linarith
    have h58_le_n : (n : ℝ) ^ (5 / 8 : ℝ) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans_eq (Real.rpow_one _)
    have h2n_le : 2 * (n : ℝ) ≤ (2 : ℝ) ^ (n / 4) := by
      have hind : ∀ r : ℕ, 64 ≤ r → 2 * (4 * (r : ℝ) + 3) ≤ (2 : ℝ) ^ r := fun r hr ↦ by
        induction r, hr using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hk64 : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
          push_cast; linarith
      have hq : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by
        exact_mod_cast (by omega : n ≤ 4 * (n / 4) + 3)
      have hn256N : 256 ≤ n := by exact_mod_cast hn256
      exact (by linarith : 2 * (n : ℝ) ≤ 2 * (4 * ((n / 4 : ℕ) : ℝ) + 3)).trans
        (hind (n / 4) (by omega))
    have hℓ_le_34n : n / 4 + ℓ₀ ≤ n := by
      have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / 10 := by
        have h10 : (10 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have : (10 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by linarith
          simpa using rpow_inv_nat_le (by norm_num) (by decide) this
        have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith
      have hceil_le : ℓ₀ ≤ n / 10 + 1 := Nat.ceil_le.mpr (by
        have : (n : ℝ) ≤ 10 * ((n / 10 : ℕ) : ℝ) + 9 := by
          exact_mod_cast (by omega : n ≤ 10 * (n / 10) + 9)
        push_cast; linarith)
      omega
    have hpow_le : (2 : ℝ) ^ (n / 4) * (2 : ℝ) ^ ℓ₀ ≤ (2 : ℝ) ^ n := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hℓ_le_34n
    rw [show (N : ℝ) = (m : ℝ) * (2 : ℝ) ^ ℓ₀ by simp [N], Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) ≤ (2 : ℝ) ^ (n / 4))
      (by positivity)).trans hpow_le
  have hk_le_N : hashDegree n ≤ N := by
    have hk_le_pow : (hashDegree n : ℝ) ≤ (Real.log (n : ℝ)) ^ (9 : ℕ) :=
      Nat.floor_le (pow_nonneg hlog_pos.le 9)
    have h9_rpow : (Real.log (n : ℝ)) ^ (9 : ℕ) ≤ (n : ℝ) ^ (9 / 8 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlog_pos.le hlog_rpow 9
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 9, ← Real.rpow_mul hn_pos.le] at h1
      rwa [show (1 / 8 : ℝ) * (9 : ℕ) = 9 / 8 by norm_num] at h1
    have hn_ge2 : (n : ℝ) ^ (9 / 8 : ℝ) ≤ (2 : ℝ) ^ ℓ₀ := by
      have hlogℓ : 9 / 8 * Real.log (n : ℝ) ≤ (ℓ₀ : ℝ) * Real.log 2 := by
        have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (ℓ₀ : ℝ) := Nat.le_ceil _
        have hn4_ge4 : (16 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have : (16 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) :=
            (by norm_num : (16 : ℝ) ^ (4 : ℕ) ≤ (2.71 : ℝ) ^ (100 : ℕ)).trans (hexp_n 100 hlog100)
          simpa using rpow_inv_nat_le (by norm_num) (by decide) this
        have hsq4 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hlog_le4 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          hlog_rpow.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
        have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le.trans' (by norm_num)
        nlinarith [Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ)]
      have hexp := Real.exp_le_exp.mpr hlogℓ
      rw [← Real.rpow_natCast 2 ℓ₀, Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num),
        mul_comm (Real.log (n : ℝ)) (9 / 8 : ℝ), mul_comm (Real.log 2) (ℓ₀ : ℝ)]
      exact hexp
    have h1 : ((2 ^ ℓ₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hm_pos
    have h2 : ((2 ^ ℓ₀ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ₀ := by push_cast; rfl
    exact_mod_cast hk_le_pow.trans (h9_rpow.trans (hn_ge2.trans (h2 ▸ h1)))
  let pol : SemiObliviousPolicy n 1 :=
    { kChoice := fun _ _ _ ↦ N
      KChoice := fun _ _ ↦ ∅
      output := fun _ ↦ 0
      kChoice_le := fun i _ _ ↦ by fin_cases i; rw [unseenAtomCardAux_zero]; exact hN_le_2n }
  let D : DetSemiObliviousCounter n 1 := ⟨pol, fun _ ↦ Equiv.refl _⟩
  refine ⟨D, ?_⟩
  let μ := (uniformHashPMF n (by omega)).toMeasure
  let U₀ : Finset (Fin n → Bool) := D.stepUnseenSet 0 (Fin.elim0, Fin.elim0)
  have hU₀_card : U₀.card = N := by
    have htr : D.runTracePrefix (hardFormula n ℓ₀ (by omega) hℓ₀_le_n ⟨fun _ ↦ 0⟩) 0
        (Nat.zero_le 1) (Fin.elim0, Fin.elim0) ≠ 0 := by
      rw [DetSemiObliviousCounter.runTracePrefix_zero, PMF.pure_apply]; simp
    have hinv := D.runTracePrefix_support_invariant
      (hardFormula n ℓ₀ (by omega) hℓ₀_le_n ⟨fun _ ↦ 0⟩) 0 (Nat.zero_le 1)
      (Fin.elim0, Fin.elim0) htr
    have hUmem := unseenQuerySet_mem_candidateUnseenFamily (D.perm 0)
      (fun b ↦ hinv.2.2.2 b ▸ D.policy.kChoice_le 0 _ b)
    simpa [U₀, DetSemiObliviousCounter.stepUnseenSet_def, pol] using
      card_of_mem_candidateUnseenFamily hUmem
  have h2m_le : 2 * m ≤ U₀.card := by
    have : 2 ≤ 2 ^ ℓ₀ :=
      (show 2 ≤ 2 ^ 8 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hℓ₀_ge8)
    rw [hU₀_card]; exact (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left m this)
  let good : Set (HashSeed n) := {c : HashSeed n | ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
    D.SatisfiesTraceConc ℓ (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)}
  let bad₀ : Set (HashSeed n) := {c : HashSeed n |
    2 * m ≤ (U₀ ∩ sol (hardFormula n ℓ₀ (by omega) hℓ₀_le_n c)).card}
  have hdisj_bad : Disjoint good bad₀ := by
    rw [Set.disjoint_left]; intro c hc hc_bad
    have htr0 : D.runTracePrefix (hardFormula n ℓ₀ (by omega) hℓ₀_le_n c) 0 (Nat.zero_le 1)
        (Fin.elim0, Fin.elim0) ≠ 0 := by
      rw [DetSemiObliviousCounter.runTracePrefix_zero, PMF.pure_apply]; simp
    have hc_tr := hc ℓ₀ hℓ₀_mem
    rw [DetSemiObliviousCounter.satisfiesTraceConc_def] at hc_tr
    have hconc := (hc_tr ⟨0, Nat.zero_lt_one⟩ (Fin.elim0, Fin.elim0) htr0).1
    rw [satisfiesSetConc_def] at hconc
    have hNexp : expectedCount (D.stepUnseenSet ⟨0, Nat.zero_lt_one⟩ (Fin.elim0, Fin.elim0)) ℓ₀ =
        (m : ℝ) := by
      rw [expectedCount_def, show D.stepUnseenSet ⟨0, Nat.zero_lt_one⟩ (Fin.elim0, Fin.elim0) = U₀
        from rfl, hU₀_card, show N = m * 2 ^ ℓ₀ from rfl]
      push_cast; have : (2 : ℝ) ^ ℓ₀ ≠ 0 := by positivity
      field_simp
    have h32 := (hconc.2.1 (by rw [hNexp]; exact hm_ge)).2
    have hcard_bad : (2 : ℝ) * (m : ℝ) ≤
        ((U₀ ∩ sol (hardFormula n ℓ₀ (by omega) hℓ₀_le_n c)).card : ℝ) := by exact_mod_cast hc_bad
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    change ((U₀ ∩ sol (hardFormula n ℓ₀ (by omega) hℓ₀_le_n c)).card : ℝ) ≤
      3 / 2 * expectedCount (D.stepUnseenSet ⟨0, Nat.zero_lt_one⟩ (Fin.elim0, Fin.elim0)) ℓ₀ at h32
    linarith
  have hgood_le_sub : μ.real good ≤ 1 - μ.real bad₀ :=
    (measureReal_mono hdisj_bad.subset_compl_right (measure_ne_top μ _)).trans_eq
      (by rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ])
  let H : HashSeed n → (Fin n → Bool) → (Fin ℓ₀ → Bool) := fun c ↦
    boolKWiseHash n ℓ₀ (hashDegree n) (by omega) hℓ₀_le_n c.coeffs
  have hH := hashFamily_boolKWiseHash h16 hℓ₀_le_n
  let Z₁ : ↥U₀ → HashSeed n → Bool := fun u c ↦ decide (H c u.1 = fun _ ↦ false)
  have hZ₁_meas : ∀ u, Measurable (Z₁ u) := fun _ _ _ ↦ trivial
  have hZ₁_ind : IsTuplewiseIndepFun (hashDegree n) Z₁ μ :=
    (hH.isTuplewiseIndepFun.comp (fun _ v ↦ decide (v = fun _ ↦ false))
      (fun _ ↦ measurable_of_countable _)).precomp (fun _ _ h ↦ Subtype.ext h)
  let p : ℝ := ((2 ^ ℓ₀ : ℕ) : ℝ)⁻¹
  have hp0 : 0 ≤ p := by positivity
  have hp₁ : ∀ u, μ {c | Z₁ u c = true} = ENNReal.ofReal p := fun u ↦ by
    have hset : {c | Z₁ u c = true} = {c | H c u.1 = fun _ ↦ false} := by ext c; simp [Z₁]
    rw [hset, hH.measure_eval_eq_inv_card u.1 (fun _ ↦ false),
      show Fintype.card (Fin ℓ₀ → Bool) = 2 ^ ℓ₀ by simp,
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.two_pow_pos ℓ₀)]
    norm_cast
  let ν : Measure (↥U₀ → Fin (2 ^ ℓ₀)) :=
    Measure.pi fun _ ↦ (PMF.uniformFintype (Fin (2 ^ ℓ₀))).toMeasure
  let Z₂ : ↥U₀ → (↥U₀ → Fin (2 ^ ℓ₀)) → Bool := fun u ω ↦ decide (ω u = 0)
  have hZ₂_meas : ∀ u, Measurable (Z₂ u) := fun _ ↦ measurable_of_countable _
  have hZ₂_ind : IsTuplewiseIndepFun (hashDegree n) Z₂ ν :=
    (ProbabilityTheory.iIndepFun_pi (fun (u : ↥U₀) ↦
      (measurable_of_countable (fun x : Fin (2 ^ ℓ₀) ↦ decide (x = 0))).aemeasurable)
      ).isTuplewiseIndepFun (hashDegree n)
  have hp₂ : ∀ u : ↥U₀, ν {ω | Z₂ u ω = true} = ENNReal.ofReal p := fun u ↦ by
    have hset : {ω : ↥U₀ → Fin (2 ^ ℓ₀) | Z₂ u ω = true} =
        Set.univ.pi (fun v ↦ if v = u then {(0 : Fin (2 ^ ℓ₀))} else Set.univ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Z₂, decide_eq_true_eq, Set.mem_univ_pi]
      exact ⟨fun h0 v ↦ by
        split_ifs with hv
        · subst hv; exact h0
        · exact Set.mem_univ _,
        fun hpi ↦ by simpa using hpi u⟩
    rw [hset, Measure.pi_pi]
    have hsingle : ∀ v : ↥U₀,
        (PMF.uniformFintype (Fin (2 ^ ℓ₀))).toMeasure
          (if v = u then {(0 : Fin (2 ^ ℓ₀))} else Set.univ) =
        if v = u then ENNReal.ofReal p else 1 := fun v ↦ by
      split_ifs with hv
      · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
          Fintype.card_fin, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.two_pow_pos ℓ₀)]
        norm_cast
      · exact measure_univ
    simp_rw [hsingle, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  let Usub : Finset ↥U₀ := Finset.univ
  have hUsub_card : Usub.card = N := by simp [Usub, hU₀_card]
  let f : ℕ → ℝ := fun s ↦ if 2 * m ≤ s then 1 else 0
  have hint_diff := integral_newtonPoly_choose_eq Z₁ Z₂ hZ₁_meas hZ₂_meas hZ₁_ind hZ₂_ind
    hp₁ hp₂ hp0 Usub (hUsub_card ▸ hk_le_N) f (fun s ↦ by dsimp [f]; split_ifs <;> norm_num)
  have hS₁_eq : ∀ c, (Usub.filter fun u ↦ Z₁ u c = true).card =
      (U₀ ∩ sol (hardFormula n ℓ₀ (by omega) hℓ₀_le_n c)).card := fun c ↦
    Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ by
        simp only [Usub, Finset.mem_filter, Finset.mem_univ, true_and, Z₁, decide_eq_true_eq] at hu
        exact Finset.mem_inter.mpr ⟨u.2, by simpa [sol_hardFormula, H] using hu⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ by
        rw [Finset.mem_inter, sol_hardFormula] at hx
        exact ⟨⟨x, hx.1⟩, by simpa [Usub, Z₁, H] using (Finset.mem_filter.mp hx.2).2, rfl⟩)
  have hS₂_eq : ∀ ω : ↥U₀ → Fin (2 ^ ℓ₀), (Usub.filter fun u ↦ Z₂ u ω = true).card =
      (U₀.filter fun x ↦ ∃ hx : x ∈ U₀, ω ⟨x, hx⟩ = 0).card := fun ω ↦
    Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ by
        simp only [Usub, Finset.mem_filter, Finset.mem_univ, true_and, Z₂, decide_eq_true_eq] at hu
        exact Finset.mem_filter.mpr ⟨u.2, u.2, hu⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ by
        obtain ⟨hxU, _, h0⟩ := Finset.mem_filter.mp hx
        exact ⟨⟨x, hxU⟩, by simpa [Usub, Z₂] using h0, rfl⟩)
  have hint₁_eq : ∫ c, f (Usub.filter fun u ↦ Z₁ u c = true).card ∂μ = μ.real bad₀ := by
    have hfn : (fun c ↦ f (Usub.filter fun u ↦ Z₁ u c = true).card) =
        bad₀.indicator (fun _ ↦ 1) := by
      funext c; rw [Set.indicator_apply]; dsimp [f, bad₀]; rw [hS₁_eq c]
    rw [hfn, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
  let bad_iid : Set (↥U₀ → Fin (2 ^ ℓ₀)) :=
    {ω | 2 * m ≤ (U₀.filter fun x ↦ ∃ hx : x ∈ U₀, ω ⟨x, hx⟩ = 0).card}
  have hint₂_eq : ∫ ω, f (Usub.filter fun u ↦ Z₂ u ω = true).card ∂ν = ν.real bad_iid := by
    have hfn : (fun ω ↦ f (Usub.filter fun u ↦ Z₂ u ω = true).card) =
        bad_iid.indicator (fun _ ↦ 1) := by
      funext ω; rw [Set.indicator_apply]; dsimp [f, bad_iid]; rw [hS₂_eq ω]
    rw [hfn, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
  rw [hint₁_eq, hint₂_eq] at hint_diff
  have hiid_lb := iid_exact_count_lower_bound U₀ m ℓ₀ hm_pos h2m_le hU₀_card hℓ₀_ge8
  let k := hashDegree n
  have hk_pos : 1 ≤ k := le_trans (by decide) (two_le_hashDegree h16)
  have hk_ge : (Real.log (n : ℝ)) ^ (9 : ℕ) / 2 ≤ (k : ℝ) := by
    have hfl : (Real.log (n : ℝ)) ^ (9 : ℕ) - 1 ≤ (k : ℝ) := by
      have := Nat.lt_floor_add_one ((Real.log (n : ℝ)) ^ (9 : ℕ))
      dsimp [k]; rw [hashDegree_def]; linarith
    have hpow9 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ (9 : ℕ) :=
      (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (9 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hlog10 9)
    linarith
  have hNp_eq : (N : ℝ) * p = (m : ℝ) := by
    dsimp [N, p]; push_cast
    have : (2 : ℝ) ^ ℓ₀ ≠ 0 := by positivity
    field_simp
  have hch_bound : (Usub.card.choose k : ℝ) * p ^ k ≤
      ((4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k / (4 : ℝ) ^ k := by
    have h1 : (Usub.card.choose k : ℝ) ≤ ((Usub.card : ℝ) ^ k) / (k.factorial : ℝ) := by
      have hnat : Usub.card.choose k * k.factorial ≤ Usub.card ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow Usub.card k
      rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
      exact_mod_cast hnat
    have hfac_lb : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
      have hexp := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
      rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)] at hexp
      rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) k), ← Real.exp_nat_mul, mul_one, mul_comm]
      exact hexp
    have hdiv : ((Usub.card : ℝ) ^ k) / (k.factorial : ℝ) ≤
        ((Usub.card : ℝ) / ((k : ℝ) / Real.exp 1)) ^ k := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_lb
    have hmul : (Usub.card : ℝ) / ((k : ℝ) / Real.exp 1) * p =
        (Real.exp 1 * (m : ℝ)) / (k : ℝ) := by
      rw [hUsub_card, ← hNp_eq]
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have heR : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp
    calc (Usub.card.choose k : ℝ) * p ^ k
        ≤ ((Usub.card : ℝ) / ((k : ℝ) / Real.exp 1)) ^ k * p ^ k :=
          mul_le_mul_of_nonneg_right (h1.trans hdiv) (by positivity)
      _ = ((Usub.card : ℝ) / ((k : ℝ) / Real.exp 1) * p) ^ k := by rw [← mul_pow]
      _ = ((Real.exp 1 * (m : ℝ)) / (k : ℝ)) ^ k := by rw [hmul]
      _ = ((4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k / (4 : ℝ) ^ k := by
          have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
          rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow]; field_simp
  have hdiff_bound : 2 * (4 : ℝ) ^ k * (Usub.card.choose k : ℝ) * p ^ k ≤
      2 * ((4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    calc 2 * (4 : ℝ) ^ k * (Usub.card.choose k : ℝ) * p ^ k
        = 2 * (4 : ℝ) ^ k * ((Usub.card.choose k : ℝ) * p ^ k) := by ring
      _ ≤ 2 * (4 : ℝ) ^ k * (((4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k / (4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hch_bound (by positivity)
      _ = 2 * ((4 : ℝ) * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by field_simp
  obtain ⟨hk_err, hiid_big⟩ :=
    counterexample_tail_bounds hC hn_pos hlog10 hlogC hm_ge hm_le_add1 hk_ge
  have herr_small : (n : ℝ) ^ (-2 * (Real.log (n : ℝ)) ^ (4 : ℕ)) ≤
      (1 : ℝ) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) := by
    rw [one_div, Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by nlinarith [pow_nonneg hlog_pos.le 4])
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) :=
    Real.rpow_pos_of_pos hn_pos _
  have hdiff_le : ν.real bad_iid - μ.real bad₀ ≤
      2 * (4 : ℝ) ^ k * (Usub.card.choose k : ℝ) * p ^ k := by
    linarith [(abs_le.mp hint_diff).1]
  have hbad0_ge : (2 * C + 2) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) ≤ μ.real bad₀ := by
    have hiid_lb' : (1 / (Real.exp 1 * (2 * m : ℝ))) * ((0.48 * Real.exp 1) ^ (2 * m)) *
        Real.exp (-1.1 * (m : ℝ)) ≤ ν.real bad_iid := hiid_lb
    have hcomb : (4 * C + 4) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) -
        1 / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) ≤ μ.real bad₀ := by
      linarith [hiid_big, hiid_lb', hdiff_le, hdiff_bound.trans (hk_err.trans herr_small)]
    have hsub_le : (2 * C + 2) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) ≤
        (4 * C + 4) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) -
          1 / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hpow_pos.le
    exact hsub_le.trans hcomb
  linarith [hgood_le_sub, hbad0_ge,
    div_lt_div_of_pos_right (by linarith : C < 2 * C + 2) hpow_pos]

end Counterexample

end Papers.arxiv_2306_10281

end
