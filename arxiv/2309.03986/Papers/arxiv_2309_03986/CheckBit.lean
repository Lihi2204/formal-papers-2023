module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03986.Defs
public import Papers.arxiv_2309_03986.SequentialPolicy
public import Papers.arxiv_2309_03986.Subroutines

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Papers.arxiv_2309_03986.SeqCompose

/-!
# Explicit `SeqStrategy` Realizations of `CheckBit` and `NoisyCompare`

This module constructs the actual sequential adaptive algorithms `\textsc{CheckBit}` (Algorithm 1)
and `\textsc{NoisyCompare}` (Algorithm 4) as genuine `SeqStrategy` strategies (`checkBitBayes`,
`checkBitWalkFrom`, `checkBitWalkStrategy`, `checkBitSeq`, and `noisyCompareSeq`) and establishes
their stopping-time output probabilities and expected query counts directly via finite-horizon
`evalTree` recurrences and the discrete maximum principle on `[-K, K]`.

## Main declarations

- **Sequential strategies**: `netObs`, `checkBitWalkFrom`, `checkBitWalkStrategy`, `checkBitBayes`,
  `checkBitSeq`, `noisyCompareSeq`.
- **Bayesian-to-walk equivalence**: `checkBitBayes_eq_checkBitWalkStrategy`.
- **Finite-boundary difference-equation characterization**:
  - `checkBitWalkFrom_evalTree_succ_of_abs_lt`, `checkBitWalkFrom_evalTree_of_le_abs`,
  - `checkBitWalkFrom_ennrealExpectedTotalQueries_ne_top`,
  - `checkBitWalkFrom_sum_outputProb_eq_one`,
  - `checkBitWalkFrom_outputProb_false_of_one_sub`,
  - `checkBitWalkFrom_outputProb_true_of_lt_half`,
  - `checkBitWalkFrom_expectedTotalQueries_of_one_sub`,
  - `checkBitWalkFrom_expectedTotalQueries_of_lt_half`.
- **Exact Algorithm 1 & Algorithm 4 performance (Lemmas 3.1 & 4.1)**:
  - `checkBitBayes_errorProb_eq`, `checkBitBayes_expectedTotalQueries_eq`,
  - `checkBitSeq_errorProb_eq`, `checkBitSeq_expectedTotalQueries_eq`,
  - `checkBitSeq_lemma_check_bit`,
  - `noisyCompareSeq_errorProb_eq`, `noisyCompareSeq_expectedTotalQueries_eq`,
  - `noisyCompareSeq_lemma_noisy_compare`.

## Source correspondence

- `journal_paper.tex`:
  - Section 3.2, Algorithm 1 and Lemma 3.1.
  - Section 4.2, Algorithm 4 and Lemma 4.1.

## Formalization Notes

None.
-/

public section

open Filter Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Net Observation Walk and Sequential `CheckBit` / `NoisyCompare` Strategies -/

/-- Net difference `(# true observations) - (# false observations)` along query history `hist`. -/
def netObs {Q : Type*} (hist : List (Q × Bool)) : ℤ :=
  hist.foldl (fun acc qb ↦ if qb.snd then acc + 1 else acc - 1) 0

@[simp]
theorem netObs_nil {Q : Type*} : netObs ([] : List (Q × Bool)) = 0 := (rfl)

private lemma foldl_step_eq_add_netObs {Q : Type*} (hist : List (Q × Bool)) (a : ℤ) :
    hist.foldl (fun acc qb ↦ if qb.snd then acc + 1 else acc - 1) a = a + netObs hist := by
  induction hist generalizing a with
  | nil => simp [netObs]
  | cons qb rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    conv_rhs => rw [netObs]; simp only [List.foldl_cons]; rw [ih]
    split_ifs <;> ring

theorem netObs_cons {Q : Type*} (qb : Q × Bool) (hist : List (Q × Bool)) :
    netObs (qb :: hist) = (if qb.snd then 1 else -1) + netObs hist := by
  conv_lhs => rw [netObs]; simp only [List.foldl_cons]
  rw [foldl_step_eq_add_netObs]
  split_ifs <;> ring

/-- Random-walk formulation of `\textsc{CheckBit}` / `\textsc{NoisyCompare}` starting at net
log-odds step `d₀ : ℤ` with symmetric absorbing barriers `±K`. -/
def checkBitWalkFrom (K : ℕ) (d₀ : ℤ) : SeqStrategy Unit Bool where
  step := fun hist ↦
    let d := d₀ + netObs hist
    if |d| < (K : ℤ) then Sum.inl ()
    else Sum.inr (decide ((K : ℤ) ≤ d))

/-- Canonical random-walk strategy starting from `d₀ = 0` (prior `α₀ = 1/2`) with barrier `K`. -/
def checkBitWalkStrategy (K : ℕ) : SeqStrategy Unit Bool :=
  checkBitWalkFrom K 0

/-- Literal Bayesian-posterior formulation of Algorithm 1 (`\textsc{CheckBit}`) and Algorithm 4
(`\textsc{NoisyCompare}`):
starts at prior `α = 1/2`, updates `α ← bayesUpdate p obs α` after each query observation, and
halts as soon as `α ∉ (δ, 1 - δ)`. -/
noncomputable def checkBitBayes (δ p : ℝ) : SeqStrategy Unit Bool where
  step := fun hist ↦
    let α := hist.foldl (fun a qb ↦ bayesUpdate p qb.snd a) (1 / 2)
    @ite _ (α ∈ Set.Ioo δ (1 - δ)) (Classical.propDecidable _)
      (Sum.inl ()) (Sum.inr (@decide (1 - δ ≤ α) (Classical.propDecidable _)))

/-- Single-bit sequential strategy `\textsc{CheckBit}(x_i, δ, p)` on coordinate `i : Fin n`. -/
noncomputable def checkBitSeq {n : ℕ} (δ p : ℝ) (i : Fin n) : SeqStrategy (Fin n) Bool :=
  SeqStrategy.liftSingleQuery i (checkBitBayes δ p)

/-- Pairwise comparison strategy `\textsc{NoisyCompare}(x_i, x_j, δ, p)` on pair `(i, j)`. -/
noncomputable def noisyCompareSeq {n : ℕ} (δ p : ℝ) (i j : Fin n) :
    SeqStrategy (Fin n × Fin n) Bool :=
  SeqStrategy.liftSingleQuery (i, j) (checkBitBayes δ p)

private lemma foldl_bayesUpdate_eq_checkBitPosterior {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hist : List (Unit × Bool)) (d₀ : ℤ) :
    hist.foldl (fun a qb ↦ bayesUpdate p qb.snd a) (checkBitPosterior p d₀) =
      checkBitPosterior p (d₀ + netObs hist) := by
  induction hist generalizing d₀ with
  | nil => simp [netObs]
  | cons qb rest ih =>
    simp only [List.foldl_cons, netObs_cons]
    cases hb : qb.snd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bayesUpdate_false_checkBitPosterior hp0 hp1 d₀, ih (d₀ - 1)]
      congr 1; ring
    · simp only [↓reduceIte]
      rw [bayesUpdate_true_checkBitPosterior hp0 hp1 d₀, ih (d₀ + 1)]
      congr 1; ring

/-- Exact equivalence between the literal Bayesian-posterior Algorithm 1 / Algorithm 4 strategy
`checkBitBayes δ p` and the symmetric integer-barrier walk `checkBitWalkStrategy
(checkBitThreshold δ p)` for `δ, p ∈ (0, 1/2)`. -/
theorem checkBitBayes_eq_checkBitWalkStrategy {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    checkBitBayes δ p = checkBitWalkStrategy (checkBitThreshold δ p) := by
  have hp1 : p < 1 := by linarith
  refine congrArg SeqStrategy.mk (funext fun hist ↦ ?_)
  dsimp only [checkBitBayes, checkBitWalkStrategy, checkBitWalkFrom]
  have hfold :
      hist.foldl (fun a qb ↦ bayesUpdate p qb.snd a) (1 / 2) =
        checkBitPosterior p (0 + netObs hist) := by
    rw [← checkBitPosterior_zero p]
    exact foldl_bayesUpdate_eq_checkBitPosterior hp0 hp1 hist 0
  rw [hfold, checkBitPosterior_mem_Ioo_iff hδ0 hδ12 hp0 hp12,
    one_sub_le_checkBitPosterior_iff hδ0 hδ12 hp0 hp12]
  simp

/-! ### Finite-Horizon `evalTree` Recurrences and Discrete Maximum Principle -/

private lemma checkBitWalkFrom_evalTreeAux_cons (K : ℕ) (d₀ : ℤ) (r : Bool) :
    ∀ (n : ℕ) (hist : List (Unit × Bool)),
      (checkBitWalkFrom K d₀).evalTreeAux (((), r) :: hist) n =
        (checkBitWalkFrom K (d₀ + if r then 1 else -1)).evalTreeAux hist n
  | 0, hist => by
    rw [SeqStrategy.evalTreeAux_zero, SeqStrategy.evalTreeAux_zero]
  | n + 1, hist => by
    rw [SeqStrategy.evalTreeAux_succ, SeqStrategy.evalTreeAux_succ]
    have hstep :
        (checkBitWalkFrom K d₀).step (((), r) :: hist) =
          (checkBitWalkFrom K (d₀ + if r then 1 else -1)).step hist := by
      dsimp only [checkBitWalkFrom]
      rw [netObs_cons, add_assoc]
    rw [hstep]
    cases (checkBitWalkFrom K (d₀ + if r then 1 else -1)).step hist with
    | inr b => rfl
    | inl u =>
      dsimp only
      rw [List.cons_append, List.cons_append,
        checkBitWalkFrom_evalTreeAux_cons K d₀ r n (hist ++ [(u, false)]),
        checkBitWalkFrom_evalTreeAux_cons K d₀ r n (hist ++ [(u, true)])]

theorem checkBitWalkFrom_evalTree_succ_of_abs_lt {K : ℕ} {d : ℤ} (hd : |d| < (K : ℤ))
    (n : ℕ) :
    (checkBitWalkFrom K d).evalTree (n + 1) =
      QueryTree.node ()
        ((checkBitWalkFrom K (d - 1)).evalTree n)
        ((checkBitWalkFrom K (d + 1)).evalTree n) := by
  rw [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_succ]
  have hst : (checkBitWalkFrom K d).step [] = Sum.inl () := by
    simp [checkBitWalkFrom, hd]
  rw [hst]
  dsimp only
  rw [List.nil_append, List.nil_append,
    checkBitWalkFrom_evalTreeAux_cons K d false n [],
    checkBitWalkFrom_evalTreeAux_cons K d true n []]
  simp only [Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg, SeqStrategy.evalTree_def]

theorem checkBitWalkFrom_evalTree_of_le_abs {K : ℕ} {d : ℤ} (hd : (K : ℤ) ≤ |d|)
    {n : ℕ} (hn : 1 ≤ n) :
    (checkBitWalkFrom K d).evalTree n = QueryTree.leaf (some (decide ((K : ℤ) ≤ d))) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_succ]
    have hnot : ¬ |d| < (K : ℤ) := not_lt.mpr hd
    have hst : (checkBitWalkFrom K d).step [] = Sum.inr (decide ((K : ℤ) ≤ d)) := by
      simp [checkBitWalkFrom, hnot]
    rw [hst]

private lemma checkBitWalkFrom_outputProb_of_ge (K : ℕ) {d : ℤ} (hd : (K : ℤ) ≤ d)
    {ν : Unit → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (b : Bool) :
    (checkBitWalkFrom K d).outputProb ν b = if b then 1 else 0 := by
  have hle : (K : ℤ) ≤ |d| := hd.trans (le_abs_self d)
  refine (checkBitWalkFrom K d).outputProb_eq_of_tendsto hν b ?_
  have hdec : decide ((K : ℤ) ≤ d) = true := decide_eq_true hd
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [checkBitWalkFrom_evalTree_of_le_abs hle hn, QueryTree.outputProb_leaf, hdec]
  cases b <;> simp

private lemma checkBitWalkFrom_outputProb_of_le_neg {K : ℕ} (hK : 1 ≤ K) {d : ℤ}
    (hd : d ≤ -(K : ℤ)) {ν : Unit → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (b : Bool) :
    (checkBitWalkFrom K d).outputProb ν b = if b then 0 else 1 := by
  have hle : (K : ℤ) ≤ |d| := by
    have : (K : ℤ) ≤ -d := by omega
    exact this.trans (neg_le_abs d)
  have hnot : ¬ (K : ℤ) ≤ d := by omega
  refine (checkBitWalkFrom K d).outputProb_eq_of_tendsto hν b ?_
  have hdec : decide ((K : ℤ) ≤ d) = false := decide_eq_false hnot
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [checkBitWalkFrom_evalTree_of_le_abs hle hn, QueryTree.outputProb_leaf, hdec]
  cases b <;> simp

private lemma checkBitWalkFrom_outputProb_harmonic {K : ℕ} {d : ℤ} (hd : |d| < (K : ℤ))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    (checkBitWalkFrom K d).outputProb (fun _ ↦ q) b =
      q * (checkBitWalkFrom K (d + 1)).outputProb (fun _ ↦ q) b +
        (1 - q) * (checkBitWalkFrom K (d - 1)).outputProb (fun _ ↦ q) b := by
  have hν : ∀ u : Unit, (fun _ : Unit ↦ q) u ∈ Set.Icc 0 1 := fun _ ↦ ⟨hq0, hq1⟩
  have htL : Tendsto (fun n : ℕ ↦ ((checkBitWalkFrom K d).evalTree (n + 1)).outputProb
      (fun _ ↦ q) (some b)) atTop
      (nhds ((checkBitWalkFrom K d).outputProb (fun _ ↦ q) b)) :=
    ((checkBitWalkFrom K d).tendsto_evalTree_outputProb hν b).comp (tendsto_add_atTop_nat 1)
  have htR : Tendsto (fun n : ℕ ↦
      q * ((checkBitWalkFrom K (d + 1)).evalTree n).outputProb (fun _ ↦ q) (some b) +
        (1 - q) * ((checkBitWalkFrom K (d - 1)).evalTree n).outputProb (fun _ ↦ q) (some b))
      atTop
      (nhds (q * (checkBitWalkFrom K (d + 1)).outputProb (fun _ ↦ q) b +
        (1 - q) * (checkBitWalkFrom K (d - 1)).outputProb (fun _ ↦ q) b)) :=
    (tendsto_const_nhds.mul ((checkBitWalkFrom K (d + 1)).tendsto_evalTree_outputProb hν b)).add
      (tendsto_const_nhds.mul ((checkBitWalkFrom K (d - 1)).tendsto_evalTree_outputProb hν b))
  have heq : ∀ n : ℕ,
      ((checkBitWalkFrom K d).evalTree (n + 1)).outputProb (fun _ ↦ q) (some b) =
        q * ((checkBitWalkFrom K (d + 1)).evalTree n).outputProb (fun _ ↦ q) (some b) +
          (1 - q) * ((checkBitWalkFrom K (d - 1)).evalTree n).outputProb (fun _ ↦ q) (some b) :=
    fun n ↦ by
      rw [checkBitWalkFrom_evalTree_succ_of_abs_lt hd n, QueryTree.outputProb_node]; ring
  simp_rw [heq] at htL
  exact tendsto_nhds_unique htL htR

private lemma discrete_subharmonic_nonpos {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (w : ℤ → ℝ) (hw_upper : w (K : ℤ) ≤ 0) (hw_lower : w (-(K : ℤ)) ≤ 0)
    (hw_sub : ∀ z : ℤ, |z| < (K : ℤ) → w z ≤ q * w (z + 1) + (1 - q) * w (z - 1)) :
    ∀ z : ℤ, |z| ≤ (K : ℤ) → w z ≤ 0 := by
  classical
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := S.exists_max_image w hS_ne
  let T : Finset ℤ := S.filter (fun z ↦ w z = w z₀)
  have hT_ne : T.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨hz₀_mem, rfl⟩⟩
  let z₁ : ℤ := T.max' hT_ne
  have hz₁_T : z₁ ∈ T := T.max'_mem hT_ne
  have hz₁_S : z₁ ∈ S := (Finset.mem_filter.mp hz₁_T).left
  have hz₁_eq : w z₁ = w z₀ := (Finset.mem_filter.mp hz₁_T).right
  have hz₁_icc : -(K : ℤ) ≤ z₁ ∧ z₁ ≤ (K : ℤ) := Finset.mem_Icc.mp hz₁_S
  have hw_le : ∀ z : ℤ, |z| ≤ (K : ℤ) → w z ≤ w z₁ := fun z hz ↦ by
    rw [hz₁_eq]
    exact hz₀_max z (Finset.mem_Icc.mpr (abs_le.mp hz))
  suffices hM : w z₁ ≤ 0 from fun z hz ↦ (hw_le z hz).trans hM
  by_contra! hpos
  have hne_upper : z₁ ≠ (K : ℤ) := fun h ↦ by linarith [h ▸ hw_upper]
  have hne_lower : z₁ ≠ -(K : ℤ) := fun h ↦ by linarith [h ▸ hw_lower]
  have hz₁_lt : |z₁| < (K : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  have hsucc_mem : z₁ + 1 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsucc_lt : w (z₁ + 1) < w z₁ := by
    refine lt_of_le_of_ne (hw_le (z₁ + 1) (abs_le.mpr ⟨by omega, by omega⟩)) ?_
    intro heq
    have hmem : z₁ + 1 ∈ T := Finset.mem_filter.mpr ⟨hsucc_mem, heq.trans hz₁_eq⟩
    have hle := T.le_max' (z₁ + 1) hmem
    change z₁ + 1 ≤ z₁ at hle
    omega
  have hpred_le : w (z₁ - 1) ≤ w z₁ := hw_le (z₁ - 1) (abs_le.mpr ⟨by omega, by omega⟩)
  have hsub := hw_sub z₁ hz₁_lt
  have hq_lt : q * w (z₁ + 1) < q * w z₁ := mul_lt_mul_of_pos_left hsucc_lt hq0
  have h1q_le : (1 - q) * w (z₁ - 1) ≤ (1 - q) * w z₁ :=
    mul_le_mul_of_nonneg_left hpred_le (sub_nonneg.mpr hq1.le)
  linarith

private lemma discrete_harmonic_eq_zero {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (w : ℤ → ℝ) (hw_upper : w (K : ℤ) = 0) (hw_lower : w (-(K : ℤ)) = 0)
    (hw_harm : ∀ z : ℤ, |z| < (K : ℤ) → w z = q * w (z + 1) + (1 - q) * w (z - 1)) :
    ∀ z : ℤ, |z| ≤ (K : ℤ) → w z = 0 := by
  have hle := discrete_subharmonic_nonpos hq0 hq1 w hw_upper.le hw_lower.le
    (fun z hz ↦ (hw_harm z hz).le)
  have hge := discrete_subharmonic_nonpos (K := K) hq0 hq1 (fun z ↦ -w z)
    (by simp [hw_upper]) (by simp [hw_lower])
    (fun z hz ↦ by linarith [hw_harm z hz])
  exact fun z hz ↦ le_antisymm (hle z hz) (by linarith [hge z hz])

private lemma gamblerRuinStepsFrom_nonneg {p : ℝ} {K : ℕ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hK : 0 < K) :
    ∀ z : ℤ, |z| ≤ (K : ℤ) → 0 ≤ gamblerRuinStepsFrom p K z := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hneg := discrete_subharmonic_nonpos (K := K) h1p0 h1p1
    (fun z ↦ -gamblerRuinStepsFrom p K z)
    (by simp [gamblerRuinStepsFrom_upper hp0 hp12 hK])
    (by simp [gamblerRuinStepsFrom_lower hp0 hp12 hK])
    (fun z _ ↦ by
      have hp := gamblerRuinStepsFrom_poisson hp0 hp12 K z
      linarith)
  exact fun z hz ↦ by linarith [hneg z hz]

private lemma evalTree_expectedTotalQueries_le_of_barrier {K : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (B : ℤ → ℝ)
    (hB_nn : ∀ z : ℤ, |z| ≤ (K : ℤ) → 0 ≤ B z)
    (hB_step : ∀ z : ℤ, |z| < (K : ℤ) → 1 + q * B (z + 1) + (1 - q) * B (z - 1) ≤ B z) :
    ∀ (n : ℕ) (z : ℤ), |z| ≤ (K : ℤ) →
      ((checkBitWalkFrom K z).evalTree n).expectedTotalQueries (fun _ ↦ q) ≤ B z
  | 0, z, hz => by
    simp only [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_zero,
      QueryTree.expectedTotalQueries_leaf]
    exact hB_nn z hz
  | n + 1, z, hz => by
    by_cases hzk : (K : ℤ) ≤ |z|
    · rw [checkBitWalkFrom_evalTree_of_le_abs hzk (by omega),
        QueryTree.expectedTotalQueries_leaf]
      exact hB_nn z hz
    · have hz_lt : |z| < (K : ℤ) := not_le.mp hzk
      have hzm : |z - 1| ≤ (K : ℤ) := abs_le.mpr (by have := abs_lt.mp hz_lt; omega)
      have hzp : |z + 1| ≤ (K : ℤ) := abs_le.mpr (by have := abs_lt.mp hz_lt; omega)
      rw [checkBitWalkFrom_evalTree_succ_of_abs_lt hz_lt n, QueryTree.expectedTotalQueries_node]
      have ih_sub := evalTree_expectedTotalQueries_le_of_barrier hq0 hq1 B hB_nn hB_step
        n (z - 1) hzm
      have ih_add := evalTree_expectedTotalQueries_le_of_barrier hq0 hq1 B hB_nn hB_step
        n (z + 1) hzp
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      linarith [mul_le_mul_of_nonneg_left ih_add hq0,
        mul_le_mul_of_nonneg_left ih_sub h1q, hB_step z hz_lt]

/-- Finiteness of the expected query count of `checkBitWalkFrom K d` when `0 < (q : ℝ) ≤ 1`. -/
theorem checkBitWalkFrom_ennrealExpectedTotalQueries_ne_top {K : ℕ} (hK : 1 ≤ K)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (z : ℤ) :
    (checkBitWalkFrom K z).ennrealExpectedTotalQueries (fun _ ↦ (q : ℝ)) ≠ ⊤ := by
  by_cases hzk : (K : ℤ) ≤ |z|
  · have hle :
        (checkBitWalkFrom K z).ennrealExpectedTotalQueries (fun _ ↦ (q : ℝ)) ≤
          ENNReal.ofReal 0 := by
      refine (checkBitWalkFrom K z).ennrealExpectedTotalQueries_le_of_forall _ fun n ↦ ?_
      cases n with
      | zero =>
        simp [SeqStrategy.evalTree_def]
      | succ m =>
        rw [checkBitWalkFrom_evalTree_of_le_abs hzk (by omega),
          QueryTree.expectedTotalQueries_leaf]
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  · have hz_le : |z| ≤ (K : ℤ) := (not_le.mp hzk).le
    set r : ℝ := (q : ℝ)
    rcases lt_trichotomy r (1 / 2) with hlt | heq | hgt
    · let B : ℤ → ℝ := fun y ↦ gamblerRuinStepsFrom r K (-y)
      have hB_nn : ∀ y : ℤ, |y| ≤ (K : ℤ) → 0 ≤ B y := fun y hy ↦
        gamblerRuinStepsFrom_nonneg hq0 hlt hK (-y) (by simpa [abs_neg] using hy)
      have hB_step : ∀ y : ℤ, |y| < (K : ℤ) →
          1 + r * B (y + 1) + (1 - r) * B (y - 1) ≤ B y := fun y _ ↦ by
        dsimp only [B]
        have hp := gamblerRuinStepsFrom_poisson hq0 hlt K (-y)
        rw [show -y + 1 = -(y - 1) by ring, show -y - 1 = -(y + 1) by ring] at hp
        linarith
      have hle :
          (checkBitWalkFrom K z).ennrealExpectedTotalQueries (fun _ ↦ r) ≤
            ENNReal.ofReal (B z) :=
        (checkBitWalkFrom K z).ennrealExpectedTotalQueries_le_of_forall _ fun n ↦
          evalTree_expectedTotalQueries_le_of_barrier
            hq0.le (unitInterval.le_one q) B hB_nn hB_step n z hz_le
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    · let B : ℤ → ℝ := fun y ↦ (K : ℝ) ^ 2 - (y : ℝ) ^ 2
      have hB_nn : ∀ y : ℤ, |y| ≤ (K : ℤ) → 0 ≤ B y := fun y hy ↦ by
        dsimp only [B]
        have hy' : |(y : ℝ)| ≤ (K : ℝ) := by exact_mod_cast hy
        have hsq : (y : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by nlinarith [abs_le.mp hy']
        linarith
      have hB_step : ∀ y : ℤ, |y| < (K : ℤ) →
          1 + r * B (y + 1) + (1 - r) * B (y - 1) ≤ B y := fun y _ ↦ by
        dsimp only [B]
        rw [heq]
        push_cast
        linarith
      have hle :
          (checkBitWalkFrom K z).ennrealExpectedTotalQueries (fun _ ↦ r) ≤
            ENNReal.ofReal (B z) :=
        (checkBitWalkFrom K z).ennrealExpectedTotalQueries_le_of_forall _ fun n ↦
          evalTree_expectedTotalQueries_le_of_barrier
            hq0.le (unitInterval.le_one q) B hB_nn hB_step n z hz_le
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    · let B : ℤ → ℝ := fun y ↦ ((K : ℝ) - y) / (2 * r - 1)
      have hden : 0 < 2 * r - 1 := by linarith
      have hB_nn : ∀ y : ℤ, |y| ≤ (K : ℤ) → 0 ≤ B y := fun y hy ↦ by
        dsimp only [B]
        have hy_le : (y : ℝ) ≤ (K : ℝ) := by exact_mod_cast (abs_le.mp hy).right
        exact div_nonneg (sub_nonneg.mpr hy_le) hden.le
      have hB_step : ∀ y : ℤ, |y| < (K : ℤ) →
          1 + r * B (y + 1) + (1 - r) * B (y - 1) ≤ B y := fun y _ ↦ by
        dsimp only [B]
        push_cast
        have halg :
            1 + r * (((K : ℝ) - ((y : ℝ) + 1)) / (2 * r - 1)) +
              (1 - r) * (((K : ℝ) - ((y : ℝ) - 1)) / (2 * r - 1)) =
                ((K : ℝ) - (y : ℝ)) / (2 * r - 1) := by
          calc
            1 + r * (((K : ℝ) - ((y : ℝ) + 1)) / (2 * r - 1)) +
                (1 - r) * (((K : ℝ) - ((y : ℝ) - 1)) / (2 * r - 1))
              = (2 * r - 1) / (2 * r - 1) +
                  r * (((K : ℝ) - ((y : ℝ) + 1)) / (2 * r - 1)) +
                  (1 - r) * (((K : ℝ) - ((y : ℝ) - 1)) / (2 * r - 1)) := by
                  rw [div_self hden.ne']
            _ = ((K : ℝ) - (y : ℝ)) / (2 * r - 1) := by ring
        exact halg.le
      have hle :
          (checkBitWalkFrom K z).ennrealExpectedTotalQueries (fun _ ↦ r) ≤
            ENNReal.ofReal (B z) :=
        (checkBitWalkFrom K z).ennrealExpectedTotalQueries_le_of_forall _ fun n ↦
          evalTree_expectedTotalQueries_le_of_barrier
            hq0.le (unitInterval.le_one q) B hB_nn hB_step n z hz_le
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- Convergence to zero of the horizon-`n` non-termination probability of `checkBitWalkFrom`,
yielding `outputProb false + outputProb true = 1`. -/
theorem checkBitWalkFrom_sum_outputProb_eq_one {K : ℕ} (hK : 1 ≤ K)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (z : ℤ) :
    (checkBitWalkFrom K z).outputProb (fun _ ↦ (q : ℝ)) false +
      (checkBitWalkFrom K z).outputProb (fun _ ↦ (q : ℝ)) true = 1 := by
  have hν : ∀ u : Unit, (fun _ : Unit ↦ (q : ℝ)) u ∈ Set.Icc 0 1 := fun _ ↦ q.property
  have hfin := checkBitWalkFrom_ennrealExpectedTotalQueries_ne_top hK hq0 z
  have hbound : ∀ n : ℕ,
      (n : ℝ) * ((checkBitWalkFrom K z).evalTree n).outputProb (fun _ ↦ (q : ℝ)) none ≤
        (checkBitWalkFrom K z).expectedTotalQueries (fun _ ↦ (q : ℝ)) := fun n ↦ by
    have h1 : (n : ℝ) * ((checkBitWalkFrom K z).evalTree n).outputProb (fun _ ↦ (q : ℝ)) none ≤
        ((checkBitWalkFrom K z).evalTree n).expectedTotalQueries (fun _ ↦ (q : ℝ)) := by
      rw [SeqStrategy.evalTree_def]
      exact (checkBitWalkFrom K z).nat_mul_outputProb_none_le_expectedTotalQueries hν n []
    exact h1.trans ((checkBitWalkFrom K z).evalTree_expectedTotalQueries_le _ n hfin)
  have hdiv_tendsto :
      Tendsto (fun n : ℕ ↦ (checkBitWalkFrom K z).expectedTotalQueries (fun _ ↦ (q : ℝ)) / (n : ℝ))
        atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnone :
      Tendsto (fun n : ℕ ↦ ((checkBitWalkFrom K z).evalTree n).outputProb (fun _ ↦ (q : ℝ)) none)
        atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      ((checkBitWalkFrom K z).evalTree n).outputProb_nonneg hν none) ?_ hdiv_tendsto
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (le_div_iff₀' hn_pos).mpr (hbound n)
  have hsum_enn := (checkBitWalkFrom K z).sum_ennrealOutputProb_eq_one_of_tendsto_none hν hnone
  have hsum_real :
      ∑ b : Bool, (checkBitWalkFrom K z).outputProb (fun _ ↦ (q : ℝ)) b = 1 := by
    simp_rw [SeqStrategy.outputProb_def]
    rw [← ENNReal.toReal_sum (fun b _ ↦ (checkBitWalkFrom K z).ennrealOutputProb_ne_top hν b),
      hsum_enn, ENNReal.toReal_one]
  rwa [Fintype.sum_bool, add_comm] at hsum_real

private lemma checkBitWalkFrom_expectedTotalQueries_of_le_abs {K : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {z : ℤ} (hz : (K : ℤ) ≤ |z|) :
    (checkBitWalkFrom K z).expectedTotalQueries (fun _ ↦ q) = 0 := by
  have hν : ∀ u : Unit, (fun _ : Unit ↦ q) u ∈ Set.Icc 0 1 := fun _ ↦ ⟨hq0, hq1⟩
  refine (checkBitWalkFrom K z).expectedTotalQueries_eq_of_tendsto hν le_rfl ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [checkBitWalkFrom_evalTree_of_le_abs hz hn, QueryTree.expectedTotalQueries_leaf]

private lemma tendsto_evalTree_expectedTotalQueries_of_ne_top {K : ℕ} (hK : 1 ≤ K)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (z : ℤ) :
    Tendsto (fun n : ℕ ↦
        ((checkBitWalkFrom K z).evalTree n).expectedTotalQueries (fun _ ↦ (q : ℝ)))
      atTop (nhds ((checkBitWalkFrom K z).expectedTotalQueries (fun _ ↦ (q : ℝ)))) := by
  have hν : ∀ u : Unit, (fun _ : Unit ↦ (q : ℝ)) u ∈ Set.Icc 0 1 := fun _ ↦ q.property
  have hfin := checkBitWalkFrom_ennrealExpectedTotalQueries_ne_top hK hq0 z
  have hbdd : BddAbove (Set.range fun n : ℕ ↦
      ((checkBitWalkFrom K z).evalTree n).expectedTotalQueries (fun _ ↦ (q : ℝ))) :=
    ⟨(checkBitWalkFrom K z).expectedTotalQueries (fun _ ↦ (q : ℝ)),
      by rintro _ ⟨n, rfl⟩; exact (checkBitWalkFrom K z).evalTree_expectedTotalQueries_le _ n hfin⟩
  have ht := tendsto_atTop_ciSup
    ((checkBitWalkFrom K z).evalTree_expectedTotalQueries_mono hν) hbdd
  have hL : (checkBitWalkFrom K z).expectedTotalQueries (fun _ ↦ (q : ℝ)) = ⨆ n : ℕ,
      ((checkBitWalkFrom K z).evalTree n).expectedTotalQueries (fun _ ↦ (q : ℝ)) :=
    (checkBitWalkFrom K z).expectedTotalQueries_eq_of_tendsto hν
      (le_ciSup_of_le hbdd 0
        ((checkBitWalkFrom K z).evalTree 0 |>.expectedTotalQueries_nonneg hν))
      ht
  exact hL ▸ ht

private lemma checkBitWalkFrom_expectedTotalQueries_poisson {K : ℕ} (hK : 1 ≤ K)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) {d : ℤ} (hd : |d| < (K : ℤ)) :
    (checkBitWalkFrom K d).expectedTotalQueries (fun _ ↦ (q : ℝ)) =
      1 + (q : ℝ) * (checkBitWalkFrom K (d + 1)).expectedTotalQueries (fun _ ↦ (q : ℝ)) +
        (1 - (q : ℝ)) * (checkBitWalkFrom K (d - 1)).expectedTotalQueries (fun _ ↦ (q : ℝ)) := by
  have htL := (tendsto_evalTree_expectedTotalQueries_of_ne_top hK hq0 d).comp
    (tendsto_add_atTop_nat 1)
  have htR : Tendsto (fun n : ℕ ↦
      1 + (q : ℝ) * ((checkBitWalkFrom K (d + 1)).evalTree n).expectedTotalQueries
          (fun _ ↦ (q : ℝ)) +
        (1 - (q : ℝ)) * ((checkBitWalkFrom K (d - 1)).evalTree n).expectedTotalQueries
          (fun _ ↦ (q : ℝ)))
      atTop (nhds (1 + (q : ℝ) * (checkBitWalkFrom K (d + 1)).expectedTotalQueries
          (fun _ ↦ (q : ℝ)) +
        (1 - (q : ℝ)) * (checkBitWalkFrom K (d - 1)).expectedTotalQueries
          (fun _ ↦ (q : ℝ)))) :=
    (tendsto_const_nhds.add
      (tendsto_const_nhds.mul
        (tendsto_evalTree_expectedTotalQueries_of_ne_top hK hq0 (d + 1)))).add
      (tendsto_const_nhds.mul
        (tendsto_evalTree_expectedTotalQueries_of_ne_top hK hq0 (d - 1)))
  have heq : ∀ n : ℕ,
      ((checkBitWalkFrom K d).evalTree (n + 1)).expectedTotalQueries (fun _ ↦ (q : ℝ)) =
        1 + (q : ℝ) * ((checkBitWalkFrom K (d + 1)).evalTree n).expectedTotalQueries
            (fun _ ↦ (q : ℝ)) +
          (1 - (q : ℝ)) * ((checkBitWalkFrom K (d - 1)).evalTree n).expectedTotalQueries
            (fun _ ↦ (q : ℝ)) := fun n ↦ by
    rw [checkBitWalkFrom_evalTree_succ_of_abs_lt hd n, QueryTree.expectedTotalQueries_node]
    ring
  dsimp only [Function.comp_def] at htL
  simp_rw [heq] at htL
  exact tendsto_nhds_unique htL htR

private lemma checkBitWalkFrom_outputProb_eq_of_harmonic {K : ℕ} (hK : 1 ≤ K)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b : Bool) (v : ℤ → ℝ)
    (hv_upper : v (K : ℤ) = if b then 1 else 0)
    (hv_lower : v (-(K : ℤ)) = if b then 0 else 1)
    (hv_harm : ∀ z : ℤ, |z| < (K : ℤ) →
      v z = q * v (z + 1) + (1 - q) * v (z - 1))
    {d : ℤ} (hd : |d| ≤ (K : ℤ)) :
    (checkBitWalkFrom K d).outputProb (fun _ ↦ q) b = v d := by
  have hν : ∀ u : Unit, (fun _ : Unit ↦ q) u ∈ Set.Icc 0 1 := fun _ ↦ ⟨hq0.le, hq1.le⟩
  let u : ℤ → ℝ := fun z ↦ (checkBitWalkFrom K z).outputProb (fun _ ↦ q) b
  have hw := discrete_harmonic_eq_zero hq0 hq1 (fun z ↦ u z - v z)
    (by
      dsimp only [u]
      rw [checkBitWalkFrom_outputProb_of_ge K le_rfl hν b, hv_upper, sub_self])
    (by
      dsimp only [u]
      rw [checkBitWalkFrom_outputProb_of_le_neg hK le_rfl hν b, hv_lower, sub_self])
    (fun z hz ↦ by
      dsimp only [u]
      rw [checkBitWalkFrom_outputProb_harmonic hz hq0.le hq1.le b, hv_harm z hz]
      ring)
    d hd
  exact sub_eq_zero.mp hw

private lemma checkBitWalkFrom_expectedTotalQueries_eq_of_poisson {K : ℕ} (hK : 1 ≤ K)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (v : ℤ → ℝ)
    (hv_upper : v (K : ℤ) = 0) (hv_lower : v (-(K : ℤ)) = 0)
    (hv_poiss : ∀ z : ℤ, |z| < (K : ℤ) →
      1 + (q : ℝ) * v (z + 1) + (1 - (q : ℝ)) * v (z - 1) = v z)
    {d : ℤ} (hd : |d| ≤ (K : ℤ)) :
    (checkBitWalkFrom K d).expectedTotalQueries (fun _ ↦ (q : ℝ)) = v d := by
  let u : ℤ → ℝ := fun z ↦ (checkBitWalkFrom K z).expectedTotalQueries (fun _ ↦ (q : ℝ))
  have hw := discrete_harmonic_eq_zero hq0 hq1 (fun z ↦ u z - v z)
    (by
      dsimp only [u]
      have hzk : (K : ℤ) ≤ |(K : ℤ)| := le_abs_self _
      rw [checkBitWalkFrom_expectedTotalQueries_of_le_abs (unitInterval.nonneg q)
        (unitInterval.le_one q) hzk, hv_upper, sub_self])
    (by
      dsimp only [u]
      have hzk : (K : ℤ) ≤ |-(K : ℤ)| := by rw [abs_neg]; exact le_abs_self _
      rw [checkBitWalkFrom_expectedTotalQueries_of_le_abs (unitInterval.nonneg q)
        (unitInterval.le_one q) hzk, hv_lower, sub_self])
    (fun z hz ↦ by
      dsimp only [u]
      rw [checkBitWalkFrom_expectedTotalQueries_poisson hK hq0 hz, ← hv_poiss z hz]
      ring)
    d hd
  exact sub_eq_zero.mp hw

/-- Exact identification of the `false` output probability of `checkBitWalkFrom K d` under step
probability `1 - p` (`p ∈ (0, 1/2)`) with `gamblerRuinErrorFrom p K d` for all `|d| ≤ K`. -/
theorem checkBitWalkFrom_outputProb_false_of_one_sub {K : ℕ} (hK : 1 ≤ K)
    {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) {d : ℤ} (hd : |d| ≤ (K : ℤ)) :
    (checkBitWalkFrom K d).outputProb (fun _ ↦ 1 - p) false = gamblerRuinErrorFrom p K d := by
  have hp1 : p < 1 := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  refine checkBitWalkFrom_outputProb_eq_of_harmonic hK h1p0 h1p1 false
    (gamblerRuinErrorFrom p K) ?_ ?_ (fun z _ ↦ ?_) hd
  · simp [gamblerRuinErrorFrom_upper]
  · simp [gamblerRuinErrorFrom_lower hp0 hp12 hK]
  · have hh := gamblerRuinErrorFrom_harmonic hp0 hp1 K z
    linarith

/-- Exact identification of the `true` output probability of `checkBitWalkFrom K d` under step
probability `p` (`p ∈ (0, 1/2)`) with `gamblerRuinErrorFrom p K (-d)` for all `|d| ≤ K`. -/
theorem checkBitWalkFrom_outputProb_true_of_lt_half {K : ℕ} (hK : 1 ≤ K)
    {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) {d : ℤ} (hd : |d| ≤ (K : ℤ)) :
    (checkBitWalkFrom K d).outputProb (fun _ ↦ p) true = gamblerRuinErrorFrom p K (-d) := by
  have hp1 : p < 1 := by linarith
  refine checkBitWalkFrom_outputProb_eq_of_harmonic hK hp0 hp1 true
    (fun z ↦ gamblerRuinErrorFrom p K (-z)) ?_ ?_ (fun z _ ↦ ?_) hd
  · simp [gamblerRuinErrorFrom_lower hp0 hp12 hK]
  · simp [gamblerRuinErrorFrom_upper]
  · have hh := gamblerRuinErrorFrom_harmonic hp0 hp1 K (-z)
    rw [show -z + 1 = -(z - 1) by ring, show -z - 1 = -(z + 1) by ring] at hh
    linarith

/-- Exact identification of the expected total query count of `checkBitWalkFrom K d` under step
probability `1 - p` (`p ∈ (0, 1/2)`) with `gamblerRuinStepsFrom p K d` for all `|d| ≤ K`. -/
theorem checkBitWalkFrom_expectedTotalQueries_of_one_sub {K : ℕ} (hK : 1 ≤ K)
    {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) {d : ℤ} (hd : |d| ≤ (K : ℤ)) :
    (checkBitWalkFrom K d).expectedTotalQueries (fun _ ↦ 1 - p) =
      gamblerRuinStepsFrom p K d := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  let q : unitInterval := ⟨1 - p, h1p0.le, h1p1.le⟩
  change (checkBitWalkFrom K d).expectedTotalQueries (fun _ ↦ (q : ℝ)) =
    gamblerRuinStepsFrom p K d
  refine checkBitWalkFrom_expectedTotalQueries_eq_of_poisson hK h1p0 h1p1
    (gamblerRuinStepsFrom p K)
    (gamblerRuinStepsFrom_upper hp0 hp12 hK)
    (gamblerRuinStepsFrom_lower hp0 hp12 hK)
    (fun z _ ↦ ?_) hd
  dsimp only [q]
  rw [sub_sub_cancel]
  exact gamblerRuinStepsFrom_poisson hp0 hp12 K z

/-- Exact identification of the expected total query count of `checkBitWalkFrom K d` under step
probability `p` (`p ∈ (0, 1/2)`) with `gamblerRuinStepsFrom p K (-d)` for all `|d| ≤ K`. -/
theorem checkBitWalkFrom_expectedTotalQueries_of_lt_half {K : ℕ} (hK : 1 ≤ K)
    {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) {d : ℤ} (hd : |d| ≤ (K : ℤ)) :
    (checkBitWalkFrom K d).expectedTotalQueries (fun _ ↦ p) =
      gamblerRuinStepsFrom p K (-d) := by
  have hp1 : p < 1 := by linarith
  let q : unitInterval := ⟨p, hp0.le, hp1.le⟩
  change (checkBitWalkFrom K d).expectedTotalQueries (fun _ ↦ (q : ℝ)) =
    gamblerRuinStepsFrom p K (-d)
  refine checkBitWalkFrom_expectedTotalQueries_eq_of_poisson hK hp0 hp1
    (fun z ↦ gamblerRuinStepsFrom p K (-z))
    (gamblerRuinStepsFrom_lower hp0 hp12 hK)
    (by simp [gamblerRuinStepsFrom_upper hp0 hp12 hK])
    (fun z _ ↦ ?_) hd
  have hp := gamblerRuinStepsFrom_poisson hp0 hp12 K (-z)
  rw [show -z + 1 = -(z - 1) by ring, show -z - 1 = -(z + 1) by ring] at hp
  dsimp only [q]
  linarith

/-! ### Exact Algorithm 1 (`CheckBit`) and Algorithm 4 (`NoisyCompare`) Formulas -/

/-- Exact error probability of the literal Bayesian strategy `checkBitBayes δ p` on input `b`:
`(checkBitBayes δ p).errorProb (fun _ ↦ bscBitParam p b) b = checkBitErrorProb δ p`. -/
theorem checkBitBayes_errorProb_eq {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (b : Bool) :
    (checkBitBayes δ p).errorProb (fun _ ↦ bscBitParam p b) b = checkBitErrorProb δ p := by
  rw [checkBitBayes_eq_checkBitWalkStrategy hδ0 hδ12 hp0 hp12]
  have hp1 : p < 1 := by linarith
  have hK := checkBitThreshold_pos hδ0 hδ12 hp0 hp12
  set K : ℕ := checkBitThreshold δ p
  have h0_le : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  cases b
  · rw [bscBitParam_false]
    let q : unitInterval := ⟨p, hp0.le, hp1.le⟩
    have hsum := checkBitWalkFrom_sum_outputProb_eq_one hK (q := q) hp0 0
    have herr : (checkBitWalkStrategy K).errorProb (fun _ ↦ p) false =
        (checkBitWalkStrategy K).outputProb (fun _ ↦ p) true := by
      rw [SeqStrategy.errorProb_def]
      dsimp only [checkBitWalkStrategy]
      dsimp only [q] at hsum
      linarith
    rw [herr]
    change (checkBitWalkFrom K 0).outputProb (fun _ ↦ p) true = checkBitErrorProb δ p
    rw [checkBitWalkFrom_outputProb_true_of_lt_half hK hp0 hp12 h0_le, neg_zero]
    exact gamblerRuinErrorFrom_zero_eq_checkBitErrorProb hδ0 hδ12 hp0 hp12
  · rw [bscBitParam_true]
    have h1p0 : 0 < 1 - p := by linarith
    have h1p1 : 1 - p < 1 := by linarith
    let q : unitInterval := ⟨1 - p, h1p0.le, h1p1.le⟩
    have hsum := checkBitWalkFrom_sum_outputProb_eq_one hK (q := q) h1p0 0
    have herr : (checkBitWalkStrategy K).errorProb (fun _ ↦ 1 - p) true =
        (checkBitWalkStrategy K).outputProb (fun _ ↦ 1 - p) false := by
      rw [SeqStrategy.errorProb_def]
      dsimp only [checkBitWalkStrategy]
      dsimp only [q] at hsum
      linarith
    rw [herr]
    change (checkBitWalkFrom K 0).outputProb (fun _ ↦ 1 - p) false = checkBitErrorProb δ p
    rw [checkBitWalkFrom_outputProb_false_of_one_sub hK hp0 hp12 h0_le]
    exact gamblerRuinErrorFrom_zero_eq_checkBitErrorProb hδ0 hδ12 hp0 hp12

/-- Exact expected query count of the literal Bayesian strategy `checkBitBayes δ p` on input `b`:
`(checkBitBayes δ p).expectedTotalQueries (fun _ ↦ bscBitParam p b) = checkBitExpectedQueries δ p`.
-/
theorem checkBitBayes_expectedTotalQueries_eq {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (b : Bool) :
    (checkBitBayes δ p).ennrealExpectedTotalQueries (fun _ ↦ bscBitParam p b) ≠ ⊤ ∧
    (checkBitBayes δ p).expectedTotalQueries (fun _ ↦ bscBitParam p b) =
      checkBitExpectedQueries δ p := by
  rw [checkBitBayes_eq_checkBitWalkStrategy hδ0 hδ12 hp0 hp12]
  have hp1 : p < 1 := by linarith
  have hK := checkBitThreshold_pos hδ0 hδ12 hp0 hp12
  set K : ℕ := checkBitThreshold δ p
  have h0_le : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  cases b
  · rw [bscBitParam_false]
    let q : unitInterval := ⟨p, hp0.le, hp1.le⟩
    refine ⟨checkBitWalkFrom_ennrealExpectedTotalQueries_ne_top hK (q := q) hp0 0, ?_⟩
    change (checkBitWalkFrom K 0).expectedTotalQueries (fun _ ↦ p) =
      checkBitExpectedQueries δ p
    rw [checkBitWalkFrom_expectedTotalQueries_of_lt_half hK hp0 hp12 h0_le, neg_zero]
    exact gamblerRuinStepsFrom_zero_eq_checkBitExpectedQueries hδ0 hδ12 hp0 hp12
  · rw [bscBitParam_true]
    have h1p0 : 0 < 1 - p := by linarith
    have h1p1 : 1 - p < 1 := by linarith
    let q : unitInterval := ⟨1 - p, h1p0.le, h1p1.le⟩
    refine ⟨checkBitWalkFrom_ennrealExpectedTotalQueries_ne_top hK (q := q) h1p0 0, ?_⟩
    change (checkBitWalkFrom K 0).expectedTotalQueries (fun _ ↦ 1 - p) =
      checkBitExpectedQueries δ p
    rw [checkBitWalkFrom_expectedTotalQueries_of_one_sub hK hp0 hp12 h0_le]
    exact gamblerRuinStepsFrom_zero_eq_checkBitExpectedQueries hδ0 hδ12 hp0 hp12

/-- **Algorithm 1 & Lemma 3.1** for the
actual lifted coordinate strategy `checkBitSeq δ p i : SeqStrategy (Fin n) Bool` under `orQueryEnv
p x`. -/
theorem checkBitSeq_errorProb_eq {n : ℕ} {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → Bool) (i : Fin n) :
    (checkBitSeq δ p i).errorProb (orQueryEnv p x) (x i) = checkBitErrorProb δ p := by
  rw [checkBitSeq, SeqStrategy.errorProb_def, SeqStrategy.outputProb_liftSingleQuery]
  have hor : (fun _ : Unit ↦ orQueryEnv p x i) = fun _ : Unit ↦ bscBitParam p (x i) :=
    funext fun _ ↦ orQueryEnv_def p x i
  rw [hor, ← SeqStrategy.errorProb_def]
  exact checkBitBayes_errorProb_eq hδ0 hδ12 hp0 hp12 (x i)

theorem checkBitSeq_expectedTotalQueries_eq {n : ℕ} {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → Bool) (i : Fin n) :
    (checkBitSeq δ p i).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
    (checkBitSeq δ p i).expectedTotalQueries (orQueryEnv p x) = checkBitExpectedQueries δ p := by
  rw [checkBitSeq, SeqStrategy.ennrealExpectedTotalQueries_liftSingleQuery,
    SeqStrategy.expectedTotalQueries_liftSingleQuery]
  have hor : (fun _ : Unit ↦ orQueryEnv p x i) = fun _ : Unit ↦ bscBitParam p (x i) :=
    funext fun _ ↦ orQueryEnv_def p x i
  rw [hor]
  exact checkBitBayes_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 (x i)

/-- **Algorithm 1 (`CheckBit`) Lemma 3.1 on the actual `SeqStrategy` / `RandSeqPolicy`**:
for every `x : Fin n → Bool` and coordinate `i : Fin n`, `checkBitSeq δ p i` estimates `x i` with
error probability at most `δ` and expected queries at most `⌈log((1-δ)/δ)/log((1-p)/p)⌉ / (1-2p) ≤
log(1/δ)/D_KL(p‖1-p) + 1/(1-2p)`. -/
theorem checkBitSeq_lemma_check_bit {n : ℕ} {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → Bool) (i : Fin n) :
    (checkBitSeq δ p i).errorProb (orQueryEnv p x) (x i) ≤ δ ∧
    (checkBitSeq δ p i).expectedTotalQueries (orQueryEnv p x) ≤
      (checkBitThreshold δ p : ℝ) / (1 - 2 * p) ∧
    (checkBitSeq δ p i).expectedTotalQueries (orQueryEnv p x) ≤
      Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p) ∧
    (checkBitSeq δ p i).expectedTotalQueries (orQueryEnv p x) ≤
      2 / (1 - Real.binEntropy p) + 3 * Real.log (1 / δ) / bscKL p := by
  obtain ⟨_, hcb_err, _, hcb_q1, hcb_q2, hcb_q3⟩ :=
    checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  rw [checkBitSeq_errorProb_eq hδ0 hδ12 hp0 hp12 x i,
    (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x i).right]
  exact ⟨hcb_err, hcb_q1, hcb_q1.trans hcb_q2, hcb_q3⟩

/-- **Algorithm 4 & Lemma 4.1** for
the actual lifted pairwise-comparison strategy `noisyCompareSeq δ p i j` under `maxQueryEnv p x`:
estimates `decide (x i < x j)` with exact error `checkBitErrorProb δ p` and exact expected query
count `checkBitExpectedQueries δ p`. -/
theorem noisyCompareSeq_errorProb_eq {n : ℕ} {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → ℝ) (i j : Fin n) :
    (noisyCompareSeq δ p i j).errorProb (maxQueryEnv p x) (decide (x i < x j)) =
      checkBitErrorProb δ p := by
  rw [noisyCompareSeq, SeqStrategy.errorProb_def, SeqStrategy.outputProb_liftSingleQuery]
  have hmax : (fun _ : Unit ↦ maxQueryEnv p x (i, j)) =
      fun _ : Unit ↦ bscBitParam p (decide (x i < x j)) :=
    funext fun _ ↦ maxQueryEnv_def p x (i, j)
  rw [hmax, ← SeqStrategy.errorProb_def]
  exact checkBitBayes_errorProb_eq hδ0 hδ12 hp0 hp12 (decide (x i < x j))

theorem noisyCompareSeq_expectedTotalQueries_eq {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) (i j : Fin n) :
    (noisyCompareSeq δ p i j).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
    (noisyCompareSeq δ p i j).expectedTotalQueries (maxQueryEnv p x) =
      checkBitExpectedQueries δ p := by
  rw [noisyCompareSeq, SeqStrategy.ennrealExpectedTotalQueries_liftSingleQuery,
    SeqStrategy.expectedTotalQueries_liftSingleQuery]
  have hmax : (fun _ : Unit ↦ maxQueryEnv p x (i, j)) =
      fun _ : Unit ↦ bscBitParam p (decide (x i < x j)) :=
    funext fun _ ↦ maxQueryEnv_def p x (i, j)
  rw [hmax]
  exact checkBitBayes_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 (decide (x i < x j))

/-- **Algorithm 4 (`NoisyCompare`) Lemma 4.1 on the actual `SeqStrategy`**. -/
theorem noisyCompareSeq_lemma_noisy_compare {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) (i j : Fin n) :
    (noisyCompareSeq δ p i j).errorProb (maxQueryEnv p x) (decide (x i < x j)) ≤ δ ∧
    (noisyCompareSeq δ p i j).expectedTotalQueries (maxQueryEnv p x) ≤
      (checkBitThreshold δ p : ℝ) / (1 - 2 * p) ∧
    (noisyCompareSeq δ p i j).expectedTotalQueries (maxQueryEnv p x) ≤
      Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p) := by
  obtain ⟨_, hcb_err, _, hcb_q1, hcb_q2, _⟩ :=
    checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  rw [noisyCompareSeq_errorProb_eq hδ0 hδ12 hp0 hp12 x i j,
    (noisyCompareSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x i j).right]
  exact ⟨hcb_err, hcb_q1, hcb_q1.trans hcb_q2⟩

end Papers.arxiv_2309_03986
