module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bansal, Pramod Subramanyan, Satyadev
   Nandakumar, "Analysis of Linux-PRNG (Pseudo Random Number Generator)", arXiv:2312.03369,
   https://arxiv.org/abs/2312.03369. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03369.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators

/-!
# Bijectivity, Entropy Preservation, Formula-2 Model Counting, and Fixed-Point Chains

Formalizes the structural algebraic, information-theoretic, and combinatorial properties of the
Linux PRNG mixing function `mix_pool_bytes` studied in:

* Ayush Bansal, Pramod Subramanyan, Satyadev Nandakumar,
  *Analysis of Linux-PRNG (Pseudo Random Number Generator)*, `arXiv:2312.03369`
  (`main.tex`, §§1, 3, 4.2, 5, lines 155–175, 250–300, 350–376).

## Main definitions

* `Papers.arxiv_2312_03369.shannonEntropy`: finite Shannon entropy (in bits) of a `PMF α`.
* `Papers.arxiv_2312_03369.minEntropy`: finite min-entropy (in bits) of a `PMF α`.
* `Papers.arxiv_2312_03369.unmixPoolBytesVec` and `mixPoolEquiv`: explicit inverse and bijection
  on `PoolState p` for fixed input bytes.

## Main results

* **Pool bijectivity (`main.tex:155, 250`)**: `mixPoolBytesVec_bijective` proves that for every
  tap-valid pool configuration (including `inputPoolParams` and `outputPoolParams`), every rotation
  mode, every initial `(ptr, rot)`, and every input byte vector `bs`, the pool update
  `x ↦ mixPoolBytesVec mode ptr rot x bs` is a bijection on `PoolState p`.
* **Entropy preservation (`main.tex:155, 157, 164, 167, 250`)**: on canonical Mathlib `PMF`:
  - `entropy_mixPoolBytesVec_fixedInput`: mixing any fixed byte sequence preserves Shannon entropy
    exactly.
  - `entropy_le_mixPoolBytesVec_independent` and `minEntropy_le_mixPoolBytesVec_independent`:
    mixing any independent random input source never decreases the pool's Shannon entropy or
    min-entropy.
  - `entropy_input_le_mixPoolBytesVec_of_injective`: whenever the input map `bs ↦ f(0, bs)` is
    injective, mixing also preserves at least the full Shannon entropy of the input source.
* **Formula-2 complete characterization & exact model count (`eq:2`, `main.tex:352, 362, 373`)**:
  - `not_formula2Sat_zero`: Formula-2 is UNSAT for `k = 0`.
  - `formula2Sat_of_pos`: Formula-2 is SAT for every `k ≥ 1` (in particular all `1 ≤ k ≤ 288`).
  - `card_fiber_mixPoolBytesVec` and `card_formula2_solutions`: every output pool state has exact
    fiber size `2^(8 * k)`, and the exact count of Formula-2 satisfying pairs is
    `2^(32 * p.poolWords) * 2^(8 * k) * (2^(8 * k) - 1)`.
* **Formula-1 structural reductions (`eq:1`, `main.tex:350, 361`)**:
  - `formula1Sat_iff_exists_nonzero_kernel`: Formula-1 is completely independent of initial pool
    state `x`.
  - `not_formula1Sat_of_le`: prefix monotonicity (`k ≤ n` preserves Formula-1 UNSAT).
  - `not_formula1Sat_of_le_poolWords`: purely algebraic proof that Formula-1 is UNSAT for all
    `k ≤ p.poolWords` (`k ≤ 32` for output pool, `k ≤ 128` for input pool).
  - `formula1Sat_of_four_mul_lt`: pigeonhole proof that Formula-1 is SAT for all
    `k > 4 * p.poolWords` (`k ≥ 129` for output pool, `k ≥ 513` for input pool).
* **Longest chain / fixed-point analysis (`main.tex:173, 375`)**:
  - `exists_unbounded_store_return_chain`: arbitrarily long byte chains leave the entire
    `(pool, addPtr, inputRotate)` state unchanged.
  - `exists_nontrivial_fixedPoint_one_byte` and `exists_nontrivial_pool_fixedPoint`: for every
    length `k ≥ 1`, nontrivial fixed-point pairs `(x, bs) ≠ (0, 0)` with `f(x, bs) = x` exist.
-/

public section

namespace Papers.arxiv_2312_03369

/-! ### Pool state bijectivity and inverse (`main.tex:155, 250`) -/

/-- Explicit inverse of `mixPoolBytesVec mode ptr rot · bs` on `PoolState p`. -/
def unmixPoolBytesVec {p : PoolParams} (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (pool : PoolState p) (bs : Fin k → BitVec 8) : PoolState p :=
  let metaStore := mixPoolBytes mode ⟨zeroPool p, ptr, rot, 0⟩ (List.ofFn bs)
  (unmixPoolBytes mode ⟨pool, metaStore.addPtr, metaStore.inputRotate, 0⟩ (List.ofFn bs)).pool

/-- `unmixPoolBytesVec` is a left inverse to `mixPoolBytesVec` whenever `p.ValidTaps`. -/
theorem unmixPoolBytesVec_mixPoolBytesVec {p : PoolParams} (hp : p.ValidTaps)
    (mode : RotationMode) (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (pool : PoolState p) (bs : Fin k → BitVec 8) :
    unmixPoolBytesVec mode ptr rot (mixPoolBytesVec mode ptr rot pool bs) bs = pool := by
  unfold unmixPoolBytesVec
  rw [mixPoolBytesVec_eq]
  have hmeta := mixPoolBytes_meta_indep mode (zeroPool p) pool ptr rot 0 0
    (List.ofFn bs) (List.ofFn bs) rfl
  have hcount : ∀ (s : EntropyStore p) (l : List (BitVec 8)),
      (mixPoolBytes mode s l).entropyCount = s.entropyCount := by
    intro s l
    induction l generalizing s with
    | nil => rfl
    | cons b bs ih => exact ih (mixPoolByte mode s b)
  have hstore :
      (⟨(mixPoolBytes mode ⟨pool, ptr, rot, 0⟩ (List.ofFn bs)).pool,
        (mixPoolBytes mode ⟨zeroPool p, ptr, rot, 0⟩ (List.ofFn bs)).addPtr,
        (mixPoolBytes mode ⟨zeroPool p, ptr, rot, 0⟩ (List.ofFn bs)).inputRotate,
        0⟩ : EntropyStore p) =
      mixPoolBytes mode ⟨pool, ptr, rot, 0⟩ (List.ofFn bs) :=
    EntropyStore.ext rfl hmeta.1 hmeta.2
      (hcount ⟨pool, ptr, rot, 0⟩ (List.ofFn bs)).symm
  dsimp only
  rw [hstore, unmixPoolBytes_mixPoolBytes hp]

/-- `unmixPoolBytesVec` is a right inverse to `mixPoolBytesVec` whenever `p.ValidTaps`. -/
theorem mixPoolBytesVec_unmixPoolBytesVec {p : PoolParams} (hp : p.ValidTaps)
    (mode : RotationMode) (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (pool : PoolState p) (bs : Fin k → BitVec 8) :
    mixPoolBytesVec mode ptr rot (unmixPoolBytesVec mode ptr rot pool bs) bs = pool := by
  unfold unmixPoolBytesVec
  rw [mixPoolBytesVec_eq]
  set m := mixPoolBytes mode ⟨zeroPool p, ptr, rot, 0⟩ (List.ofFn bs)
  have hmeta_unmix : ∀ (s : EntropyStore p) (l : List (BitVec 8)),
      (unmixPoolBytes mode s l).entropyCount = s.entropyCount := by
    intro s l
    induction l generalizing s with
    | nil => rfl
    | cons b bs ih => exact ih s
  have hback := mixPoolBytes_unmixPoolBytes hp mode ⟨pool, m.addPtr, m.inputRotate, 0⟩
    (List.ofFn bs)
  have hmeta_back :
      (unmixPoolBytes mode ⟨pool, m.addPtr, m.inputRotate, 0⟩ (List.ofFn bs)).addPtr = ptr ∧
      (unmixPoolBytes mode ⟨pool, m.addPtr, m.inputRotate, 0⟩ (List.ofFn bs)).inputRotate =
        rot := by
    have h1 := unmixPoolBytes_mixPoolBytes hp mode ⟨zeroPool p, ptr, rot, 0⟩ (List.ofFn bs)
    have h2 : ∀ (p₁ p₂ : PoolState p) (ap : Fin p.poolWords) (ir : Fin 32) (l : List (BitVec 8)),
        (unmixPoolBytes mode ⟨p₁, ap, ir, 0⟩ l).addPtr =
          (unmixPoolBytes mode ⟨p₂, ap, ir, 0⟩ l).addPtr ∧
        (unmixPoolBytes mode ⟨p₁, ap, ir, 0⟩ l).inputRotate =
          (unmixPoolBytes mode ⟨p₂, ap, ir, 0⟩ l).inputRotate := by
      intro p₁ p₂ ap ir l
      induction l generalizing p₁ p₂ ap ir with
      | nil => exact ⟨rfl, rfl⟩
      | cons b bs ih =>
        rw [unmixPoolBytes_cons, unmixPoolBytes_cons, unmixPoolByte_addPtr, unmixPoolByte_addPtr,
          unmixPoolByte_inputRotate, unmixPoolByte_inputRotate]
        have ⟨ha, hr⟩ := ih p₁ p₂ ap ir
        exact ⟨congrArg (nextPtr p) ha, by rw [ha, hr]⟩
    have hm_count : m.entropyCount = 0 := by
      have hcount : ∀ (s : EntropyStore p) (l : List (BitVec 8)),
          (mixPoolBytes mode s l).entropyCount = s.entropyCount := by
        intro s l
        induction l generalizing s with
        | nil => rfl
        | cons b bs ih => exact ih (mixPoolByte mode s b)
      exact hcount ⟨zeroPool p, ptr, rot, 0⟩ (List.ofFn bs)
    have hm_eq : m = ⟨m.pool, m.addPtr, m.inputRotate, 0⟩ :=
      EntropyStore.ext rfl rfl rfl hm_count
    have h1' : unmixPoolBytes mode ⟨m.pool, m.addPtr, m.inputRotate, 0⟩ (List.ofFn bs) =
        ⟨zeroPool p, ptr, rot, 0⟩ := by
      rw [← hm_eq]; exact h1
    have ⟨ha, hr⟩ := h2 pool m.pool m.addPtr m.inputRotate (List.ofFn bs)
    exact ⟨ha.trans (congrArg EntropyStore.addPtr h1'),
      hr.trans (congrArg EntropyStore.inputRotate h1')⟩
  have hstore :
      (⟨(unmixPoolBytes mode ⟨pool, m.addPtr, m.inputRotate, 0⟩ (List.ofFn bs)).pool,
        ptr, rot, 0⟩ : EntropyStore p) =
      unmixPoolBytes mode ⟨pool, m.addPtr, m.inputRotate, 0⟩ (List.ofFn bs) :=
    EntropyStore.ext rfl hmeta_back.1.symm hmeta_back.2.symm
      (hmeta_unmix ⟨pool, m.addPtr, m.inputRotate, 0⟩ (List.ofFn bs)).symm
  rw [hstore, hback]

/-- **Pool state bijectivity (`main.tex:155, 250`)**: for any tap-valid pool configuration and any
fixed byte sequence `bs`, the map `pool ↦ mixPoolBytesVec mode ptr rot pool bs` is bijective. -/
theorem mixPoolBytesVec_bijective {p : PoolParams} (hp : p.ValidTaps)
    (mode : RotationMode) (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (bs : Fin k → BitVec 8) :
    Function.Bijective (fun pool ↦ mixPoolBytesVec mode ptr rot pool bs) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun pool ↦ unmixPoolBytesVec mode ptr rot pool bs,
     fun pool ↦ unmixPoolBytesVec_mixPoolBytesVec hp mode ptr rot pool bs,
     fun pool ↦ mixPoolBytesVec_unmixPoolBytesVec hp mode ptr rot pool bs⟩

/-- Equivalence induced on `PoolState p` by mixing a fixed `k`-byte vector `bs`. -/
def mixPoolEquiv {p : PoolParams} (hp : p.ValidTaps) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat} (bs : Fin k → BitVec 8) :
    PoolState p ≃ PoolState p where
  toFun pool := mixPoolBytesVec mode ptr rot pool bs
  invFun pool := unmixPoolBytesVec mode ptr rot pool bs
  left_inv pool := unmixPoolBytesVec_mixPoolBytesVec hp mode ptr rot pool bs
  right_inv pool := mixPoolBytesVec_unmixPoolBytesVec hp mode ptr rot pool bs

/-! ### Shannon entropy and min-entropy preservation (`main.tex:155, 157, 164, 167, 250`) -/

/-- Finite Shannon entropy (in bits) of a probability mass function `μ : PMF α` on a finite type:
`H(μ) = - ∑ a, p(a) · log₂(p(a))` (with `0 · log₂ 0 = 0`, matching `Real.log 0 = 0`). -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (μ : PMF α) : ℝ :=
  - ∑ a : α, (μ a).toReal * (Real.log (μ a).toReal / Real.log 2)

/-- Finite min-entropy (in bits) of a probability mass function `μ : PMF α` on a nonempty finite
type: `H_∞(μ) = - log₂(max_a p(a))`. -/
noncomputable def minEntropy {α : Type*} [Fintype α] [Nonempty α] (μ : PMF α) : ℝ :=
  - (Real.log (Finset.univ.sup' Finset.univ_nonempty fun a : α ↦ (μ a).toReal) / Real.log 2)

private lemma pmf_sum_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have h1 : ∑ a : α, μ a = 1 := by simpa [tsum_fintype] using μ.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a), h1, ENNReal.toReal_one]

private lemma pmf_bind_toReal {α β : Type*} [Fintype α] (ν : PMF α) (κ : α → PMF β) (b : β) :
    (ν.bind κ b).toReal = ∑ a : α, (ν a).toReal * (κ a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (ν.apply_ne_top a) ((κ a).apply_ne_top b))]
  simp only [ENNReal.toReal_mul]

private lemma pmf_pushforward_apply_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (μ : PMF α) (a : α) :
    (μ.bind fun x ↦ PMF.pure (f x)) (f a) = μ a := by
  rw [PMF.bind_apply, tsum_eq_single a]
  · simp
  · intro x hx
    rw [PMF.pure_apply_of_ne _ _ (fun h ↦ hx (hf h.symm)), mul_zero]

private lemma pmf_max_pos {α : Type*} [Fintype α] [Nonempty α] (μ : PMF α) :
    0 < Finset.univ.sup' Finset.univ_nonempty fun a : α ↦ (μ a).toReal := by
  by_contra hle
  push Not at hle
  have hall : ∀ a : α, (μ a).toReal ≤ 0 := fun a ↦
    le_trans (Finset.le_sup' (f := fun x : α ↦ (μ x).toReal) (Finset.mem_univ a)) hle
  have hsum : ∑ a : α, (μ a).toReal ≤ 0 := by
    calc
      ∑ a : α, (μ a).toReal ≤ ∑ _a : α, (0 : ℝ) := Finset.sum_le_sum fun a _ ↦ hall a
      _ = 0 := by simp
  rw [pmf_sum_toReal] at hsum
  exact absurd hsum (by norm_num)

/-- Shannon entropy is nonnegative for every `PMF` on a finite type. -/
theorem shannonEntropy_nonneg {α : Type*} [Fintype α] (μ : PMF α) : 0 ≤ shannonEntropy μ := by
  unfold shannonEntropy
  rw [neg_nonneg]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Finset.sum_nonpos fun a _ ↦ ?_
  by_cases hp : (μ a).toReal = 0
  · simp [hp]
  · have hp_pos : 0 < (μ a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hp_le1 : (μ a).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one μ a
    have hlog_le : Real.log (μ a).toReal ≤ 0 := Real.log_nonpos hp_pos.le hp_le1
    exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le (div_nonpos_of_nonpos_of_nonneg hlog_le hlog2.le)

/-- Pushforward of a `PMF` along an injective map preserves Shannon entropy exactly. -/
theorem shannonEntropy_map_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) {f : α → β} (hf : Function.Injective f) :
    shannonEntropy (μ.bind fun a ↦ PMF.pure (f a)) = shannonEntropy μ := by
  classical
  unfold shannonEntropy
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun x _ y _ h ↦ hf h)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pmf_pushforward_apply_of_injective hf]
  · intro b _ hb
    have hnone : ∀ a : α, b ≠ f a := by
      intro a ha
      exact hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩)
    have h0 : (μ.bind fun a ↦ PMF.pure (f a)) b = 0 := by
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [PMF.pure_apply_of_ne _ _ (hnone a), mul_zero]
    simp [h0]

/-- Concavity of finite Shannon entropy under mixtures (`PMF.bind`):
`∑ a, ν(a) · H(κ a) ≤ H(ν.bind κ)`. -/
theorem sum_mul_shannonEntropy_le_shannonEntropy_bind {α β : Type*} [Fintype α] [Fintype β]
    (ν : PMF α) (κ : α → PMF β) :
    ∑ a : α, (ν a).toReal * shannonEntropy (κ a) ≤ shannonEntropy (ν.bind κ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let q : β → ℝ := fun b ↦ (ν.bind κ b).toReal
  have hpt : ∀ a : α, ∀ b : β,
      (ν a).toReal * (κ a b).toReal * (Real.log (q b) - Real.log (κ a b).toReal) ≤
        (ν a).toReal * (q b - (κ a b).toReal) := by
    intro a b
    by_cases ha : (ν a).toReal = 0
    · simp [ha]
    · have ha_pos : 0 < (ν a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha)
      by_cases hb : (κ a b).toReal = 0
      · simp only [hb, mul_zero, zero_mul, sub_zero]
        exact mul_nonneg ha_pos.le ENNReal.toReal_nonneg
      · have hb_pos : 0 < (κ a b).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
        have hq_ge : (ν a).toReal * (κ a b).toReal ≤ q b := by
          change (ν a).toReal * (κ a b).toReal ≤ (ν.bind κ b).toReal
          rw [pmf_bind_toReal]
          exact Finset.single_le_sum
            (f := fun x : α ↦ (ν x).toReal * (κ x b).toReal)
            (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ a)
        have hq_pos : 0 < q b := lt_of_lt_of_le (mul_pos ha_pos hb_pos) hq_ge
        have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hb_pos)
        rw [Real.log_div hq_pos.ne' hb_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos ha_pos hb_pos).le
        have hsimp : (ν a).toReal * (κ a b).toReal * (q b / (κ a b).toReal - 1) =
            (ν a).toReal * (q b - (κ a b).toReal) := by
          rw [mul_sub, mul_one, mul_assoc, mul_div_cancel₀ _ hb_pos.ne', mul_sub]
        rwa [hsimp] at hmul
  have hsum_le :
      ∑ a : α, ∑ b : β,
        (ν a).toReal * (κ a b).toReal * (Real.log (q b) - Real.log (κ a b).toReal) ≤ 0 := by
    calc
      ∑ a : α, ∑ b : β,
          (ν a).toReal * (κ a b).toReal * (Real.log (q b) - Real.log (κ a b).toReal)
        ≤ ∑ a : α, ∑ b : β, (ν a).toReal * (q b - (κ a b).toReal) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpt a b
      _ = ∑ a : α, (ν a).toReal * ((∑ b : β, q b) - ∑ b : β, (κ a b).toReal) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hq1 : ∑ b : β, q b = 1 := pmf_sum_toReal (ν.bind κ)
          have hk1 : ∑ b : β, (κ a b).toReal = 1 := pmf_sum_toReal (κ a)
          rw [hq1, hk1, sub_self, mul_zero]
  have hsplit :
      ∑ a : α, ∑ b : β,
        (ν a).toReal * (κ a b).toReal * (Real.log (q b) - Real.log (κ a b).toReal) =
      (∑ b : β, q b * Real.log (q b)) -
        ∑ a : α, (ν a).toReal * ∑ b : β, (κ a b).toReal * Real.log (κ a b).toReal := by
    have h1 : ∀ a : α,
        (∑ b : β, (ν a).toReal * (κ a b).toReal * (Real.log (q b) - Real.log (κ a b).toReal)) =
        (∑ b : β, (ν a).toReal * (κ a b).toReal * Real.log (q b)) -
          (ν a).toReal * ∑ b : β, (κ a b).toReal * Real.log (κ a b).toReal := by
      intro a
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    exact (pmf_bind_toReal ν κ b).symm
  rw [hsplit] at hsum_le
  have hdiv :
      (∑ b : β, q b * Real.log (q b)) / Real.log 2 ≤
        (∑ a : α, (ν a).toReal * ∑ b : β, (κ a b).toReal * Real.log (κ a b).toReal) /
          Real.log 2 :=
    div_le_div_of_nonneg_right (sub_nonpos.mp hsum_le) hlog2.le
  have hlhs :
      (∑ b : β, q b * Real.log (q b)) / Real.log 2 = - shannonEntropy (ν.bind κ) := by
    unfold shannonEntropy
    rw [neg_neg, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [q, div_eq_mul_inv, mul_assoc]
  have hrhs :
      (∑ a : α, (ν a).toReal * ∑ b : β, (κ a b).toReal * Real.log (κ a b).toReal) / Real.log 2 =
        - ∑ a : α, (ν a).toReal * shannonEntropy (κ a) := by
    unfold shannonEntropy
    rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_neg, neg_neg, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [div_eq_mul_inv, mul_assoc]
  rw [hlhs, hrhs] at hdiv
  exact neg_le_neg_iff.mp hdiv

/-- **Fixed-input Shannon entropy preservation (`main.tex:155, 250`)**:
mixing any fixed byte vector `bs` into a random pool distribution `μ` preserves its Shannon entropy
exactly. -/
theorem entropy_mixPoolBytesVec_fixedInput {p : PoolParams} (hp : p.ValidTaps)
    (mode : RotationMode) (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (μ : PMF (PoolState p)) (bs : Fin k → BitVec 8) :
    shannonEntropy (μ.bind fun pool ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs)) =
      shannonEntropy μ :=
  shannonEntropy_map_of_injective μ (mixPoolBytesVec_bijective hp mode ptr rot bs).injective

/-- **Independent-input Shannon entropy preservation (`main.tex:155, 167, 250`)**:
mixing an independent random `k`-byte sample `ν` into a random pool distribution `μ` never
decreases the pool's Shannon entropy. -/
theorem entropy_le_mixPoolBytesVec_independent {p : PoolParams} (hp : p.ValidTaps)
    (mode : RotationMode) (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (μ : PMF (PoolState p)) (ν : PMF (Fin k → BitVec 8)) :
    shannonEntropy μ ≤
      shannonEntropy
        (ν.bind fun bs ↦ μ.bind fun pool ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs)) := by
  have hsum := sum_mul_shannonEntropy_le_shannonEntropy_bind ν
    (fun bs ↦ μ.bind fun pool ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs))
  have hconst :
      (∑ bs : Fin k → BitVec 8, (ν bs).toReal *
        shannonEntropy (μ.bind fun pool ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs))) =
      shannonEntropy μ := by
    simp_rw [entropy_mixPoolBytesVec_fixedInput hp mode ptr rot μ]
    rw [← Finset.sum_mul, pmf_sum_toReal ν, one_mul]
  rwa [hconst] at hsum

/-- **Fixed-input min-entropy preservation**: mixing any fixed byte vector preserves min-entropy
exactly. -/
theorem minEntropy_mixPoolBytesVec_fixedInput {p : PoolParams} (hp : p.ValidTaps)
    (mode : RotationMode) (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (μ : PMF (PoolState p)) (bs : Fin k → BitVec 8) :
    minEntropy (μ.bind fun pool ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs)) =
      minEntropy μ := by
  have hinj := (mixPoolBytesVec_bijective hp mode ptr rot bs).injective
  have hsurj := (mixPoolBytesVec_bijective hp mode ptr rot bs).surjective
  unfold minEntropy
  congr 3
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun y _ ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    rw [pmf_pushforward_apply_of_injective hinj]
    exact Finset.le_sup' (f := fun a : PoolState p ↦ (μ a).toReal) (Finset.mem_univ x)
  · refine Finset.sup'_le _ _ fun x _ ↦ ?_
    rw [← pmf_pushforward_apply_of_injective hinj μ x]
    exact Finset.le_sup'
      (f := fun y : PoolState p ↦
        ((μ.bind fun pool ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs)) y).toReal)
      (Finset.mem_univ _)

/-- **Independent-input min-entropy preservation**: mixing any independent random input source `ν`
never decreases the pool's min-entropy. -/
theorem minEntropy_le_mixPoolBytesVec_independent {p : PoolParams} (hp : p.ValidTaps)
    (mode : RotationMode) (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (μ : PMF (PoolState p)) (ν : PMF (Fin k → BitVec 8)) :
    minEntropy μ ≤
      minEntropy
        (ν.bind fun bs ↦ μ.bind fun pool ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x : PoolState p ↦ (μ x).toReal
  have hsup_le :
      (Finset.univ.sup' Finset.univ_nonempty fun y : PoolState p ↦
        ((ν.bind fun bs ↦
            μ.bind fun pool ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs)) y).toReal) ≤
      M := by
    refine Finset.sup'_le _ _ fun y _ ↦ ?_
    rw [pmf_bind_toReal]
    calc
      ∑ bs : Fin k → BitVec 8,
          (ν bs).toReal *
            ((μ.bind fun pool ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs)) y).toReal
        ≤ ∑ bs : Fin k → BitVec 8, (ν bs).toReal * M := by
          refine Finset.sum_le_sum fun bs _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          obtain ⟨x, hx⟩ := (mixPoolBytesVec_bijective hp mode ptr rot bs).surjective y
          rw [← hx,
            pmf_pushforward_apply_of_injective
              (mixPoolBytesVec_bijective hp mode ptr rot bs).injective]
          exact Finset.le_sup' (f := fun a : PoolState p ↦ (μ a).toReal) (Finset.mem_univ x)
      _ = M := by rw [← Finset.sum_mul, pmf_sum_toReal ν, one_mul]
  unfold minEntropy
  exact neg_le_neg (div_le_div_of_nonneg_right
    (Real.log_le_log (pmf_max_pos _) hsup_le) hlog2.le)

/-- **Input-entropy preservation under injectivity**: whenever `bs ↦ mixPoolBytesVec mode ptr rot x
bs` is injective (equivalently `¬ Formula1Sat p mode ptr rot k`), mixing an independent input
distribution `ν` into any pool distribution `μ` preserves at least the full Shannon entropy of `ν`.
-/
theorem entropy_input_le_mixPoolBytesVec_of_injective {p : PoolParams}
    (mode : RotationMode) (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (hinj : ∀ x : PoolState p, Function.Injective (fun bs : Fin k → BitVec 8 ↦
      mixPoolBytesVec mode ptr rot x bs))
    (μ : PMF (PoolState p)) (ν : PMF (Fin k → BitVec 8)) :
    shannonEntropy ν ≤
      shannonEntropy
        (ν.bind fun bs ↦ μ.bind fun pool ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs)) := by
  rw [PMF.bind_comm]
  have hsum := sum_mul_shannonEntropy_le_shannonEntropy_bind μ
    (fun pool ↦ ν.bind fun bs ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs))
  have hconst :
      (∑ pool : PoolState p, (μ pool).toReal *
        shannonEntropy (ν.bind fun bs ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs))) =
      shannonEntropy ν := by
    have hpt : ∀ pool : PoolState p,
        shannonEntropy (ν.bind fun bs ↦ PMF.pure (mixPoolBytesVec mode ptr rot pool bs)) =
          shannonEntropy ν :=
      fun pool ↦ shannonEntropy_map_of_injective ν (hinj pool)
    simp_rw [hpt]
    rw [← Finset.sum_mul, pmf_sum_toReal μ, one_mul]
  rwa [hconst] at hsum

/-! ### Formula-2 complete characterization & exact model count (`eq:2`, `main.tex:352, 362`) -/

/-- For `k = 0` input bytes, Formula-2 is UNSAT because `f(x, []) = x`. -/
theorem not_formula2Sat_zero (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) :
    ¬ Formula2Sat p mode ptr rot 0 := by
  rw [formula2Sat_iff]
  rintro ⟨x₁, x₂, i₁, i₂, hne, heq⟩
  have hi : i₁ = i₂ := funext fun j ↦ Fin.elim0 j
  have hx : x₁ = x₂ := by
    simpa [mixPoolBytesVec_eq] using heq
  rcases hne with h | h
  · exact h hx
  · exact h hi

/-- **Formula-2 is SAT for every positive byte length `k ≥ 1`** (`eq:2`, `main.tex:352, 362`):
for any tap-valid pool configuration (`inputPoolParams` or `outputPoolParams`), any rotation mode,
and any `k ≥ 1` (in particular all `1 ≤ k ≤ 288`), distinct pairs `(x₁, i₁) ≠ (x₂, i₂)` collide
under `mix_pool_bytes`. -/
theorem formula2Sat_of_pos {p : PoolParams} (hp : p.ValidTaps) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat} (hk : 1 ≤ k) :
    Formula2Sat p mode ptr rot k := by
  rw [formula2Sat_iff]
  let i₁ : Fin k → BitVec 8 := fun _ ↦ 0#8
  let i₂ : Fin k → BitVec 8 := fun j ↦ if j.val = 0 then 1#8 else 0#8
  have hi_ne : i₁ ≠ i₂ := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [i₁, i₂, ↓reduceIte] at h0
    exact absurd h0 (by decide)
  let x₁ : PoolState p := zeroPool p
  let y : PoolState p := mixPoolBytesVec mode ptr rot x₁ i₁
  let x₂ : PoolState p := unmixPoolBytesVec mode ptr rot y i₂
  refine ⟨x₁, x₂, i₁, i₂, Or.inr hi_ne, ?_⟩
  exact (mixPoolBytesVec_unmixPoolBytesVec hp mode ptr rot y i₂).symm

/-- Exact cardinality of `PoolState p`: `2^(32 * p.poolWords)`. -/
theorem card_poolState (p : PoolParams) :
    Fintype.card (PoolState p) = 2 ^ (32 * p.poolWords) := by
  change Fintype.card (Fin p.poolWords → BitVec 32) = 2 ^ (32 * p.poolWords)
  rw [Fintype.card_fun, Fintype.card_fin, ← FinEnum.card_eq_fintypeCard,
    FinEnum.card_bitVec, ← pow_mul]

/-- Exact cardinality of `k`-byte input vectors `Fin k → BitVec 8`: `2^(8 * k)`. -/
theorem card_inputBytes (k : Nat) :
    Fintype.card (Fin k → BitVec 8) = 2 ^ (8 * k) := by
  rw [Fintype.card_fun, Fintype.card_fin, ← FinEnum.card_eq_fintypeCard,
    FinEnum.card_bitVec, ← pow_mul]

/-- **Exact model count of every output fiber (`main.tex:120, 345, 373`)**:
for every target pool state `y`, the set of input pairs `(x, bs)` mapping to `y` has cardinality
exactly `2^(8 * k)`. -/
theorem card_fiber_mixPoolBytesVec {p : PoolParams} (hp : p.ValidTaps) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) (y : PoolState p) :
    (Finset.univ.filter fun pair : PoolState p × (Fin k → BitVec 8) ↦
      mixPoolBytesVec mode ptr rot pair.1 pair.2 = y).card = 2 ^ (8 * k) := by
  have heq : (Finset.univ.filter fun pair : PoolState p × (Fin k → BitVec 8) ↦
      mixPoolBytesVec mode ptr rot pair.1 pair.2 = y) =
      Finset.univ.image (fun bs : Fin k → BitVec 8 ↦
        (unmixPoolBytesVec mode ptr rot y bs, bs)) := by
    ext ⟨x, bs⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨bs, ?_, rfl⟩
      rw [← h, unmixPoolBytesVec_mixPoolBytesVec hp]
    · rintro ⟨bs', rfl, rfl⟩
      exact mixPoolBytesVec_unmixPoolBytesVec hp mode ptr rot y bs'
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_univ, card_inputBytes]
  · intro bs₁ bs₂ h
    exact (Prod.mk.inj h).2

/-- **Exact model count of Formula-2 (`eq:2`, `main.tex:120, 345, 352, 373`)**:
the number of colliding distinct input-store pairs `((x₁, i₁), (x₂, i₂))` with
`(x₁ ≠ x₂ ∨ i₁ ≠ i₂) ∧ f(x₁, i₁) = f(x₂, i₂)` is exactly
`2^(32 * p.poolWords) * 2^(8 * k) * (2^(8 * k) - 1)`. -/
theorem card_formula2_solutions {p : PoolParams} (hp : p.ValidTaps) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    (Finset.univ.filter fun q : (PoolState p × (Fin k → BitVec 8)) ×
        (PoolState p × (Fin k → BitVec 8)) ↦
      (q.1.1 ≠ q.2.1 ∨ q.1.2 ≠ q.2.2) ∧
        mixPoolBytesVec mode ptr rot q.1.1 q.1.2 =
          mixPoolBytesVec mode ptr rot q.2.1 q.2.2).card =
      2 ^ (32 * p.poolWords) * 2 ^ (8 * k) * (2 ^ (8 * k) - 1) := by
  let f : PoolState p × (Fin k → BitVec 8) → PoolState p :=
    fun z ↦ mixPoolBytesVec mode ptr rot z.1 z.2
  let S := Finset.univ.filter fun q : (PoolState p × (Fin k → BitVec 8)) ×
      (PoolState p × (Fin k → BitVec 8)) ↦
    (q.1.1 ≠ q.2.1 ∨ q.1.2 ≠ q.2.2) ∧ f q.1 = f q.2
  change S.card = _
  have hS : S = Finset.univ.biUnion fun y : PoolState p ↦
      (Finset.univ.filter fun z ↦ f z = y).offDiag := by
    ext ⟨z₁, z₂⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_offDiag]
    constructor
    · rintro ⟨hne, heq⟩
      refine ⟨f z₁, rfl, heq.symm, ?_⟩
      intro hpair
      have h1 : z₁.1 = z₂.1 := congrArg Prod.fst hpair
      have h2 : z₁.2 = z₂.2 := congrArg Prod.snd hpair
      rcases hne with h | h
      · exact h h1
      · exact h h2
    · rintro ⟨y, h1, h2, hne⟩
      refine ⟨?_, h1.trans h2.symm⟩
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
  rw [hS, Finset.card_biUnion]
  · simp only [f, Finset.offDiag_card, card_fiber_mixPoolBytesVec hp mode ptr rot k,
      Finset.sum_const, Finset.card_univ, card_poolState, smul_eq_mul]
    have hsub : 2 ^ (8 * k) * 2 ^ (8 * k) - 2 ^ (8 * k) = 2 ^ (8 * k) * (2 ^ (8 * k) - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hsub, mul_assoc]
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨z₁, z₂⟩ hz₁ hz₂
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    exact hne (hz₁.1.symm.trans hz₂.1)

/-! ### Formula-1 structural reductions (`eq:1`, `main.tex:350, 361`) -/

/-- **Initial-state independence of Formula-1**:
`Formula1Sat p mode ptr rot k` holds iff there exists a nonzero `k`-byte input `bs` mapped to
`zeroPool p` from `zeroPool p`. -/
theorem formula1Sat_iff_exists_nonzero_kernel (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    Formula1Sat p mode ptr rot k ↔
      ∃ bs : Fin k → BitVec 8, bs ≠ (fun _ ↦ 0#8) ∧
        mixPoolBytesVec mode ptr rot (zeroPool p) bs = zeroPool p := by
  rw [formula1Sat_iff]
  constructor
  · rintro ⟨x, i₁, i₂, hne, heq⟩
    rw [mixPoolBytesVec_decompose mode ptr rot x i₁,
      mixPoolBytesVec_decompose mode ptr rot x i₂] at heq
    have hm := xorPool_left_cancel heq
    refine ⟨fun j ↦ i₁ j ^^^ i₂ j, ?_, ?_⟩
    · intro h0
      apply hne
      funext j
      have hj := congrFun h0 j
      have h1 : i₁ j = i₁ j ^^^ (i₂ j ^^^ i₂ j) := by simp
      rw [h1, ← BitVec.xor_assoc, hj, BitVec.zero_xor]
    · rw [mixPoolBytesVec_zero_xor, hm, xorPool_self]
  · rintro ⟨bs, hne, h0⟩
    refine ⟨zeroPool p, bs, fun _ ↦ 0#8, hne, ?_⟩
    rw [h0]
    have hrep : List.ofFn (fun _ : Fin k ↦ 0#8) = List.replicate k 0#8 := by
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      simp
    rw [mixPoolBytesVec_eq, hrep, mixPoolBytes_zero]

/-- **Equivalence with injectivity of `bs ↦ f(x, bs)`**:
`¬ Formula1Sat` iff for every initial pool `x`, the input mixing map is injective. -/
theorem not_formula1Sat_iff_forall_injective (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    ¬ Formula1Sat p mode ptr rot k ↔
      ∀ x : PoolState p, Function.Injective (fun bs : Fin k → BitVec 8 ↦
        mixPoolBytesVec mode ptr rot x bs) := by
  rw [formula1Sat_iff]
  constructor
  · intro h x i₁ i₂ heq
    by_contra hne
    exact h ⟨x, i₁, i₂, hne, heq⟩
  · rintro hinj ⟨x, i₁, i₂, hne, heq⟩
    exact hne (hinj x heq)

/-- **Prefix monotonicity of Formula-1 UNSAT**:
if Formula-1 is UNSAT at length `n`, then Formula-1 is UNSAT at every shorter length `k ≤ n`. -/
theorem not_formula1Sat_of_le {p : PoolParams} {mode : RotationMode}
    {ptr : Fin p.poolWords} {rot : Fin 32} {k n : Nat} (hkn : k ≤ n)
    (hn : ¬ Formula1Sat p mode ptr rot n) :
    ¬ Formula1Sat p mode ptr rot k := by
  rw [formula1Sat_iff_exists_nonzero_kernel] at hn ⊢
  rintro ⟨bs, hne, hzero⟩
  let bs' : Fin n → BitVec 8 := fun j ↦ if h : j.val < k then bs ⟨j.val, h⟩ else 0#8
  apply hn
  refine ⟨bs', ?_, ?_⟩
  · intro h0
    apply hne
    funext j
    have hj := congrFun h0 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩
    simpa [bs', j.isLt] using hj
  · have hlist : List.ofFn bs' = List.ofFn bs ++ List.replicate (n - k) 0#8 := by
      apply List.ext_getElem (by simp; omega)
      intro i hi₁ hi₂
      simp only [List.getElem_ofFn, bs']
      by_cases hik : i < k
      · rw [dite_eq_left hik, List.getElem_append_left (by simp; omega)]
        simp
      · rw [dite_eq_right hik, List.getElem_append_right (by simp; omega)]
        simp
    rw [mixPoolBytesVec_eq] at hzero ⊢
    rw [hlist, mixPoolBytes_append]
    set s₁ := mixPoolBytes mode ⟨zeroPool p, ptr, rot, 0⟩ (List.ofFn bs)
    have hcount : ∀ (s : EntropyStore p) (l : List (BitVec 8)),
        (mixPoolBytes mode s l).entropyCount = s.entropyCount := by
      intro s l
      induction l generalizing s with
      | nil => rfl
      | cons b bl ih => exact ih (mixPoolByte mode s b)
    have hs₁ : s₁ = ⟨zeroPool p, s₁.addPtr, s₁.inputRotate, 0⟩ :=
      EntropyStore.ext hzero rfl rfl (hcount _ _)
    rw [hs₁, mixPoolBytes_zero]

private theorem addPtr_after_steps {p : PoolParams} (mode : RotationMode)
    (s : EntropyStore p) (bs : List (BitVec 8)) :
    (mixPoolBytes mode s bs).addPtr.val =
      (s.addPtr.val + bs.length * (p.poolWords - 1)) % p.poolWords := by
  induction bs generalizing s with
  | nil =>
    simp [Nat.mod_eq_of_lt s.addPtr.isLt]
  | cons b bs ih =>
    rw [mixPoolBytes_cons, ih (mixPoolByte mode s b), mixPoolByte_addPtr, prevPtr_val,
      List.length_cons]
    have hp := p.hPoolPos
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **First-pass algebraic injectivity (`k ≤ p.poolWords`)**:
for ANY pool configuration (`k ≤ 32` for output pool, `k ≤ 128` for input pool), ANY rotation mode,
and ANY initial `(ptr, rot)`, Formula-1 is UNSAT. -/
theorem not_formula1Sat_of_le_poolWords (p : PoolParams)
    (mode : RotationMode) (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat}
    (hk : k ≤ p.poolWords) :
    ¬ Formula1Sat p mode ptr rot k := by
  suffices hmain : ∀ (m : Nat) (hm : m ≤ p.poolWords) (ptr0 : Fin p.poolWords) (rot0 : Fin 32)
      (bs : List (BitVec 8)), bs.length = m →
      (mixPoolBytes mode ⟨zeroPool p, ptr0, rot0, 0⟩ bs).pool = zeroPool p →
      ∀ b ∈ bs, b = 0#8 by
    rw [formula1Sat_iff_exists_nonzero_kernel]
    rintro ⟨bs, hne, h0⟩
    apply hne
    funext j
    exact hmain k hk ptr rot (List.ofFn bs) (by simp) h0 (bs j)
      (List.mem_ofFn.mpr ⟨j, rfl⟩)
  intro m hm ptr0 rot0 bs hlen hzero
  induction bs using List.reverseRecOn generalizing m with
  | nil =>
    intro _ hb
    simp at hb
  | append_singleton pref last ih =>
    simp only [List.length_append, List.length_singleton] at hlen
    have hm1 : pref.length < p.poolWords := by omega
    rw [mixPoolBytes_append] at hzero
    set s₁ := mixPoolBytes mode ⟨zeroPool p, ptr0, rot0, 0⟩ pref
    have hs₁_step : (mixPoolByte mode s₁ last).pool = zeroPool p := by
      simpa [mixPoolBytes_cons, mixPoolBytes_nil] using hzero
    -- Every slot modified by `pref` is at `(ptr0 - t) mod poolWords` for `1 ≤ t ≤ pref.length`,
    -- while `last` writes to `i_last = prevPtr p s₁.addPtr`, which was NOT touched by `pref`!
    have hnot_touched : ∀ (l : List (BitVec 8)) (s : EntropyStore p) (j : Fin p.poolWords),
        (∀ t : Nat, 1 ≤ t → t ≤ l.length →
          j.val ≠ (s.addPtr.val + t * (p.poolWords - 1)) % p.poolWords) →
        (mixPoolBytes mode s l).pool j = s.pool j := by
      intro l
      induction l with
      | nil => intro _ _ _; rfl
      | cons b rest ihr =>
        intro s j hdisj
        rw [mixPoolBytes_cons, ihr (mixPoolByte mode s b) j]
        · have hj1 : j ≠ prevPtr p s.addPtr := by
            intro heq
            have h1 := hdisj 1 (by omega) (by simp)
            have hv := congrArg Fin.val heq
            rw [prevPtr_val] at hv
            have hp0 := p.hPoolPos
            rw [hv] at h1
            exact h1 (by congr 1; omega)
          simp [mixPoolByte_pool, hj1]
        · intro t ht1 ht2
          have hsucc := hdisj (t + 1) (by omega) (by simp; omega)
          rw [mixPoolByte_addPtr, prevPtr_val]
          intro heq
          apply hsucc
          rw [heq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
          have hp0 := p.hPoolPos
          have : s.addPtr.val + p.poolWords - 1 + t * (p.poolWords - 1) =
              s.addPtr.val + (t + 1) * (p.poolWords - 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [this]
    -- Show `s₁.pool j = 0` for all `j ≠ i_last` directly from `hs₁_step`!
    set iLast := prevPtr p s₁.addPtr
    have hs₁_ne : ∀ j : Fin p.poolWords, j ≠ iLast → s₁.pool j = 0#32 := by
      intro j hj
      have hval := congrFun hs₁_step j
      simpa [mixPoolByte_pool, iLast, hj, zeroPool_apply] using hval
    -- Show `s₁.pool iLast = 0` because `pref` never touched `iLast`!
    have hiLast_fresh : ∀ t : Nat, 1 ≤ t → t ≤ pref.length →
        iLast.val ≠ (ptr0.val + t * (p.poolWords - 1)) % p.poolWords := by
      intro t ht1 ht2 heq
      have hiLast_val :
          iLast.val = (ptr0.val + (pref.length + 1) * (p.poolWords - 1)) % p.poolWords := by
        simp only [iLast, prevPtr_val]
        rw [addPtr_after_steps mode ⟨zeroPool p, ptr0, rot0, 0⟩ pref]
        have hp0 := p.hPoolPos
        dsimp only
        rw [Nat.add_sub_assoc hp0, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [hiLast_val] at heq
      -- Both sides equal `(ptr0 - d) mod poolWords` with `1 ≤ t < pref.length + 1 ≤ poolWords`.
      have hdiff_pos : 0 < pref.length + 1 - t := by omega
      have hdiff_lt : pref.length + 1 - t < p.poolWords := by omega
      have hmul_eq :
          ((ptr0.val + (pref.length + 1) * (p.poolWords - 1)) + (pref.length + 1)) % p.poolWords =
          ((ptr0.val + t * (p.poolWords - 1)) + (pref.length + 1)) % p.poolWords := by
        rw [Nat.add_mod, heq, ← Nat.add_mod]
      have hlhs :
          ((ptr0.val + (pref.length + 1) * (p.poolWords - 1)) + (pref.length + 1)) % p.poolWords =
          ptr0.val % p.poolWords := by
        have hp0 := p.hPoolPos
        have h1 : ptr0.val + (pref.length + 1) * (p.poolWords - 1) + (pref.length + 1) =
            ptr0.val + (pref.length + 1) * p.poolWords := by
          have : (pref.length + 1) * (p.poolWords - 1) + (pref.length + 1) =
              (pref.length + 1) * p.poolWords := by
            calc
              (pref.length + 1) * (p.poolWords - 1) + (pref.length + 1) =
                  (pref.length + 1) * ((p.poolWords - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = (pref.length + 1) * p.poolWords := by rw [Nat.sub_add_cancel hp0]
          omega
        rw [h1, Nat.add_mul_mod_self_right]
      have hrhs :
          ((ptr0.val + t * (p.poolWords - 1)) + (pref.length + 1)) % p.poolWords =
          (ptr0.val + (pref.length + 1 - t)) % p.poolWords := by
        have hp0 := p.hPoolPos
        have h1 : ptr0.val + t * (p.poolWords - 1) + (pref.length + 1) =
            ptr0.val + (pref.length + 1 - t) + t * p.poolWords := by
          have : t * (p.poolWords - 1) + t = t * p.poolWords := by
            calc
              t * (p.poolWords - 1) + t = t * ((p.poolWords - 1) + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
              _ = t * p.poolWords := by rw [Nat.sub_add_cancel hp0]
          omega
        rw [h1, Nat.add_mul_mod_self_right]
      rw [hlhs, hrhs] at hmul_eq
      have hptr := ptr0.isLt
      rw [Nat.mod_eq_of_lt hptr] at hmul_eq
      by_cases hsum : ptr0.val + (pref.length + 1 - t) < p.poolWords
      · rw [Nat.mod_eq_of_lt hsum] at hmul_eq
        omega
      · have hwrap : (ptr0.val + (pref.length + 1 - t)) % p.poolWords =
            ptr0.val + (pref.length + 1 - t) - p.poolWords := by
          have hge : p.poolWords ≤ ptr0.val + (pref.length + 1 - t) := by omega
          calc
            (ptr0.val + (pref.length + 1 - t)) % p.poolWords =
                (ptr0.val + (pref.length + 1 - t) - p.poolWords + p.poolWords) % p.poolWords := by
              rw [Nat.sub_add_cancel hge]
            _ = (ptr0.val + (pref.length + 1 - t) - p.poolWords) % p.poolWords :=
              Nat.add_mod_right _ _
            _ = ptr0.val + (pref.length + 1 - t) - p.poolWords := Nat.mod_eq_of_lt (by omega)
        rw [hwrap] at hmul_eq
        omega
    have hs₁_iLast : s₁.pool iLast = 0#32 :=
      hnot_touched pref ⟨zeroPool p, ptr0, rot0, 0⟩ iLast hiLast_fresh
    have hs₁_zero : s₁.pool = zeroPool p := by
      funext j
      by_cases hj : j = iLast
      · subst hj; exact hs₁_iLast
      · exact hs₁_ne j hj
    have hlast_zero : last = 0#8 := by
      have hval := congrFun hs₁_step iLast
      simp only [mixPoolByte_pool, iLast, ↓reduceIte, hs₁_zero, zeroPool_apply, tapXor_zeroPool,
        BitVec.xor_zero] at hval
      have htw := twistStep_bijective.injective (hval.trans twistStep_zero.symm)
      have hrot := rotateWord_injective mode s₁.inputRotate.val
        (htw.trans (rotateWord_zero mode s₁.inputRotate.val).symm)
      exact setWidth_byte_injective (hrot.trans (by decide : BitVec.setWidth 32 0#8 = 0#32).symm)
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hpref | rfl
    · exact ih pref.length (by omega) rfl hs₁_zero b hpref
    · exact hlast_zero

/-- **Pigeonhole upper bound on injectivity**:
whenever `4 * p.poolWords < k` (i.e., `k ≥ 129` for the 32-word output pool or `k ≥ 513` for the
128-word input pool), Formula-1 is necessarily SAT because `2^(8 * k) > 2^(32 * p.poolWords)`. -/
theorem formula1Sat_of_four_mul_lt (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat} (hk : 4 * p.poolWords < k) :
    Formula1Sat p mode ptr rot k := by
  by_contra hunsat
  have hinj := (not_formula1Sat_iff_forall_injective p mode ptr rot k).mp hunsat (zeroPool p)
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [card_inputBytes, card_poolState] at hcard
  have hlt : 2 ^ (32 * p.poolWords) < 2 ^ (8 * k) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-! ### Fixed-point chains ("longest chain", `main.tex:173, 375`) -/

/-- The reduced store state `(pool, addPtr, inputRotate)` without the monotonic counter, which
lives in a finite set and is permuted bijectively by `mixPoolByte`. -/
@[ext] structure CoreStore (p : PoolParams) where
  /-- Pool words. -/
  pool : PoolState p
  /-- Current pool pointer. -/
  addPtr : Fin p.poolWords
  /-- Current rotation value. -/
  inputRotate : Fin 32

private def coreStoreEquiv (p : PoolParams) :
    CoreStore p ≃ PoolState p × Fin p.poolWords × Fin 32 where
  toFun c := (c.pool, c.addPtr, c.inputRotate)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def mixCoreByte {p : PoolParams} (mode : RotationMode) (b : BitVec 8)
    (c : CoreStore p) : CoreStore p :=
  let s' := mixPoolByte mode ⟨c.pool, c.addPtr, c.inputRotate, 0⟩ b
  ⟨s'.pool, s'.addPtr, s'.inputRotate⟩

private def unmixCoreByte {p : PoolParams} (mode : RotationMode) (b : BitVec 8)
    (c : CoreStore p) : CoreStore p :=
  let s' := unmixPoolByte mode ⟨c.pool, c.addPtr, c.inputRotate, 0⟩ b
  ⟨s'.pool, s'.addPtr, s'.inputRotate⟩

private lemma mixCoreByte_iterate {p : PoolParams} (mode : RotationMode) (b : BitVec 8)
    (c : CoreStore p) (k : Nat) :
    (mixCoreByte mode b)^[k] c =
      let s' := mixPoolBytes mode ⟨c.pool, c.addPtr, c.inputRotate, 0⟩ (List.replicate k b)
      ⟨s'.pool, s'.addPtr, s'.inputRotate⟩ := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (mixCoreByte mode b c), List.replicate_succ,
      mixPoolBytes_cons]
    have hcnt : (mixPoolByte mode ⟨c.pool, c.addPtr, c.inputRotate, 0⟩ b).entropyCount = 0 := rfl
    have heq :
        (⟨(mixCoreByte mode b c).pool, (mixCoreByte mode b c).addPtr,
          (mixCoreByte mode b c).inputRotate, 0⟩ : EntropyStore p) =
        mixPoolByte mode ⟨c.pool, c.addPtr, c.inputRotate, 0⟩ b :=
      EntropyStore.ext rfl rfl rfl hcnt.symm
    simp only [heq]

/-- **Unbounded full-store return chains (`main.tex:173, 375`)**:
for any tap-valid pool configuration, any rotation mode, any initial store `s`, any byte `b`, and
any target bound `M`, there exists a chain length `k ≥ M` such that mixing `k` copies of `b`
returns the exact initial `EntropyStore` (`pool`, `addPtr`, `inputRotate`, and `entropyCount`). -/
theorem exists_unbounded_store_return_chain {p : PoolParams} (hp : p.ValidTaps)
    (mode : RotationMode) (s : EntropyStore p) (b : BitVec 8) (M : Nat) :
    ∃ k : Nat, M ≤ k ∧ 1 ≤ k ∧ mixPoolBytes mode s (List.replicate k b) = s := by
  let _ : Fintype (CoreStore p) := Fintype.ofEquiv _ (coreStoreEquiv p).symm
  let f : CoreStore p → CoreStore p := mixCoreByte mode b
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ h
    have hinv : ∀ c : CoreStore p, unmixCoreByte mode b (f c) = c := fun c ↦ by
      have hu := unmixPoolByte_mixPoolByte hp mode ⟨c.pool, c.addPtr, c.inputRotate, 0⟩ b
      exact CoreStore.ext (congrArg EntropyStore.pool hu) (congrArg EntropyStore.addPtr hu)
        (congrArg EntropyStore.inputRotate hu)
    rw [← hinv c₁, ← hinv c₂, h]
  let c0 : CoreStore p := ⟨s.pool, s.addPtr, s.inputRotate⟩
  have hlt : Fintype.card (CoreStore p) < Fintype.card (Fin (Fintype.card (CoreStore p) + 1)) := by
    simp
  obtain ⟨i, j, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun n : Fin (Fintype.card (CoreStore p) + 1) ↦ f^[n.val] c0) hlt
  have hex_period : ∃ d : Nat, 1 ≤ d ∧ f^[d] c0 = c0 := by
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun hv ↦ hne (Fin.ext hv)
      omega
    rcases hlt_or with hij | hji
    · refine ⟨j.val - i.val, by omega, ?_⟩
      have h1 : f^[i.val] (f^[j.val - i.val] c0) = f^[i.val] c0 := by
        rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega, ← heq]
      exact (hf_inj.iterate i.val) h1
    · refine ⟨i.val - j.val, by omega, ?_⟩
      have h1 : f^[j.val] (f^[i.val - j.val] c0) = f^[j.val] c0 := by
        rw [← Function.iterate_add_apply, show j.val + (i.val - j.val) = i.val by omega, heq]
      exact (hf_inj.iterate j.val) h1
  obtain ⟨d, hd1, hperiod⟩ := hex_period
  have hmul_iter : ∀ m : Nat, f^[d * m] c0 = c0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hperiod, ih]
  let m := M + 1
  refine ⟨d * m, ?_, ?_, ?_⟩
  · calc M ≤ M + 1 := Nat.le_succ M
      _ = 1 * m := (Nat.one_mul m).symm
      _ ≤ d * m := Nat.mul_le_mul_right m hd1
  · calc 1 ≤ 1 * 1 := le_refl 1
      _ ≤ d * m := Nat.mul_le_mul hd1 (by omega)
  · have hiter : (mixCoreByte mode b)^[d * m] c0 = c0 := hmul_iter m
    rw [mixCoreByte_iterate] at hiter
    have hmeta := mixPoolBytes_meta_indep mode s.pool s.pool s.addPtr s.inputRotate
      s.entropyCount 0 (List.replicate (d * m) b) (List.replicate (d * m) b) rfl
    have hpool_indep : ∀ (s₁ s₂ : EntropyStore p) (l : List (BitVec 8)),
        s₁.pool = s₂.pool → s₁.addPtr = s₂.addPtr → s₁.inputRotate = s₂.inputRotate →
        (mixPoolBytes mode s₁ l).pool = (mixPoolBytes mode s₂ l).pool := by
      intro s₁ s₂ l hp0 ha hr
      induction l generalizing s₁ s₂ with
      | nil => exact hp0
      | cons x xs ih =>
        apply ih
        · funext j; simp [mixPoolByte_pool, hp0, ha, hr]
        · simp [mixPoolByte_addPtr, ha]
        · simp [mixPoolByte_inputRotate, ha, hr]
    have hcnt : ∀ (st : EntropyStore p) (l : List (BitVec 8)),
        (mixPoolBytes mode st l).entropyCount = st.entropyCount := by
      intro st l
      induction l generalizing st with
      | nil => rfl
      | cons x xs ih => exact ih (mixPoolByte mode st x)
    refine EntropyStore.ext ?_ ?_ ?_ (hcnt s _)
    · exact (hpool_indep s ⟨s.pool, s.addPtr, s.inputRotate, 0⟩ _ rfl rfl rfl).trans
        (congrArg CoreStore.pool hiter)
    · exact hmeta.1.trans (congrArg CoreStore.addPtr hiter)
    · exact hmeta.2.trans (congrArg CoreStore.inputRotate hiter)

/-- **Nontrivial 1-byte fixed point (`main.tex:173`)**:
for any byte `b` (including nonzero `b = 1#8`) and any tap-valid pool where `tap5` is distinct from
the other four taps modulo `p.poolWords` (such as both `inputPoolParams` and `outputPoolParams`),
there exists a nonzero pool `x` left unchanged by mixing `[b]`. -/
theorem exists_nontrivial_fixedPoint_one_byte {p : PoolParams} (hp : p.ValidTaps)
    (mode : RotationMode) (ptr : Fin p.poolWords) (rot : Fin 32)
    (hdistinct : tapIndex p (prevPtr p ptr) p.tap5 ≠ tapIndex p (prevPtr p ptr) p.tap1 ∧
      tapIndex p (prevPtr p ptr) p.tap5 ≠ tapIndex p (prevPtr p ptr) p.tap2 ∧
      tapIndex p (prevPtr p ptr) p.tap5 ≠ tapIndex p (prevPtr p ptr) p.tap3 ∧
      tapIndex p (prevPtr p ptr) p.tap5 ≠ tapIndex p (prevPtr p ptr) p.tap4)
    (b : BitVec 8) (hb : b ≠ 0#8) :
    ∃ x : PoolState p, x ≠ zeroPool p ∧
      mixPoolBytesVec mode ptr rot x (fun _ : Fin 1 ↦ b) = x := by
  rw [PoolParams.validTaps_iff] at hp
  let i' := prevPtr p ptr
  let j5 := tapIndex p i' p.tap5
  have hj5_ne : j5 ≠ i' := tapIndex_ne_self i' hp.2.2.2.2
  let w0 : BitVec 32 := rotateWord mode (BitVec.setWidth 32 b) rot.val
  let x : PoolState p := fun j ↦ if j = j5 then w0 else 0#32
  have hw0_ne : w0 ≠ 0#32 := by
    intro h0
    apply hb
    exact setWidth_byte_injective (rotateWord_injective mode rot.val
      (h0.trans (rotateWord_zero mode rot.val).symm) |>.trans
      (by decide : BitVec.setWidth 32 0#8 = 0#32).symm)
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    have hval := congrFun hx0 j5
    simp only [x, ↓reduceIte, zeroPool_apply] at hval
    exact hw0_ne hval
  · funext j
    simp only [mixPoolBytesVec_eq, List.ofFn_succ, List.ofFn_zero, mixPoolBytes_cons,
      mixPoolBytes_nil, mixPoolByte_pool]
    by_cases hj : j = prevPtr p ptr
    · subst hj
      simp only [↓reduceIte]
      have hx_i : x i' = 0#32 := by simp [x, hj5_ne.symm]
      have htap : tapXor x i' = w0 := by
        simp only [tapXor_eq, x, j5, i', hdistinct.1.symm, hdistinct.2.1.symm,
          hdistinct.2.2.1.symm, hdistinct.2.2.2.symm, ↓reduceIte, BitVec.zero_xor]
      change twistStep (w0 ^^^ x i' ^^^ tapXor x i') = x i'
      rw [hx_i, htap, BitVec.xor_zero, BitVec.xor_self, twistStep_zero]
    · simp [hj]

/-- **Nontrivial fixed-point chains of EVERY positive length `k ≥ 1` (`main.tex:173, 375`)**:
for any tap-valid pool, any rotation mode, any initial `(ptr, rot)`, and ANY length `k ≥ 1`,
there exists a nontrivial pair `(x, bs)` with `(x ≠ zeroPool p ∨ bs ≠ 0)` such that
`mixPoolBytesVec mode ptr rot x bs = x`. -/
theorem exists_nontrivial_pool_fixedPoint (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) {k : Nat} (hk : 1 ≤ k) :
    ∃ (x : PoolState p) (bs : Fin k → BitVec 8),
      (x ≠ zeroPool p ∨ bs ≠ fun _ ↦ 0#8) ∧
      mixPoolBytesVec mode ptr rot x bs = x := by
  let L : PoolState p → PoolState p :=
    fun x ↦ xorPool (mixPoolBytesVec mode ptr rot x (fun _ : Fin k ↦ 0#8)) x
  by_cases hinj : Function.Injective L
  · have hsurj : Function.Surjective L := Finite.injective_iff_surjective.mp hinj
    let bs : Fin k → BitVec 8 := fun j ↦ if j.val = 0 then 1#8 else 0#8
    have hbs_ne : bs ≠ fun _ ↦ 0#8 := by
      intro h
      have h0 := congrFun h ⟨0, by omega⟩
      simp only [bs, ↓reduceIte] at h0
      exact absurd h0 (by decide)
    obtain ⟨x, hx⟩ := hsurj (mixPoolBytesVec mode ptr rot (zeroPool p) bs)
    refine ⟨x, bs, Or.inr hbs_ne, ?_⟩
    rw [mixPoolBytesVec_decompose mode ptr rot x bs, ← hx]
    simp only [L, ← xorPool_assoc, xorPool_self, zeroPool_xorPool]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨x₁, x₂, hL, hne⟩ := hinj
    let x := xorPool x₁ x₂
    have hx_ne : x ≠ zeroPool p := by
      intro h0
      apply hne
      have := congrArg (xorPool x₁) h0
      simpa [x, ← xorPool_assoc] using this.symm
    refine ⟨x, fun _ ↦ 0#8, Or.inl hx_ne, ?_⟩
    have hL_lin : ∀ a b : PoolState p, L (xorPool a b) = xorPool (L a) (L b) := by
      intro a b
      have hmix := mixPoolBytes_xor mode a b ptr rot
        (List.ofFn (fun _ : Fin k ↦ 0#8)) (List.ofFn (fun _ : Fin k ↦ 0#8)) (by simp)
      have hzip : List.zipWith (· ^^^ ·) (List.ofFn (fun _ : Fin k ↦ 0#8))
          (List.ofFn (fun _ : Fin k ↦ 0#8)) = List.ofFn (fun _ : Fin k ↦ 0#8) := by
        apply List.ext_getElem (by simp)
        intro i hi₁ hi₂
        simp
      rw [hzip] at hmix
      funext j
      have hm := congrFun hmix j
      simp only [L, mixPoolBytesVec_eq, xorPool_apply] at hm ⊢
      rw [hm]
      ac_rfl
    have hLx : L x = zeroPool p := by
      rw [hL_lin x₁ x₂, hL, xorPool_self]
    have hLx' := congrArg (fun z ↦ xorPool z x) hLx
    simpa [L, xorPool_assoc, xorPool_self, xorPool_zeroPool, zeroPool_xorPool] using hLx'

end Papers.arxiv_2312_03369
