module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling-Hua Chang, Po-Ning Chen, Fady Alajaji,
   "On Decoder Ties for the Binary Symmetric Channel with Arbitrarily Distributed Input",
   arXiv:2303.08175 (v1), https://arxiv.org/abs/2303.08175v1, DOI:
   https://doi.org/10.3390/e25040668. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Mathlib.InformationTheory.Hamming

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Basic Definitions for MAP Decoder Ties over the Binary Symmetric Channel

Foundational definitions and identities for block codes transmitted over the memoryless binary
symmetric channel (BSC) with crossover probability $0 < p < 1/2$ under an arbitrary input prior
distribution and maximum a posteriori (MAP) decoding:

* Coordinate-restricted Hamming distance $d(x^n, y^n \mid \mathcal{S})$ on `Fin n → Bool`.
* The BSC likelihood ratio $q = (1 - p) / p > 1$, joint codeword-output probability mass
  $P_{X^n, Y^n}(\mathbf{c}_i, y^n) = P_{X^n}(\mathbf{c}_i) p^n q^{n - d(\mathbf{c}_i, y^n)}$,
  marginal output probability $P_{Y^n}(y^n)$, posterior probability
  $P_{X^n \mid Y^n}(\mathbf{c}_i \mid y^n)$, single-bit flip scaling identities, and bitwise
  translation invariance.
* MAP decoders, the minimum MAP decoding error probability $a_n$, the tie-inducing output sets
  $\mathcal{T}_i$ and tie probability $\delta_n$, the tie-free error sets $\mathcal{N}_i$ and
  tie-free error probability $b_n$, the sandwich inequality $b_n \le a_n \le b_n + \delta_n$, and
  the weighted ratio-sum inequality.

## Main declarations

* `Papers.arxiv_2303_08175.hammingDistOn`: Hamming distance restricted to a coordinate subset
  `S : Finset (Fin n)`.
* `Papers.arxiv_2303_08175.bscRatio`: BSC likelihood ratio $q = (1 - p) / p$.
* `Papers.arxiv_2303_08175.bscCodeJoint`, `Papers.arxiv_2303_08175.jointProb`,
  `Papers.arxiv_2303_08175.outputProb`, `Papers.arxiv_2303_08175.posteriorProb`: joint,
  marginal output, and posterior probability masses over the $n$-fold BSC.
* `Papers.arxiv_2303_08175.jointProb_eq_pow_mul_bscRatio_pow`: exact exponential representation
  $P_{X^n, Y^n}(\mathbf{c}_i, y^n) = P_{X^n}(\mathbf{c}_i) p^n q^{n - d(\mathbf{c}_i, y^n)}$.
* `Papers.arxiv_2303_08175.IsMAPDecoder`, `Papers.arxiv_2303_08175.minMapErrProb`,
  `Papers.arxiv_2303_08175.tieSet`, `Papers.arxiv_2303_08175.noTieErrSet`,
  `Papers.arxiv_2303_08175.tieProb`, `Papers.arxiv_2303_08175.noTieErrProb`: MAP decoder
  optimality, tie and tie-free error events, posterior characterizations, XOR translation
  invariance, and $b_n \le a_n \le b_n + \delta_n$.

## Source correspondence

From `paper-revised.tex` (`arXiv:2303.08175v1`):

* Section 1 (restricted Hamming distance): `hammingDistOn`, `hammingDistOn_empty`,
  `hammingDistOn_univ`.
* Section 2, `\eqref{MAP}`, `\eqref{b_p}`, `\eqref{delta_p}`, `\eqref{eq:anbndn}`, Eq. (12),
  `\eqref{p1-tn_a}`, `\eqref{delta_n}`, `\eqref{eq:no-ties}`, `\eqref{eq:bn-form}`,
  `\eqref{rate-sum}`: `bscRatio`, `outputProb`, `posteriorProb`, `IsMAPDecoder`,
  `isMAPDecoder_iff_posterior`, `minMapErrProb`, `tieSet`, `mem_tieSet_iff_posterior`,
  `noTieErrSet`, `mem_noTieErrSet_iff_posterior`, `tieProb`, `noTieErrProb`,
  `noTieErrProb_le_minMapErrProb`, `minMapErrProb_le_noTieErrProb_add_tieProb`,
  `sum_le_mul_sum_of_forall_le`.
* Section 3, `\eqref{prob}` and Footnote 1: `jointProb_eq_pow_mul_bscRatio_pow`,
  `jointProb_xorWords`, `minMapErrProb_xorWords`, `tieProb_xorWords`, `noTieErrProb_xorWords`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08175

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory ProbabilityTheory

/-! ### Restricted Hamming distance on binary tuples -/

section RestrictedHamming

variable {n : ℕ}

/-- The Hamming distance between binary words `x y : Fin n → Bool` restricted to a coordinate
subset `S : Finset (Fin n)`. -/
@[expose] def hammingDistOn (S : Finset (Fin n)) (x y : Fin n → Bool) : ℕ :=
  (S.filter fun t ↦ x t ≠ y t).card

/-- Definitional unfolding of `hammingDistOn`. -/
theorem hammingDistOn_def (S : Finset (Fin n)) (x y : Fin n → Bool) :
    hammingDistOn S x y = (S.filter fun t ↦ x t ≠ y t).card := by
  unfold hammingDistOn
  rfl

/-- Restricted Hamming distance over the empty coordinate set is `0`. -/
@[simp, grind =]
theorem hammingDistOn_empty (x y : Fin n → Bool) : hammingDistOn ∅ x y = 0 := by
  simp [hammingDistOn_def]

/-- Restricted Hamming distance over `Finset.univ` equals `hammingDist x y`. -/
@[simp, grind =]
theorem hammingDistOn_univ (x y : Fin n → Bool) :
    hammingDistOn Finset.univ x y = hammingDist x y := by
  unfold hammingDistOn hammingDist
  rfl

/-- Symmetry of `hammingDistOn`. -/
theorem hammingDistOn_comm (S : Finset (Fin n)) (x y : Fin n → Bool) :
    hammingDistOn S x y = hammingDistOn S y x := by
  simp_rw [hammingDistOn_def, ne_comm]

/-- `hammingDistOn S x y` is at most `S.card`. -/
theorem hammingDistOn_le_card (S : Finset (Fin n)) (x y : Fin n → Bool) :
    hammingDistOn S x y ≤ S.card :=
  Finset.card_filter_le S _

/-- `hammingDistOn S x y = S.card` iff `x` and `y` disagree at every coordinate in `S`. -/
theorem hammingDistOn_eq_card_iff {S : Finset (Fin n)} {x y : Fin n → Bool} :
    hammingDistOn S x y = S.card ↔ ∀ t ∈ S, x t ≠ y t := by
  rw [hammingDistOn_def, Finset.card_filter_eq_iff]

/-- `hammingDistOn S x y = 0` iff `x` and `y` agree at every coordinate in `S`. -/
theorem hammingDistOn_eq_zero_iff {S : Finset (Fin n)} {x y : Fin n → Bool} :
    hammingDistOn S x y = 0 ↔ ∀ t ∈ S, x t = y t := by
  simp [hammingDistOn_def, Finset.filter_eq_empty_iff]

/-- Additivity of `hammingDistOn` over disjoint coordinate sets. -/
theorem hammingDistOn_union_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (x y : Fin n → Bool) :
    hammingDistOn (S ∪ T) x y = hammingDistOn S x y + hammingDistOn T x y := by
  have hdisj : Disjoint (S.filter fun t ↦ x t ≠ y t) (T.filter fun t ↦ x t ≠ y t) :=
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦
      Finset.disjoint_left.mp hST (Finset.mem_filter.mp ht1).1 (Finset.mem_filter.mp ht2).1
  rw [hammingDistOn_def, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
    hammingDistOn_def, hammingDistOn_def]

/-- Difference decomposition of `hammingDistOn` for `T ⊆ S`. -/
theorem hammingDistOn_sdiff {S T : Finset (Fin n)} (hTS : T ⊆ S) (x y : Fin n → Bool) :
    hammingDistOn (S \ T) x y + hammingDistOn T x y = hammingDistOn S x y := by
  rw [← hammingDistOn_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hTS]

/-- Decomposition of total `hammingDist x y` into `S` and `Sᶜ`. -/
theorem hammingDist_eq_add_hammingDistOn_compl (S : Finset (Fin n)) (x y : Fin n → Bool) :
    hammingDist x y = hammingDistOn S x y + hammingDistOn Sᶜ x y := by
  rw [← hammingDistOn_univ, ← hammingDistOn_union_of_disjoint disjoint_compl_right,
    Finset.union_compl]

/-- Monotonicity of `hammingDistOn` with respect to subset inclusion. -/
theorem hammingDistOn_le_of_subset {S T : Finset (Fin n)} (hST : S ⊆ T) (x y : Fin n → Bool) :
    hammingDistOn S x y ≤ hammingDistOn T x y :=
  Finset.card_le_card (Finset.filter_subset_filter _ hST)

/-- Flipping coordinate `t₀ ∉ S` in `y` leaves `hammingDistOn S x y` unchanged. -/
theorem hammingDistOn_update_of_notMem {S : Finset (Fin n)} {t₀ : Fin n} (ht₀ : t₀ ∉ S)
    (x y : Fin n → Bool) (b : Bool) :
    hammingDistOn S x (Function.update y t₀ b) = hammingDistOn S x y := by
  rw [hammingDistOn_def, hammingDistOn_def]
  congr 1
  refine Finset.filter_congr fun t ht ↦ ?_
  have hne : t ≠ t₀ := fun h ↦ ht₀ (h ▸ ht)
  simp [hne]

/-- Flipping coordinate `t₀ ∈ S` from `x t₀` to `!x t₀` increases `hammingDistOn S x y` by `1`. -/
theorem hammingDistOn_update_flip_eq {S : Finset (Fin n)} {t₀ : Fin n} (ht₀ : t₀ ∈ S)
    (x y : Fin n → Bool) (hy : y t₀ = x t₀) :
    hammingDistOn S x (Function.update y t₀ (!y t₀)) = hammingDistOn S x y + 1 := by
  rw [hammingDistOn_def, hammingDistOn_def]
  have hsub : (S.filter fun t ↦ x t ≠ Function.update y t₀ (!y t₀) t) =
      insert t₀ (S.filter fun t ↦ x t ≠ y t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    rcases eq_or_ne t t₀ with rfl | hne
    · simp [ht₀, hy]
    · simp [hne]
  have hnotmem : t₀ ∉ S.filter fun t ↦ x t ≠ y t := by simp [hy]
  rw [hsub, Finset.card_insert_of_notMem hnotmem]

/-- Flipping coordinate `t₀ ∈ S` when `y t₀ ≠ x t₀` decreases `hammingDistOn S x y` by `1`. -/
theorem hammingDistOn_update_flip_ne {S : Finset (Fin n)} {t₀ : Fin n} (ht₀ : t₀ ∈ S)
    (x y : Fin n → Bool) (hy : y t₀ ≠ x t₀) :
    hammingDistOn S x (Function.update y t₀ (!y t₀)) + 1 = hammingDistOn S x y := by
  rw [hammingDistOn_def, hammingDistOn_def]
  have hbool : (!y t₀) = x t₀ := by cases hx : x t₀ <;> cases hy' : y t₀ <;> simp_all
  have hsub : (S.filter fun t ↦ x t ≠ y t) =
      insert t₀ (S.filter fun t ↦ x t ≠ Function.update y t₀ (!y t₀) t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    rcases eq_or_ne t t₀ with rfl | hne
    · simp [ht₀, hbool, ne_comm.mp hy]
    · simp [hne]
  have hnotmem : t₀ ∉ S.filter fun t ↦ x t ≠ Function.update y t₀ (!y t₀) t := by
    simp [hbool]
  rw [hsub, Finset.card_insert_of_notMem hnotmem]

end RestrictedHamming

/-! ### Joint message-output probability mass over the $n$-fold BSC -/

section BSCJoint

/-- The BSC likelihood ratio $q = (1 - p) / p$. -/
noncomputable def bscRatio (p : ℝ) : ℝ := (1 - p) / p

/-- Definitional unfolding of `bscRatio`. -/
theorem bscRatio_def (p : ℝ) : bscRatio p = (1 - p) / p := by
  unfold bscRatio
  rfl

/-- For `0 < p` and `p < 1`, `bscRatio p` is strictly positive. -/
theorem bscRatio_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < bscRatio p :=
  div_pos (sub_pos.mpr hp1) hp0

/-- For `0 < p` and `p < 1 / 2`, `1 < bscRatio p`. -/
theorem one_lt_bscRatio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 1 < bscRatio p := by
  rw [bscRatio_def, one_lt_div hp0]
  linarith

/-- Joint message-output probability mass function on `Fin M × (Fin n → Bool)` induced by prior
`π : PMF (Fin M)`, encoder `c : Fin M → (Fin n → Bool)`, and the $n$-fold extension of
`binarySymmetricChannel p hp0 hp1`. -/
noncomputable def bscCodeJoint (n M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) : PMF (Fin M × (Fin n → Bool)) :=
  channelJointPMF π fun i ↦ dmcExtend n (binarySymmetricChannel p hp0 hp1) (c i)

/-- Definitional unfolding of `bscCodeJoint`. -/
theorem bscCodeJoint_def (n M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) :
    bscCodeJoint n M p hp0 hp1 c π =
      channelJointPMF π fun i ↦ dmcExtend n (binarySymmetricChannel p hp0 hp1) (c i) := by
  unfold bscCodeJoint
  rfl

/-- Real-valued joint probability mass $P_{X^n, Y^n}(\mathbf{c}_i, y^n)$ of message `i` and
received word `y`. -/
noncomputable def jointProb {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool) : ℝ :=
  (bscCodeJoint n M p hp0 hp1 c π (i, y)).toReal

/-- Definitional unfolding of `jointProb`. -/
theorem jointProb_def {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool) :
    jointProb p hp0 hp1 c π i y = (bscCodeJoint n M p hp0 hp1 c π (i, y)).toReal := by
  unfold jointProb
  rfl

/-- `jointProb` is always nonnegative. -/
theorem jointProb_nonneg {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool) :
    0 ≤ jointProb p hp0 hp1 c π i y :=
  ENNReal.toReal_nonneg

/-- `jointProb` equals
`(π i).toReal * ((dmcExtend n (binarySymmetricChannel p hp0 hp1) (c i)) y).toReal`. -/
theorem jointProb_eq_mul {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool) :
    jointProb p hp0 hp1 c π i y =
      (π i).toReal *
        ((dmcExtend n (binarySymmetricChannel p hp0 hp1) (c i)) y).toReal := by
  rw [jointProb_def, bscCodeJoint_def, channelJointPMF_apply, ENNReal.toReal_mul]

/-- The total joint probability mass over all messages and received words is `1`. -/
theorem sum_jointProb_eq_one {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) :
    ∑ i : Fin M, ∑ y : Fin n → Bool, jointProb p hp0 hp1 c π i y = 1 := by
  simp_rw [jointProb_def]
  rw [← Fintype.sum_prod_type']
  exact (bscCodeJoint n M p hp0 hp1 c π).sum_toReal_eq_one

/-- Real-valued transition probability of the $n$-fold BSC:
$P_{Y^n \mid X^n}(y^n \mid x^n) = p^n q^{n - d(x^n, y^n)}$ for `0 < p < 1`. -/
theorem toReal_dmcExtend_bsc_apply {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x y : Fin n → Bool) :
    ((dmcExtend n (binarySymmetricChannel p hp0.le hp1.le) x) y).toReal =
      p ^ n * bscRatio p ^ (n - hammingDist x y) := by
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  have hterm : ∀ t : Fin n,
      (binarySymmetricChannel p hp0.le hp1.le (x t) (y t)).toReal =
        p * (if x t = y t then bscRatio p else 1) := fun t ↦ by
    rw [toReal_binarySymmetricChannel_apply]
    rcases eq_or_ne (x t) (y t) with hxy | hxy
    · rw [ite_eq_left hxy.symm, ite_eq_left hxy, bscRatio_def, mul_div_cancel₀ _ hp0.ne']
    · rw [ite_eq_right (Ne.symm hxy), ite_eq_right hxy, mul_one]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Finset.prod_filter]
  have hcard : (Finset.univ.filter fun t : Fin n ↦ x t = y t).card = n - hammingDist x y := by
    have hsum : (Finset.univ.filter fun t : Fin n ↦ x t = y t).card +
        (Finset.univ.filter fun t : Fin n ↦ ¬(x t = y t)).card = n := by
      simpa [Fintype.card_fin] using
        Finset.univ.card_filter_add_card_filter_not (fun t : Fin n ↦ x t = y t)
    have hhd : (Finset.univ.filter fun t : Fin n ↦ ¬(x t = y t)).card = hammingDist x y := rfl
    omega
  rw [Finset.prod_const, hcard]

/-- Closed-form joint probability mass over the $n$-fold BSC:
$P_{X^n, Y^n}(\mathbf{c}_i, y^n) = P_{X^n}(\mathbf{c}_i) p^n q^{n - d(\mathbf{c}_i, y^n)}$. -/
theorem jointProb_eq_pow_mul_bscRatio_pow {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool) :
    jointProb p hp0.le hp1.le c π i y =
      (π i).toReal * p ^ n * bscRatio p ^ (n - hammingDist (c i) y) := by
  rw [jointProb_eq_mul, toReal_dmcExtend_bsc_apply hp0 hp1, mul_assoc]

/-- Under positive prior `0 < π i` and `0 < p < 1`, `jointProb` is strictly positive. -/
theorem jointProb_pos {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : Fin M → (Fin n → Bool)) {π : PMF (Fin M)} (hπ : ∀ i, 0 < π i)
    (i : Fin M) (y : Fin n → Bool) :
    0 < jointProb p hp0.le hp1.le c π i y := by
  rw [jointProb_eq_pow_mul_bscRatio_pow hp0 hp1]
  have hπ_pos : 0 < (π i).toReal := ENNReal.toReal_pos (hπ i).ne' (π.apply_ne_top i)
  have hq_pos : 0 < bscRatio p := bscRatio_pos hp0 hp1
  positivity

/-- Flipping coordinate `t₀` in `y` when `y t₀ = c i t₀` divides `jointProb` by `bscRatio p`. -/
theorem jointProb_update_flip_eq_mul_bscRatio {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool)
    (t₀ : Fin n) (hy : y t₀ = c i t₀) :
    jointProb p hp0.le hp1.le c π i (Function.update y t₀ (!y t₀)) * bscRatio p =
      jointProb p hp0.le hp1.le c π i y := by
  have hd : hammingDist (c i) (Function.update y t₀ (!y t₀)) = hammingDist (c i) y + 1 := by
    simpa [hammingDistOn_univ] using
      hammingDistOn_update_flip_eq (Finset.mem_univ t₀) (c i) y hy
  have hle : hammingDist (c i) y + 1 ≤ n := by
    rw [← hd]
    exact hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)
  rw [jointProb_eq_pow_mul_bscRatio_pow hp0 hp1, jointProb_eq_pow_mul_bscRatio_pow hp0 hp1, hd]
  have hexp : n - hammingDist (c i) y = (n - (hammingDist (c i) y + 1)) + 1 := by omega
  rw [hexp, pow_succ, mul_assoc]

/-- Flipping coordinate `t₀` in `y` when `y t₀ ≠ c i t₀` multiplies `jointProb` by `bscRatio p`. -/
theorem jointProb_update_flip_ne {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool)
    (t₀ : Fin n) (hy : y t₀ ≠ c i t₀) :
    jointProb p hp0.le hp1.le c π i (Function.update y t₀ (!y t₀)) =
      jointProb p hp0.le hp1.le c π i y * bscRatio p := by
  have hd : hammingDist (c i) (Function.update y t₀ (!y t₀)) + 1 = hammingDist (c i) y := by
    simpa [hammingDistOn_univ] using
      hammingDistOn_update_flip_ne (Finset.mem_univ t₀) (c i) y hy
  have hle : hammingDist (c i) y ≤ n :=
    hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)
  rw [jointProb_eq_pow_mul_bscRatio_pow hp0 hp1, jointProb_eq_pow_mul_bscRatio_pow hp0 hp1]
  have hexp : n - hammingDist (c i) (Function.update y t₀ (!y t₀)) =
      (n - hammingDist (c i) y) + 1 := by omega
  rw [hexp, pow_succ]
  ring

/-- Real-valued marginal output probability mass $P_{Y^n}(y^n)$ of received word `y` over the
$n$-fold BSC under input prior `π` and encoder `c`. -/
noncomputable def outputProb {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (y : Fin n → Bool) : ℝ :=
  (channelOutputPMF π
    (fun i ↦ dmcExtend n (binarySymmetricChannel p hp0 hp1) (c i)) y).toReal

/-- Definitional unfolding of `outputProb`. -/
theorem outputProb_def {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (y : Fin n → Bool) :
    outputProb p hp0 hp1 c π y =
      (channelOutputPMF π
        (fun i ↦ dmcExtend n (binarySymmetricChannel p hp0 hp1) (c i)) y).toReal := by
  unfold outputProb
  rfl

/-- `outputProb` equals the sum of `jointProb` over all message indices `i : Fin M`. -/
theorem outputProb_eq_sum {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (y : Fin n → Bool) :
    outputProb p hp0 hp1 c π y = ∑ i : Fin M, jointProb p hp0 hp1 c π i y := by
  rw [outputProb_def, toReal_channelOutputPMF_apply]
  simp_rw [jointProb_eq_mul]

/-- For `0 < M` and `0 < p < 1`, `outputProb` is strictly positive at every received word `y`. -/
theorem outputProb_pos {n M : ℕ} (hM : 0 < M) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (y : Fin n → Bool) :
    0 < outputProb p hp0.le hp1.le c π y := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [outputProb_eq_sum]
  have hsum_π : ∑ i : Fin M, (π i).toReal = 1 := π.sum_toReal_eq_one
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin M)), 0 < (π i).toReal := by
    by_contra! hle
    have hle_sum : ∑ i : Fin M, (π i).toReal ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hle i (Finset.mem_univ i)
    linarith
  obtain ⟨i₀, _, hi₀⟩ := hex
  have hterm_pos : 0 < jointProb p hp0.le hp1.le c π i₀ y := by
    rw [jointProb_eq_pow_mul_bscRatio_pow hp0 hp1]
    have hq_pos : 0 < bscRatio p := bscRatio_pos hp0 hp1
    positivity
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun i _ ↦ jointProb_nonneg p hp0.le hp1.le c π i y)
      (Finset.mem_univ i₀))

/-- Posterior probability
$P_{X^n \mid Y^n}(\mathbf{c}_i \mid y^n) = P_{X^n, Y^n}(\mathbf{c}_i, y^n) / P_{Y^n}(y^n)$
of message `i` given received word `y`. -/
noncomputable def posteriorProb {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool) : ℝ :=
  jointProb p hp0 hp1 c π i y / outputProb p hp0 hp1 c π y

/-- Definitional unfolding of `posteriorProb`. -/
theorem posteriorProb_def {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool) :
    posteriorProb p hp0 hp1 c π i y =
      jointProb p hp0 hp1 c π i y / outputProb p hp0 hp1 c π y := by
  unfold posteriorProb
  rfl

/-- `posteriorProb` is always nonnegative. -/
theorem posteriorProb_nonneg {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool) :
    0 ≤ posteriorProb p hp0 hp1 c π i y :=
  div_nonneg (jointProb_nonneg p hp0 hp1 c π i y) ENNReal.toReal_nonneg

/-- Multiplying `posteriorProb` by `outputProb` recovers `jointProb`. -/
theorem posteriorProb_mul_outputProb {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool) :
    posteriorProb p hp0 hp1 c π i y * outputProb p hp0 hp1 c π y =
      jointProb p hp0 hp1 c π i y := by
  rw [posteriorProb_def]
  rcases eq_or_ne (outputProb p hp0 hp1 c π y) 0 with h0 | hne
  · have hsum0 : ∑ r : Fin M, jointProb p hp0 hp1 c π r y = 0 := by
      rw [← outputProb_eq_sum, h0]
    have hi0 : jointProb p hp0 hp1 c π i y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun r _ ↦ jointProb_nonneg p hp0 hp1 c π r y)).mp hsum0 i (Finset.mem_univ i)
    simp [h0, hi0]
  · exact div_mul_cancel₀ _ hne

/-- For `0 < M` and `0 < p < 1`, the posterior probabilities sum to `1` over `i : Fin M`. -/
theorem sum_posteriorProb_eq_one {n M : ℕ} (hM : 0 < M) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (y : Fin n → Bool) :
    ∑ i : Fin M, posteriorProb p hp0.le hp1.le c π i y = 1 := by
  have hy_pos : 0 < outputProb p hp0.le hp1.le c π y := outputProb_pos hM hp0 hp1 c π y
  simp_rw [posteriorProb_def, ← Finset.sum_div, ← outputProb_eq_sum]
  exact div_self hy_pos.ne'

/-- Componentwise XOR of two binary words `z x : Fin n → Bool`. -/
def xorWords {n : ℕ} (z x : Fin n → Bool) : Fin n → Bool :=
  fun t ↦ xor (z t) (x t)

/-- Definitional unfolding of `xorWords`. -/
theorem xorWords_def {n : ℕ} (z x : Fin n → Bool) :
    xorWords z x = fun t ↦ xor (z t) (x t) := by
  unfold xorWords
  rfl

/-- Componentwise XOR with a fixed word `z` is an involution. -/
theorem xorWords_involutive {n : ℕ} (z : Fin n → Bool) :
    Function.Involutive (xorWords z) := fun x ↦ by
  funext t
  cases hzt : z t <;> cases hxt : x t <;> simp [xorWords_def, hzt, hxt]

/-- Componentwise XOR of a binary word with itself is the all-`false` word. -/
@[simp, grind =]
theorem xorWords_self {n : ℕ} (x : Fin n → Bool) :
    xorWords x x = fun _ ↦ false := by
  funext t
  cases x t <;> simp [xorWords_def]

/-- Componentwise XOR preserves `hammingDistOn`. -/
theorem hammingDistOn_xorWords {n : ℕ} (S : Finset (Fin n)) (z x y : Fin n → Bool) :
    hammingDistOn S (xorWords z x) (xorWords z y) = hammingDistOn S x y := by
  rw [hammingDistOn_def, hammingDistOn_def]
  congr 1
  refine Finset.filter_congr fun t _ ↦ ?_
  cases h1 : z t <;> cases h2 : x t <;> cases h3 : y t <;> simp [xorWords, h1, h2, h3]

private lemma jointProb_xorWords_of_nonneg {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (z : Fin n → Bool)
    (i : Fin M) (y : Fin n → Bool) :
    jointProb p hp0 hp1 (fun r ↦ xorWords z (c r)) π i (xorWords z y) =
      jointProb p hp0 hp1 c π i y := by
  rw [jointProb_eq_mul, jointProb_eq_mul, dmcExtend_apply, dmcExtend_apply,
    PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
  cases hzt : z t <;> cases hyt : y t <;> cases hcit : c i t <;>
    simp [xorWords_def, hzt, hyt, hcit]

private lemma jointProb_xorWords_left {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (z : Fin n → Bool)
    (i : Fin M) (y : Fin n → Bool) :
    jointProb p hp0 hp1 (fun r ↦ xorWords z (c r)) π i y =
      jointProb p hp0 hp1 c π i (xorWords z y) := by
  nth_rw 1 [← xorWords_involutive z y]
  exact jointProb_xorWords_of_nonneg p hp0 hp1 c π z i (xorWords z y)

/-- Componentwise XOR preserves `jointProb` over the BSC. -/
theorem jointProb_xorWords {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (z : Fin n → Bool)
    (i : Fin M) (y : Fin n → Bool) :
    jointProb p hp0.le hp1.le (fun r ↦ xorWords z (c r)) π i (xorWords z y) =
      jointProb p hp0.le hp1.le c π i y :=
  jointProb_xorWords_of_nonneg p hp0.le hp1.le c π z i y

end BSCJoint

/-! ### MAP decoding, tie probabilities, and tie-free error probabilities -/

section MAPDecoding

/-- A decoder `g : (Fin n → Bool) → Fin M` is a **maximum a posteriori (MAP) decoder** for prior
`π` and codebook `c` over the BSC if for every received word `y` and every message index `r`,
`jointProb p hp0 hp1 c π r y ≤ jointProb p hp0 hp1 c π (g y) y`. -/
def IsMAPDecoder {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (g : (Fin n → Bool) → Fin M) : Prop :=
  ∀ (y : Fin n → Bool) (r : Fin M),
    jointProb p hp0 hp1 c π r y ≤ jointProb p hp0 hp1 c π (g y) y

/-- Definitional unfolding of `IsMAPDecoder`. -/
theorem isMAPDecoder_def {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (g : (Fin n → Bool) → Fin M) :
    IsMAPDecoder p hp0 hp1 c π g =
      ∀ (y : Fin n → Bool) (r : Fin M),
        jointProb p hp0 hp1 c π r y ≤ jointProb p hp0 hp1 c π (g y) y := by
  unfold IsMAPDecoder
  rfl

private lemma jointProb_le_iff_posteriorProb_le {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (r s : Fin M) (y : Fin n → Bool) :
    jointProb p hp0 hp1 c π r y ≤ jointProb p hp0 hp1 c π s y ↔
      posteriorProb p hp0 hp1 c π r y ≤ posteriorProb p hp0 hp1 c π s y := by
  rcases eq_or_ne (outputProb p hp0 hp1 c π y) 0 with h0 | hne
  · have hsum0 : ∑ k : Fin M, jointProb p hp0 hp1 c π k y = 0 := by
      rw [← outputProb_eq_sum, h0]
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin M)), jointProb p hp0 hp1 c π k y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ jointProb_nonneg p hp0 hp1 c π k y)).mp hsum0
    simp [posteriorProb_def, h0, hzero _ (Finset.mem_univ _)]
  · have hy_pos : 0 < outputProb p hp0 hp1 c π y :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    simp only [posteriorProb_def, div_le_div_iff_of_pos_right hy_pos]

private lemma jointProb_eq_iff_posteriorProb_eq {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (r s : Fin M) (y : Fin n → Bool) :
    jointProb p hp0 hp1 c π r y = jointProb p hp0 hp1 c π s y ↔
      posteriorProb p hp0 hp1 c π r y = posteriorProb p hp0 hp1 c π s y := by
  simp only [le_antisymm_iff, jointProb_le_iff_posteriorProb_le]

private lemma jointProb_lt_iff_posteriorProb_lt {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (r s : Fin M) (y : Fin n → Bool) :
    jointProb p hp0 hp1 c π r y < jointProb p hp0 hp1 c π s y ↔
      posteriorProb p hp0 hp1 c π r y < posteriorProb p hp0 hp1 c π s y := by
  simp only [lt_iff_le_not_ge, jointProb_le_iff_posteriorProb_le]

/-- Posterior characterization of MAP decoding (`\eqref{MAP}`, Eq. `(3)`). -/
theorem isMAPDecoder_iff_posterior {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (g : (Fin n → Bool) → Fin M) :
    IsMAPDecoder p hp0 hp1 c π g ↔
      ∀ (y : Fin n → Bool) (r : Fin M),
        posteriorProb p hp0 hp1 c π r y ≤ posteriorProb p hp0 hp1 c π (g y) y := by
  simp only [isMAPDecoder_def, jointProb_le_iff_posteriorProb_le]

/-- Under a uniform prior `PMF.uniformFintype (Fin M)`, `IsMAPDecoder` is equivalent to
`InformationTheory.IsMLDecoder` for the $n$-fold BSC. -/
theorem isMAPDecoder_uniform_iff_isMLDecoder {n M : ℕ} [Nonempty (Fin M)] (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin M → (Fin n → Bool))
    (g : (Fin n → Bool) → Fin M) :
    IsMAPDecoder p hp0 hp1 c (PMF.uniformFintype (Fin M)) g ↔
      IsMLDecoder (dmcExtend n (binarySymmetricChannel p hp0 hp1)) c g := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have hcard : 0 < Fintype.card (Fin M) := Fintype.card_pos
    rw [Fintype.card_fin] at hcard
    exact Nat.cast_pos.mpr hcard
  have hunif : ∀ r : Fin M, (PMF.uniformFintype (Fin M) r).toReal = (M : ℝ)⁻¹ := fun r ↦ by
    simp
  simp only [isMAPDecoder_def, isMLDecoder_def, jointProb_eq_mul]
  refine ⟨fun h y r ↦ ?_, fun h y r ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (h y r) hM_pos.le
    rw [hunif, hunif, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at h1
    exact (ENNReal.toReal_le_toReal ((dmcExtend _ _ _).apply_ne_top y)
      ((dmcExtend _ _ _).apply_ne_top y)).mp h1
  · rw [hunif, hunif]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono ((dmcExtend _ _ _).apply_ne_top y) (h y r)) (inv_nonneg.mpr hM_pos.le)

/-- Average decoding error probability of decoder `g` under input prior `π`. -/
noncomputable def decoderErrProbWeighted {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (g : (Fin n → Bool) → Fin M) : ℝ :=
  ∑ i : Fin M, ∑ y : Fin n → Bool, if g y = i then 0 else jointProb p hp0 hp1 c π i y

/-- Definitional unfolding of `decoderErrProbWeighted`. -/
theorem decoderErrProbWeighted_def {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (g : (Fin n → Bool) → Fin M) :
    decoderErrProbWeighted p hp0 hp1 c π g =
      ∑ i : Fin M, ∑ y : Fin n → Bool, if g y = i then 0 else jointProb p hp0 hp1 c π i y := by
  unfold decoderErrProbWeighted
  rfl

/-- Weighted average decoding error probability expressed as the prior-weighted expectation of
`InformationTheory.codeWordError` for the block code `⟨c, g⟩`. -/
theorem decoderErrProbWeighted_eq_sum_channelBlockCode {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M))
    (g : (Fin n → Bool) → Fin M) :
    decoderErrProbWeighted p hp0 hp1 c π g =
      ∑ i : Fin M, (π i).toReal *
        codeWordError (binarySymmetricChannel p hp0 hp1) ⟨c, g⟩ i := by
  rw [decoderErrProbWeighted_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [codeWordError_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases eq_or_ne (g y) i with h | h
  · simp [h]
  · simp [h, jointProb_eq_mul]

/-- Under a uniform prior `PMF.uniformFintype (Fin M)`, `decoderErrProbWeighted` equals
`InformationTheory.avgDecoderErrProb`. -/
theorem decoderErrProbWeighted_uniform_eq_avgDecoderErrProb {n M : ℕ} [Nonempty (Fin M)] (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin M → (Fin n → Bool))
    (g : (Fin n → Bool) → Fin M) :
    decoderErrProbWeighted p hp0 hp1 c (PMF.uniformFintype (Fin M)) g =
      avgDecoderErrProb (dmcExtend n (binarySymmetricChannel p hp0 hp1)) c g := by
  rw [decoderErrProbWeighted_def, avgDecoderErrProb_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [decoderErrProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs
  · simp
  ·    rw [jointProb_eq_mul, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fin]

/-- The minimal probability of decoding error $a_n$ achieved by MAP decoding:
$a_n = 1 - \sum_{y^n} \max_{r \in \mathrm{Fin}\,M} P_{X^n, Y^n}(\mathbf{c}_r, y^n)$ for $M > 0$,
and `0` for $M = 0$. -/
noncomputable def minMapErrProb {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) : ℝ :=
  if hM : 0 < M then
    1 - ∑ y : Fin n → Bool,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
        (fun r : Fin M ↦ jointProb p hp0 hp1 c π r y)
  else 0

/-- Definitional unfolding of `minMapErrProb`. -/
theorem minMapErrProb_def {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) :
    minMapErrProb p hp0 hp1 c π =
      if hM : 0 < M then
        1 - ∑ y : Fin n → Bool,
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
            (fun r : Fin M ↦ jointProb p hp0 hp1 c π r y)
      else 0 := by
  unfold minMapErrProb
  rfl

/-- Bitwise XOR translation of the codebook preserves `minMapErrProb` (Footnote 1). -/
theorem minMapErrProb_xorWords {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (z : Fin n → Bool) :
    minMapErrProb p hp0 hp1 (fun r ↦ xorWords z (c r)) π =
      minMapErrProb p hp0 hp1 c π := by
  rw [minMapErrProb_def, minMapErrProb_def]
  split_ifs with hM
  · congr 1
    refine Fintype.sum_bijective (xorWords z) (xorWords_involutive z).bijective _ _ fun y ↦ ?_
    congr 1
    funext r
    exact jointProb_xorWords_left p hp0 hp1 c π z r y
  · rfl

/-- For `0 < M`, there exists a MAP decoder `g : (Fin n → Bool) → Fin M`. -/
theorem exists_isMAPDecoder {n M : ℕ} (hM : 0 < M) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) :
    ∃ g : (Fin n → Bool) → Fin M, IsMAPDecoder p hp0 hp1 c π g := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  choose g hg using fun y : Fin n → Bool ↦
    Finset.exists_max_image Finset.univ (fun r : Fin M ↦ jointProb p hp0 hp1 c π r y) hne
  exact ⟨g, fun y r ↦ (hg y).2 r (Finset.mem_univ r)⟩

private lemma sum_ite_ne_eq_sum_erase {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (g : (Fin n → Bool) → Fin M)
    (y : Fin n → Bool) :
    (∑ i : Fin M, if g y = i then 0 else jointProb p hp0 hp1 c π i y) =
      ∑ i ∈ Finset.univ.erase (g y), jointProb p hp0 hp1 c π i y := by
  have hcongr : (∑ i : Fin M, if g y = i then 0 else jointProb p hp0 hp1 c π i y) =
      ∑ i : Fin M, if i ≠ g y then jointProb p hp0 hp1 c π i y else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rcases eq_or_ne (g y) i with h | h
      · simp [h]
      · simp [h, h.symm]
  rw [hcongr, ← Finset.sum_filter, Finset.filter_ne']

private lemma total_jointProb_eq_add_decoderErrProbWeighted {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M))
    (g : (Fin n → Bool) → Fin M) :
    (∑ i : Fin M, ∑ y : Fin n → Bool, jointProb p hp0 hp1 c π i y) =
      (∑ y : Fin n → Bool, jointProb p hp0 hp1 c π (g y) y) +
        decoderErrProbWeighted p hp0 hp1 c π g := by
  rw [decoderErrProbWeighted_def, Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [sum_ite_ne_eq_sum_erase]
  exact (Finset.add_sum_erase Finset.univ (fun i ↦ jointProb p hp0 hp1 c π i y)
    (Finset.mem_univ (g y))).symm

/-- Every decoder `g` has error probability at least `minMapErrProb`. -/
theorem minMapErrProb_le_decoderErrProbWeighted {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (g : (Fin n → Bool) → Fin M) :
    minMapErrProb p hp0 hp1 c π ≤ decoderErrProbWeighted p hp0 hp1 c π g := by
  rw [minMapErrProb_def]
  split_ifs with hM
  · have htot := total_jointProb_eq_add_decoderErrProbWeighted p hp0 hp1 c π g
    rw [sum_jointProb_eq_one] at htot
    have hsup : ∑ y : Fin n → Bool, jointProb p hp0 hp1 c π (g y) y ≤
        ∑ y : Fin n → Bool,
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
            (fun r : Fin M ↦ jointProb p hp0 hp1 c π r y) :=
      Finset.sum_le_sum fun y _ ↦
        Finset.le_sup' (fun r : Fin M ↦ jointProb p hp0 hp1 c π r y) (Finset.mem_univ (g y))
    linarith
  · rw [decoderErrProbWeighted_def]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun y _ ↦ by
      split_ifs
      · exact le_rfl
      · exact jointProb_nonneg _ _ _ _ _ _ _

/-- Every MAP decoder achieves `minMapErrProb` exactly. -/
theorem IsMAPDecoder.decoderErrProbWeighted_eq_minMapErrProb {n M : ℕ} (hM : 0 < M)
    {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {c : Fin M → (Fin n → Bool)}
    {π : PMF (Fin M)} {g : (Fin n → Bool) → Fin M} (hg : IsMAPDecoder p hp0 hp1 c π g) :
    decoderErrProbWeighted p hp0 hp1 c π g = minMapErrProb p hp0 hp1 c π := by
  refine le_antisymm ?_ (minMapErrProb_le_decoderErrProbWeighted p hp0 hp1 c π g)
  rw [minMapErrProb_def]
  split_ifs
  have htot := total_jointProb_eq_add_decoderErrProbWeighted p hp0 hp1 c π g
  rw [sum_jointProb_eq_one] at htot
  have hsup : ∑ y : Fin n → Bool,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
        (fun r : Fin M ↦ jointProb p hp0 hp1 c π r y) ≤
      ∑ y : Fin n → Bool, jointProb p hp0 hp1 c π (g y) y :=
    Finset.sum_le_sum fun y _ ↦ Finset.sup'_le _ _ fun r _ ↦ hg y r
  linarith

/-- The set $\mathcal{T}_i$ of channel outputs `y` inducing a MAP decoding tie when message `i`
is transmitted: some competing `r ≠ i` achieves the same joint probability as `i`, and no
competing `h ≠ i` achieves strictly larger joint probability. -/
noncomputable def tieSet {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun y ↦
    (∃ r : Fin M, r ≠ i ∧ jointProb p hp0 hp1 c π i y = jointProb p hp0 hp1 c π r y) ∧
      ∀ h : Fin M, h ≠ i → jointProb p hp0 hp1 c π h y ≤ jointProb p hp0 hp1 c π i y

/-- Membership characterization for `tieSet`. -/
@[simp, grind =]
theorem mem_tieSet_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i : Fin M} {y : Fin n → Bool} :
    y ∈ tieSet p hp0 hp1 c π i ↔
      (∃ r : Fin M, r ≠ i ∧ jointProb p hp0 hp1 c π i y = jointProb p hp0 hp1 c π r y) ∧
        ∀ h : Fin M, h ≠ i → jointProb p hp0 hp1 c π h y ≤ jointProb p hp0 hp1 c π i y := by
  classical
  simp [tieSet]

/-- Posterior membership characterization for `tieSet` (Eqs. `(7)`–`(8)`). -/
theorem mem_tieSet_iff_posterior {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i : Fin M} {y : Fin n → Bool} :
    y ∈ tieSet p hp0 hp1 c π i ↔
      (∃ r : Fin M, r ≠ i ∧
        posteriorProb p hp0 hp1 c π i y = posteriorProb p hp0 hp1 c π r y) ∧
      ∀ h : Fin M, h ≠ i →
        posteriorProb p hp0 hp1 c π h y ≤ posteriorProb p hp0 hp1 c π i y := by
  simp only [mem_tieSet_iff, jointProb_eq_iff_posteriorProb_eq, jointProb_le_iff_posteriorProb_le]

/-- The set $\mathcal{N}_i$ of channel outputs `y` leading to a tie-free MAP decoding error when
message `i` is transmitted: some competing `r ≠ i` has strictly larger joint probability. -/
noncomputable def noTieErrSet {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun y ↦
    ∃ r : Fin M, r ≠ i ∧ jointProb p hp0 hp1 c π i y < jointProb p hp0 hp1 c π r y

/-- Membership characterization for `noTieErrSet`. -/
@[simp, grind =]
theorem mem_noTieErrSet_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i : Fin M} {y : Fin n → Bool} :
    y ∈ noTieErrSet p hp0 hp1 c π i ↔
      ∃ r : Fin M, r ≠ i ∧ jointProb p hp0 hp1 c π i y < jointProb p hp0 hp1 c π r y := by
  classical
  simp [noTieErrSet]

/-- Posterior membership characterization for `noTieErrSet` (Eqs. `(10)`–`(11)`). -/
theorem mem_noTieErrSet_iff_posterior {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i : Fin M} {y : Fin n → Bool} :
    y ∈ noTieErrSet p hp0 hp1 c π i ↔
      ∃ r : Fin M, r ≠ i ∧
        posteriorProb p hp0 hp1 c π i y < posteriorProb p hp0 hp1 c π r y := by
  simp only [mem_noTieErrSet_iff, jointProb_lt_iff_posteriorProb_lt]

/-- `tieSet` and `noTieErrSet` are disjoint for each message `i`. -/
theorem disjoint_tieSet_noTieErrSet {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) :
    Disjoint (tieSet p hp0 hp1 c π i) (noTieErrSet p hp0 hp1 c π i) := by
  rw [Finset.disjoint_left]
  intro y hT hN
  obtain ⟨_, hle⟩ := mem_tieSet_iff.mp hT
  obtain ⟨r, hri, hlt⟩ := mem_noTieErrSet_iff.mp hN
  exact not_lt_of_ge (hle r hri) hlt

/-- The probability $\delta_n = \sum_i P_{X^n, Y^n}(\mathbf{c}_i, \mathcal{T}_i)$ that the
transmitted codeword participates in a MAP decoder tie. -/
noncomputable def tieProb {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) : ℝ :=
  ∑ i : Fin M, ∑ y ∈ tieSet p hp0 hp1 c π i, jointProb p hp0 hp1 c π i y

/-- Definitional unfolding of `tieProb`. -/
theorem tieProb_def {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) :
    tieProb p hp0 hp1 c π =
      ∑ i : Fin M, ∑ y ∈ tieSet p hp0 hp1 c π i, jointProb p hp0 hp1 c π i y := by
  unfold tieProb
  rfl

/-- `tieProb` is nonnegative. -/
theorem tieProb_nonneg {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) :
    0 ≤ tieProb p hp0 hp1 c π :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ jointProb_nonneg _ _ _ _ _ _ _

private lemma mem_tieSet_xorWords_iff {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (z : Fin n → Bool)
    (i : Fin M) (y : Fin n → Bool) :
    xorWords z y ∈ tieSet p hp0 hp1 (fun r ↦ xorWords z (c r)) π i ↔
      y ∈ tieSet p hp0 hp1 c π i := by
  simp only [mem_tieSet_iff, jointProb_xorWords_of_nonneg]

/-- Bitwise XOR translation of the codebook preserves `tieProb` (Footnote 1). -/
theorem tieProb_xorWords {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (z : Fin n → Bool) :
    tieProb p hp0 hp1 (fun r ↦ xorWords z (c r)) π =
      tieProb p hp0 hp1 c π := by
  rw [tieProb_def, tieProb_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_nbij (xorWords z)
    (fun y hy ↦ (mem_tieSet_xorWords_iff p hp0 hp1 c π z i (xorWords z y)).mp
      (by simpa [xorWords_involutive z y] using hy))
    (xorWords_involutive z).injective.injOn
    (fun w hw ↦ ⟨xorWords z w,
      (mem_tieSet_xorWords_iff p hp0 hp1 c π z i w).mpr hw,
      xorWords_involutive z w⟩)
    (fun y _ ↦ jointProb_xorWords_left p hp0 hp1 c π z i y)

/-- The tie-free MAP error probability
$b_n = \sum_i P_{X^n, Y^n}(\mathbf{c}_i, \mathcal{N}_i)$. -/
noncomputable def noTieErrProb {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) : ℝ :=
  ∑ i : Fin M, ∑ y ∈ noTieErrSet p hp0 hp1 c π i, jointProb p hp0 hp1 c π i y

/-- Definitional unfolding of `noTieErrProb`. -/
theorem noTieErrProb_def {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) :
    noTieErrProb p hp0 hp1 c π =
      ∑ i : Fin M, ∑ y ∈ noTieErrSet p hp0 hp1 c π i, jointProb p hp0 hp1 c π i y := by
  unfold noTieErrProb
  rfl

/-- `noTieErrProb` is nonnegative. -/
theorem noTieErrProb_nonneg {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) :
    0 ≤ noTieErrProb p hp0 hp1 c π :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ jointProb_nonneg _ _ _ _ _ _ _

private lemma mem_noTieErrSet_xorWords_iff {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (z : Fin n → Bool)
    (i : Fin M) (y : Fin n → Bool) :
    xorWords z y ∈ noTieErrSet p hp0 hp1 (fun r ↦ xorWords z (c r)) π i ↔
      y ∈ noTieErrSet p hp0 hp1 c π i := by
  simp only [mem_noTieErrSet_iff, jointProb_xorWords_of_nonneg]

/-- Bitwise XOR translation of the codebook preserves `noTieErrProb` (Footnote 1). -/
theorem noTieErrProb_xorWords {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (z : Fin n → Bool) :
    noTieErrProb p hp0 hp1 (fun r ↦ xorWords z (c r)) π =
      noTieErrProb p hp0 hp1 c π := by
  rw [noTieErrProb_def, noTieErrProb_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_nbij (xorWords z)
    (fun y hy ↦ (mem_noTieErrSet_xorWords_iff p hp0 hp1 c π z i (xorWords z y)).mp
      (by simpa [xorWords_involutive z y] using hy))
    (xorWords_involutive z).injective.injOn
    (fun w hw ↦ ⟨xorWords z w,
      (mem_noTieErrSet_xorWords_iff p hp0 hp1 c π z i w).mpr hw,
      xorWords_involutive z w⟩)
    (fun y _ ↦ jointProb_xorWords_left p hp0 hp1 c π z i y)

private lemma sum_ite_ne_row_eq_filter {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (g : (Fin n → Bool) → Fin M) (i : Fin M) :
    (∑ y : Fin n → Bool, if g y = i then 0 else jointProb p hp0 hp1 c π i y) =
      ∑ y ∈ Finset.univ.filter fun y ↦ g y ≠ i, jointProb p hp0 hp1 c π i y := by
  have hcongr : (∑ y : Fin n → Bool, if g y = i then 0 else jointProb p hp0 hp1 c π i y) =
      ∑ y : Fin n → Bool, if g y ≠ i then jointProb p hp0 hp1 c π i y else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by
      rcases eq_or_ne (g y) i with h | h
      · simp [h]
      · simp [h]
  rw [hcongr, ← Finset.sum_filter]

/-- Lower bound $b_n \le a_n$ on the minimum MAP decoding error probability. -/
theorem noTieErrProb_le_minMapErrProb {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) :
    noTieErrProb p hp0 hp1 c π ≤ minMapErrProb p hp0 hp1 c π := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [noTieErrProb_def, minMapErrProb_def]
  obtain ⟨g, hg⟩ := exists_isMAPDecoder hM p hp0 hp1 c π
  rw [← hg.decoderErrProbWeighted_eq_minMapErrProb hM, noTieErrProb_def,
    decoderErrProbWeighted_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sum_ite_ne_row_eq_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_)
    (fun y _ _ ↦ jointProb_nonneg _ _ _ _ _ _ _)
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ y, fun hgi ↦ ?_⟩
  obtain ⟨r, _, hlt⟩ := mem_noTieErrSet_iff.mp hy
  have hmax := hg y r
  rw [hgi] at hmax
  exact not_lt_of_ge hmax hlt

/-- Upper bound $a_n \le b_n + \delta_n$ on the minimum MAP decoding error probability. -/
theorem minMapErrProb_le_noTieErrProb_add_tieProb {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) :
    minMapErrProb p hp0 hp1 c π ≤ noTieErrProb p hp0 hp1 c π + tieProb p hp0 hp1 c π := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [noTieErrProb_def, tieProb_def, minMapErrProb_def]
  obtain ⟨g, hg⟩ := exists_isMAPDecoder hM p hp0 hp1 c π
  rw [← hg.decoderErrProbWeighted_eq_minMapErrProb hM, decoderErrProbWeighted_def,
    noTieErrProb_def, tieProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sum_ite_ne_row_eq_filter, add_comm,
    ← Finset.sum_union (disjoint_tieSet_noTieErrSet p hp0 hp1 c π i)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_)
    (fun y _ _ ↦ jointProb_nonneg _ _ _ _ _ _ _)
  rw [Finset.mem_filter] at hy
  rw [Finset.mem_union, mem_tieSet_iff, mem_noTieErrSet_iff]
  have hmax : jointProb p hp0 hp1 c π i y ≤ jointProb p hp0 hp1 c π (g y) y := hg y i
  rcases lt_or_eq_of_le hmax with hlt | heq
  · exact Or.inr ⟨g y, hy.2, hlt⟩
  · refine Or.inl ⟨⟨g y, hy.2, heq⟩, fun h _ ↦ ?_⟩
    rw [heq]
    exact hg y h

end MAPDecoding

/-! ### Weighted ratio-sum inequality -/

section RatioSum

/-- If $\alpha_k \le C \beta_k$ for all $k \in S$, then
$\sum_{k \in S} \alpha_k \le C \sum_{k \in S} \beta_k$. -/
theorem sum_le_mul_sum_of_forall_le {ι : Type*} (S : Finset ι) {α β : ι → ℝ} {C : ℝ}
    (h : ∀ k ∈ S, α k ≤ C * β k) :
    ∑ k ∈ S, α k ≤ C * ∑ k ∈ S, β k := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- Quotient form of the ratio-sum inequality when $\sum_{k \in S} \beta_k > 0$. -/
theorem div_sum_le_of_forall_le {ι : Type*} (S : Finset ι) {α β : ι → ℝ} {C : ℝ}
    (hβ_pos : 0 < ∑ k ∈ S, β k) (h : ∀ k ∈ S, α k ≤ C * β k) :
    (∑ k ∈ S, α k) / (∑ k ∈ S, β k) ≤ C := by
  rw [div_le_iff₀ hβ_pos]
  exact sum_le_mul_sum_of_forall_le S h

end RatioSum

end Papers.arxiv_2303_08175
