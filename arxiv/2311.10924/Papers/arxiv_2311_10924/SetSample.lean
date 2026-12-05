module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PoissonBinomial
public import Papers.arxiv_2311_10924.Sampling
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 3 (`Set-Sample`) and Two-Sided Negative Correlation

Formalizes Algorithm 3 (`alg:sample` / `\SSSample`, `main.tex:440-454`) of `arXiv:2311.10924`:
* `setSampleStreamPMF`: draws `x ~ Bin(n_est, p)` via `poissonBinomial (List.replicate n_est p)`
  and samples a uniform `min(x, |E_rem|)`-subset `H₂ ⊆ E_rem`.
* `setSamplePMF`: independently samples `H₁ ⊆ E'` with probability `p` (`bernoulliSubsetPMF`) and
  `H₂ ⊆ E_rem` (`setSampleStreamPMF`), returning `H₁ ∪ H₂`.
* Proves the exact two-stage coupling (`setSampleStreamPMF_eq_twoStage`) when `n_est ≤ |E_rem|`,
  the exact marginals (`setSamplePMF_prob_mem`), and full two-sided negative correlation
  (`setSamplePMF_negativelyCorrelated`) via Chebyshev's sum inequality and disjoint-union closure.

## Main definitions

* `Papers.arxiv_2311_10924.setSampleStreamPMF`, `setSamplePMF`: Algorithm 3 (`alg:sample`).

## Main results

* `Papers.arxiv_2311_10924.setSampleStreamPMF_eq_twoStage`: exact binomial-hypergeometric
  coupling when `n_est ≤ |E_rem|`.
* `Papers.arxiv_2311_10924.setSampleStreamPMF_negativelyCorrelated`,
  `disjoint_union_negativelyCorrelated`, `setSamplePMF_negativelyCorrelated`: two-sided negative
  correlation for `Set-Sample`.
* `Papers.arxiv_2311_10924.setSamplePMF_prob_mem`: exact per-edge inclusion probabilities (`p` on
  `E'`, `(n_est / |E_rem|) · p` on `E_rem`).
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section SetSample

variable {α : Type*}

/-- Stream half `H₂` of Algorithm 3 (`alg:sample` / `Set-Sample`, `main.tex:448-450`):
draw `x ~ Bin(n_est, p)` (via `poissonBinomial (List.replicate n_est p)`) and select a uniformly
random `min(x, |E_rem|)`-subset of `E_rem`. -/
@[expose] noncomputable def setSampleStreamPMF (E_rem : Finset α) (n_est : ℕ) (p : I) :
    PMF (Finset α) :=
  (poissonBinomial (List.replicate n_est p)).bind fun x ↦
    uniformSubsetPMF E_rem (min x E_rem.card) (min_le_right _ _)

/-- **Algorithm 3 (`alg:sample`, `\SSSample`, `main.tex:440-454`)**:
sample `H₁ ⊆ E'` independently with probability `p`, draw `x ~ Bin(n_est, p)` (where
`n_est = ⌊s⌋ - |E'|`), take `H₂` as a uniformly random `min(x, |E_rem|)`-subset from the remaining
stream `E_rem`, and return `H₁ ∪ H₂`. -/
@[expose] noncomputable def setSamplePMF [DecidableEq α] (E' E_rem : Finset α) (n_est : ℕ) (p : I) :
    PMF (Finset α) :=
  (bernoulliSubsetPMF E' p).bind fun H₁ ↦
    (setSampleStreamPMF E_rem n_est p).map fun H₂ ↦ H₁ ∪ H₂

/-- Bind expansion of `setSampleStreamPMF`. -/
theorem setSampleStreamPMF_eq_bind (E_rem : Finset α) (n_est : ℕ) (p : I) :
    setSampleStreamPMF E_rem n_est p =
      (poissonBinomial (List.replicate n_est p)).bind fun x ↦
        uniformSubsetPMF E_rem (min x E_rem.card) (min_le_right _ _) := rfl

/-- Bind expansion of `setSamplePMF`. -/
theorem setSamplePMF_eq_bind [DecidableEq α] (E' E_rem : Finset α) (n_est : ℕ) (p : I) :
    setSamplePMF E' E_rem n_est p =
      (bernoulliSubsetPMF E' p).bind fun H₁ ↦
        (setSampleStreamPMF E_rem n_est p).map fun H₂ ↦ H₁ ∪ H₂ := rfl

/-- Every set in the support of `setSampleStreamPMF E_rem n_est p` is a subset of `E_rem`. -/
theorem subset_of_mem_support_setSampleStreamPMF {E_rem : Finset α} {n_est : ℕ} {p : I}
    {H : Finset α} (hH : H ∈ (setSampleStreamPMF E_rem n_est p).support) : H ⊆ E_rem := by
  rw [setSampleStreamPMF, PMF.mem_support_bind_iff] at hH
  rcases hH with ⟨x, _, hHx⟩
  exact ((mem_support_uniformSubsetPMF _).1 hHx).1

/-- Every set in the support of `setSamplePMF E' E_rem n_est p` is a subset of `E' ∪ E_rem`. -/
theorem subset_of_mem_support_setSamplePMF [DecidableEq α] {E' E_rem : Finset α} {n_est : ℕ} {p : I}
    {H : Finset α} (hH : H ∈ (setSamplePMF E' E_rem n_est p).support) : H ⊆ E' ∪ E_rem := by
  rw [setSamplePMF, PMF.mem_support_bind_iff] at hH
  rcases hH with ⟨H₁, hH₁, hH₂⟩
  rw [PMF.mem_support_map_iff] at hH₂
  rcases hH₂ with ⟨H₂, hH₂, rfl⟩
  exact Finset.union_subset_union (subset_of_mem_support_bernoulliSubsetPMF hH₁)
    (subset_of_mem_support_setSampleStreamPMF hH₂)

/-- Exact coupling identity for `Set-Sample`: when `n_est ≤ |E_rem|`, drawing `x ~ Bin(n_est, p)`
and then a uniform `x`-subset of `E_rem` has the exact same distribution as drawing a uniform
`n_est`-subset `U ⊆ E_rem` and independently keeping each element of `U` with probability `p`. -/
theorem setSampleStreamPMF_eq_twoStage (E_rem : Finset α) {n_est : ℕ} (hn : n_est ≤ E_rem.card)
    (p : I) :
    setSampleStreamPMF E_rem n_est p =
      (uniformSubsetPMF E_rem n_est hn).bind fun U ↦ bernoulliSubsetPMF U p := by
  classical
  ext K
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [setSampleStreamPMF, PMF.bind_apply, PMF.bind_apply]
  by_cases hK : K ⊆ E_rem ∧ K.card ≤ n_est
  · rcases hK with ⟨hKE, hKn⟩
    have hlhs : (∑' x : ℕ, poissonBinomial (List.replicate n_est p) x *
        uniformSubsetPMF E_rem (min x E_rem.card) (min_le_right _ _) K).toReal =
        (n_est.choose K.card : ℝ) * (p : ℝ) ^ K.card * (1 - (p : ℝ)) ^ (n_est - K.card) /
          (E_rem.card.choose K.card : ℝ) := by
      rw [tsum_eq_single K.card]
      · have hmin : min K.card E_rem.card = K.card := min_eq_left (hKn.trans hn)
        have hKmem : K ∈ E_rem.powersetCard (min K.card E_rem.card) := by
          rw [Finset.mem_powersetCard, hmin]; exact ⟨hKE, rfl⟩
        rw [ENNReal.toReal_mul, poissonBinomial_replicate_apply_toReal,
          uniformSubsetPMF_apply, ite_eq_left hKmem, Finset.card_powersetCard,
          hmin, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
      · intro x hx
        by_cases hxle : x ≤ n_est
        · have hne : K ∉ E_rem.powersetCard (min x E_rem.card) := by
            intro hmem
            rw [Finset.mem_powersetCard, min_eq_left (hxle.trans hn)] at hmem
            exact hx hmem.2.symm
          rw [uniformSubsetPMF_apply, ite_eq_right hne, mul_zero]
        · rw [poissonBinomial_eq_zero_of_lt (by simp; omega), zero_mul]
    have hrhs : (∑' U : Finset α, uniformSubsetPMF E_rem n_est hn U *
        bernoulliSubsetPMF U p K).toReal =
        ((E_rem.card - K.card).choose (n_est - K.card) : ℝ) / (E_rem.card.choose n_est : ℝ) *
          ((p : ℝ) ^ K.card * (1 - (p : ℝ)) ^ (n_est - K.card)) := by
      have htsum : ∑' U : Finset α, uniformSubsetPMF E_rem n_est hn U *
          bernoulliSubsetPMF U p K =
          ∑ U ∈ (E_rem.powersetCard n_est).filter (fun U ↦ K ⊆ U),
            uniformSubsetPMF E_rem n_est hn U * bernoulliSubsetPMF U p K := by
        refine tsum_eq_sum fun U hU ↦ ?_
        rw [Finset.mem_filter, not_and] at hU
        by_cases hUmem : U ∈ E_rem.powersetCard n_est
        · have h0 : bernoulliSubsetPMF U p K = 0 := by
            rcases ENNReal.toReal_eq_zero_iff (bernoulliSubsetPMF U p K) |>.1
              (by rw [bernoulliSubsetPMF_apply_toReal, ite_eq_right (hU hUmem)]) with h0 | htop
            · exact h0
            · exact absurd htop (PMF.apply_ne_top _ _)
          rw [h0, mul_zero]
        · rw [uniformSubsetPMF_apply, ite_eq_right hUmem, zero_mul]
      rw [htsum, ENNReal.toReal_sum (fun U _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
      have hterm : ∀ U ∈ (E_rem.powersetCard n_est).filter (fun U ↦ K ⊆ U),
          (uniformSubsetPMF E_rem n_est hn U * bernoulliSubsetPMF U p K).toReal =
          (E_rem.card.choose n_est : ℝ)⁻¹ *
            ((p : ℝ) ^ K.card * (1 - (p : ℝ)) ^ (n_est - K.card)) := by
        intro U hU
        rw [Finset.mem_filter] at hU
        have hUcard : U.card = n_est := (Finset.mem_powersetCard.1 hU.1).2
        rw [ENNReal.toReal_mul, uniformSubsetPMF_apply, ite_eq_left hU.1,
          Finset.card_powersetCard, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          bernoulliSubsetPMF_apply_toReal, ite_eq_left hU.2, hUcard]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        card_powersetCard_superset hKE n_est, ite_eq_left hKn, div_eq_mul_inv]
      ring
    rw [hlhs, hrhs]
    have hid_nat : n_est.choose K.card * E_rem.card.choose n_est =
        (E_rem.card - K.card).choose (n_est - K.card) * E_rem.card.choose K.card := by
      have h := Nat.choose_mul (n := E_rem.card) hKn
      linarith
    have hid : (n_est.choose K.card : ℝ) * (E_rem.card.choose n_est : ℝ) =
        ((E_rem.card - K.card).choose (n_est - K.card) : ℝ) * (E_rem.card.choose K.card : ℝ) := by
      exact_mod_cast hid_nat
    have hch1 : (E_rem.card.choose K.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (hKn.trans hn)).ne'
    have hch2 : (E_rem.card.choose n_est : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos hn).ne'
    field_simp [hch1, hch2]
    linear_combination (p : ℝ) ^ K.card * (1 - (p : ℝ)) ^ (n_est - K.card) * hid
  · have hlhs0 : ∑' x : ℕ, poissonBinomial (List.replicate n_est p) x *
        uniformSubsetPMF E_rem (min x E_rem.card) (min_le_right _ _) K = 0 := by
      refine tsum_eq_zero_iff.2 fun x ↦ ?_
      by_cases hxle : x ≤ n_est
      · have hne : K ∉ E_rem.powersetCard (min x E_rem.card) := by
          intro hmem
          rw [Finset.mem_powersetCard, min_eq_left (hxle.trans hn)] at hmem
          exact hK ⟨hmem.1, hmem.2 ▸ hxle⟩
        rw [uniformSubsetPMF_apply, ite_eq_right hne, mul_zero]
      · rw [poissonBinomial_eq_zero_of_lt (by simp; omega), zero_mul]
    have hrhs0 : ∑' U : Finset α, uniformSubsetPMF E_rem n_est hn U *
        bernoulliSubsetPMF U p K = 0 := by
      refine tsum_eq_zero_iff.2 fun U ↦ ?_
      by_cases hU : U ∈ E_rem.powersetCard n_est
      · have hnot : ¬ K ⊆ U := by
          intro hKU
          rw [Finset.mem_powersetCard] at hU
          exact hK ⟨hKU.trans hU.1, (Finset.card_le_card hKU).trans_eq hU.2⟩
        have h0 : bernoulliSubsetPMF U p K = 0 := by
          rcases ENNReal.toReal_eq_zero_iff (bernoulliSubsetPMF U p K) |>.1
            (by rw [bernoulliSubsetPMF_apply_toReal, ite_eq_right hnot]) with h0 | htop
          · exact h0
          · exact absurd htop (PMF.apply_ne_top _ _)
        rw [h0, mul_zero]
      · rw [uniformSubsetPMF_apply, ite_eq_right hU, zero_mul]
    rw [hlhs0, hrhs0]

/-- Marginal inclusion probability for `setSampleStreamPMF` when `n_est ≤ |E_rem|`:
for every `e ∈ E_rem`, `Pr[e ∈ H₂] = (n_est / |E_rem|) · p`. -/
theorem setSampleStreamPMF_prob_mem (E_rem : Finset α) {n_est : ℕ} (hn : n_est ≤ E_rem.card)
    (p : I) {e : α} (he : e ∈ E_rem) :
    ((setSampleStreamPMF E_rem n_est p).toOuterMeasure {H | e ∈ H}).toReal =
      ((n_est : ℝ) / (E_rem.card : ℝ)) * (p : ℝ) := by
  classical
  rw [setSampleStreamPMF_eq_twoStage E_rem hn p]
  have hbind : (((uniformSubsetPMF E_rem n_est hn).bind fun U ↦
      bernoulliSubsetPMF U p).toOuterMeasure {H | e ∈ H}).toReal =
      ∑ U ∈ E_rem.powersetCard n_est,
        ((uniformSubsetPMF E_rem n_est hn) U).toReal *
          ((bernoulliSubsetPMF U p).toOuterMeasure {H | e ∈ H}).toReal := by
    rw [PMF.toOuterMeasure_bind_apply]
    have htsum : ∑' U : Finset α, uniformSubsetPMF E_rem n_est hn U *
        (bernoulliSubsetPMF U p).toOuterMeasure {H | e ∈ H} =
        ∑ U ∈ E_rem.powersetCard n_est, uniformSubsetPMF E_rem n_est hn U *
          (bernoulliSubsetPMF U p).toOuterMeasure {H | e ∈ H} := by
      refine tsum_eq_sum fun U hU ↦ ?_
      rw [uniformSubsetPMF_apply, ite_eq_right hU, zero_mul]
    rw [htsum, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun U _ ↦ ENNReal.toReal_mul
    · intro U _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _)
  rw [hbind]
  have hterm : ∀ U ∈ E_rem.powersetCard n_est,
      ((uniformSubsetPMF E_rem n_est hn) U).toReal *
        ((bernoulliSubsetPMF U p).toOuterMeasure {H | e ∈ H}).toReal =
      (if e ∈ U then ((uniformSubsetPMF E_rem n_est hn) U).toReal else 0) * (p : ℝ) := by
    intro U _
    by_cases heU : e ∈ U
    · rw [ite_eq_left heU, bernoulliSubsetPMF_prob_mem U p heU]
    · rw [ite_eq_right heU, zero_mul]
      have h0 : ((bernoulliSubsetPMF U p).toOuterMeasure {H | e ∈ H}).toReal = 0 := by
        have hdisj : (bernoulliSubsetPMF U p).toOuterMeasure {H | e ∈ H} = 0 := by
          rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          intro H hH heH
          exact heU (subset_of_mem_support_bernoulliSubsetPMF hH heH)
        rw [hdisj, ENNReal.toReal_zero]
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  rw [← uniformSubsetPMF_prob_mem hn he, PMF.toOuterMeasure_apply]
  have htsum : ∑' U : Finset α, {U : Finset α | e ∈ U}.indicator
      (uniformSubsetPMF E_rem n_est hn) U =
      ∑ U ∈ E_rem.powersetCard n_est,
        {U : Finset α | e ∈ U}.indicator (uniformSubsetPMF E_rem n_est hn) U := by
    refine tsum_eq_sum fun U hU ↦ ?_
    by_cases heU : e ∈ U
    · rw [Set.indicator_of_mem (show U ∈ {U : Finset α | e ∈ U} from heU),
        uniformSubsetPMF_apply, ite_eq_right hU]
    · exact Set.indicator_of_notMem (show U ∉ {U : Finset α | e ∈ U} from heU) _
  rw [htsum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun U _ ↦ ?_
    by_cases heU : e ∈ U
    · rw [Set.indicator_of_mem (show U ∈ {U : Finset α | e ∈ U} from heU), ite_eq_left heU]
    · rw [Set.indicator_of_notMem (show U ∉ {U : Finset α | e ∈ U} from heU), ite_eq_right heU,
        ENNReal.toReal_zero]
  · intro U _
    by_cases heU : e ∈ U
    · rw [Set.indicator_of_mem (show U ∈ {U : Finset α | e ∈ U} from heU)]
      exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem (show U ∉ {U : Finset α | e ∈ U} from heU)]
      exact ENNReal.zero_ne_top

/-- Chebyshev sum inequality for two antitone sequences on `Finset.range m`:
if `f` and `g` are antitone and weights `w ≥ 0`, then
`(∑ j, w j * f j) * (∑ k, w k * g k) ≤ (∑ k, w k * f k * g k) * (∑ j, w j)`. -/
private theorem chebyshev_antitone_sum (m : ℕ) (w f g : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hf : Antitone f) (hg : Antitone g) :
    (∑ j ∈ Finset.range m, w j * f j) * (∑ k ∈ Finset.range m, w k * g k) ≤
      (∑ k ∈ Finset.range m, w k * f k * g k) * (∑ j ∈ Finset.range m, w j) := by
  have hdiff_nn : 0 ≤ ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range m,
      w k * w j * (f k - f j) * (g k - g j) := by
    refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    have hprod : 0 ≤ (f k - f j) * (g k - g j) := by
      rcases le_total k j with hkj | hjk
      · exact mul_nonneg (sub_nonneg.2 (hf hkj)) (sub_nonneg.2 (hg hkj))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf hjk)) (sub_nonpos.2 (hg hjk))
    have hww : 0 ≤ w k * w j := mul_nonneg (hw k) (hw j)
    simpa only [mul_assoc] using mul_nonneg hww hprod
  have hexp : ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range m,
        w k * w j * (f k - f j) * (g k - g j) =
      2 * ((∑ k ∈ Finset.range m, w k * f k * g k) * (∑ j ∈ Finset.range m, w j) -
        (∑ j ∈ Finset.range m, w j * f j) * (∑ k ∈ Finset.range m, w k * g k)) := by
    have hpt : ∀ k j : ℕ, w k * w j * (f k - f j) * (g k - g j) =
        w k * f k * g k * w j + w j * f j * g j * w k -
        w k * f k * (w j * g j) - w j * f j * (w k * g k) := fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range m, w k * f k * g k * w j =
        (∑ k ∈ Finset.range m, w k * f k * g k) * (∑ j ∈ Finset.range m, w j) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have s2 : ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range m, w j * f j * g j * w k =
        (∑ k ∈ Finset.range m, w k * f k * g k) * (∑ j ∈ Finset.range m, w j) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have s3 : ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range m, w k * f k * (w j * g j) =
        (∑ j ∈ Finset.range m, w j * f j) * (∑ k ∈ Finset.range m, w k * g k) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have s4 : ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range m, w j * f j * (w k * g k) =
        (∑ j ∈ Finset.range m, w j * f j) * (∑ k ∈ Finset.range m, w k * g k) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [s1, s2, s3, s4]; ring
  linarith

/-- Two-sided negative correlation for `setSampleStreamPMF` when `n_est ≤ |E_rem|`. -/
theorem setSampleStreamPMF_negativelyCorrelated [DecidableEq α] (E_rem : Finset α) {n_est : ℕ}
    (hn : n_est ≤ E_rem.card) (p : I) :
    NegativelyCorrelated (setSampleStreamPMF E_rem n_est p)
      (fun e : E_rem ↦ fun H ↦ decide (e.1 ∈ H)) := by
  classical
  have hstage_true : ∀ (T : Finset E_rem),
      ((setSampleStreamPMF E_rem n_est p).toOuterMeasure
        {H | ∀ x ∈ T, decide (x.1 ∈ H) = true}).toReal =
      (p : ℝ) ^ T.card *
        ((uniformSubsetPMF E_rem n_est hn).toOuterMeasure
          {U | ∀ x ∈ T, decide (x.1 ∈ U) = true}).toReal := by
    intro T
    rw [setSampleStreamPMF_eq_twoStage E_rem hn p, PMF.toOuterMeasure_bind_apply]
    have htsum : ∑' U : Finset α, uniformSubsetPMF E_rem n_est hn U *
        (bernoulliSubsetPMF U p).toOuterMeasure {H | ∀ x ∈ T, decide (x.1 ∈ H) = true} =
        ∑ U ∈ E_rem.powersetCard n_est, uniformSubsetPMF E_rem n_est hn U *
          (bernoulliSubsetPMF U p).toOuterMeasure {H | ∀ x ∈ T, decide (x.1 ∈ H) = true} := by
      refine tsum_eq_sum fun U hU ↦ ?_
      rw [uniformSubsetPMF_apply, ite_eq_right hU, zero_mul]
    rw [htsum, ENNReal.toReal_sum]
    · simp_rw [ENNReal.toReal_mul]
      have hterm : ∀ U ∈ E_rem.powersetCard n_est,
          (uniformSubsetPMF E_rem n_est hn U).toReal *
            ((bernoulliSubsetPMF U p).toOuterMeasure
              {H | ∀ x ∈ T, decide (x.1 ∈ H) = true}).toReal =
          (p : ℝ) ^ T.card *
            if ∀ x ∈ T, decide (x.1 ∈ U) = true then
              (uniformSubsetPMF E_rem n_est hn U).toReal
            else 0 := by
        intro U _
        by_cases hTU : ∀ x ∈ T, decide (x.1 ∈ U) = true
        · rw [ite_eq_left hTU]
          let T' : Finset U := T.attach.map
            ⟨fun (x : { x : E_rem // x ∈ T }) ↦ ⟨x.1.1, decide_eq_true_iff.1 (hTU x.1 x.2)⟩,
              fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → α) h))⟩
          have hT'_card : T'.card = T.card := by rw [Finset.card_map, Finset.card_attach]
          have hset : {H : Finset α | ∀ x ∈ T, decide (x.1 ∈ H) = true} =
              {H : Finset α | ∀ y ∈ T', decide (y.1 ∈ H) = true} := by
            ext H
            simp only [Set.mem_ofPred_eq, T', Finset.mem_map, Finset.mem_attach, true_and,
              forall_exists_index, forall_apply_eq_imp_iff]
            exact ⟨fun h x ↦ h x.1 x.2, fun h x hx ↦ h ⟨x, hx⟩⟩
          rw [hset, bernoulliSubsetPMF_prob_all U p true T', hT'_card]
          simp [mul_comm]
        · rw [ite_eq_right hTU, mul_zero]
          push Not at hTU
          rcases hTU with ⟨x, hxT, hxU⟩
          have h0 : (bernoulliSubsetPMF U p).toOuterMeasure
              {H | ∀ y ∈ T, decide (y.1 ∈ H) = true} = 0 := by
            rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
            intro H hH hHall
            have hxH : x.1 ∈ H := decide_eq_true_iff.1 (hHall x hxT)
            exact hxU (decide_eq_true (subset_of_mem_support_bernoulliSubsetPMF hH hxH))
          rw [h0, ENNReal.toReal_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [PMF.toOuterMeasure_apply]
      have htsum2 : ∑' U : Finset α, {U : Finset α | ∀ x ∈ T, decide (x.1 ∈ U) = true}.indicator
          (uniformSubsetPMF E_rem n_est hn) U =
          ∑ U ∈ E_rem.powersetCard n_est,
            {U : Finset α | ∀ x ∈ T, decide (x.1 ∈ U) = true}.indicator
              (uniformSubsetPMF E_rem n_est hn) U := by
        refine tsum_eq_sum fun U hU ↦ ?_
        by_cases hTU : ∀ x ∈ T, decide (x.1 ∈ U) = true
        · rw [Set.indicator_of_mem hTU, uniformSubsetPMF_apply, ite_eq_right hU]
        · exact Set.indicator_of_notMem hTU _
      rw [htsum2, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun U _ ↦ ?_
        by_cases hTU : ∀ x ∈ T, decide (x.1 ∈ U) = true
        · rw [Set.indicator_of_mem hTU, ite_eq_left hTU]
        · rw [Set.indicator_of_notMem hTU, ite_eq_right hTU, ENNReal.toReal_zero]
      · intro U _
        by_cases hTU : ∀ x ∈ T, decide (x.1 ∈ U) = true
        · rw [Set.indicator_of_mem hTU]; exact PMF.apply_ne_top _ _
        · rw [Set.indicator_of_notMem hTU]; exact ENNReal.zero_ne_top
    · intro U _; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _)
  constructor
  · intro S a ha
    have hrest : {H : Finset α | ∀ b ∈ S, b ≠ a → decide (b.1 ∈ H) = true} =
        {H | ∀ b ∈ S.erase a, decide (b.1 ∈ H) = true} := by
      ext H; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp]
      exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
    have hU := uniformSubsetPMF_negativelyCorrelatedUpper E_rem n_est hn S a ha
    rw [hrest] at hU ⊢
    have h1 := hstage_true S
    have h2 := hstage_true (S.erase a)
    have h3 := hstage_true {a}
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h3
    rw [h1, h2, h3, Finset.card_erase_of_mem ha]
    have hpow : (p : ℝ) ^ S.card = (p : ℝ) * (p : ℝ) ^ (S.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Finset.card_pos.2 ⟨a, ha⟩)]
    rw [hpow]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    calc (p : ℝ) * (p : ℝ) ^ (S.card - 1) *
          ((uniformSubsetPMF E_rem n_est hn).toOuterMeasure
            {U | ∀ i ∈ S, decide (i.1 ∈ U) = true}).toReal
        ≤ (p : ℝ) * (p : ℝ) ^ (S.card - 1) *
            (((uniformSubsetPMF E_rem n_est hn).toOuterMeasure
              {U | decide (a.1 ∈ U) = true}).toReal *
             ((uniformSubsetPMF E_rem n_est hn).toOuterMeasure
              {U | ∀ b ∈ S.erase a, decide (b.1 ∈ U) = true}).toReal) :=
          mul_le_mul_of_nonneg_left hU (by positivity)
      _ = ((p : ℝ) * ((uniformSubsetPMF E_rem n_est hn).toOuterMeasure
              {U | decide (a.1 ∈ U) = true}).toReal) *
          ((p : ℝ) ^ (S.card - 1) * ((uniformSubsetPMF E_rem n_est hn).toOuterMeasure
              {U | ∀ b ∈ S.erase a, decide (b.1 ∈ U) = true}).toReal) := by ring
  · intro S a ha
    have hstage_false : ∀ (T : Finset E_rem),
        ((setSampleStreamPMF E_rem n_est p).toOuterMeasure
          {H | ∀ x ∈ T, decide (x.1 ∈ H) = false}).toReal =
        ∑ U ∈ E_rem.powersetCard n_est,
          (uniformSubsetPMF E_rem n_est hn U).toReal *
            (1 - (p : ℝ)) ^ (T.filter fun x ↦ x.1 ∈ U).card := by
      intro T
      rw [setSampleStreamPMF_eq_twoStage E_rem hn p, PMF.toOuterMeasure_bind_apply]
      have htsum : ∑' U : Finset α, uniformSubsetPMF E_rem n_est hn U *
          (bernoulliSubsetPMF U p).toOuterMeasure
            {H | ∀ x ∈ T, decide (x.1 ∈ H) = false} =
          ∑ U ∈ E_rem.powersetCard n_est, uniformSubsetPMF E_rem n_est hn U *
            (bernoulliSubsetPMF U p).toOuterMeasure
              {H | ∀ x ∈ T, decide (x.1 ∈ H) = false} := by
        refine tsum_eq_sum fun U hU ↦ ?_
        rw [uniformSubsetPMF_apply, ite_eq_right hU, zero_mul]
      rw [htsum, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [ENNReal.toReal_mul]
        congr 1
        let TU : Finset U := (T.filter fun x ↦ x.1 ∈ U).attach.map
          ⟨fun (x : { x : E_rem // x ∈ T.filter fun y ↦ y.1 ∈ U }) ↦
              ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩,
            fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → α) h))⟩
        have hTU_card : TU.card = (T.filter fun x ↦ x.1 ∈ U).card := by
          rw [Finset.card_map, Finset.card_attach]
        have hset : {H : Finset α | ∀ x ∈ T, decide (x.1 ∈ H) = false} ∩
              (bernoulliSubsetPMF U p).support =
            {H : Finset α | ∀ y ∈ TU, decide (y.1 ∈ H) = false} ∩
              (bernoulliSubsetPMF U p).support := by
          ext H
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, decide_eq_false_iff_not, TU,
            Finset.mem_map, Finset.mem_attach, true_and,
            forall_exists_index, forall_apply_eq_imp_iff]
          constructor
          · rintro ⟨hH, hsupp⟩
            exact ⟨fun ⟨x, hx⟩ ↦ hH x (Finset.mem_filter.1 hx).1, hsupp⟩
          · rintro ⟨hH, hsupp⟩
            refine ⟨fun x hxT hxH ↦ ?_, hsupp⟩
            have hxU : x.1 ∈ U := subset_of_mem_support_bernoulliSubsetPMF hsupp hxH
            exact hH ⟨x, Finset.mem_filter.2 ⟨hxT, hxU⟩⟩ hxH
        have heq_prob : (bernoulliSubsetPMF U p).toOuterMeasure
              {H | ∀ x ∈ T, decide (x.1 ∈ H) = false} =
            (bernoulliSubsetPMF U p).toOuterMeasure
              {H | ∀ y ∈ TU, decide (y.1 ∈ H) = false} := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun H ↦ ?_
          by_cases hsupp : H ∈ (bernoulliSubsetPMF U p).support
          · have hiff : (H ∈ {H | ∀ x ∈ T, decide (x.1 ∈ H) = false}) ↔
                (H ∈ {H | ∀ y ∈ TU, decide (y.1 ∈ H) = false}) := by
              have := Set.ext_iff.1 hset H
              simpa only [Set.mem_inter_iff, hsupp, and_true] using this
            by_cases hm : H ∈ {H | ∀ x ∈ T, decide (x.1 ∈ H) = false}
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.1 hm)]
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.2 hm)]
          · have h0 : bernoulliSubsetPMF U p H = 0 := (PMF.apply_eq_zero_iff _ _).2 hsupp
            rw [Set.indicator_apply, Set.indicator_apply, h0, ite_self, ite_self]
        rw [heq_prob, bernoulliSubsetPMF_prob_all U p false TU, hTU_card]
        simp
      · intro U _; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _)
    have hprob_a : ((setSampleStreamPMF E_rem n_est p).toOuterMeasure
        {H | decide (a.1 ∈ H) = false}).toReal =
        1 - ((n_est : ℝ) / (E_rem.card : ℝ)) * (p : ℝ) := by
      have hset : {H : Finset α | decide (a.1 ∈ H) = false} = {H | a.1 ∈ H}ᶜ := by
        ext H; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, decide_eq_false_iff_not]
      rw [hset]
      have h1 := toOuterMeasure_toReal_add_compl (setSampleStreamPMF E_rem n_est p) {H | a.1 ∈ H}
      have h2 := setSampleStreamPMF_prob_mem E_rem hn p a.2
      linarith
    have hS_f : {H : Finset α | ∀ x ∈ S, (!(decide (x.1 ∈ H))) = true} =
        {H | ∀ x ∈ S, decide (x.1 ∈ H) = false} := by
      ext H; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
    have hrest : {H : Finset α | ∀ b ∈ S, b ≠ a → (!(decide (b.1 ∈ H))) = true} =
        {H | ∀ b ∈ S.erase a, decide (b.1 ∈ H) = false} := by
      ext H; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp, Bool.not_eq_true']
      exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
    have ha_f : {H : Finset α | (!(decide (a.1 ∈ H))) = true} =
        {H | decide (a.1 ∈ H) = false} := by
      ext H; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
    change ((setSampleStreamPMF E_rem n_est p).toOuterMeasure
        {H | ∀ x ∈ S, (!(decide (x.1 ∈ H))) = true}).toReal ≤
      ((setSampleStreamPMF E_rem n_est p).toOuterMeasure
        {H | (!(decide (a.1 ∈ H))) = true}).toReal *
      ((setSampleStreamPMF E_rem n_est p).toOuterMeasure
        {H | ∀ b ∈ S, b ≠ a → (!(decide (b.1 ∈ H))) = true}).toReal
    rw [hS_f, hrest, ha_f, hstage_false S, hstage_false (S.erase a), hprob_a]
    set E := S.erase a
    set M := E_rem.card
    set s := E.card
    set W : Finset (Finset α) := E_rem.powersetCard n_est
    have hM_pos : 0 < M := Finset.card_pos.2 ⟨a.1, a.2⟩
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
    have hW_card : (W.card : ℝ) = (M.choose n_est : ℝ) := by rw [Finset.card_powersetCard]
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
      rw [hW_card]; exact Nat.cast_pos.2 (Nat.choose_pos hn)
    have hwt : ∀ U ∈ W, (uniformSubsetPMF E_rem n_est hn U).toReal = (W.card : ℝ)⁻¹ := by
      intro U hU
      rw [uniformSubsetPMF_apply, ite_eq_left hU, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    have hsplit : ∀ U ∈ W,
        (1 - (p : ℝ)) ^ (S.filter fun x ↦ x.1 ∈ U).card =
        (1 - (p : ℝ)) ^ (E.filter fun x ↦ x.1 ∈ U).card *
          (if a.1 ∈ U then 1 - (p : ℝ) else 1) := by
      intro U _
      have hS_ins : S = insert a E := (Finset.insert_erase ha).symm
      rw [hS_ins, Finset.filter_insert]
      by_cases haU : a.1 ∈ U
      · rw [ite_eq_left haU, ite_eq_left haU, Finset.card_insert_of_notMem]
        · rw [pow_succ]
        · intro hmem; exact (Finset.mem_erase.1 (Finset.mem_filter.1 hmem).1).1 rfl
      · rw [ite_eq_right haU, ite_eq_right haU, mul_one]
    have hlhs_eq : ∑ U ∈ W, (uniformSubsetPMF E_rem n_est hn U).toReal *
        (1 - (p : ℝ)) ^ (S.filter fun x ↦ x.1 ∈ U).card =
        (W.card : ℝ)⁻¹ * ∑ U ∈ W, (1 - (p : ℝ)) ^ (E.filter fun x ↦ x.1 ∈ U).card *
          (if a.1 ∈ U then 1 - (p : ℝ) else 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU ↦ by rw [hwt U hU, hsplit U hU]
    have hrhs_eq : ∑ U ∈ W, (uniformSubsetPMF E_rem n_est hn U).toReal *
        (1 - (p : ℝ)) ^ (E.filter fun x ↦ x.1 ∈ U).card =
        (W.card : ℝ)⁻¹ * ∑ U ∈ W, (1 - (p : ℝ)) ^ (E.filter fun x ↦ x.1 ∈ U).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU ↦ by rw [hwt U hU]
    rw [hlhs_eq, hrhs_eq, ← mul_assoc,
      mul_comm (1 - (n_est : ℝ) / (M : ℝ) * (p : ℝ)) (W.card : ℝ)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hW_pos.le)
    have hkey : (n_est : ℝ) / (M : ℝ) * ∑ U ∈ W, (1 - (p : ℝ)) ^ (E.filter fun x ↦ x.1 ∈ U).card ≤
        ∑ U ∈ W, if a.1 ∈ U then (1 - (p : ℝ)) ^ (E.filter fun x ↦ x.1 ∈ U).card else 0 := by
      let cnt (U : Finset α) : ℕ := (E.filter fun x ↦ x.1 ∈ U).card
      have hcnt_mem : ∀ U ∈ W, cnt U ∈ Finset.range (s + 1) := by
        intro U _
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
      let EU : Finset α := E.map ⟨Subtype.val, Subtype.val_injective⟩
      have hEU_sub : EU ⊆ E_rem := by
        intro x hx; rcases Finset.mem_map.1 hx with ⟨y, _, rfl⟩; exact y.2
      have hEU_card : EU.card = s := Finset.card_map _
      have ha_not_EU : a.1 ∉ EU := by
        intro hmem
        rcases Finset.mem_map.1 hmem with ⟨y, hyE, hyx⟩
        have : y = a := Subtype.ext hyx
        exact (Finset.mem_erase.1 (this ▸ hyE)).1 rfl
      have hcnt_eq : ∀ U : Finset α, cnt U = (EU ∩ U).card := by
        intro U
        refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_inter.2 ⟨Finset.mem_map.2 ⟨x, hx.1, rfl⟩, hx.2⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro y hy
          rw [Finset.mem_inter] at hy
          rcases Finset.mem_map.1 hy.1 with ⟨x, hxE, rfl⟩
          exact ⟨x, Finset.mem_filter.2 ⟨hxE, hy.2⟩, rfl⟩
      have hMs_pos : 0 < M - s := by
        have h1 : insert a.1 EU ⊆ E_rem := Finset.insert_subset a.2 hEU_sub
        have h2 := Finset.card_le_card h1
        rw [Finset.card_insert_of_notMem ha_not_EU, hEU_card] at h2
        omega
      let cTot (k : ℕ) : ℕ := (W.filter fun U ↦ cnt U = k).card
      let cIn (k : ℕ) : ℕ := (W.filter fun U ↦ cnt U = k ∧ a.1 ∈ U).card
      have hrel_k : ∀ k : ℕ, (M - s) * cIn k = (n_est - k) * cTot k := by
        intro k
        have hsym : ∀ y ∈ E_rem \ EU,
            (W.filter fun U ↦ cnt U = k ∧ y ∈ U).card = cIn k := by
          intro y hy
          let sw : Equiv.Perm α := Equiv.swap y a.1
          have hsw_Erem : ∀ z, z ∈ E_rem ↔ sw z ∈ E_rem := by
            intro z
            by_cases hzy : z = y
            · subst hzy; simp [sw, (Finset.mem_sdiff.1 hy).1, a.2]
            · by_cases hza : z = a.1
              · subst hza; simp [sw, (Finset.mem_sdiff.1 hy).1, a.2]
              · simp [sw, Equiv.swap_apply_of_ne_of_ne hzy hza]
          have hsw_EU : ∀ z, z ∈ EU → sw z = z := by
            intro z hz
            have hzy : z ≠ y := fun h ↦ (Finset.mem_sdiff.1 hy).2 (h ▸ hz)
            have hza : z ≠ a.1 := fun h ↦ ha_not_EU (h ▸ hz)
            exact Equiv.swap_apply_of_ne_of_ne hzy hza
          refine Finset.card_bij (fun U _ ↦ U.map sw.toEmbedding) ?_ ?_ ?_
          · intro U hU
            rw [Finset.mem_filter] at hU ⊢
            have hUsub : U ⊆ E_rem := (Finset.mem_powersetCard.1 hU.1).1
            have hUcard : U.card = n_est := (Finset.mem_powersetCard.1 hU.1).2
            refine ⟨Finset.mem_powersetCard.2 ⟨?_, by rw [Finset.card_map, hUcard]⟩, ?_, ?_⟩
            · intro z hz
              rcases Finset.mem_map.1 hz with ⟨w, hwU, rfl⟩
              exact (hsw_Erem w).1 (hUsub hwU)
            · rw [hcnt_eq, ← hU.2.1, hcnt_eq]
              have hinter : EU ∩ U.map sw.toEmbedding = EU ∩ U := by
                ext z
                simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply]
                constructor
                · rintro ⟨hzEU, w, hwU, hsw⟩
                  have h1 : sw z = z := hsw_EU z hzEU
                  have h2 : w = z := sw.injective (hsw.trans h1.symm)
                  exact ⟨hzEU, h2 ▸ hwU⟩
                · rintro ⟨hzEU, hzU⟩
                  exact ⟨hzEU, z, hzU, hsw_EU z hzEU⟩
              rw [hinter]
            · exact Finset.mem_map.2 ⟨y, hU.2.2, Equiv.swap_apply_left y a.1⟩
          · intro U₁ _ U₂ _ heq
            ext z
            have hmem := Finset.ext_iff.1 heq (sw z)
            simpa only [Finset.mem_map, Equiv.toEmbedding_apply, sw.injective.eq_iff,
              exists_eq_right] using hmem
          · intro V hV
            rw [Finset.mem_filter] at hV
            have hVsub : V ⊆ E_rem := (Finset.mem_powersetCard.1 hV.1).1
            have hVcard : V.card = n_est := (Finset.mem_powersetCard.1 hV.1).2
            refine ⟨V.map sw.toEmbedding, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_powersetCard.2 ⟨?_, by rw [Finset.card_map, hVcard]⟩, ?_, ?_⟩
              · intro z hz
                rcases Finset.mem_map.1 hz with ⟨w, hwV, rfl⟩
                exact (hsw_Erem w).1 (hVsub hwV)
              · rw [hcnt_eq, ← hV.2.1, hcnt_eq]
                have hinter : EU ∩ V.map sw.toEmbedding = EU ∩ V := by
                  ext z
                  simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply]
                  constructor
                  · rintro ⟨hzEU, w, hwV, hsw⟩
                    have h1 : sw z = z := hsw_EU z hzEU
                    have h2 : w = z := sw.injective (hsw.trans h1.symm)
                    exact ⟨hzEU, h2 ▸ hwV⟩
                  · rintro ⟨hzEU, hzV⟩
                    exact ⟨hzEU, z, hzV, hsw_EU z hzEU⟩
                rw [hinter]
              · exact Finset.mem_map.2 ⟨a.1, hV.2.2, Equiv.swap_apply_right y a.1⟩
            · ext z
              simp only [Finset.mem_map, Equiv.toEmbedding_apply, exists_exists_and_eq_and,
                sw, Equiv.swap_apply_self, exists_eq_right]
        have hdouble : ∑ y ∈ E_rem \ EU, (W.filter fun U ↦ cnt U = k ∧ y ∈ U).card =
            ∑ U ∈ W.filter (fun U ↦ cnt U = k), (U \ EU).card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm, Finset.sum_filter]
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          by_cases hkU : cnt U = k
          · rw [ite_eq_left hkU]
            have hUsub : U ⊆ E_rem := (Finset.mem_powersetCard.1 hU).1
            have hfilt : (E_rem \ EU).filter (fun y ↦ y ∈ U) = U \ EU := by
              ext y; simp only [Finset.mem_filter, Finset.mem_sdiff]
              exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hUsub h.1, h.2⟩, h.1⟩⟩
            calc ∑ y ∈ E_rem \ EU, (if cnt U = k ∧ y ∈ U then 1 else 0)
                = ∑ y ∈ E_rem \ EU, (if y ∈ U then 1 else 0) :=
                  Finset.sum_congr rfl fun y _ ↦ by simp [hkU]
              _ = ((E_rem \ EU).filter (fun y ↦ y ∈ U)).card := (Finset.card_filter _ _).symm
              _ = (U \ EU).card := by rw [hfilt]
          · rw [ite_eq_right hkU]; simp [hkU]
        have hlhs_d : ∑ y ∈ E_rem \ EU, (W.filter fun U ↦ cnt U = k ∧ y ∈ U).card =
            (M - s) * cIn k := by
          rw [Finset.sum_congr rfl hsym, Finset.sum_const, Finset.card_sdiff_of_subset hEU_sub,
            hEU_card, smul_eq_mul]
        have hrhs_d : ∑ U ∈ W.filter (fun U ↦ cnt U = k), (U \ EU).card =
            (n_est - k) * cTot k := by
          have hcard_sdiff : ∀ U ∈ W.filter (fun U ↦ cnt U = k), (U \ EU).card = n_est - k := by
            intro U hU
            rw [Finset.mem_filter] at hU
            have hUcard : U.card = n_est := (Finset.mem_powersetCard.1 hU.1).2
            have h1 : (U \ EU).card + (U ∩ EU).card = U.card :=
              Finset.card_sdiff_add_card_inter U EU
            have h2 : (U ∩ EU).card = k := by rw [Finset.inter_comm, ← hcnt_eq, hU.2]
            omega
          rw [Finset.sum_congr rfl hcard_sdiff, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [← hlhs_d, hdouble, hrhs_d]
      have hsum_tot : ∑ U ∈ W, (1 - (p : ℝ)) ^ cnt U =
          ∑ k ∈ Finset.range (s + 1), (cTot k : ℝ) * (1 - (p : ℝ)) ^ k := by
        have := Finset.sum_fiberwise_of_maps_to hcnt_mem (fun U ↦ (1 - (p : ℝ)) ^ cnt U)
        rw [← this]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcongr : ∑ U ∈ W.filter (fun U ↦ cnt U = k), (1 - (p : ℝ)) ^ cnt U =
            ∑ _U ∈ W.filter (fun U ↦ cnt U = k), (1 - (p : ℝ)) ^ k :=
          Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.1 hU).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hsum_in : ∑ U ∈ W, (if a.1 ∈ U then (1 - (p : ℝ)) ^ cnt U else 0) =
          ∑ k ∈ Finset.range (s + 1), (cIn k : ℝ) * (1 - (p : ℝ)) ^ k := by
        have := Finset.sum_fiberwise_of_maps_to hcnt_mem
          (fun U ↦ if a.1 ∈ U then (1 - (p : ℝ)) ^ cnt U else 0)
        rw [← this]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcongr : ∑ U ∈ W.filter (fun U ↦ cnt U = k),
            (if a.1 ∈ U then (1 - (p : ℝ)) ^ cnt U else 0) =
            ∑ _U ∈ W.filter (fun U ↦ cnt U = k ∧ a.1 ∈ U), (1 - (p : ℝ)) ^ k := by
          rw [← Finset.sum_filter, Finset.filter_filter]
          refine Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.1 hU).2.1]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hsum_cTot : ∑ k ∈ Finset.range (s + 1), (cTot k : ℝ) = (W.card : ℝ) := by
        have := Finset.sum_fiberwise_of_maps_to hcnt_mem (fun _ ↦ (1 : ℝ))
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using this
      have hsum_k_cTot : ∑ k ∈ Finset.range (s + 1), (k : ℝ) * (cTot k : ℝ) =
          (s : ℝ) * (n_est : ℝ) / (M : ℝ) * (W.card : ℝ) := by
        have h1 : ∑ k ∈ Finset.range (s + 1), (k : ℝ) * (cTot k : ℝ) =
            ∑ U ∈ W, (cnt U : ℝ) := by
          have := Finset.sum_fiberwise_of_maps_to hcnt_mem (fun U ↦ (cnt U : ℝ))
          rw [← this]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcongr : ∑ U ∈ W.filter (fun U ↦ cnt U = k), (cnt U : ℝ) =
              ∑ _U ∈ W.filter (fun U ↦ cnt U = k), (k : ℝ) :=
            Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.1 hU).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [h1]
        have h2 : ∑ U ∈ W, (cnt U : ℝ) =
            ∑ x ∈ E, ((W.filter fun U ↦ x.1 ∈ U).card : ℝ) := by
          simp_rw [cnt, Finset.card_filter, Nat.cast_sum]
          rw [Finset.sum_comm]
        rw [h2]
        have h3 : ∀ x ∈ E, ((W.filter fun U ↦ x.1 ∈ U).card : ℝ) =
            (n_est : ℝ) / (M : ℝ) * (W.card : ℝ) := by
          intro x _
          have hprob := uniformSubsetPMF_prob_superset hn (Finset.singleton_subset_iff.2 x.2)
          have hmem := uniformSubsetPMF_prob_mem hn x.2
          have hset : {A : Finset α | ({x.1} : Finset α) ⊆ A} = {A | x.1 ∈ A} := by
            ext A; simp only [Set.mem_ofPred_eq, Finset.singleton_subset_iff]
          rw [hset, hmem] at hprob
          have hcnt_x : (W.filter fun U ↦ x.1 ∈ U).card =
              (W.filter fun U ↦ ({x.1} : Finset α) ⊆ U).card := by
            congr 1; ext U; simp only [Finset.singleton_subset_iff]
          rw [hcnt_x, card_powersetCard_superset (Finset.singleton_subset_iff.2 x.2) n_est,
            Finset.card_singleton]
          rw [Finset.card_singleton] at hprob
          split_ifs at hprob with h1
          · rw [ite_eq_left h1, hW_card]
            have hch_ne : (M.choose n_est : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.2 (Nat.choose_pos hn).ne'
            change (((M - 1).choose (n_est - 1) : ℝ)) = (n_est : ℝ) / (M : ℝ) * (M.choose n_est : ℝ)
            rw [hprob, div_mul_cancel₀ _ hch_ne]
          · rw [ite_eq_right h1, Nat.cast_zero]
            change (0 : ℝ) = (n_est : ℝ) / (M : ℝ) * (W.card : ℝ)
            rw [hprob, zero_mul]
        rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum_tot, hsum_in]
      have hMs_rpos : (0 : ℝ) < (M - s : ℕ) := Nat.cast_pos.2 hMs_pos
      have hMs_cast : ((M - s : ℕ) : ℝ) = (M : ℝ) - (s : ℝ) := by
        exact_mod_cast Nat.cast_sub (by omega : s ≤ M)
      have hrel_r : ∀ k ∈ Finset.range (s + 1),
          ((M - s : ℕ) : ℝ) * (cIn k : ℝ) = ((n_est : ℝ) - (k : ℝ)) * (cTot k : ℝ) := by
        intro k _
        by_cases hkn : k ≤ n_est
        · have hcast : ((M - s : ℕ) : ℝ) * (cIn k : ℝ) =
              ((n_est - k : ℕ) : ℝ) * (cTot k : ℝ) := by exact_mod_cast hrel_k k
          rw [hcast, Nat.cast_sub hkn]
        · have hc0 : cTot k = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro U hU hcnt
            have hle : cnt U ≤ U.card := by
              rw [hcnt_eq]; exact Finset.card_le_card Finset.inter_subset_right
            have hUc : U.card = n_est := (Finset.mem_powersetCard.1 hU).2
            omega
          have hi0 : cIn k = 0 := by
            have hsub : W.filter (fun U ↦ cnt U = k ∧ a.1 ∈ U) ⊆ W.filter (fun U ↦ cnt U = k) :=
              fun U hU ↦ Finset.mem_filter.2
                ⟨(Finset.mem_filter.1 hU).1, (Finset.mem_filter.1 hU).2.1⟩
            have hle : cIn k ≤ cTot k := Finset.card_le_card hsub
            omega
          simp [hc0, hi0]
      rw [← mul_le_mul_iff_left₀ hMs_rpos, ← mul_le_mul_iff_left₀ hW_pos]
      have hRHS_rew : (∑ k ∈ Finset.range (s + 1), (cIn k : ℝ) * (1 - (p : ℝ)) ^ k) *
          ((M - s : ℕ) : ℝ) * (W.card : ℝ) =
          (∑ k ∈ Finset.range (s + 1), (cTot k : ℝ) * ((n_est : ℝ) - (k : ℝ)) *
            (1 - (p : ℝ)) ^ k) * (W.card : ℝ) := by
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have h := hrel_r k hk
        linear_combination ((1 - (p : ℝ)) ^ k) * h
      rw [hRHS_rew]
      have havg : (n_est : ℝ) / (M : ℝ) * ((M - s : ℕ) : ℝ) * (W.card : ℝ) =
          ∑ j ∈ Finset.range (s + 1), (cTot j : ℝ) * ((n_est : ℝ) - (j : ℝ)) := by
        have hexp : ∑ j ∈ Finset.range (s + 1), (cTot j : ℝ) * ((n_est : ℝ) - (j : ℝ)) =
            (n_est : ℝ) * (∑ j ∈ Finset.range (s + 1), (cTot j : ℝ)) -
            (∑ j ∈ Finset.range (s + 1), (j : ℝ) * (cTot j : ℝ)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun _ _ ↦ by ring
          · refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hexp, hsum_cTot, hsum_k_cTot, hMs_cast]
        field_simp [hM_ne]
      have hLHS_rew : (n_est : ℝ) / (M : ℝ) *
          (∑ k ∈ Finset.range (s + 1), (cTot k : ℝ) * (1 - (p : ℝ)) ^ k) *
          ((M - s : ℕ) : ℝ) * (W.card : ℝ) =
          (∑ j ∈ Finset.range (s + 1), (cTot j : ℝ) * ((n_est : ℝ) - (j : ℝ))) *
          (∑ k ∈ Finset.range (s + 1), (cTot k : ℝ) * (1 - (p : ℝ)) ^ k) := by
        rw [← havg]; ring
      rw [hLHS_rew, ← hsum_cTot]
      have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
      have hq1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
      exact chebyshev_antitone_sum (s + 1) (fun k ↦ (cTot k : ℝ))
        (fun k ↦ (n_est : ℝ) - (k : ℝ)) (fun k ↦ (1 - (p : ℝ)) ^ k)
        (fun k ↦ Nat.cast_nonneg _)
        (fun _ _ h ↦ by have : (_ : ℝ) ≤ _ := Nat.cast_le.2 h; linarith)
        (fun _ _ h ↦ pow_le_pow_of_le_one hq0 hq1 h)
    have hsplit_sum : ∑ U ∈ W, (1 - (p : ℝ)) ^ (E.filter fun x ↦ x.1 ∈ U).card *
          (if a.1 ∈ U then 1 - (p : ℝ) else 1) =
        (∑ U ∈ W, (1 - (p : ℝ)) ^ (E.filter fun x ↦ x.1 ∈ U).card) -
        (p : ℝ) * (∑ U ∈ W, if a.1 ∈ U then
          (1 - (p : ℝ)) ^ (E.filter fun x ↦ x.1 ∈ U).card else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit_sum]
    have hmul_p := mul_le_mul_of_nonneg_left hkey p.2.1
    linarith

/-- Independent union of two disjoint two-sided negatively correlated subset distributions is
two-sided negatively correlated. -/
theorem disjoint_union_negativelyCorrelated [DecidableEq α] {E₁ E₂ : Finset α}
    (hdisj : Disjoint E₁ E₂) {μ₁ μ₂ : PMF (Finset α)}
    (hsupp₁ : ∀ H ∈ μ₁.support, H ⊆ E₁) (hsupp₂ : ∀ H ∈ μ₂.support, H ⊆ E₂)
    (hnc₁ : NegativelyCorrelated μ₁ (fun e : E₁ ↦ fun H ↦ decide (e.1 ∈ H)))
    (hnc₂ : NegativelyCorrelated μ₂ (fun e : E₂ ↦ fun H ↦ decide (e.1 ∈ H))) :
    NegativelyCorrelated (μ₁.bind fun H₁ ↦ μ₂.map fun H₂ ↦ H₁ ∪ H₂)
      (fun e : (E₁ ∪ E₂ : Finset α) ↦ fun H ↦ decide (e.1 ∈ H)) := by
  classical
  set μ := μ₁.bind fun H₁ ↦ μ₂.map fun H₂ ↦ H₁ ∪ H₂
  have hfact : ∀ (b : Bool) (T : Finset (E₁ ∪ E₂ : Finset α)),
      (μ.toOuterMeasure {H | ∀ x ∈ T, decide (x.1 ∈ H) = b}).toReal =
      (μ₁.toOuterMeasure
        {H₁ | ∀ x ∈ T.filter (fun x ↦ x.1 ∈ E₁), decide (x.1 ∈ H₁) = b}).toReal *
      (μ₂.toOuterMeasure
        {H₂ | ∀ x ∈ T.filter (fun x ↦ x.1 ∈ E₂), decide (x.1 ∈ H₂) = b}).toReal := by
    intro b T
    rw [PMF.toOuterMeasure_bind_apply]
    have htsum : ∑' H₁ : Finset α, μ₁ H₁ *
        (μ₂.map fun H₂ ↦ H₁ ∪ H₂).toOuterMeasure {H | ∀ x ∈ T, decide (x.1 ∈ H) = b} =
        (∑' H₁ : Finset α, {H₁ | ∀ x ∈ T.filter (fun x ↦ x.1 ∈ E₁),
            decide (x.1 ∈ H₁) = b}.indicator μ₁ H₁) *
        (μ₂.toOuterMeasure {H₂ | ∀ x ∈ T.filter (fun x ↦ x.1 ∈ E₂),
            decide (x.1 ∈ H₂) = b}) := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun H₁ ↦ ?_
      by_cases hH₁ : H₁ ∈ μ₁.support
      · have hH₁E₁ : H₁ ⊆ E₁ := hsupp₁ H₁ hH₁
        rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        by_cases hcond₁ : ∀ x ∈ T.filter (fun x ↦ x.1 ∈ E₁), decide (x.1 ∈ H₁) = b
        · rw [Set.indicator_of_mem hcond₁]
          congr 1
          refine tsum_congr fun H₂ ↦ ?_
          by_cases hH₂ : H₂ ∈ μ₂.support
          · have hH₂E₂ : H₂ ⊆ E₂ := hsupp₂ H₂ hH₂
            have hiff : (∀ x ∈ T, decide (x.1 ∈ H₁ ∪ H₂) = b) ↔
                (∀ x ∈ T.filter (fun x ↦ x.1 ∈ E₂), decide (x.1 ∈ H₂) = b) := by
              constructor
              · intro hall x hx
                rw [Finset.mem_filter] at hx
                have hnot1 : x.1 ∉ H₁ := fun h ↦ Finset.disjoint_left.1 hdisj (hH₁E₁ h) hx.2
                have := hall x hx.1
                simpa only [Finset.mem_union, hnot1, false_or] using this
              · intro hall₂ x hxT
                rcases Finset.mem_union.1 x.2 with hx1 | hx2
                · have hnot2 : x.1 ∉ H₂ := fun h ↦ Finset.disjoint_left.1 hdisj hx1 (hH₂E₂ h)
                  have := hcond₁ x (Finset.mem_filter.2 ⟨hxT, hx1⟩)
                  simpa only [Finset.mem_union, hnot2, or_false] using this
                · have hnot1 : x.1 ∉ H₁ := fun h ↦ Finset.disjoint_left.1 hdisj (hH₁E₁ h) hx2
                  have := hall₂ x (Finset.mem_filter.2 ⟨hxT, hx2⟩)
                  simpa only [Finset.mem_union, hnot1, false_or] using this
            by_cases hm : ∀ x ∈ T.filter (fun x ↦ x.1 ∈ E₂), decide (x.1 ∈ H₂) = b
            · rw [Set.indicator_of_mem (show H₂ ∈ _ from hiff.2 hm), Set.indicator_of_mem hm]
            · rw [Set.indicator_of_notMem (show H₂ ∉ _ from mt hiff.1 hm),
                Set.indicator_of_notMem hm]
          · have h0 : μ₂ H₂ = 0 := (PMF.apply_eq_zero_iff _ _).2 hH₂
            rw [Set.indicator_apply, Set.indicator_apply, h0, ite_self, ite_self]
        · rw [Set.indicator_of_notMem hcond₁, zero_mul]
          have h0 : (∑' H₂ : Finset α,
              ((fun H₂ ↦ H₁ ∪ H₂) ⁻¹' {H | ∀ x ∈ T, decide (x.1 ∈ H) = b}).indicator μ₂ H₂) =
              0 := by
            refine tsum_eq_zero_iff.2 fun H₂ ↦ ?_
            by_cases hH₂ : H₂ ∈ μ₂.support
            · have hH₂E₂ : H₂ ⊆ E₂ := hsupp₂ H₂ hH₂
              have hnot : H₂ ∉ (fun H₂ ↦ H₁ ∪ H₂) ⁻¹' {H | ∀ x ∈ T, decide (x.1 ∈ H) = b} := by
                intro hmem
                apply hcond₁
                intro x hx
                rw [Finset.mem_filter] at hx
                have hnot2 : x.1 ∉ H₂ := fun h ↦ Finset.disjoint_left.1 hdisj hx.2 (hH₂E₂ h)
                have := hmem x hx.1
                simpa only [Finset.mem_union, hnot2, or_false] using this
              exact Set.indicator_of_notMem hnot _
            · have h0' : μ₂ H₂ = 0 := (PMF.apply_eq_zero_iff _ _).2 hH₂
              rw [Set.indicator_apply, h0', ite_self]
          rw [h0, mul_zero]
      · have h0 : μ₁ H₁ = 0 := (PMF.apply_eq_zero_iff _ _).2 hH₁
        rw [h0, zero_mul, Set.indicator_apply, h0, ite_self, zero_mul]
    rw [htsum, ← PMF.toOuterMeasure_apply, ENNReal.toReal_mul]
  have hside : ∀ (b : Bool),
      (∀ (S : Finset E₁) (a : E₁), a ∈ S →
        (μ₁.toOuterMeasure {H | ∀ i ∈ S, decide (i.1 ∈ H) = b}).toReal ≤
        (μ₁.toOuterMeasure {H | decide (a.1 ∈ H) = b}).toReal *
          (μ₁.toOuterMeasure {H | ∀ i ∈ S.erase a, decide (i.1 ∈ H) = b}).toReal) →
      (∀ (S : Finset E₂) (a : E₂), a ∈ S →
        (μ₂.toOuterMeasure {H | ∀ i ∈ S, decide (i.1 ∈ H) = b}).toReal ≤
        (μ₂.toOuterMeasure {H | decide (a.1 ∈ H) = b}).toReal *
          (μ₂.toOuterMeasure {H | ∀ i ∈ S.erase a, decide (i.1 ∈ H) = b}).toReal) →
      ∀ (S : Finset (E₁ ∪ E₂ : Finset α)) (a : (E₁ ∪ E₂ : Finset α)), a ∈ S →
        (μ.toOuterMeasure {H | ∀ i ∈ S, decide (i.1 ∈ H) = b}).toReal ≤
        (μ.toOuterMeasure {H | decide (a.1 ∈ H) = b}).toReal *
          (μ.toOuterMeasure {H | ∀ i ∈ S.erase a, decide (i.1 ∈ H) = b}).toReal := by
    intro b hb₁ hb₂ S a ha
    have hsing : {H : Finset α | decide (a.1 ∈ H) = b} =
        {H | ∀ i ∈ ({a} : Finset (E₁ ∪ E₂ : Finset α)), decide (i.1 ∈ H) = b} := by
      ext H; simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
    rw [hsing, hfact b S, hfact b {a}, hfact b (S.erase a)]
    rcases Finset.mem_union.1 a.2 with ha1 | ha2
    · have ha_not2 : a.1 ∉ E₂ := Finset.disjoint_left.1 hdisj ha1
      have hf2_eq : (S.erase a).filter (fun x ↦ x.1 ∈ E₂) = S.filter (fun x ↦ x.1 ∈ E₂) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hxS⟩, hx2⟩; exact ⟨hxS, hx2⟩
        · rintro ⟨hxS, hx2⟩; exact ⟨⟨fun hxa ↦ ha_not2 (hxa ▸ hx2), hxS⟩, hx2⟩
      have hsing2 : ({a} : Finset (E₁ ∪ E₂ : Finset α)).filter (fun x ↦ x.1 ∈ E₂) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl; exact ha_not2
      have hsing1 : ({a} : Finset (E₁ ∪ E₂ : Finset α)).filter (fun x ↦ x.1 ∈ E₁) = {a} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; exact ha1
      have hprob_empty2 : (μ₂.toOuterMeasure
          {H₂ | ∀ x ∈ (∅ : Finset (E₁ ∪ E₂ : Finset α)), decide (x.1 ∈ H₂) = b}).toReal = 1 := by
        simp only [Finset.notMem_empty, false_implies, implies_true, Set.ofPred_true,
          PMF.toOuterMeasure_apply, Set.indicator_univ, μ₂.tsum_coe, ENNReal.toReal_one]
      rw [hf2_eq, hsing2, hsing1, hprob_empty2, mul_one]
      let S₁ : Finset E₁ := (S.filter fun x ↦ x.1 ∈ E₁).attach.map
        ⟨fun (x : { x : (E₁ ∪ E₂ : Finset α) // x ∈ S.filter fun y ↦ y.1 ∈ E₁ }) ↦
            ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩,
          fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : E₁ → α) h))⟩
      let a₁ : E₁ := ⟨a.1, ha1⟩
      have ha₁S₁ : a₁ ∈ S₁ :=
        Finset.mem_map.2 ⟨⟨a, Finset.mem_filter.2 ⟨ha, ha1⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hstep := hb₁ S₁ a₁ ha₁S₁
      have heqS₁ : {H₁ : Finset α | ∀ x ∈ S.filter (fun x ↦ x.1 ∈ E₁), decide (x.1 ∈ H₁) = b} =
          {H₁ : Finset α | ∀ i ∈ S₁, decide (i.1 ∈ H₁) = b} := by
        ext H₁
        simp only [Set.mem_ofPred_eq, S₁, Finset.mem_map, Finset.mem_attach, true_and,
          forall_exists_index, forall_apply_eq_imp_iff]
        exact ⟨fun h x ↦ h x.1 x.2, fun h x hx ↦ h ⟨x, hx⟩⟩
      have heqE₁ : {H₁ : Finset α | ∀ x ∈ (S.erase a).filter (fun x ↦ x.1 ∈ E₁),
            decide (x.1 ∈ H₁) = b} =
          {H₁ : Finset α | ∀ i ∈ S₁.erase a₁, decide (i.1 ∈ H₁) = b} := by
        ext H₁
        simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_erase, S₁, Finset.mem_map,
          Finset.mem_attach, true_and]
        constructor
        · rintro h i ⟨hia, ⟨x, hx⟩, rfl⟩
          have hx' := Finset.mem_filter.1 hx
          refine h x ⟨⟨fun hxa ↦ hia (Subtype.ext ?_), hx'.1⟩, hx'.2⟩
          exact congrArg (Subtype.val : (E₁ ∪ E₂ : Finset α) → α) hxa
        · rintro h x ⟨⟨hxa, hxS⟩, hx1⟩
          refine h ⟨x.1, hx1⟩ ⟨fun heq ↦ hxa (Subtype.ext ?_),
            ⟨x, Finset.mem_filter.2 ⟨hxS, hx1⟩⟩, rfl⟩
          exact congrArg (Subtype.val : E₁ → α) heq
      have heqa₁ : {H₁ : Finset α | ∀ x ∈ ({a} : Finset (E₁ ∪ E₂ : Finset α)),
            decide (x.1 ∈ H₁) = b} = {H₁ : Finset α | decide (a₁.1 ∈ H₁) = b} := by
        ext H₁; simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, a₁]
      rw [heqS₁, heqE₁, heqa₁]
      calc (μ₁.toOuterMeasure {H₁ | ∀ i ∈ S₁, decide (i.1 ∈ H₁) = b}).toReal *
            (μ₂.toOuterMeasure {H₂ | ∀ x ∈ S.filter (fun x ↦ x.1 ∈ E₂),
              decide (x.1 ∈ H₂) = b}).toReal
          ≤ ((μ₁.toOuterMeasure {H₁ | decide (a₁.1 ∈ H₁) = b}).toReal *
             (μ₁.toOuterMeasure {H₁ | ∀ i ∈ S₁.erase a₁, decide (i.1 ∈ H₁) = b}).toReal) *
            (μ₂.toOuterMeasure {H₂ | ∀ x ∈ S.filter (fun x ↦ x.1 ∈ E₂),
              decide (x.1 ∈ H₂) = b}).toReal :=
            mul_le_mul_of_nonneg_right hstep ENNReal.toReal_nonneg
        _ = _ := by ring
    · have ha_not1 : a.1 ∉ E₁ := Finset.disjoint_right.1 hdisj ha2
      have hf1_eq : (S.erase a).filter (fun x ↦ x.1 ∈ E₁) = S.filter (fun x ↦ x.1 ∈ E₁) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hxS⟩, hx1⟩; exact ⟨hxS, hx1⟩
        · rintro ⟨hxS, hx1⟩; exact ⟨⟨fun hxa ↦ ha_not1 (hxa ▸ hx1), hxS⟩, hx1⟩
      have hsing1 : ({a} : Finset (E₁ ∪ E₂ : Finset α)).filter (fun x ↦ x.1 ∈ E₁) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl; exact ha_not1
      have hsing2 : ({a} : Finset (E₁ ∪ E₂ : Finset α)).filter (fun x ↦ x.1 ∈ E₂) = {a} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; exact ha2
      have hprob_empty1 : (μ₁.toOuterMeasure
          {H₁ | ∀ x ∈ (∅ : Finset (E₁ ∪ E₂ : Finset α)), decide (x.1 ∈ H₁) = b}).toReal = 1 := by
        simp only [Finset.notMem_empty, false_implies, implies_true, Set.ofPred_true,
          PMF.toOuterMeasure_apply, Set.indicator_univ, μ₁.tsum_coe, ENNReal.toReal_one]
      rw [hf1_eq, hsing1, hsing2, hprob_empty1, one_mul]
      let S₂ : Finset E₂ := (S.filter fun x ↦ x.1 ∈ E₂).attach.map
        ⟨fun (x : { x : (E₁ ∪ E₂ : Finset α) // x ∈ S.filter fun y ↦ y.1 ∈ E₂ }) ↦
            ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩,
          fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : E₂ → α) h))⟩
      let a₂ : E₂ := ⟨a.1, ha2⟩
      have ha₂S₂ : a₂ ∈ S₂ :=
        Finset.mem_map.2 ⟨⟨a, Finset.mem_filter.2 ⟨ha, ha2⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hstep := hb₂ S₂ a₂ ha₂S₂
      have heqS₂ : {H₂ : Finset α | ∀ x ∈ S.filter (fun x ↦ x.1 ∈ E₂), decide (x.1 ∈ H₂) = b} =
          {H₂ : Finset α | ∀ i ∈ S₂, decide (i.1 ∈ H₂) = b} := by
        ext H₂
        simp only [Set.mem_ofPred_eq, S₂, Finset.mem_map, Finset.mem_attach, true_and,
          forall_exists_index, forall_apply_eq_imp_iff]
        exact ⟨fun h x ↦ h x.1 x.2, fun h x hx ↦ h ⟨x, hx⟩⟩
      have heqE₂ : {H₂ : Finset α | ∀ x ∈ (S.erase a).filter (fun x ↦ x.1 ∈ E₂),
            decide (x.1 ∈ H₂) = b} =
          {H₂ : Finset α | ∀ i ∈ S₂.erase a₂, decide (i.1 ∈ H₂) = b} := by
        ext H₂
        simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_erase, S₂, Finset.mem_map,
          Finset.mem_attach, true_and]
        constructor
        · rintro h i ⟨hia, ⟨x, hx⟩, rfl⟩
          have hx' := Finset.mem_filter.1 hx
          refine h x ⟨⟨fun hxa ↦ hia (Subtype.ext ?_), hx'.1⟩, hx'.2⟩
          exact congrArg (Subtype.val : (E₁ ∪ E₂ : Finset α) → α) hxa
        · rintro h x ⟨⟨hxa, hxS⟩, hx2⟩
          refine h ⟨x.1, hx2⟩ ⟨fun heq ↦ hxa (Subtype.ext ?_),
            ⟨x, Finset.mem_filter.2 ⟨hxS, hx2⟩⟩, rfl⟩
          exact congrArg (Subtype.val : E₂ → α) heq
      have heqa₂ : {H₂ : Finset α | ∀ x ∈ ({a} : Finset (E₁ ∪ E₂ : Finset α)),
            decide (x.1 ∈ H₂) = b} = {H₂ : Finset α | decide (a₂.1 ∈ H₂) = b} := by
        ext H₂; simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, a₂]
      rw [heqS₂, heqE₂, heqa₂]
      calc (μ₁.toOuterMeasure {H₁ | ∀ x ∈ S.filter (fun x ↦ x.1 ∈ E₁),
              decide (x.1 ∈ H₁) = b}).toReal *
            (μ₂.toOuterMeasure {H₂ | ∀ i ∈ S₂, decide (i.1 ∈ H₂) = b}).toReal
          ≤ (μ₁.toOuterMeasure {H₁ | ∀ x ∈ S.filter (fun x ↦ x.1 ∈ E₁),
              decide (x.1 ∈ H₁) = b}).toReal *
            ((μ₂.toOuterMeasure {H₂ | decide (a₂.1 ∈ H₂) = b}).toReal *
             (μ₂.toOuterMeasure {H₂ | ∀ i ∈ S₂.erase a₂, decide (i.1 ∈ H₂) = b}).toReal) :=
            mul_le_mul_of_nonneg_left hstep ENNReal.toReal_nonneg
        _ = _ := by ring
  constructor
  · intro S a ha
    have hrest : {H : Finset α | ∀ b ∈ S, b ≠ a → decide (b.1 ∈ H) = true} =
        {H | ∀ b ∈ S.erase a, decide (b.1 ∈ H) = true} := by
      ext H; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp]
      exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
    have hb₁ : ∀ (T : Finset E₁) (x : E₁), x ∈ T →
        (μ₁.toOuterMeasure {H | ∀ i ∈ T, decide (i.1 ∈ H) = true}).toReal ≤
        (μ₁.toOuterMeasure {H | decide (x.1 ∈ H) = true}).toReal *
          (μ₁.toOuterMeasure {H | ∀ i ∈ T.erase x, decide (i.1 ∈ H) = true}).toReal := by
      intro T x hx
      have hr := hnc₁.1 T x hx
      have heq : {H : Finset α | ∀ b ∈ T, b ≠ x → decide (b.1 ∈ H) = true} =
          {H | ∀ i ∈ T.erase x, decide (i.1 ∈ H) = true} := by
        ext H; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp]
        exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
      rwa [heq] at hr
    have hb₂ : ∀ (T : Finset E₂) (x : E₂), x ∈ T →
        (μ₂.toOuterMeasure {H | ∀ i ∈ T, decide (i.1 ∈ H) = true}).toReal ≤
        (μ₂.toOuterMeasure {H | decide (x.1 ∈ H) = true}).toReal *
          (μ₂.toOuterMeasure {H | ∀ i ∈ T.erase x, decide (i.1 ∈ H) = true}).toReal := by
      intro T x hx
      have hr := hnc₂.1 T x hx
      have heq : {H : Finset α | ∀ b ∈ T, b ≠ x → decide (b.1 ∈ H) = true} =
          {H | ∀ i ∈ T.erase x, decide (i.1 ∈ H) = true} := by
        ext H; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp]
        exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
      rwa [heq] at hr
    rw [hrest]
    exact hside true hb₁ hb₂ S a ha
  · intro S a ha
    have hS_f : {H : Finset α | ∀ i ∈ S, (!(decide (i.1 ∈ H))) = true} =
        {H | ∀ i ∈ S, decide (i.1 ∈ H) = false} := by
      ext H; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
    have ha_f : {H : Finset α | (!(decide (a.1 ∈ H))) = true} =
        {H | decide (a.1 ∈ H) = false} := by
      ext H; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
    have hrest : {H : Finset α | ∀ b ∈ S, b ≠ a → (!(decide (b.1 ∈ H))) = true} =
        {H | ∀ b ∈ S.erase a, decide (b.1 ∈ H) = false} := by
      ext H; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp, Bool.not_eq_true']
      exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
    have hb₁ : ∀ (T : Finset E₁) (x : E₁), x ∈ T →
        (μ₁.toOuterMeasure {H | ∀ i ∈ T, decide (i.1 ∈ H) = false}).toReal ≤
        (μ₁.toOuterMeasure {H | decide (x.1 ∈ H) = false}).toReal *
          (μ₁.toOuterMeasure {H | ∀ i ∈ T.erase x, decide (i.1 ∈ H) = false}).toReal := by
      intro T x hx
      have hr := hnc₁.2 T x hx
      have h1 : {H : Finset α | ∀ i ∈ T, (!(decide (i.1 ∈ H))) = true} =
          {H | ∀ i ∈ T, decide (i.1 ∈ H) = false} := by
        ext H; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
      have h2 : {H : Finset α | (!(decide (x.1 ∈ H))) = true} =
          {H | decide (x.1 ∈ H) = false} := by
        ext H; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
      have h3 : {H : Finset α | ∀ b ∈ T, b ≠ x → (!(decide (b.1 ∈ H))) = true} =
          {H | ∀ i ∈ T.erase x, decide (i.1 ∈ H) = false} := by
        ext H; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp, Bool.not_eq_true']
        exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
      change (μ₁.toOuterMeasure {H | ∀ i ∈ T, (!(decide (i.1 ∈ H))) = true}).toReal ≤
        (μ₁.toOuterMeasure {H | (!(decide (x.1 ∈ H))) = true}).toReal *
          (μ₁.toOuterMeasure {H | ∀ b ∈ T, b ≠ x → (!(decide (b.1 ∈ H))) = true}).toReal at hr
      rwa [h1, h2, h3] at hr
    have hb₂ : ∀ (T : Finset E₂) (x : E₂), x ∈ T →
        (μ₂.toOuterMeasure {H | ∀ i ∈ T, decide (i.1 ∈ H) = false}).toReal ≤
        (μ₂.toOuterMeasure {H | decide (x.1 ∈ H) = false}).toReal *
          (μ₂.toOuterMeasure {H | ∀ i ∈ T.erase x, decide (i.1 ∈ H) = false}).toReal := by
      intro T x hx
      have hr := hnc₂.2 T x hx
      have h1 : {H : Finset α | ∀ i ∈ T, (!(decide (i.1 ∈ H))) = true} =
          {H | ∀ i ∈ T, decide (i.1 ∈ H) = false} := by
        ext H; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
      have h2 : {H : Finset α | (!(decide (x.1 ∈ H))) = true} =
          {H | decide (x.1 ∈ H) = false} := by
        ext H; simp only [Set.mem_ofPred_eq, Bool.not_eq_true']
      have h3 : {H : Finset α | ∀ b ∈ T, b ≠ x → (!(decide (b.1 ∈ H))) = true} =
          {H | ∀ i ∈ T.erase x, decide (i.1 ∈ H) = false} := by
        ext H; simp only [Set.mem_ofPred_eq, Finset.mem_erase, and_imp, Bool.not_eq_true']
        exact ⟨fun h b hba hbS ↦ h b hbS hba, fun h b hbS hba ↦ h b hba hbS⟩
      change (μ₂.toOuterMeasure {H | ∀ i ∈ T, (!(decide (i.1 ∈ H))) = true}).toReal ≤
        (μ₂.toOuterMeasure {H | (!(decide (x.1 ∈ H))) = true}).toReal *
          (μ₂.toOuterMeasure {H | ∀ b ∈ T, b ≠ x → (!(decide (b.1 ∈ H))) = true}).toReal at hr
      rwa [h1, h2, h3] at hr
    change (μ.toOuterMeasure {H | ∀ i ∈ S, (!(decide (i.1 ∈ H))) = true}).toReal ≤
      (μ.toOuterMeasure {H | (!(decide (a.1 ∈ H))) = true}).toReal *
        (μ.toOuterMeasure {H | ∀ b ∈ S, b ≠ a → (!(decide (b.1 ∈ H))) = true}).toReal
    rw [hS_f, ha_f, hrest]
    exact hside false hb₁ hb₂ S a ha

/-- **Algorithm 3 (`Set-Sample`) produces two-sided negatively correlated edge indicators** across
`E' ∪ E_rem` whenever `Disjoint E' E_rem` and `n_est ≤ |E_rem|`. -/
theorem setSamplePMF_negativelyCorrelated [DecidableEq α] {E' E_rem : Finset α}
    (hdisj : Disjoint E' E_rem) {n_est : ℕ} (hn : n_est ≤ E_rem.card) (p : I) :
    NegativelyCorrelated (setSamplePMF E' E_rem n_est p)
      (fun e : (E' ∪ E_rem : Finset α) ↦ fun H ↦ decide (e.1 ∈ H)) := by
  refine disjoint_union_negativelyCorrelated hdisj
    (fun H hH ↦ subset_of_mem_support_bernoulliSubsetPMF hH) ?_
    (bernoulliSubsetPMF_negativelyCorrelated E' p)
    (setSampleStreamPMF_negativelyCorrelated E_rem hn p)
  intro H hH
  rw [setSampleStreamPMF, PMF.mem_support_bind_iff] at hH
  rcases hH with ⟨x, _, hHx⟩
  exact ((mem_support_uniformSubsetPMF _).1 hHx).1

/-- Marginal inclusion probability for `setSamplePMF`:
* for `e ∈ E'`, `Pr[e ∈ H] = p`;
* for `e ∈ E_rem`, `Pr[e ∈ H] = (n_est / |E_rem|) · p`. -/
theorem setSamplePMF_prob_mem [DecidableEq α] {E' E_rem : Finset α} (hdisj : Disjoint E' E_rem)
    {n_est : ℕ} (hn : n_est ≤ E_rem.card) (p : I) {e : α} :
    (e ∈ E' → ((setSamplePMF E' E_rem n_est p).toOuterMeasure {H | e ∈ H}).toReal = (p : ℝ)) ∧
    (e ∈ E_rem → ((setSamplePMF E' E_rem n_est p).toOuterMeasure {H | e ∈ H}).toReal =
      ((n_est : ℝ) / (E_rem.card : ℝ)) * (p : ℝ)) := by
  classical
  have hsupp₂ : ∀ H₂ ∈ (setSampleStreamPMF E_rem n_est p).support, H₂ ⊆ E_rem := by
    intro H₂ hH₂
    rw [setSampleStreamPMF, PMF.mem_support_bind_iff] at hH₂
    rcases hH₂ with ⟨x, _, hHx⟩
    exact ((mem_support_uniformSubsetPMF _).1 hHx).1
  constructor
  · intro he
    have he_not₂ : e ∉ E_rem := Finset.disjoint_left.1 hdisj he
    rw [setSamplePMF, PMF.toOuterMeasure_bind_apply]
    have htsum : ∑' H₁ : Finset α, bernoulliSubsetPMF E' p H₁ *
        ((setSampleStreamPMF E_rem n_est p).map fun H₂ ↦ H₁ ∪ H₂).toOuterMeasure {H | e ∈ H} =
        (bernoulliSubsetPMF E' p).toOuterMeasure {H₁ | e ∈ H₁} := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun H₁ ↦ ?_
      rw [PMF.toOuterMeasure_map_apply]
      by_cases he₁ : e ∈ H₁
      · rw [Set.indicator_of_mem (show H₁ ∈ {H₁ : Finset α | e ∈ H₁} from he₁)]
        have hpre : (fun H₂ ↦ H₁ ∪ H₂) ⁻¹' {H | e ∈ H} = Set.univ := by
          ext H₂; simp [he₁]
        rw [hpre, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, mul_one]
      · rw [Set.indicator_of_notMem (show H₁ ∉ {H₁ : Finset α | e ∈ H₁} from he₁)]
        have h0 : (setSampleStreamPMF E_rem n_est p).toOuterMeasure
            ((fun H₂ ↦ H₁ ∪ H₂) ⁻¹' {H | e ∈ H}) = 0 := by
          rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          intro H₂ hH₂ hmem
          rcases Finset.mem_union.1 hmem with h1 | h2
          · exact he₁ h1
          · exact he_not₂ (hsupp₂ H₂ hH₂ h2)
        rw [h0, mul_zero]
    rw [htsum, bernoulliSubsetPMF_prob_mem E' p he]
  · intro he
    have he_not₁ : e ∉ E' := Finset.disjoint_right.1 hdisj he
    rw [setSamplePMF, PMF.toOuterMeasure_bind_apply]
    have htsum : ∑' H₁ : Finset α, bernoulliSubsetPMF E' p H₁ *
        ((setSampleStreamPMF E_rem n_est p).map fun H₂ ↦ H₁ ∪ H₂).toOuterMeasure {H | e ∈ H} =
        (setSampleStreamPMF E_rem n_est p).toOuterMeasure {H₂ | e ∈ H₂} := by
      have hfactor : ∀ H₁ : Finset α, bernoulliSubsetPMF E' p H₁ *
          ((setSampleStreamPMF E_rem n_est p).map fun H₂ ↦ H₁ ∪ H₂).toOuterMeasure
            {H | e ∈ H} =
          bernoulliSubsetPMF E' p H₁ *
            (setSampleStreamPMF E_rem n_est p).toOuterMeasure {H₂ | e ∈ H₂} := by
        intro H₁
        by_cases hH₁ : H₁ ∈ (bernoulliSubsetPMF E' p).support
        · have he₁ : e ∉ H₁ := fun h ↦ he_not₁ (subset_of_mem_support_bernoulliSubsetPMF hH₁ h)
          rw [PMF.toOuterMeasure_map_apply]
          congr 2
          ext H₂; simp [he₁]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hH₁, zero_mul, zero_mul]
      simp_rw [hfactor]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [htsum, setSampleStreamPMF_prob_mem E_rem hn p he]

end SetSample

end Papers.arxiv_2311_10924

end
