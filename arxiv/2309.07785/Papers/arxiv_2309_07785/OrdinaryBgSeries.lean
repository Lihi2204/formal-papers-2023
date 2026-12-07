module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritram Dhar, Avi Mukhopadhyay, "A
   bijective proof of an identity of Berkovich and Uncu", arXiv:2309.07785,
   https://arxiv.org/abs/2309.07785v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07785.BgRank
public import PaperLib.Combinatorics.Young.BoxGeneratingSeries

/-!
# Gaussian $q$-Binomial Box Series and Ordinary-Partition BG-Rank Generating Functions

This module formalizes the $q$-binomial box generating series, the $2$-core / $2$-quotient
bounded BG-rank decomposition for ordinary partitions, and the Berkovich--Uncu ordinary-partition
BG-rank generating identities (`arXiv:2309.07785v3`):

1. **Gaussian $q$-binomial coefficients and box generating series**:
   Proves the explicit quotient formula `qBinomZ_eq_qPochhammer_div` over fields avoiding roots of
   unity, the bounded box polynomial identity `rmk1_box_generating_poly`, the `Nat.Partition`
   formal power series identity `rmk1_partition_powerSeries`, and the complex analytic limit
   `rmk1_tendsto_qBinom` as $m \to \infty$.
2. **$2$-core / $2$-quotient bounded bijection at $t = 2$**:
   Constructs `ordinaryBgBoundedEquiv`, identifying Young diagrams with $\mu_0 \le 2 N + \nu$
   ($\nu \in \{0, 1\}$) and $\mathrm{BG}(\mu) = k$ with pairs $(q_0, q_1)$ having
   $(q_0)_0' \le N + \nu - k$ and $(q_1)_0' \le N + k$, satisfying the exact size formula
   $|\mu| = (2 k^2 - k) + 2(|q_0| + |q_1|)$ (`card_ordinaryBgBoundedEquiv`), together with the
   support range lemma `isEmpty_ordinaryBg_of_outside_Icc`.
3. **Berkovich--Uncu ordinary-partition generating series and sum rule**:
   Defines `ordinaryBgPowerSeries` ($\tilde{B}_M(k, X) \in R\llbracket X \rrbracket$), proves the
   formal identity `ordinaryBgPowerSeries_two_mul_add`, the complex analytic identities
   `hasSum_ordinaryBg_two_mul_add`, `tsum_ordinaryBg_two_mul_add`,
   `tsum_ordinaryBg_two_mul_add_eq_div`, and their graded `Nat.Partition` counterparts, and
   derives the sum-over-$k$ identities `sum_ordinaryBgPowerSeries_eq_invQPochSeries` in
   $R\llbracket X \rrbracket$ and `sum_inv_qPochhammer_sq_eq_inv_qPochhammer` over $\mathbb{C}$.

## Main declarations

- `Papers.arxiv_2309_07785.qBinomZ_eq_qPochhammer_div`,
  `Papers.arxiv_2309_07785.rmk1_box_generating_poly`,
  `Papers.arxiv_2309_07785.rmk1_partition_powerSeries`,
  `Papers.arxiv_2309_07785.rmk1_tendsto_qBinom`: Gaussian $q$-binomial quotient, box
  polynomial/power-series generating functions, and $m \to \infty$ limit.
- `Papers.arxiv_2309_07785.ordinaryBgBoundedEquiv`,
  `Papers.arxiv_2309_07785.card_ordinaryBgBoundedEquiv`,
  `Papers.arxiv_2309_07785.isEmpty_ordinaryBg_of_outside_Icc`,
  `Papers.arxiv_2309_07785.bgRank_mem_Icc_of_rowLen_zero_le`: bounded $2$-core / $2$-quotient
  bijection and BG-rank support bounds.
- `Papers.arxiv_2309_07785.ordinaryBgPowerSeries`,
  `Papers.arxiv_2309_07785.ordinaryBgPowerSeries_two_mul_add`,
  `Papers.arxiv_2309_07785.hasSum_ordinaryBg_two_mul_add`,
  `Papers.arxiv_2309_07785.tsum_ordinaryBg_two_mul_add`,
  `Papers.arxiv_2309_07785.tsum_ordinaryBg_two_mul_add_eq_div`,
  `Papers.arxiv_2309_07785.hasSum_partitionBg_two_mul_add`,
  `Papers.arxiv_2309_07785.tsum_partitionBg_two_mul_add`,
  `Papers.arxiv_2309_07785.sum_ordinaryBgPowerSeries_eq_invQPochSeries`,
  `Papers.arxiv_2309_07785.sum_inv_qPochhammer_sq_eq_inv_qPochhammer`: formal and complex
  analytic ordinary-partition BG-rank generating series and total-sum identity.

## Source correspondence

Source file: `BerkovichUncu_Bijective.tex` (`arXiv:2309.07785v3`)

- Section 1 (, lines 102–115) and Remark 1 (, lines 113–115):
  `qBinomZ_eq_qPochhammer_div`, `rmk1_box_generating_poly`, `rmk1_partition_powerSeries`,
  `rmk1_partition_powerSeries_qBinomZ`, `rmk1_tendsto_qBinom`.
- Section 5 (, lines 482–488), Equation (5.1), and Equation (5.3): `ordinaryBgBoundedEquiv`,
  `card_ordinaryBgBoundedEquiv`,
  `isEmpty_ordinaryBg_of_outside_Icc`, `ordinaryBgPowerSeries`,
  `ordinaryBgPowerSeries_two_mul_add`, `hasSum_ordinaryBg_two_mul_add`,
  `summable_ordinaryBg_two_mul_add`, `tsum_ordinaryBg_two_mul_add`,
  `tsum_ordinaryBg_two_mul_add_eq_div`, `hasSum_partitionBg_two_mul_add`,
  `summable_partitionBg_two_mul_add`, `tsum_partitionBg_two_mul_add`,
  `tsum_partitionBg_two_mul_add_eq_div`, `sum_ordinaryBgPowerSeries_eq_invQPochSeries`,
  `sum_X_pow_mul_invQPochSeries_eq_invQPochSeries`,
  `sum_inv_qPochhammer_sq_eq_inv_qPochhammer`.

## Formalization Notes

None in the scope of this module.
-/

namespace Papers.arxiv_2309_07785

@[expose] public section

open scoped BigOperators Finset PowerSeries
open PaperLib

/-! ### Section 1: Gaussian $q$-binomial quotient, box series, and $m \to \infty$ limit -/

/-- Explicit quotient formula for the integer-indexed Gaussian $q$-binomial coefficient over any
field `K` with `1 - q ^ (j + 1) ≠ 0` for all `j : ℕ`. -/
theorem qBinomZ_eq_qPochhammer_div {K : Type*} [Field K] {q : K}
    (hq : ∀ j : ℕ, 1 - q ^ (j + 1) ≠ 0) (m n : ℤ) :
    CylindricPartition.qBinomZ q m n =
      if 0 ≤ n ∧ n ≤ m then
        TauCeti.qPochhammer q q m.toNat /
          (TauCeti.qPochhammer q q n.toNat * TauCeti.qPochhammer q q (m - n).toNat)
      else 0 := by
  split_ifs with hmn
  · have hm : 0 ≤ m := hmn.1.trans hmn.2
    rw [CylindricPartition.qBinomZ_of_nonneg q hm hmn.1,
      QSeries.A2Bailey.qBinom_eq_qPochhammer_mul_invQPoch hq m.toNat n.toNat,
      show (m.toNat : ℤ) - (n.toNat : ℤ) = ((m - n).toNat : ℤ) by omega,
      QSeries.A2Bailey.invQPoch_natCast, QSeries.A2Bailey.invQPoch_natCast,
      div_eq_mul_inv, mul_inv, mul_assoc]
  · by_cases hn : n < 0
    · exact CylindricPartition.qBinomZ_of_neg_right q hn
    · exact CylindricPartition.qBinomZ_of_lt q (by omega)

/-- Box generating polynomial for Young diagrams with at most `n` rows and at most `m` columns
over an arbitrary commutative ring `R`. -/
theorem rmk1_box_generating_poly {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    ∑ μ : YoungDiagram.BoxDiagram n m, q ^ μ.1.card = QAnalogue.qBinom q (m + n) n :=
  YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom q n m

private def partitionBoxEquivYoungDiagram (k n m : ℕ) :
    {p : k.Partition // p.parts.card ≤ n ∧ p.largestPart ≤ m} ≃
      {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ (n : ℤ) ∧ (μ.rowLen 0 : ℤ) ≤ (m : ℤ) ∧
        μ.card = k} where
  toFun p :=
    ⟨YoungDiagram.ofPartition p.1,
      by rw [YoungDiagram.colLen_zero_ofPartition]; exact Int.ofNat_le.mpr p.2.1,
      by rw [← Nat.Partition.largestPart_eq_rowLen_zero]; exact Int.ofNat_le.mpr p.2.2,
      YoungDiagram.card_ofPartition p.1⟩
  invFun μ :=
    ⟨μ.1.toPartition μ.2.2.2,
      by
        have hcol : (YoungDiagram.ofPartition (μ.1.toPartition μ.2.2.2)).colLen 0 =
            μ.1.colLen 0 := by rw [YoungDiagram.ofPartition_toPartition]
        rw [← YoungDiagram.colLen_zero_ofPartition, hcol]
        exact Int.ofNat_le.mp μ.2.1,
      by
        rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.ofPartition_toPartition]
        exact Int.ofNat_le.mp μ.2.2.1⟩
  left_inv p := Subtype.ext YoungDiagram.toPartition_ofPartition
  right_inv μ := Subtype.ext (YoungDiagram.ofPartition_toPartition μ.2.2.2)

/-- Formal power series identity equating the generating function of partitions into at most `n`
parts each of size at most `m` with `QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (m + n) n`. -/
theorem rmk1_partition_powerSeries (R : Type*) [CommRing R] (n m : ℕ) :
    PowerSeries.mk (fun k ↦ (Nat.card {p : k.Partition //
      p.parts.card ≤ n ∧ p.largestPart ≤ m} : R)) =
      QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (m + n) n := by
  have hbox := PowerSeries.powerSeriesMk_colLen_le_and_rowLen_le_eq_qBinomZ R
    (d := 1) le_rfl (m : ℤ) (n : ℤ)
  rw [pow_one, CylindricPartition.qBinomZ_of_nonneg _ (by omega) (by omega),
    show ((m : ℤ) + (n : ℤ)).toNat = m + n by omega, Int.toNat_natCast] at hbox
  rw [← hbox]
  ext k
  simp only [PowerSeries.coeff_mk, one_dvd, ite_true, Nat.div_one]
  congr 1
  exact Nat.card_congr (partitionBoxEquivYoungDiagram k n m)

/-- Integer-indexed `CylindricPartition.qBinomZ` form of the bounded-partition formal power series
identity. -/
theorem rmk1_partition_powerSeries_qBinomZ (R : Type*) [CommRing R] (n m : ℕ) :
    PowerSeries.mk (fun k ↦ (Nat.card {p : k.Partition //
      p.parts.card ≤ n ∧ p.largestPart ≤ m} : R)) =
      CylindricPartition.qBinomZ (PowerSeries.X : R⟦X⟧) ((m : ℤ) + (n : ℤ)) (n : ℤ) := by
  rw [rmk1_partition_powerSeries,
    CylindricPartition.qBinomZ_of_nonneg _ (by omega) (by omega),
    show ((m : ℤ) + (n : ℤ)).toNat = m + n by omega, Int.toNat_natCast]

/-- Complex analytic limit of `QAnalogue.qBinom q (m + n) n` as `m → ∞` for `‖q‖ < 1`. -/
theorem rmk1_tendsto_qBinom {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ QAnalogue.qBinom q (m + n) n)
      Filter.atTop (nhds (1 / TauCeti.qPochhammer q q n)) := by
  rw [one_div]
  exact YoungDiagram.tendsto_qBinom_atTop_inv_qPochhammer hq n

/-! ### Section 2: $2$-core / $2$-quotient bounded bijection at $t = 2$ -/

private theorem nu_lt_two {ν : ℕ} (hν : ν = 0 ∨ ν = 1) : ν < 2 := by
  rcases hν with rfl | rfl <;> decide

private theorem ceil_sub_zero_div_two {ν : ℕ} (hν : ν = 0 ∨ ν = 1) :
    ⌈((ν : ℚ) - (((0 : Fin 2).1 : ℕ) : ℚ)) / ((2 : ℕ) : ℚ)⌉ = (ν : ℤ) := by
  rcases hν with rfl | rfl
  · norm_num
  · refine Int.ceil_eq_iff.mpr ?_
    norm_num

private theorem ceil_sub_one_div_two {ν : ℕ} (hν : ν = 0 ∨ ν = 1) :
    ⌈((ν : ℚ) - (((1 : Fin 2).1 : ℕ) : ℚ)) / ((2 : ℕ) : ℚ)⌉ = 0 := by
  rcases hν with rfl | rfl
  · refine Int.ceil_eq_iff.mpr ?_
    norm_num
  · norm_num

private theorem residueDiff_two_zero_eq_bgRank (μ : YoungDiagram) :
    μ.residueDiff 2 0 = bgRank μ :=
  (bgRank_eq_residueDiff μ).symm

private theorem residueDiff_two_one_eq_neg_bgRank (μ : YoungDiagram) :
    μ.residueDiff 2 1 = -bgRank μ := by
  have hsum := μ.sum_residueDiff_fin_eq_zero 2
  rw [Fin.sum_univ_two] at hsum
  have h0 : μ.residueDiff 2 0 = bgRank μ := residueDiff_two_zero_eq_bgRank μ
  change μ.residueDiff 2 0 + μ.residueDiff 2 1 = 0 at hsum
  linarith

private theorem twoZeroSumVec_sum (k : ℤ) :
    ∑ i : Fin 2, (if i = 0 then k else -k) = 0 := by
  rw [Fin.sum_univ_two]
  simp

private theorem residueDiff_twoCoreOfBg_zero (k : ℤ) :
    ((YoungDiagram.tCoreEquivZeroSumVec 2 (by decide)).symm
      ⟨fun i ↦ if i = 0 then k else -k, twoZeroSumVec_sum k⟩).1.residueDiff 2 (0 : Fin 2).1 =
      k := by
  rw [YoungDiagram.residueDiff_tCoreEquivZeroSumVec_symm]
  rfl

private theorem residueDiff_twoCoreOfBg_one (k : ℤ) :
    ((YoungDiagram.tCoreEquivZeroSumVec 2 (by decide)).symm
      ⟨fun i ↦ if i = 0 then k else -k, twoZeroSumVec_sum k⟩).1.residueDiff 2 (1 : Fin 2).1 =
      -k := by
  rw [YoungDiagram.residueDiff_tCoreEquivZeroSumVec_symm]
  rfl

private theorem twoCore_eq_twoCoreOfBg {μ : YoungDiagram} {k : ℤ} (hk : bgRank μ = k) :
    μ.tCore 2 (by decide) =
      (YoungDiagram.tCoreEquivZeroSumVec 2 (by decide)).symm
        ⟨fun i ↦ if i = 0 then k else -k, twoZeroSumVec_sum k⟩ := by
  apply (YoungDiagram.tCoreEquivZeroSumVec 2 (by decide)).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  funext i
  rw [YoungDiagram.tCoreEquivZeroSumVec_apply_coe, YoungDiagram.residueDiff_tCore]
  rcases i with ⟨_ | _ | i, hi⟩
  · change μ.residueDiff 2 0 = k
    rw [residueDiff_two_zero_eq_bgRank, hk]
  · change μ.residueDiff 2 1 = if (1 : Fin 2) = 0 then k else -k
    have hne : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right hne, residueDiff_two_one_eq_neg_bgRank, hk]
  · omega

/-- Exact cell count of the $2$-core of any Young diagram `μ` in terms of `bgRank μ`. -/
theorem card_tCore_two (μ : YoungDiagram) :
    (μ.tCore 2 (by decide)).1.card = (2 * (bgRank μ) ^ 2 - bgRank μ).toNat := by
  have h2 := YoungDiagram.two_mul_card_tCore_eq 2 (by decide) μ
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h2
  have h0 : μ.residueDiff 2 (0 : Fin 2).1 = bgRank μ := residueDiff_two_zero_eq_bgRank μ
  have h1 : μ.residueDiff 2 (1 : Fin 2).1 = -bgRank μ := residueDiff_two_one_eq_neg_bgRank μ
  rw [h0, h1] at h2
  have hcast : (((μ.tCore 2 (by decide)).1.card : ℕ) : ℤ) = 2 * (bgRank μ) ^ 2 - bgRank μ := by
    norm_num at h2
    linarith
  exact Int.ofNat_inj.mp (hcast.trans (Int.toNat_of_nonneg (nonneg_two_mul_sq_sub _)).symm)

/-- Explicit bijection between Young diagrams `μ` with `μ.rowLen 0 ≤ 2 * N + ν` (`ν ∈ {0, 1}`)
and `bgRank μ = k`, and pairs `(q0, q1)` of $2$-quotient Young diagrams satisfying
`(q0.colLen 0 : ℤ) ≤ N + ν - k` and `(q1.colLen 0 : ℤ) ≤ N + k`. -/
noncomputable def ordinaryBgBoundedEquiv {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) (k : ℤ) :
    {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k} ≃
      {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k} ×
        {q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ (N : ℤ) + k} where
  toFun μ :=
    (⟨μ.1.tQuotient 2 (by decide) 0, by
        have hq := (YoungDiagram.rowLen_zero_le_mul_add_iff_tQuotient_colLen 2 (by decide) μ.1 N
          (nu_lt_two hν)).mp μ.2.1
        have h0 := hq 0
        have hfv0 : (0 : Fin 2).1 = 0 := rfl
        rw [ceil_sub_zero_div_two hν, hfv0, residueDiff_two_zero_eq_bgRank, μ.2.2] at h0
        exact h0⟩,
     ⟨μ.1.tQuotient 2 (by decide) 1, by
        have hq := (YoungDiagram.rowLen_zero_le_mul_add_iff_tQuotient_colLen 2 (by decide) μ.1 N
          (nu_lt_two hν)).mp μ.2.1
        have h1 := hq 1
        have hfv1 : (1 : Fin 2).1 = 1 := rfl
        rw [ceil_sub_one_div_two hν, hfv1, residueDiff_two_one_eq_neg_bgRank, μ.2.2] at h1
        omega⟩)
  invFun q :=
    ⟨(YoungDiagram.tCoreQuotientEquiv 2 (by decide)).symm
      ((YoungDiagram.tCoreEquivZeroSumVec 2 (by decide)).symm
          ⟨fun i ↦ if i = 0 then k else -k, by rw [Fin.sum_univ_two]; simp⟩,
        fun i ↦ if i = 0 then q.1.1 else q.2.1),
      by
        set qvec : Fin 2 → YoungDiagram := fun i ↦ if i = 0 then q.1.1 else q.2.1
        set core := (YoungDiagram.tCoreEquivZeroSumVec 2 (by decide)).symm
          ⟨fun i ↦ if i = 0 then k else -k, by rw [Fin.sum_univ_two]; simp⟩
        set μ := (YoungDiagram.tCoreQuotientEquiv 2 (by decide)).symm (core, qvec)
        refine ⟨?_, ?_⟩
        · refine (YoungDiagram.rowLen_zero_le_mul_add_iff_tQuotient_colLen 2 (by decide) μ N
            (nu_lt_two hν)).mpr fun i ↦ ?_
          rw [YoungDiagram.tQuotient_tCoreQuotientEquiv_symm,
            YoungDiagram.residueDiff_tCoreQuotientEquiv_symm]
          rcases i with ⟨_ | _ | i, hi⟩
          · change ((qvec 0).colLen 0 : ℤ) ≤
              (N : ℤ) + ⌈((ν : ℚ) - (((0 : Fin 2).1 : ℕ) : ℚ)) / ((2 : ℕ) : ℚ)⌉ -
                core.1.residueDiff 2 (0 : Fin 2).1
            rw [ceil_sub_zero_div_two hν, residueDiff_twoCoreOfBg_zero]
            exact q.1.2
          · change ((qvec 1).colLen 0 : ℤ) ≤
              (N : ℤ) + ⌈((ν : ℚ) - (((1 : Fin 2).1 : ℕ) : ℚ)) / ((2 : ℕ) : ℚ)⌉ -
                core.1.residueDiff 2 (1 : Fin 2).1
            rw [ceil_sub_one_div_two hν, residueDiff_twoCoreOfBg_one]
            dsimp only [qvec]
            have hne : (1 : Fin 2) ≠ 0 := by decide
            rw [ite_eq_right hne]
            have h2 := q.2.2
            omega
          · omega
        · rw [bgRank_eq_residueDiff]
          change μ.residueDiff 2 (0 : Fin 2).1 = k
          rw [YoungDiagram.residueDiff_tCoreQuotientEquiv_symm, residueDiff_twoCoreOfBg_zero]⟩
  left_inv μ := by
    apply Subtype.ext
    dsimp only
    have hqeq : (fun i : Fin 2 ↦
        if i = 0 then μ.1.tQuotient 2 (by decide) 0
        else μ.1.tQuotient 2 (by decide) 1) = μ.1.tQuotient 2 (by decide) := by
      funext i
      rcases i with ⟨_ | _ | i, hi⟩
      · rfl
      · have hne : (1 : Fin 2) ≠ 0 := by decide
        change (if (1 : Fin 2) = 0 then _ else _) = _
        rw [ite_eq_right hne]
        rfl
      · omega
    rw [hqeq, ← twoCore_eq_twoCoreOfBg μ.2.2, ← YoungDiagram.tCoreQuotientEquiv_apply]
    exact (YoungDiagram.tCoreQuotientEquiv 2 (by decide)).symm_apply_apply μ.1
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [YoungDiagram.tQuotient_tCoreQuotientEquiv_symm]
      dsimp only
      exact ite_eq_left rfl
    · apply Subtype.ext
      dsimp only
      rw [YoungDiagram.tQuotient_tCoreQuotientEquiv_symm]
      dsimp only
      have hne : (1 : Fin 2) ≠ 0 := by decide
      exact ite_eq_right hne

/-- First quotient component under `ordinaryBgBoundedEquiv`. -/
@[simp, grind =]
theorem ordinaryBgBoundedEquiv_fst_val {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) (k : ℤ)
    (μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k}) :
    (ordinaryBgBoundedEquiv hν N k μ).1.1 = μ.1.tQuotient 2 (by decide) 0 :=
  rfl

/-- Second quotient component under `ordinaryBgBoundedEquiv`. -/
@[simp, grind =]
theorem ordinaryBgBoundedEquiv_snd_val {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) (k : ℤ)
    (μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k}) :
    (ordinaryBgBoundedEquiv hν N k μ).2.1 = μ.1.tQuotient 2 (by decide) 1 :=
  rfl

/-- Weight decomposition under `ordinaryBgBoundedEquiv`:
`μ.1.card = (2 * k ^ 2 - k).toNat + 2 * (q0.1.card + q1.1.card)`. -/
theorem card_ordinaryBgBoundedEquiv {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) (k : ℤ)
    (μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k}) :
    μ.1.card = (2 * k ^ 2 - k).toNat +
      2 * ((ordinaryBgBoundedEquiv hν N k μ).1.1.card +
        (ordinaryBgBoundedEquiv hν N k μ).2.1.card) := by
  have hcard := YoungDiagram.card_eq_card_tCore_add_mul_sum_tQuotient 2 (by decide) μ.1
  rw [Fin.sum_univ_two, card_tCore_two, μ.2.2,
    ← ordinaryBgBoundedEquiv_fst_val hν N k μ, ← ordinaryBgBoundedEquiv_snd_val hν N k μ] at hcard
  exact hcard

/-- Weight formula for the inverse of `ordinaryBgBoundedEquiv`. -/
theorem card_ordinaryBgBoundedEquiv_symm {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) (k : ℤ)
    (q : {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k} ×
      {q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ (N : ℤ) + k}) :
    ((ordinaryBgBoundedEquiv hν N k).symm q).1.card =
      (2 * k ^ 2 - k).toNat + 2 * (q.1.1.card + q.2.1.card) := by
  have h := card_ordinaryBgBoundedEquiv hν N k ((ordinaryBgBoundedEquiv hν N k).symm q)
  rwa [Equiv.apply_symm_apply] at h

/-- Support bound: no Young diagram with `μ.rowLen 0 ≤ 2 * N + ν` (`ν ∈ {0, 1}`) has BG-rank
outside the closed integer interval `[-N, N + ν]`. -/
theorem isEmpty_ordinaryBg_of_outside_Icc {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) {k : ℤ}
    (hk : k < -(N : ℤ) ∨ (N : ℤ) + (ν : ℤ) < k) :
    IsEmpty {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k} := by
  refine ⟨fun μ ↦ ?_⟩
  have hq := ordinaryBgBoundedEquiv hν N k μ
  have h0 : (0 : ℤ) ≤ (hq.1.1.colLen 0 : ℤ) := Int.natCast_nonneg _
  have h1 : (0 : ℤ) ≤ (hq.2.1.colLen 0 : ℤ) := Int.natCast_nonneg _
  have hb0 := hq.1.2
  have hb1 := hq.2.2
  omega

/-- Every Young diagram `μ` with `μ.rowLen 0 ≤ 2 * N + ν` (`ν ∈ {0, 1}`) has
`bgRank μ ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ))`. -/
theorem bgRank_mem_Icc_of_rowLen_zero_le {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ)
    {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 2 * N + ν) :
    bgRank μ ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)) := by
  rw [Finset.mem_Icc]
  by_contra hnot
  have hk : bgRank μ < -(N : ℤ) ∨ (N : ℤ) + (ν : ℤ) < bgRank μ := by omega
  exact (isEmpty_ordinaryBg_of_outside_Icc hν N hk).false ⟨μ, hμ, rfl⟩

/-- Partition form of the BG-rank support bound: if `p.largestPart ≤ 2 * N + ν` (`ν ∈ {0, 1}`),
then `partitionBgRank p ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ))`. -/
theorem partitionBgRank_mem_Icc_of_largestPart_le {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ)
    {n : ℕ} {p : n.Partition} (hp : p.largestPart ≤ 2 * N + ν) :
    partitionBgRank p ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)) := by
  rw [partitionBgRank_def]
  rw [Nat.Partition.largestPart_eq_rowLen_zero] at hp
  exact bgRank_mem_Icc_of_rowLen_zero_le hν N hp

/-! ### Section 3: Ordinary-partition BG-rank generating series and total-sum identity -/

/-- Formal power series in `R⟦X⟧` counting partitions into parts at most `M` with BG-rank `k`. -/
noncomputable def ordinaryBgPowerSeries (R : Type*) [CommRing R] (M : ℕ) (k : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (Nat.card {p : n.Partition // p.largestPart ≤ M ∧ partitionBgRank p = k} : R)

/-- Definitional formula for `ordinaryBgPowerSeries`. -/
theorem ordinaryBgPowerSeries_def (R : Type*) [CommRing R] (M : ℕ) (k : ℤ) :
    ordinaryBgPowerSeries R M k = PowerSeries.mk fun n ↦
      (Nat.card {p : n.Partition // p.largestPart ≤ M ∧ partitionBgRank p = k} : R) :=
  rfl

/-- Coefficient extraction for `ordinaryBgPowerSeries`. -/
@[simp, grind =]
theorem coeff_ordinaryBgPowerSeries (R : Type*) [CommRing R] (M : ℕ) (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (ordinaryBgPowerSeries R M k) =
      (Nat.card {p : n.Partition // p.largestPart ≤ M ∧ partitionBgRank p = k} : R) := by
  rw [ordinaryBgPowerSeries_def, PowerSeries.coeff_mk]

private def partitionBgEquivYoungDiagram (n M : ℕ) (k : ℤ) :
    {p : n.Partition // p.largestPart ≤ M ∧ partitionBgRank p = k} ≃
      {μ : YoungDiagram // μ.rowLen 0 ≤ M ∧ bgRank μ = k ∧ μ.card = n} where
  toFun p :=
    ⟨YoungDiagram.ofPartition p.1,
      by rw [← Nat.Partition.largestPart_eq_rowLen_zero]; exact p.2.1,
      by rw [← partitionBgRank_def]; exact p.2.2,
      YoungDiagram.card_ofPartition p.1⟩
  invFun μ :=
    ⟨μ.1.toPartition μ.2.2.2,
      by rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.ofPartition_toPartition]
         exact μ.2.1,
      by rw [partitionBgRank_def, YoungDiagram.ofPartition_toPartition]; exact μ.2.2.1⟩
  left_inv p := Subtype.ext YoungDiagram.toPartition_ofPartition
  right_inv μ := Subtype.ext (YoungDiagram.ofPartition_toPartition μ.2.2.2)

/-- Fiber characterization of `ordinaryBgPowerSeries` in terms of bounded Young diagrams. -/
theorem ordinaryBgPowerSeries_eq_youngDiagram (R : Type*) [CommRing R] (M : ℕ) (k : ℤ) :
    ordinaryBgPowerSeries R M k = PowerSeries.mk fun n ↦
      (Nat.card {μ : YoungDiagram // μ.rowLen 0 ≤ M ∧ bgRank μ = k ∧ μ.card = n} : R) := by
  ext n
  rw [coeff_ordinaryBgPowerSeries, PowerSeries.coeff_mk]
  congr 1
  exact Nat.card_congr (partitionBgEquivYoungDiagram n M k)

/-- Vanishing of `ordinaryBgPowerSeries R (2 * N + ν) k` when `k ∉ [-N, N + ν]`. -/
theorem ordinaryBgPowerSeries_eq_zero_of_outside_Icc (R : Type*) [CommRing R]
    {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) {k : ℤ}
    (hk : k < -(N : ℤ) ∨ (N : ℤ) + (ν : ℤ) < k) :
    ordinaryBgPowerSeries R (2 * N + ν) k = 0 := by
  rw [ordinaryBgPowerSeries_eq_youngDiagram]
  ext n
  rw [PowerSeries.coeff_mk, map_zero]
  have hempty : IsEmpty {μ : YoungDiagram //
      μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k ∧ μ.card = n} :=
    ⟨fun μ ↦ (isEmpty_ordinaryBg_of_outside_Icc hν N hk).false ⟨μ.1, μ.2.1, μ.2.2.1⟩⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero]

private theorem finite_youngDiagram_card (n : ℕ) : Finite {μ : YoungDiagram // μ.card = n} :=
  Finite.of_equiv n.Partition YoungDiagram.equivPartition.symm

private theorem finite_colLen_le_and_card (B : ℤ) (n : ℕ) :
    Finite {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B ∧ μ.card = n} :=
  have := finite_youngDiagram_card n
  Finite.of_injective
    (fun μ : {μ : YoungDiagram // (μ.colLen 0 : ℤ) ≤ B ∧ μ.card = n} ↦
      (⟨μ.1, μ.2.2⟩ : {μ : YoungDiagram // μ.card = n}))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {μ : YoungDiagram // μ.card = n} ↦ x.1) h)

private theorem coeff_mul_invQPochSeries_two (R : Type*) [CommRing R] (B₁ B₂ : ℤ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.invQPochSeries R 2 (by decide) B₁ *
      PowerSeries.invQPochSeries R 2 (by decide) B₂) =
      if 2 ∣ m then
        ∑ p ∈ Finset.antidiagonal (m / 2),
          (Nat.card {q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ B₁ ∧ q1.card = p.1} : R) *
            (Nat.card {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ B₂ ∧ q0.card = p.2} : R)
      else 0 := by
  have hc₁ : ∀ k, PowerSeries.coeff k (PowerSeries.invQPochSeries R 2 (by decide) B₁) =
      if 2 ∣ k then
        (Nat.card {q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ B₁ ∧ q1.card = k / 2} : R)
      else 0 := fun k ↦ by
    rw [← PowerSeries.powerSeriesMk_colLen_le_eq_invQPochSeries R (by decide) B₁,
      PowerSeries.coeff_mk]
  have hc₂ : ∀ k, PowerSeries.coeff k (PowerSeries.invQPochSeries R 2 (by decide) B₂) =
      if 2 ∣ k then
        (Nat.card {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ B₂ ∧ q0.card = k / 2} : R)
      else 0 := fun k ↦ by
    rw [← PowerSeries.powerSeriesMk_colLen_le_eq_invQPochSeries R (by decide) B₂,
      PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_mul]
  simp_rw [hc₁, hc₂]
  split_ifs with hm
  · obtain ⟨s, hs⟩ := hm
    have hs_div : m / 2 = s := by omega
    rw [hs_div]
    let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 * p.1, 2 * p.2)
    have hsub : (Finset.antidiagonal s).image f ⊆ Finset.antidiagonal m := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_antidiagonal] at hp ⊢
      dsimp only [f]
      omega
    have hzero : ∀ x ∈ Finset.antidiagonal m, x ∉ (Finset.antidiagonal s).image f →
        (if 2 ∣ x.1 then
            (Nat.card {q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ B₁ ∧ q1.card = x.1 / 2} : R)
          else 0) *
          (if 2 ∣ x.2 then
            (Nat.card {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ B₂ ∧ q0.card = x.2 / 2} : R)
          else 0) = 0 := by
      intro x hx hnot
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : 2 ∣ x.1
      · by_cases hx2 : 2 ∣ x.2
        · exfalso
          apply hnot
          refine Finset.mem_image.mpr ⟨(x.1 / 2, x.2 / 2), ?_, ?_⟩
          · rw [Finset.mem_antidiagonal]; omega
          · ext <;> dsimp only [f] <;> omega
        · rw [ite_eq_right hx2, mul_zero]
      · rw [ite_eq_right hx1, zero_mul]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [f]
      rw [ite_eq_left (dvd_mul_right 2 p.1), ite_eq_left (dvd_mul_right 2 p.2),
        Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    · intro p₁ _ p₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only [f] at h1 h2
      ext <;> omega
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : 2 ∣ x.1
    · have hx2 : ¬ 2 ∣ x.2 := fun h2 ↦ hm (hx ▸ dvd_add hx1 h2)
      rw [ite_eq_right hx2, mul_zero]
    · rw [ite_eq_right hx1, zero_mul]

private def prodCardFiberEquivSigma (B₁ B₂ : ℤ) (s : ℕ) :
    {q : {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ B₂} ×
        {q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ B₁} //
        q.1.1.card + q.2.1.card = s} ≃
      Σ p : Finset.antidiagonal s,
        {q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ B₁ ∧ q1.card = p.1.1} ×
          {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ B₂ ∧ q0.card = p.1.2} where
  toFun q :=
    ⟨⟨(q.1.2.1.card, q.1.1.1.card), Finset.mem_antidiagonal.mpr (by omega)⟩,
      ⟨q.1.2.1, q.1.2.2, rfl⟩, ⟨q.1.1.1, q.1.1.2, rfl⟩⟩
  invFun x :=
    ⟨(⟨x.2.2.1, x.2.2.2.1⟩, ⟨x.2.1.1, x.2.1.2.1⟩), by
      have hp := Finset.mem_antidiagonal.mp x.1.2
      dsimp only
      rw [x.2.1.2.2, x.2.2.2.2]
      omega⟩
  left_inv q := by apply Subtype.ext; ext <;> rfl
  right_inv := fun ⟨⟨⟨a, b⟩, hp⟩, ⟨⟨q1, hq1_le, hq1_c⟩, ⟨q0, hq0_le, hq0_c⟩⟩⟩ ↦ by
    dsimp only at hq1_c hq0_c
    subst hq1_c hq0_c
    rfl

/-- Formal power series identity for ordinary partitions into parts at most `2 * N + ν` with
fixed BG-rank `k`:
$\tilde{B}_{2N+\nu}(k, X) = X^{2k^2 - k} (X^2; X^2)_{N+k}^{-1} (X^2; X^2)_{N+\nu-k}^{-1}$. -/
theorem ordinaryBgPowerSeries_two_mul_add (R : Type*) [CommRing R] {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (N : ℕ) (k : ℤ) :
    ordinaryBgPowerSeries R (2 * N + ν) k =
      (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - k).toNat *
        PowerSeries.invQPochSeries R 2 (by decide) ((N : ℤ) + k) *
        PowerSeries.invQPochSeries R 2 (by decide) ((N : ℤ) + (ν : ℤ) - k) := by
  rw [mul_assoc, ordinaryBgPowerSeries_eq_youngDiagram]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
    coeff_mul_invQPochSeries_two]
  by_cases hnt : (2 * k ^ 2 - k).toNat ≤ n ∧ 2 ∣ n - (2 * k ^ 2 - k).toNat
  · rw [ite_eq_left hnt.1, ite_eq_left hnt.2]
    let s := (n - (2 * k ^ 2 - k).toNat) / 2
    have hs : 2 * s = n - (2 * k ^ 2 - k).toNat := Nat.mul_div_cancel' hnt.2
    let eCard :
        {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k ∧ μ.card = n} ≃
          {q : {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k} ×
              {q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ (N : ℤ) + k} //
              q.1.1.card + q.2.1.card = s} :=
      { toFun := fun μ ↦ ⟨ordinaryBgBoundedEquiv hν N k ⟨μ.1, μ.2.1, μ.2.2.1⟩, by
          have hc := card_ordinaryBgBoundedEquiv hν N k ⟨μ.1, μ.2.1, μ.2.2.1⟩
          have hμn : μ.1.card = n := μ.2.2.2
          have hsub : 2 * ((ordinaryBgBoundedEquiv hν N k ⟨μ.1, μ.2.1, μ.2.2.1⟩).1.1.card +
              (ordinaryBgBoundedEquiv hν N k ⟨μ.1, μ.2.1, μ.2.2.1⟩).2.1.card) = 2 * s := by
            dsimp only at hc
            omega
          omega⟩
        invFun := fun q ↦
          ⟨((ordinaryBgBoundedEquiv hν N k).symm q.1).1,
            ((ordinaryBgBoundedEquiv hν N k).symm q.1).2.1,
            ((ordinaryBgBoundedEquiv hν N k).symm q.1).2.2, by
            have hc := card_ordinaryBgBoundedEquiv_symm hν N k q.1
            have hqs : q.1.1.1.card + q.1.2.1.card = s := q.2
            have hle : (2 * k ^ 2 - k).toNat ≤ n := hnt.1
            rw [hc, hqs, hs]
            exact Nat.add_sub_cancel' hle⟩
        left_inv := fun μ ↦ Subtype.ext <| congrArg
          (fun x : {y : YoungDiagram // y.rowLen 0 ≤ 2 * N + ν ∧ bgRank y = k} ↦ x.1)
          ((ordinaryBgBoundedEquiv hν N k).left_inv ⟨μ.1, μ.2.1, μ.2.2.1⟩)
        right_inv := fun q ↦ Subtype.ext <| (ordinaryBgBoundedEquiv hν N k).right_inv q.1 }
    have hfin (p : Finset.antidiagonal s) :
        Finite ({q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ (N : ℤ) + k ∧ q1.card = p.1.1} ×
          {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧
            q0.card = p.1.2}) :=
      have := finite_colLen_le_and_card ((N : ℤ) + k) p.1.1
      have := finite_colLen_le_and_card ((N : ℤ) + (ν : ℤ) - k) p.1.2
      inferInstance
    rw [Nat.card_congr (eCard.trans (prodCardFiberEquivSigma ((N : ℤ) + k)
        ((N : ℤ) + (ν : ℤ) - k) s)),
      Nat.card_sigma, Nat.cast_sum,
      Finset.sum_coe_sort (Finset.antidiagonal s) (fun p ↦
        (Nat.card ({q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ (N : ℤ) + k ∧ q1.card = p.1} ×
          {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧
            q0.card = p.2}) : R))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.card_prod, Nat.cast_mul]
  · have hempty : IsEmpty {μ : YoungDiagram //
        μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k ∧ μ.card = n} := by
      refine ⟨fun μ ↦ ?_⟩
      have hc := card_ordinaryBgBoundedEquiv hν N k ⟨μ.1, μ.2.1, μ.2.2.1⟩
      dsimp only at hc
      have hμn : μ.1.card = n := μ.2.2.2
      have hle : (2 * k ^ 2 - k).toNat ≤ n := by rw [← hμn, hc]; exact Nat.le_add_right _ _
      have hdvd : 2 ∣ n - (2 * k ^ 2 - k).toNat :=
        ⟨(ordinaryBgBoundedEquiv hν N k ⟨μ.1, μ.2.1, μ.2.2.1⟩).1.1.card +
          (ordinaryBgBoundedEquiv hν N k ⟨μ.1, μ.2.1, μ.2.2.1⟩).2.1.card, by
          have hsub : n - (2 * k ^ 2 - k).toNat = 2 *
              ((ordinaryBgBoundedEquiv hν N k ⟨μ.1, μ.2.1, μ.2.2.1⟩).1.1.card +
                (ordinaryBgBoundedEquiv hν N k ⟨μ.1, μ.2.1, μ.2.2.1⟩).2.1.card) := by omega
          exact hsub⟩
      exact hnt ⟨hle, hdvd⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hnt
    · rfl
    · rfl

private theorem norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

/-- Complex analytic `HasSum` identity for ordinary partitions into parts at most `2 * N + ν`
with BG-rank `k` (`‖q‖ < 1`). -/
theorem hasSum_ordinaryBg_two_mul_add {q : ℂ} (hq : ‖q‖ < 1) {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (N : ℕ) (k : ℤ) :
    HasSum (fun μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k} ↦ q ^ μ.1.card)
      (q ^ (2 * k ^ 2 - k).toNat *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + k) *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + (ν : ℤ) - k)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hnorm0 : Summable fun q0 : {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k} ↦
      ‖(q ^ 2) ^ q0.1.card‖ :=
    YoungDiagram.summable_norm_pow_card_colLen_le hq2 _
  have hnorm1 : Summable fun q1 : {q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ (N : ℤ) + k} ↦
      ‖(q ^ 2) ^ q1.1.card‖ :=
    YoungDiagram.summable_norm_pow_card_colLen_le hq2 _
  have hsum0 : HasSum
      (fun q0 : {q0 : YoungDiagram // (q0.colLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k} ↦
        (q ^ 2) ^ q0.1.card)
      (QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + (ν : ℤ) - k)) := by
    rw [← YoungDiagram.tsum_pow_card_colLen_le hq2]
    exact (YoungDiagram.summable_pow_card_colLen_le hq2 _).hasSum
  have hsum1 : HasSum
      (fun q1 : {q1 : YoungDiagram // (q1.colLen 0 : ℤ) ≤ (N : ℤ) + k} ↦
        (q ^ 2) ^ q1.1.card)
      (QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + k)) := by
    rw [← YoungDiagram.tsum_pow_card_colLen_le hq2]
    exact (YoungDiagram.summable_pow_card_colLen_le hq2 _).hasSum
  have hprod := (hsum0.mul hsum1 (summable_mul_of_summable_norm hnorm0 hnorm1)).mul_left
    (q ^ (2 * k ^ 2 - k).toNat)
  have heqv : HasSum
      (fun μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k} ↦ q ^ μ.1.card)
      (q ^ (2 * k ^ 2 - k).toNat *
        (QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + (ν : ℤ) - k) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + k))) := by
    refine ((Equiv.hasSum_iff (ordinaryBgBoundedEquiv hν N k)).mpr hprod).congr_fun fun μ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [card_ordinaryBgBoundedEquiv hν N k μ, pow_add, pow_mul, pow_add]
  have hlim : q ^ (2 * k ^ 2 - k).toNat *
      (QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + (ν : ℤ) - k) *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + k)) =
      q ^ (2 * k ^ 2 - k).toNat *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + k) *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + (ν : ℤ) - k) := by
    ring
  rwa [hlim] at heqv

/-- Summability of `q ^ μ.1.card` over Young diagrams with `μ.rowLen 0 ≤ 2 * N + ν` and
`bgRank μ = k` for `‖q‖ < 1`. -/
theorem summable_ordinaryBg_two_mul_add {q : ℂ} (hq : ‖q‖ < 1) {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (N : ℕ) (k : ℤ) :
    Summable (fun μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k} ↦
      q ^ μ.1.card) :=
  (hasSum_ordinaryBg_two_mul_add hq hν N k).summable

/-- Complex analytic `tsum` identity for ordinary partitions into parts at most `2 * N + ν` with
BG-rank `k` (`‖q‖ < 1`). -/
theorem tsum_ordinaryBg_two_mul_add {q : ℂ} (hq : ‖q‖ < 1) {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (N : ℕ) (k : ℤ) :
    (∑' μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k}, q ^ μ.1.card) =
      q ^ (2 * k ^ 2 - k).toNat *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + k) *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + (ν : ℤ) - k) :=
  (hasSum_ordinaryBg_two_mul_add hq hν N k).tsum_eq

/-- Explicit $q$-Pochhammer quotient formula for the `tsum` over ordinary partitions with
`μ.rowLen 0 ≤ 2 * N + ν` and `bgRank μ = k` when `-N ≤ k ≤ N + ν`. -/
theorem tsum_ordinaryBg_two_mul_add_eq_div {q : ℂ} (hq : ‖q‖ < 1) {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (N : ℕ) {k : ℤ} (hk_lo : -(N : ℤ) ≤ k) (hk_hi : k ≤ (N : ℤ) + (ν : ℤ)) :
    (∑' μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k}, q ^ μ.1.card) =
      q ^ (2 * k ^ 2 - k).toNat /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + k).toNat *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + (ν : ℤ) - k).toNat) := by
  rw [tsum_ordinaryBg_two_mul_add hq hν N k,
    QSeries.A2Bailey.invQPoch_of_nonneg (q ^ 2) (by omega),
    QSeries.A2Bailey.invQPoch_of_nonneg (q ^ 2) (by omega),
    div_eq_mul_inv, mul_inv, mul_assoc]

private def fiberCardEquivPartitionBg (M : ℕ) (k : ℤ) (n : ℕ) :
    ((fun μ : {μ : YoungDiagram // μ.rowLen 0 ≤ M ∧ bgRank μ = k} ↦ μ.1.card) ⁻¹' {n}) ≃
      {p : n.Partition // p.largestPart ≤ M ∧ partitionBgRank p = k} :=
  { toFun := fun μ ↦ (partitionBgEquivYoungDiagram n M k).symm
      ⟨μ.1.1, μ.1.2.1, μ.1.2.2, Set.mem_singleton_iff.mp μ.2⟩
    invFun := fun p ↦
      let μ := partitionBgEquivYoungDiagram n M k p
      ⟨⟨μ.1, μ.2.1, μ.2.2.1⟩, Set.mem_singleton_iff.mpr μ.2.2.2⟩
    left_inv := fun μ ↦ by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun x : {y : YoungDiagram // y.rowLen 0 ≤ M ∧ bgRank y = k ∧ y.card = n} ↦
          x.1)
        ((partitionBgEquivYoungDiagram n M k).right_inv
          ⟨μ.1.1, μ.1.2.1, μ.1.2.2, Set.mem_singleton_iff.mp μ.2⟩)
    right_inv := fun p ↦ (partitionBgEquivYoungDiagram n M k).left_inv p }

/-- Graded `ℕ`-indexed `HasSum` identity for `Nat.Partition` coefficients of the ordinary BG-rank
generating series (`‖q‖ < 1`). -/
theorem hasSum_partitionBg_two_mul_add {q : ℂ} (hq : ‖q‖ < 1) {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (N : ℕ) (k : ℤ) :
    HasSum
      (fun n : ℕ ↦ (Nat.card {p : n.Partition //
        p.largestPart ≤ 2 * N + ν ∧ partitionBgRank p = k} : ℂ) * q ^ n)
      (q ^ (2 * k ^ 2 - k).toNat *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + k) *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + (ν : ℤ) - k)) := by
  have hfib := (hasSum_ordinaryBg_two_mul_add hq hν N k).tsum_fiberwise (fun μ ↦ μ.1.card)
  refine hfib.congr_fun fun n ↦ ?_
  have hcongr : (∑' μ : (fun μ : {μ : YoungDiagram //
        μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k} ↦ μ.1.card) ⁻¹' {n}, q ^ μ.1.1.card) =
      ∑' _ : (fun μ : {μ : YoungDiagram //
        μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k} ↦ μ.1.card) ⁻¹' {n}, q ^ n :=
    tsum_congr fun μ ↦ by
      have hμ : μ.1.1.card = n := Set.mem_singleton_iff.mp μ.2
      rw [hμ]
  rw [hcongr, tsum_const, nsmul_eq_mul,
    Nat.card_congr (fiberCardEquivPartitionBg (2 * N + ν) k n)]

/-- Summability of the graded `Nat.Partition` BG-rank generating series for `‖q‖ < 1`. -/
theorem summable_partitionBg_two_mul_add {q : ℂ} (hq : ‖q‖ < 1) {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (N : ℕ) (k : ℤ) :
    Summable (fun n : ℕ ↦ (Nat.card {p : n.Partition //
      p.largestPart ≤ 2 * N + ν ∧ partitionBgRank p = k} : ℂ) * q ^ n) :=
  (hasSum_partitionBg_two_mul_add hq hν N k).summable

/-- Graded `ℕ`-indexed `tsum` identity for `Nat.Partition` coefficients of the ordinary BG-rank
generating series (`‖q‖ < 1`). -/
theorem tsum_partitionBg_two_mul_add {q : ℂ} (hq : ‖q‖ < 1) {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (N : ℕ) (k : ℤ) :
    (∑' n : ℕ, (Nat.card {p : n.Partition //
        p.largestPart ≤ 2 * N + ν ∧ partitionBgRank p = k} : ℂ) * q ^ n) =
      q ^ (2 * k ^ 2 - k).toNat *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + k) *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((N : ℤ) + (ν : ℤ) - k) :=
  (hasSum_partitionBg_two_mul_add hq hν N k).tsum_eq

/-- Explicit $q$-Pochhammer quotient formula for the graded `Nat.Partition` BG-rank generating
series when `-N ≤ k ≤ N + ν`. -/
theorem tsum_partitionBg_two_mul_add_eq_div {q : ℂ} (hq : ‖q‖ < 1) {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (N : ℕ) {k : ℤ} (hk_lo : -(N : ℤ) ≤ k) (hk_hi : k ≤ (N : ℤ) + (ν : ℤ)) :
    (∑' n : ℕ, (Nat.card {p : n.Partition //
        p.largestPart ≤ 2 * N + ν ∧ partitionBgRank p = k} : ℂ) * q ^ n) =
      q ^ (2 * k ^ 2 - k).toNat /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + k).toNat *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + (ν : ℤ) - k).toNat) := by
  rw [tsum_partitionBg_two_mul_add hq hν N k,
    QSeries.A2Bailey.invQPoch_of_nonneg (q ^ 2) (by omega),
    QSeries.A2Bailey.invQPoch_of_nonneg (q ^ 2) (by omega),
    div_eq_mul_inv, mul_inv, mul_assoc]

private def rowLenLeEquivSigmaBg {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν} ≃
      Σ k : Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
        {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k.1} where
  toFun μ := ⟨⟨bgRank μ.1, bgRank_mem_Icc_of_rowLen_zero_le hν N μ.2⟩, ⟨μ.1, μ.2, rfl⟩⟩
  invFun x := ⟨x.2.1, x.2.2.1⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨k, hk⟩, ⟨μ, hμ, hbg⟩⟩ ↦ by
    dsimp only at hbg
    subst hbg
    rfl

private def rowLenLeCardEquivSigmaBg {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) :
    {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ ((2 * N + ν : ℕ) : ℤ) ∧ μ.card = n} ≃
      Σ k : Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
        {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k.1 ∧ μ.card = n} where
  toFun μ :=
    ⟨⟨bgRank μ.1, bgRank_mem_Icc_of_rowLen_zero_le hν N (Int.ofNat_le.mp μ.2.1)⟩,
      ⟨μ.1, Int.ofNat_le.mp μ.2.1, rfl, μ.2.2⟩⟩
  invFun x := ⟨x.2.1, Int.ofNat_le.mpr x.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨k, hk⟩, ⟨μ, hμ, hbg, hc⟩⟩ ↦ by
    dsimp only at hbg
    subst hbg
    rfl

/-- Formal power series total-sum identity over BG-ranks $k \in [-N, N + \nu]$:
$\sum_{k=-N}^{N+\nu} \tilde{B}_{2N+\nu}(k, X) = (X; X)_{2N+\nu}^{-1}$. -/
theorem sum_ordinaryBgPowerSeries_eq_invQPochSeries (R : Type*) [CommRing R] {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
      ordinaryBgPowerSeries R (2 * N + ν) k =
    PowerSeries.invQPochSeries R 1 le_rfl ((2 * N + ν : ℕ) : ℤ) := by
  rw [← PowerSeries.powerSeriesMk_rowLen_le_one_eq_invQPochSeries R ((2 * N + ν : ℕ) : ℤ)]
  ext n
  rw [map_sum, PowerSeries.coeff_mk]
  have hterm : ∀ k : ℤ,
      PowerSeries.coeff n (ordinaryBgPowerSeries R (2 * N + ν) k) =
        (Nat.card {μ : YoungDiagram //
          μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k ∧ μ.card = n} : R) := fun k ↦ by
    rw [ordinaryBgPowerSeries_eq_youngDiagram, PowerSeries.coeff_mk]
  simp_rw [hterm]
  rw [← Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)))]
  have hfin (k : Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ))) :
      Finite {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k.1 ∧ μ.card = n} :=
    have := finite_youngDiagram_card n
    Finite.of_injective (fun μ ↦ (⟨μ.1, μ.2.2.2⟩ : {μ : YoungDiagram // μ.card = n}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : {μ : YoungDiagram // μ.card = n} ↦ x.1) h)
  rw [← Nat.cast_sum, ← Nat.card_sigma,
    ← Nat.card_congr (rowLenLeCardEquivSigmaBg hν N n)]

/-- Formal power series identity obtained by combining the $2$-core / $2$-quotient decomposition
with the total BG-rank partition sum in `R⟦X⟧`. -/
theorem sum_X_pow_mul_invQPochSeries_eq_invQPochSeries (R : Type*) [CommRing R] {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
      (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - k).toNat *
        PowerSeries.invQPochSeries R 2 (by decide) ((N : ℤ) + k) *
        PowerSeries.invQPochSeries R 2 (by decide) ((N : ℤ) + (ν : ℤ) - k) =
    PowerSeries.invQPochSeries R 1 le_rfl ((2 * N + ν : ℕ) : ℤ) := by
  rw [← sum_ordinaryBgPowerSeries_eq_invQPochSeries R hν N]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (ordinaryBgPowerSeries_two_mul_add R hν N k).symm

/-- Complex analytic identity summing the Berkovich--Uncu generating terms over all
$k \in [-N, N + \nu]$:
$\sum_{k=-N}^{N+\nu} \frac{q^{2k^2 - k}}{(q^2; q^2)_{N+k} (q^2; q^2)_{N+\nu-k}}
  = \frac{1}{(q; q)_{2N+\nu}}$
for `q : ℂ` with `‖q‖ < 1`. -/
theorem sum_inv_qPochhammer_sq_eq_inv_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
      q ^ (2 * k ^ 2 - k).toNat /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + k).toNat *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + (ν : ℤ) - k).toNat) =
    1 / TauCeti.qPochhammer q q (2 * N + ν) := by
  let eInt : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν} ≃
      {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ ((2 * N + ν : ℕ) : ℤ)} :=
    ⟨fun μ ↦ ⟨μ.1, Int.ofNat_le.mpr μ.2⟩, fun μ ↦ ⟨μ.1, Int.ofNat_le.mp μ.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_all :
      Summable (fun μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν} ↦ q ^ μ.1.card) :=
    (eInt.summable_iff.mpr
      (YoungDiagram.summable_pow_card_rowLen_le hq ((2 * N + ν : ℕ) : ℤ))).congr fun _ ↦ rfl
  have htsum_all : (∑' μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν}, q ^ μ.1.card) =
      1 / TauCeti.qPochhammer q q (2 * N + ν) := by
    have heq := eInt.tsum_eq (fun μ : {μ : YoungDiagram //
        (μ.rowLen 0 : ℤ) ≤ ((2 * N + ν : ℕ) : ℤ)} ↦ q ^ μ.1.card)
    change (∑' μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν}, q ^ μ.1.card) =
      ∑' μ : {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ ((2 * N + ν : ℕ) : ℤ)}, q ^ μ.1.card at heq
    rw [heq, YoungDiagram.tsum_pow_card_rowLen_le hq, QSeries.A2Bailey.invQPoch_natCast, one_div]
  have hsum_sig : Summable (fun x : Σ k : Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
      {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k.1} ↦ q ^ x.2.1.card) :=
    ((rowLenLeEquivSigmaBg hν N).symm.summable_iff.mpr hsum_all).congr fun _ ↦ rfl
  have htsum_sig : (∑' x : Σ k : Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
        {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k.1}, q ^ x.2.1.card) =
      (∑' μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν}, q ^ μ.1.card) :=
    (rowLenLeEquivSigmaBg hν N).symm.tsum_eq
      (fun μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν} ↦ q ^ μ.1.card)
  rw [← htsum_all, ← htsum_sig,
    hsum_sig.tsum_sigma' (fun k ↦ summable_ordinaryBg_two_mul_add hq hν N k.1),
    tsum_fintype]
  dsimp only
  rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)))
    (fun k ↦ ∑' μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * N + ν ∧ bgRank μ = k}, q ^ μ.1.card)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact (tsum_ordinaryBg_two_mul_add_eq_div hq hν N hk.1 hk.2).symm

/-- Top row length of the benchmark diagram `(10, 7, 4, 2)` equals `10`. -/
theorem fig1Diagram_rowLen_zero : fig1Diagram.rowLen 0 = 10 := by
  rw [← YoungDiagram.getD_rowLens, fig1Diagram_rowLens]
  rfl

/-- Total cell count of the benchmark diagram `(10, 7, 4, 2)` equals `23`. -/
theorem fig1Diagram_card : fig1Diagram.card = 23 := by
  rw [← YoungDiagram.sum_rowLens_eq_card, fig1Diagram_rowLens]
  decide

/-- Positive non-vacuity witness on `(10, 7, 4, 2)` (`N = 5`, `ν = 0`, `k = -1`): its
$2$-quotients have combined weight `(23 - 3) / 2 = 10`. -/
theorem fig1Diagram_ordinaryBg_quotient_card :
    let μ : {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * 5 + 0 ∧ bgRank μ = -1} :=
      ⟨fig1Diagram, by rw [fig1Diagram_rowLen_zero], bgRank_fig1Diagram⟩
    (ordinaryBgBoundedEquiv (Or.inl rfl) 5 (-1) μ).1.1.card +
      (ordinaryBgBoundedEquiv (Or.inl rfl) 5 (-1) μ).2.1.card = 10 := by
  intro μ
  have hc := card_ordinaryBgBoundedEquiv (Or.inl rfl) 5 (-1) μ
  have h3 : (2 * (-1 : ℤ) ^ 2 - (-1 : ℤ)).toNat = 3 := by decide
  have h23 : μ.1.card = 23 := fig1Diagram_card
  rw [h3, h23] at hc
  omega

/-- Negative support witness: no Young diagram with `μ.rowLen 0 ≤ 10` has BG-rank `6`. -/
theorem empty_ordinaryBg_five_zero_six :
    IsEmpty {μ : YoungDiagram // μ.rowLen 0 ≤ 2 * 5 + 0 ∧ bgRank μ = 6} :=
  isEmpty_ordinaryBg_of_outside_Icc (Or.inl rfl) 5 (Or.inr (by decide))

end

end Papers.arxiv_2309_07785
