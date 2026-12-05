module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.BinomialCoupling

import Mathlib.Probability.Independence.InfinitePi

/-!
# Monotone Block Coupling on Dyadic Scales

Lifts the binomial coupling `binomialCouplingPMF` to uniform Boolean hypercubes on dyadic blocks
`blockLen k` (`permuted-RW-20.tex`, lines 795–799), and defines the coupled non-lazy walk pair
`(nlWalk₁, nlWalk₂)` on `nonlazySpace` whose increment differences are coordinatewise monotone on
blocks with `boolWt₁ ≤ boolWt₂`.

## Main declarations

* `Papers.arxiv_2302_00760.bernBoolPMF`, `Papers.arxiv_2302_00760.bernBoolPMF_apply`,
  `Papers.arxiv_2302_00760.bernBoolPMF_toMeasure_eq`,
  `Papers.arxiv_2302_00760.bernBoolPMF_toMeasure_apply`,
  `Papers.arxiv_2302_00760.integral_bernBoolPMF`.
* `Papers.arxiv_2302_00760.boolWt`, `Papers.arxiv_2302_00760.bStep`,
  `Papers.arxiv_2302_00760.sum_bStep_eq`.
* `Papers.arxiv_2302_00760.blockCouplingPMF`,
  `Papers.arxiv_2302_00760.blockCouplingPMF_support_mono`,
  `Papers.arxiv_2302_00760.blockCouplingPMF_map_boolWt`.
* `Papers.arxiv_2302_00760.blockLen`, `Papers.arxiv_2302_00760.blockStart`,
  `Papers.arxiv_2302_00760.blockK`, `Papers.arxiv_2302_00760.nonlazySpace`,
  `Papers.arxiv_2302_00760.nonlazyMeasure`, `Papers.arxiv_2302_00760.nlBit₁`,
  `Papers.arxiv_2302_00760.nlBit₂`, `Papers.arxiv_2302_00760.nlWalk₁`,
  `Papers.arxiv_2302_00760.nlWalk₂`,
  `Papers.arxiv_2302_00760.nonlazyMeasure_map_nlBit`,
  `Papers.arxiv_2302_00760.nlWalk_blockStart_succ`,
  `Papers.arxiv_2302_00760.nlWalk_diff_mono_of_block_le`.

## Source correspondence

* `permuted-RW-20.tex` Section 5.2 (lines 795–802).

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators ProbabilityTheory Topology unitInterval
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_00760

section MonotoneBlockCoupling

/-- Bernoulli(`q`) distribution on `Bool`. -/
noncomputable def bernBoolPMF (q : unitInterval) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (q : ℝ) else ENNReal.ofReal (1 - (q : ℝ)))
    (by rw [Fintype.sum_bool]; simp [← ENNReal.ofReal_add (unitInterval.nonneg q)
      (sub_nonneg.mpr (unitInterval.le_one q))])

theorem bernBoolPMF_apply (q : unitInterval) (b : Bool) :
    bernBoolPMF q b = if b then ENNReal.ofReal (q : ℝ) else ENNReal.ofReal (1 - (q : ℝ)) := by
  rw [bernBoolPMF, PMF.ofFintype_apply]

theorem bernBoolPMF_toMeasure_eq (q : unitInterval) :
    (bernBoolPMF q).toMeasure = ENNReal.ofReal (q : ℝ) • Measure.dirac true +
      ENNReal.ofReal (1 - (q : ℝ)) • Measure.dirac false := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bernBoolPMF_apply]
  cases b <;> simp [add_apply, smul_apply]

theorem bernBoolPMF_toMeasure_apply (q : unitInterval) (s : Set Bool) :
    (bernBoolPMF q).toMeasure s = s.indicator (fun _ ↦ ENNReal.ofReal (q : ℝ)) true +
      s.indicator (fun _ ↦ ENNReal.ofReal (1 - (q : ℝ))) false := by
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [bernBoolPMF_toMeasure_eq, Measure.dirac_apply' _ MeasurableSet.of_discrete, ht, hf]

theorem integral_bernBoolPMF (q : unitInterval) (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂(bernBoolPMF q).toMeasure = (q : ℝ) * f true + (1 - (q : ℝ)) * f false := by
  have hd : ∀ b : Bool, Integrable f (Measure.dirac b) := fun _ ↦ integrable_dirac (by simp)
  rw [bernBoolPMF_toMeasure_eq, integral_add_measure ((hd _).smul_measure ENNReal.ofReal_ne_top)
      ((hd _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (unitInterval.nonneg q),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (unitInterval.le_one q))]; rfl

private def trueSet (n : ℕ) (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ x j = true

/-- Hamming weight (number of `true` coordinates) of a Boolean vector of length `n`. -/
def boolWt (n : ℕ) (x : Fin n → Bool) : ℕ := (trueSet n x).card

private def trueSetEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := trueSet n
  invFun s j := decide (j ∈ s)
  left_inv x := funext fun j ↦ by simp [trueSet]
  right_inv s := by ext j; simp [trueSet]

private lemma boolWt_le (n : ℕ) (x : Fin n → Bool) : boolWt n x ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private lemma boolWt_symm (n : ℕ) (s : Finset (Fin n)) :
    boolWt n ((trueSetEquiv n).symm s) = s.card := by
  change ((trueSetEquiv n) ((trueSetEquiv n).symm s)).card = s.card; rw [Equiv.apply_symm_apply]

private lemma card_filter_not_true (n : ℕ) (x : Fin n → Bool) :
    (Finset.univ.filter fun j ↦ ¬ x j = true).card = n - boolWt n x := by
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]; rfl

/-- Product `Bernoulli(q)^n` distribution on `Fin n → Bool`. -/
noncomputable def iidBoolPMF (n : ℕ) (q : unitInterval) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun x : Fin n → Bool ↦ ∏ j : Fin n, bernBoolPMF q (x j))
    (by rw [← Fintype.prod_sum fun (_ : Fin n) (b : Bool) ↦ bernBoolPMF q b]
        exact Finset.prod_eq_one fun _ _ ↦ by simpa [tsum_fintype] using (bernBoolPMF q).tsum_coe)

private lemma iidBoolPMF_eq_pow (n : ℕ) (q : unitInterval) (x : Fin n → Bool) :
    iidBoolPMF n q x =
      ENNReal.ofReal ((q : ℝ) ^ boolWt n x * (1 - (q : ℝ)) ^ (n - boolWt n x)) := by
  rw [iidBoolPMF, PMF.ofFintype_apply,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ x j = true),
    Finset.prod_congr rfl (g := fun _ ↦ ENNReal.ofReal (q : ℝ)) fun j hj ↦ by
      simp [(Finset.mem_filter.mp hj).2, bernBoolPMF_apply], Finset.prod_const,
    ← ENNReal.ofReal_pow (unitInterval.nonneg q),
    Finset.prod_congr rfl (g := fun _ ↦ ENNReal.ofReal (1 - (q : ℝ))) fun j hj ↦ by
      simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2, bernBoolPMF_apply],
    Finset.prod_const, card_filter_not_true, ← ENNReal.ofReal_pow (sub_nonneg.mpr
      (unitInterval.le_one q)), ← ENNReal.ofReal_mul (pow_nonneg (unitInterval.nonneg q) _)]; rfl

private lemma iidBoolPMF_toMeasure (n : ℕ) (q : unitInterval) :
    (iidBoolPMF n q).toMeasure = Measure.infinitePi fun _ : Fin n ↦ (bernBoolPMF q).toMeasure := by
  rw [Measure.infinitePi_eq_pi]; refine Measure.ext_of_singleton fun x ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.pi_singleton,
    iidBoolPMF, PMF.ofFintype_apply]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private noncomputable def uniformSetPMF (n a : ℕ) : PMF (Finset (Fin n)) :=
  if h : a ≤ n then
    PMF.ofFinset (fun s ↦ if s.card = a then (n.choose a : ℝ≥0∞)⁻¹ else 0)
      ((Finset.univ : Finset (Fin n)).powersetCard a) (by
        rw [Finset.sum_congr rfl fun _ hs ↦ ite_eq_left_iff.mpr fun hne ↦
            absurd (Finset.mem_powersetCard.mp hs).2 hne, Finset.sum_const,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')
            (ENNReal.natCast_ne_top _)])
      (fun _ hs ↦ by simp [show _ ≠ a from fun hq ↦ hs (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hq⟩)])
  else PMF.pure ∅

private lemma uniformSetPMF_apply_of_le {n a : ℕ} (h : a ≤ n) (s : Finset (Fin n)) :
    uniformSetPMF n a s = if s.card = a then (n.choose a : ℝ≥0∞)⁻¹ else 0 := by
  simp only [uniformSetPMF, h, ↓reduceDIte, PMF.ofFinset_apply]

private lemma binPMF_bind_uniformSetPMF (n : ℕ) (q : unitInterval) :
    ((binPMF n q).bind (uniformSetPMF n)).map (trueSetEquiv n).symm = iidBoolPMF n q := by
  classical
  ext x; rw [PMF.map_apply, tsum_eq_single (trueSet n x)]
  · split_ifs with heq
    · rw [PMF.bind_apply, tsum_eq_single (boolWt n x)]
      · have hwt := boolWt_le n x
        rw [binPMF_apply, binomial_singleton, uniformSetPMF_apply_of_le hwt, iidBoolPMF_eq_pow]
        simp only [boolWt] at hwt ⊢
        rw [ite_true, mul_assoc (n.choose (trueSet n x).card : ℝ), ENNReal.ofReal_mul
          (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_right_comm, ENNReal.mul_inv_cancel
          (Nat.cast_ne_zero.mpr (Nat.choose_pos hwt).ne') (ENNReal.natCast_ne_top _), one_mul]
      · intro a ha; by_cases han : a ≤ n
        · simp [uniformSetPMF_apply_of_le han, show (trueSet n x).card ≠ a from Ne.symm ha]
        · simp [binPMF_apply, binomial_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge han)]
    · exact absurd ((trueSetEquiv n).symm_apply_apply x).symm heq
  · intro s hs; split_ifs with heq
    · exact absurd ((trueSetEquiv n).symm_apply_eq.mp heq.symm) hs
    · rfl

private noncomputable def setPairFinset (n a b : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (((Finset.univ : Finset (Fin n)).powersetCard a) ×ˢ
    ((Finset.univ : Finset (Fin n)).powersetCard b)).filter fun p ↦ p.1 ⊆ p.2

private lemma setPairFinset_card_fst {n a b : ℕ} (hab : a ≤ b) :
    (setPairFinset n a b).card = n.choose a * (n - a).choose (b - a) := by
  rw [setPairFinset, Finset.card_filter, Finset.sum_product]
  trans ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard a, (n - a).choose (b - a)
  · refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [← Finset.card_filter]
    have hsa : s.card = a := (Finset.mem_powersetCard.mp hs).2
    simpa [hsa, Finset.card_univ, Fintype.card_fin] using Finset.card_filter_powersetCard_subset s
      (Finset.univ : Finset (Fin n)) b (Finset.subset_univ s) (hsa ▸ hab)
  · simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma setPairFinset_card_snd {n a b : ℕ} :
    (setPairFinset n a b).card = n.choose b * b.choose a := by
  rw [setPairFinset, Finset.card_filter, Finset.sum_product_right]
  trans ∑ _t ∈ (Finset.univ : Finset (Fin n)).powersetCard b, b.choose a
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hsub : ((Finset.univ : Finset (Fin n)).powersetCard a).filter (· ⊆ t) =
        t.powersetCard a := by ext s; simp [Finset.mem_powersetCard, and_comm]
    rw [← Finset.card_filter, hsub, Finset.card_powersetCard, (Finset.mem_powersetCard.mp ht).2]
  · simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def liftSetPairPMF (n a b : ℕ) : PMF (Finset (Fin n) × Finset (Fin n)) :=
  if h : a ≤ b ∧ b ≤ n then
    PMF.ofFinset (fun p ↦ if p ∈ setPairFinset n a b then ((setPairFinset n a b).card : ℝ≥0∞)⁻¹
        else 0) (setPairFinset n a b)
      (by have hpos : 0 < (setPairFinset n a b).card := by
            rw [setPairFinset_card_fst h.1]
            exact Nat.mul_pos (Nat.choose_pos (h.1.trans h.2))
              (Nat.choose_pos (Nat.sub_le_sub_right h.2 a))
          rw [Finset.sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hp hn,
            Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne')
              (ENNReal.natCast_ne_top _)])
      (fun p hp ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hp)
  else (uniformSetPMF n a).bind fun s ↦ (uniformSetPMF n b).map fun t ↦ (s, t)

private lemma liftSetPairPMF_map_fst (n a b : ℕ) :
    (liftSetPairPMF n a b).map Prod.fst = uniformSetPMF n a := by
  by_cases h : a ≤ b ∧ b ≤ n
  · classical
    ext s
    rw [PMF.map_apply, uniformSetPMF_apply_of_le (h.1.trans h.2), tsum_eq_sum (s :=
      setPairFinset n a b) fun p hp ↦ by split_ifs <;> simp [liftSetPairPMF, h, hp]]
    have hsum : ∑ p ∈ setPairFinset n a b, (if s = p.1 then liftSetPairPMF n a b p else 0) =
        (((setPairFinset n a b).filter (fun p ↦ s = p.1)).card : ℝ≥0∞) *
          ((setPairFinset n a b).card : ℝ≥0∞)⁻¹ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p hp ↦ by split_ifs <;> simp [liftSetPairPMF, *]
    trans (((setPairFinset n a b).filter (fun p ↦ s = p.1)).card : ℝ≥0∞) *
        ((setPairFinset n a b).card : ℝ≥0∞)⁻¹
    · convert hsum
    by_cases hsa : s.card = a
    · have hfilt : (setPairFinset n a b).filter (fun p ↦ s = p.1) = ({s} : Finset _) ×ˢ
          (((Finset.univ : Finset (Fin n)).powersetCard b).filter (s ⊆ ·)) := by
        ext ⟨u, v⟩; simp only [setPairFinset, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨fun ⟨⟨⟨_, hvb⟩, huv⟩, hsu⟩ ↦ ⟨hsu.symm, hvb, hsu ▸ huv⟩,
          fun ⟨hus, hvb, hsv⟩ ↦ ⟨⟨⟨hus ▸ hsa, hvb⟩, hus ▸ hsv⟩, hus.symm⟩⟩
      rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul,
        Finset.card_filter_powersetCard_subset s _ b (Finset.subset_univ s) (hsa ▸ h.1), hsa,
        Finset.card_univ, Fintype.card_fin, setPairFinset_card_fst h.1, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.choose_pos (h.1.trans h.2)).ne'))
          (Or.inl (ENNReal.natCast_ne_top _)), mul_comm ((n.choose a : ℝ≥0∞)⁻¹), ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos
          (Nat.sub_le_sub_right h.2 a)).ne') (ENNReal.natCast_ne_top _), one_mul]; simp
    · have h0 : (setPairFinset n a b).filter (fun p ↦ s = p.1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun ⟨u, v⟩ huv heq ↦ hsa (heq ▸ (Finset.mem_powersetCard.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1).2)
      simp [h0, hsa]
  · simp [liftSetPairPMF, h, PMF.map_bind, PMF.map_comp]

private lemma liftSetPairPMF_map_snd (n a b : ℕ) :
    (liftSetPairPMF n a b).map Prod.snd = uniformSetPMF n b := by
  by_cases h : a ≤ b ∧ b ≤ n
  · classical
    ext t
    rw [PMF.map_apply, uniformSetPMF_apply_of_le h.2, tsum_eq_sum (s := setPairFinset n a b)
      fun p hp ↦ by split_ifs <;> simp [liftSetPairPMF, h, hp]]
    have hsum : ∑ p ∈ setPairFinset n a b, (if t = p.2 then liftSetPairPMF n a b p else 0) =
        (((setPairFinset n a b).filter (fun p ↦ t = p.2)).card : ℝ≥0∞) *
          ((setPairFinset n a b).card : ℝ≥0∞)⁻¹ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p hp ↦ by split_ifs <;> simp [liftSetPairPMF, *]
    trans (((setPairFinset n a b).filter (fun p ↦ t = p.2)).card : ℝ≥0∞) *
        ((setPairFinset n a b).card : ℝ≥0∞)⁻¹
    · convert hsum
    by_cases htb : t.card = b
    · have hfilt : (setPairFinset n a b).filter (fun p ↦ t = p.2) =
          t.powersetCard a ×ˢ ({t} : Finset (Finset (Fin n))) := by
        ext ⟨u, v⟩; simp only [setPairFinset, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨fun ⟨⟨⟨hua, _⟩, huv⟩, htv⟩ ↦ ⟨⟨htv ▸ huv, hua⟩, htv.symm⟩,
          fun ⟨⟨hut, hua⟩, hvt⟩ ↦ ⟨⟨⟨hua, hvt ▸ htb⟩, hvt ▸ hut⟩, hvt.symm⟩⟩
      rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_powersetCard,
        htb, setPairFinset_card_snd, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr
          (Nat.choose_pos h.2).ne')) (Or.inl (ENNReal.natCast_ne_top _)),
        mul_comm ((n.choose b : ℝ≥0∞)⁻¹), ← mul_assoc, ENNReal.mul_inv_cancel
          (Nat.cast_ne_zero.mpr (Nat.choose_pos h.1).ne') (ENNReal.natCast_ne_top _), one_mul]
      simp
    · have h0 : (setPairFinset n a b).filter (fun p ↦ t = p.2) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun ⟨u, v⟩ huv heq ↦ htb (heq ▸ (Finset.mem_powersetCard.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2).2)
      simp [h0, htb]
  · simp [liftSetPairPMF, h, PMF.map_bind, PMF.map_comp, PMF.bind_const, PMF.map_id]

private lemma liftSetPairPMF_support {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    {s t : Finset (Fin n)} (hst : (s, t) ∈ (liftSetPairPMF n a b).support) :
    s.card = a ∧ t.card = b ∧ (a ≤ b → s ⊆ t) := by
  rw [PMF.mem_support_iff, liftSetPairPMF] at hst; by_cases hab : a ≤ b
  · simp only [hab, hb, and_self, ↓reduceDIte, PMF.ofFinset_apply] at hst
    have hmem : (s, t) ∈ setPairFinset n a b :=
      by_contra fun hn ↦ hst (ite_eq_right_iff.mpr fun h ↦ absurd h hn)
    simp only [setPairFinset, Finset.mem_filter, Finset.mem_product,
      Finset.mem_powersetCard] at hmem
    exact ⟨hmem.1.1.2, hmem.1.2.2, fun _ ↦ hmem.2⟩
  · simp only [show ¬ (a ≤ b ∧ b ≤ n) from fun h ↦ hab h.1, ↓reduceDIte] at hst
    obtain ⟨u, hu, hst'⟩ := (PMF.mem_support_bind_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hst)
    have hsu : u = s := by
      by_contra hne; apply (PMF.mem_support_iff _ _).mp hst'
      rw [PMF.map_apply, tsum_eq_zero_iff]; exact fun v ↦ by simp [Ne.symm hne]
    rw [PMF.mem_support_iff, uniformSetPMF_apply_of_le ha] at hu
    have htb : t.card = b := by_contra fun hne ↦ (PMF.mem_support_iff _ _).mp hst' (by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro v
      by_cases hvt : v = t
      · subst hvt; simp [uniformSetPMF_apply_of_le hb, hne]
      · simp [Ne.symm hvt])
    exact ⟨hsu ▸ by_contra fun hne ↦ hu (by simp [hne]), htb, fun hle ↦ absurd hle hab⟩

/-- Joint coupling of two i.i.d. `Bernoulli(q)^n` vectors obtained by lifting
`binomialCouplingPMF`. -/
noncomputable def blockCouplingPMF (n : ℕ) (q : unitInterval) :
    PMF ((Fin n → Bool) × (Fin n → Bool)) :=
  ((binomialCouplingPMF n q (Nat.ceil (Real.sqrt n / (Real.log n) ^ 2))).bind fun p ↦
    liftSetPairPMF n p.1 p.2).map (Prod.map (trueSetEquiv n).symm (trueSetEquiv n).symm)

theorem blockCouplingPMF_map_fst (n : ℕ) (q : unitInterval) :
    (blockCouplingPMF n q).map Prod.fst = iidBoolPMF n q := by
  let m := Nat.ceil (Real.sqrt n / (Real.log n) ^ 2)
  rw [blockCouplingPMF, PMF.map_comp, show Prod.fst ∘ Prod.map (trueSetEquiv n).symm
    (trueSetEquiv n).symm = (trueSetEquiv n).symm ∘ Prod.fst from rfl, ← PMF.map_comp,
    PMF.map_bind, show ((binomialCouplingPMF n q m).bind fun p ↦ (liftSetPairPMF n p.1 p.2).map
      Prod.fst) = (binPMF n q).bind (uniformSetPMF n) from by
      rw [← binomialCouplingPMF_map_fst n q m, PMF.bind_map]
      simp only [liftSetPairPMF_map_fst]; rfl,
    binPMF_bind_uniformSetPMF]

theorem blockCouplingPMF_map_snd (n : ℕ) (q : unitInterval) :
    (blockCouplingPMF n q).map Prod.snd = iidBoolPMF n q := by
  let m := Nat.ceil (Real.sqrt n / (Real.log n) ^ 2)
  rw [blockCouplingPMF, PMF.map_comp, show Prod.snd ∘ Prod.map (trueSetEquiv n).symm
    (trueSetEquiv n).symm = (trueSetEquiv n).symm ∘ Prod.snd from rfl, ← PMF.map_comp,
    PMF.map_bind, show ((binomialCouplingPMF n q m).bind fun p ↦ (liftSetPairPMF n p.1 p.2).map
      Prod.snd) = (binPMF n q).bind (uniformSetPMF n) from by
      rw [← binomialCouplingPMF_map_snd n q m, PMF.bind_map]
      simp only [liftSetPairPMF_map_snd]; rfl,
    binPMF_bind_uniformSetPMF]

/-- Signed step `bStep b ∈ {-1, 1}` corresponding to a Boolean coin flip. -/
def bStep (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem bStep_true : bStep true = 1 := by rw [bStep]; rfl

@[simp] theorem bStep_false : bStep false = -1 := by rw [bStep]; rfl

theorem sum_bStep_eq (n : ℕ) (x : Fin n → Bool) :
    ∑ j : Fin n, bStep (x j) = 2 * (boolWt n x : ℤ) - (n : ℤ) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x j = true),
    Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun j hj ↦ by
      simp [(Finset.mem_filter.mp hj).2], Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ)) fun j hj ↦ by
      simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2], Finset.sum_const,
    card_filter_not_true, nsmul_eq_mul, mul_neg_one, Nat.cast_sub (boolWt_le n x)]
  change (boolWt n x : ℤ) + _ = _; ring

private lemma exists_of_mem_support_map {α β : Type*} {p : PMF α} {f : α → β} {b : β}
    (hb : b ∈ (p.map f).support) : ∃ a ∈ p.support, f a = b := by
  by_contra h; push Not at h; apply (PMF.mem_support_iff _ _).mp hb
  rw [PMF.map_apply, tsum_eq_zero_iff]; intro a; split_ifs with ha
  · exact by_contra fun hn ↦ h a ((PMF.mem_support_iff _ _).mpr hn) ha.symm
  · rfl

theorem blockCouplingPMF_support_mono {n : ℕ} {q : unitInterval}
    {x y : Fin n → Bool} (hxy : (x, y) ∈ (blockCouplingPMF n q).support)
    (hle : ∑ j : Fin n, bStep (x j) ≤ ∑ j : Fin n, bStep (y j)) :
    ∀ j : Fin n, x j = true → y j = true := by
  classical
  let m := Nat.ceil (Real.sqrt n / (Real.log n) ^ 2)
  rw [sum_bStep_eq, sum_bStep_eq] at hle; have hwt : boolWt n x ≤ boolWt n y := by omega
  obtain ⟨⟨s, t⟩, hst_supp, hmap⟩ := exists_of_mem_support_map hxy
  have hx_eq : x = (trueSetEquiv n).symm s := (Prod.ext_iff.mp hmap).1.symm
  have hy_eq : y = (trueSetEquiv n).symm t := (Prod.ext_iff.mp hmap).2.symm
  obtain ⟨⟨a, b⟩, hab_supp, hst_lift⟩ := (PMF.mem_support_bind_iff _ _ _).mp hst_supp
  have hle_n := binomialCouplingPMF_support_le n q m (a, b) hab_supp
  obtain ⟨hsa, htb, hsub⟩ := liftSetPairPMF_support hle_n.1 hle_n.2 hst_lift
  have hax : boolWt n x = a := hx_eq ▸ (boolWt_symm n s).trans hsa
  have hby : boolWt n y = b := hy_eq ▸ (boolWt_symm n t).trans htb
  intro j hj; rw [hx_eq] at hj; rw [hy_eq]
  exact decide_eq_true (hsub (by omega) (of_decide_eq_true hj))

theorem blockCouplingPMF_map_boolWt (n : ℕ) (q : unitInterval) :
    (blockCouplingPMF n q).map (fun p ↦ (boolWt n p.1, boolWt n p.2)) =
      binomialCouplingPMF n q (Nat.ceil (Real.sqrt n / (Real.log n) ^ 2)) := by
  classical
  let m := Nat.ceil (Real.sqrt n / (Real.log n) ^ 2)
  change (blockCouplingPMF n q).map (fun p ↦ (boolWt n p.1, boolWt n p.2)) =
    binomialCouplingPMF n q m
  rw [blockCouplingPMF, PMF.map_comp, PMF.map_bind]; ext ⟨a, b⟩; rw [PMF.bind_apply]
  trans ∑' p : ℕ × ℕ, binomialCouplingPMF n q m p * (if (a, b) = p then (1 : ℝ≥0∞) else 0)
  · refine tsum_congr fun p ↦ ?_; by_cases hp : p ∈ (binomialCouplingPMF n q m).support
    · congr 1; have hle_n := binomialCouplingPMF_support_le n q m p hp; rw [PMF.map_apply]
      have heq_p : ∀ s t, (s, t) ∈ (liftSetPairPMF n p.1 p.2).support →
          ((fun p ↦ (boolWt n p.1, boolWt n p.2)) ∘
            Prod.map (trueSetEquiv n).symm (trueSetEquiv n).symm) (s, t) = p := fun s t hst ↦ by
        obtain ⟨h1, h2, _⟩ := liftSetPairPMF_support hle_n.1 hle_n.2 hst
        exact Prod.ext ((boolWt_symm n s).trans h1) ((boolWt_symm n t).trans h2)
      split_ifs with hcd
      · refine (tsum_congr fun ⟨s, t⟩ ↦ ?_).trans (liftSetPairPMF n p.1 p.2).tsum_coe
        by_cases hst : (s, t) ∈ (liftSetPairPMF n p.1 p.2).support
        · rw [heq_p s t hst, hcd]; simp
        · rw [PMF.mem_support_iff, not_not] at hst; simp [hst]
      · rw [tsum_eq_zero_iff]; rintro ⟨s, t⟩
        by_cases hst : (s, t) ∈ (liftSetPairPMF n p.1 p.2).support
        · rw [heq_p s t hst]; simp [hcd]
        · rw [PMF.mem_support_iff, not_not] at hst; simp [hst]
    · rw [PMF.mem_support_iff, not_not] at hp
      change binomialCouplingPMF n q m p * _ = binomialCouplingPMF n q m p * _; simp [hp]
  · simp

/-- Dyadic block lengths `blockLen 0 = 2`, `blockLen k = 2 ^ k` for `k ≥ 1`. -/
def blockLen (k : ℕ) : ℕ := if k = 0 then 2 else 2 ^ k

theorem blockLen_eq_two_pow {k : ℕ} (hk : 1 ≤ k) : blockLen k = 2 ^ k := by
  simp [blockLen, show k ≠ 0 by omega]

/-- Starting times of the dyadic blocks: `blockStart 0 = 0`, `blockStart k = 2 ^ k` for `k ≥ 1`. -/
def blockStart (k : ℕ) : ℕ := if k = 0 then 0 else 2 ^ k

theorem blockStart_eq_two_pow {k : ℕ} (hk : 1 ≤ k) : blockStart k = 2 ^ k := by
  simp [blockStart, show k ≠ 0 by omega]

theorem blockStart_succ (k : ℕ) : blockStart (k + 1) = blockStart k + blockLen k := by
  cases k <;> simp [blockStart, blockLen, pow_succ']; omega

theorem blockStart_mono : Monotone blockStart :=
  monotone_nat_of_le_succ fun k ↦ by rw [blockStart_succ]; omega

/-- Block index `k` containing `t : ℕ`. -/
def blockK (t : ℕ) : ℕ := if t < 2 then 0 else Nat.log 2 t

theorem blockK_spec (t : ℕ) :
    blockStart (blockK t) ≤ t ∧ t < blockStart (blockK t) + blockLen (blockK t) := by
  by_cases ht : t < 2
  · simp [blockK, ht, blockStart, blockLen]
  · have hk1 : 1 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ t)
    simp only [blockK, ht, ↓reduceIte, blockStart, show Nat.log 2 t ≠ 0 by omega, blockLen]
    refine ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
    rw [← two_mul, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) t

private noncomputable def blockEquiv : ℕ ≃ Σ k : ℕ, Fin (blockLen k) where
  toFun t := ⟨blockK t, ⟨t - blockStart (blockK t), by have := blockK_spec t; omega⟩⟩
  invFun p := blockStart p.1 + p.2.1
  left_inv t := Nat.add_sub_cancel' (blockK_spec t).1
  right_inv := fun ⟨k, j⟩ ↦ by
    have hk_eq : blockK (blockStart k + j.1) = k := by
      cases k with
      | zero => have hj := j.2; simp only [blockLen, ite_true] at hj; simp [blockStart, blockK, hj]
      | succ k =>
        have hj : j.1 < 2 ^ (k + 1) := by simpa [blockLen] using j.2
        have h2 : 2 ^ (k + 1) + j.1 < 2 ^ (k + 1 + 1) := by rw [pow_succ']; omega
        have hge2 : ¬ (2 ^ (k + 1) + j.1 < 2) := by
          have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega
        have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (Nat.le_add_right (2 ^ (k + 1)) j.1)
        have := Nat.log_lt_of_lt_pow (by omega : 2 ^ (k + 1) + j.1 ≠ 0) h2
        simp [blockK, blockStart, hge2]; omega
    exact Sigma.ext hk_eq ((Fin.heq_ext_iff (congrArg blockLen hk_eq)).mpr (by simp [hk_eq]))

/-- Product sample space of independent dyadic block couplings. -/
abbrev nonlazySpace : Type := Π k : ℕ, (Fin (blockLen k) → Bool) × (Fin (blockLen k) → Bool)

/-- Product probability measure of independent dyadic block couplings with parameter `q`. -/
noncomputable def nonlazyMeasure (q : unitInterval) : Measure nonlazySpace :=
  Measure.infinitePi fun k ↦ (blockCouplingPMF (blockLen k) q).toMeasure

theorem nonlazyMeasure_def (q : unitInterval) :
    nonlazyMeasure q = Measure.infinitePi fun k ↦ (blockCouplingPMF (blockLen k) q).toMeasure := by
  rw [nonlazyMeasure]

scoped instance instIsProbabilityMeasureNonlazyMeasure (q : unitInterval) :
    IsProbabilityMeasure (nonlazyMeasure q) := by rw [nonlazyMeasure_def]; infer_instance

theorem nonlazyMeasure_map_eval (q : unitInterval) (k : ℕ) :
    (nonlazyMeasure q).map (fun ω₁ : nonlazySpace ↦ ω₁ k) =
      (blockCouplingPMF (blockLen k) q).toMeasure := by
  rw [nonlazyMeasure_def]
  exact (measurePreserving_eval_infinitePi
    (fun j ↦ (blockCouplingPMF (blockLen j) q).toMeasure) k).map_eq

/-- First coupled bit sequence extracted from `nonlazySpace`. -/
noncomputable def nlBit₁ (ω : nonlazySpace) (s : ℕ) : Bool :=
  (ω (blockEquiv s).1).1 (blockEquiv s).2

/-- Second coupled bit sequence extracted from `nonlazySpace`. -/
noncomputable def nlBit₂ (ω : nonlazySpace) (s : ℕ) : Bool :=
  (ω (blockEquiv s).1).2 (blockEquiv s).2

/-- First coupled non-lazy random walk on `ℤ` constructed from `nlBit₁`. -/
noncomputable def nlWalk₁ (ω : nonlazySpace) (n : ℕ) : ℤ :=
  ∑ s ∈ Finset.range n, bStep (nlBit₁ ω s)

theorem nlWalk₁_def (ω : nonlazySpace) (n : ℕ) :
    nlWalk₁ ω n = ∑ s ∈ Finset.range n, bStep (nlBit₁ ω s) := by
  rw [nlWalk₁]

/-- Second coupled non-lazy random walk on `ℤ` constructed from `nlBit₂`. -/
noncomputable def nlWalk₂ (ω : nonlazySpace) (n : ℕ) : ℤ :=
  ∑ s ∈ Finset.range n, bStep (nlBit₂ ω s)

theorem nlWalk₂_def (ω : nonlazySpace) (n : ℕ) :
    nlWalk₂ ω n = ∑ s ∈ Finset.range n, bStep (nlBit₂ ω s) := by
  rw [nlWalk₂]

theorem measurable_nlBit₁ : Measurable nlBit₁ :=
  measurable_pi_iff.mpr fun s ↦ (measurable_of_countable
    (fun v : (Fin (blockLen (blockEquiv s).1) → Bool) × _ ↦ v.1 (blockEquiv s).2)).comp
    (measurable_pi_apply (blockEquiv s).1)

theorem measurable_nlBit₂ : Measurable nlBit₂ :=
  measurable_pi_iff.mpr fun s ↦ (measurable_of_countable
    (fun v : _ × (Fin (blockLen (blockEquiv s).1) → Bool) ↦ v.2 (blockEquiv s).2)).comp
    (measurable_pi_apply (blockEquiv s).1)

theorem measurable_nlWalk₁ : Measurable nlWalk₁ :=
  measurable_pi_iff.mpr fun _ ↦ measurable_sum _ fun s _ ↦
    (measurable_of_countable bStep).comp ((measurable_pi_apply s).comp measurable_nlBit₁)

theorem measurable_nlWalk₂ : Measurable nlWalk₂ :=
  measurable_pi_iff.mpr fun _ ↦ measurable_sum _ fun s _ ↦
    (measurable_of_countable bStep).comp ((measurable_pi_apply s).comp measurable_nlBit₂)

theorem nonlazyMeasure_map_nlBit (q : unitInterval) :
    (nonlazyMeasure q).map nlBit₁ = Measure.infinitePi (fun _ : ℕ ↦ (bernBoolPMF q).toMeasure) ∧
    (nonlazyMeasure q).map nlBit₂ = Measure.infinitePi (fun _ : ℕ ↦ (bernBoolPMF q).toMeasure) := by
  have hhelp : ∀ (proj : ∀ k, (Fin (blockLen k) → Bool) × (Fin (blockLen k) → Bool) →
      (Fin (blockLen k) → Bool)), (∀ k, ((blockCouplingPMF (blockLen k) q).toMeasure).map (proj k)
      = (iidBoolPMF (blockLen k) q).toMeasure) → (nonlazyMeasure q).map
      (fun ω s ↦ proj (blockEquiv s).1 (ω (blockEquiv s).1) (blockEquiv s).2) =
      Measure.infinitePi (fun _ : ℕ ↦ (bernBoolPMF q).toMeasure) := fun proj hpm ↦ by
    let π : nonlazySpace → (Π k : ℕ, Fin (blockLen k) → Bool) := fun ω k ↦ proj k (ω k)
    have hπ : Measurable π := measurable_pi_iff.mpr fun k ↦
      (measurable_of_countable (proj k)).comp (measurable_pi_apply k)
    have h1 : (nonlazyMeasure q).map π = Measure.infinitePi fun k ↦
        Measure.infinitePi fun _ : Fin (blockLen k) ↦ (bernBoolPMF q).toMeasure := by
      rw [nonlazyMeasure_def, Measure.infinitePi_map_pi _ fun k ↦ measurable_of_countable _]
      exact congrArg Measure.infinitePi (funext fun k ↦ (hpm k).trans (iidBoolPMF_toMeasure _ _))
    have h2 : (fun ω s ↦ proj (blockEquiv s).1 (ω (blockEquiv s).1) (blockEquiv s).2) =
        (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ Bool) blockEquiv.symm) ∘
          ((MeasurableEquiv.piCurry fun _ _ ↦ Bool).symm ∘ π) := by
      ext ω s; rw [Function.comp_apply, Function.comp_apply, ← blockEquiv.symm_apply_apply s,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
        blockEquiv.apply_symm_apply]; rfl
    rw [h2, ← Measure.map_map (MeasurableEquiv.piCongrLeft _ _).measurable
        ((MeasurableEquiv.piCurry _).symm.measurable.comp hπ),
      ← Measure.map_map (MeasurableEquiv.piCurry _).symm.measurable hπ, h1,
      Measure.infinitePi_map_piCurry_symm,
      Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℕ ↦ (bernBoolPMF q).toMeasure)]
  exact ⟨hhelp (fun _ p ↦ p.1) fun k ↦ by rw [PMF.toMeasure_map _ _ (measurable_of_countable _),
      blockCouplingPMF_map_fst], hhelp (fun _ p ↦ p.2) fun k ↦ by
      rw [PMF.toMeasure_map _ _ (measurable_of_countable _), blockCouplingPMF_map_snd]⟩

theorem nlWalk_blockStart_succ (ω : nonlazySpace) (k : ℕ) :
    nlWalk₁ ω (blockStart (k + 1)) =
      nlWalk₁ ω (blockStart k) + ∑ j : Fin (blockLen k), bStep ((ω k).1 j) ∧
    nlWalk₂ ω (blockStart (k + 1)) =
      nlWalk₂ ω (blockStart k) + ∑ j : Fin (blockLen k), bStep ((ω k).2 j) := by
  have hpart : ∀ g : ℕ → ℤ, ∑ s ∈ Finset.range (blockStart (k + 1)), g s =
      ∑ s ∈ Finset.range (blockStart k), g s + ∑ j : Fin (blockLen k), g (blockStart k + j.1) :=
    fun g ↦ by rw [blockStart_succ, Finset.sum_range_add,
      Fin.sum_univ_eq_sum_range (fun j ↦ g (blockStart k + j))]
  refine ⟨(hpart _).trans ?_, (hpart _).trans ?_⟩ <;>
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by
      have heq : blockEquiv (blockStart k + j.1) = ⟨k, j⟩ := blockEquiv.right_inv ⟨k, j⟩
      first | (dsimp only [nlBit₁]; rw [heq]) | (dsimp only [nlBit₂]; rw [heq]))

theorem nlWalk_diff_mono_of_block_le {ω : nonlazySpace} {N₁ : ℕ}
    (hmono : ∀ k, N₁ ≤ k → ∀ j : Fin (blockLen k), (ω k).1 j = true → (ω k).2 j = true)
    {u v : ℕ} (hu : blockStart N₁ ≤ u) (huv : u ≤ v) :
    nlWalk₂ ω u - nlWalk₁ ω u ≤ nlWalk₂ ω v - nlWalk₁ ω v := by
  have hstep : ∀ s, blockStart N₁ ≤ s → bStep (nlBit₁ ω s) ≤ bStep (nlBit₂ ω s) := fun s hs ↦ by
    have hk_ge : N₁ ≤ (blockEquiv s).1 := by_contra fun hlt ↦ by
      have h1 : s < blockStart ((blockEquiv s).1 + 1) := by
        rw [blockStart_succ]; exact (blockK_spec s).2
      have h2 : blockStart ((blockEquiv s).1 + 1) ≤ blockStart N₁ := blockStart_mono (not_le.mp hlt)
      omega
    have hbit := hmono (blockEquiv s).1 hk_ge (blockEquiv s).2
    dsimp only [nlBit₁, nlBit₂, bStep] at hbit ⊢
    cases h1 : (ω (blockEquiv s).1).1 (blockEquiv s).2 <;>
      cases h2 : (ω (blockEquiv s).1).2 (blockEquiv s).2 <;> simp_all
  have hsum : 0 ≤ ∑ s ∈ Finset.Ico u v, (bStep (nlBit₂ ω s) - bStep (nlBit₁ ω s)) :=
    Finset.sum_nonneg fun s hs ↦ sub_nonneg.mpr (hstep s (hu.trans (Finset.mem_Ico.mp hs).1))
  have heq : nlWalk₂ ω v - nlWalk₁ ω v - (nlWalk₂ ω u - nlWalk₁ ω u) =
      ∑ s ∈ Finset.Ico u v, (bStep (nlBit₂ ω s) - bStep (nlBit₁ ω s)) := by
    dsimp only [nlWalk₁, nlWalk₂]
    rw [Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico (fun s ↦ bStep (nlBit₂ ω s)) huv,
      ← Finset.sum_range_add_sum_Ico (fun s ↦ bStep (nlBit₁ ω s)) huv]; ring
  linarith

end MonotoneBlockCoupling

end Papers.arxiv_2302_00760
