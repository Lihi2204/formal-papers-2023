module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibai Aedo, Uwe Grimm, Ian Short, "Forward
   limit sets of semigroups of substitutions", arXiv:2305.00078 (v1),
   https://arxiv.org/abs/2305.00078. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2305_00078.BasicLimitSets

/-!
# Upper Bound on Logarithmic Hausdorff Dimension of Forward Limit Sets

Exponential word-length growth, cylinder coverings, and the logarithmic Hausdorff dimension upper
bound `log_{r(F)} |F|` for finitely generated substitution semigroups, together with the
squared-pair specialization to the Fibonacci substitution pair `{0 ↦ 01, 1 ↦ 0}` and
`{0 ↦ 10, 1 ↦ 0}`, formalizing Section 9 and Theorem 1.6 (Part 1) of Ibai Aedo, Uwe Grimm, and
Ian Short, *Forward limit sets of semigroups of substitutions* (`arXiv:2305.00078v1`).
-/

public section

namespace Papers.arxiv_2305_00078

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Exponential Word Growth -/

section ExponentialGrowth

variable {A : Type*}

private lemma mul_substSetLength_le_length_apply {F : Set (Substitution A)} {f : Substitution A}
    (hf : f ∈ F) (u : FreeSemigroup A) :
    substSetLength F * u.length ≤ (f u).length :=
  FreeSemigroup.recOnMul u
    (fun a ↦ by simpa [FreeSemigroup.length_of] using substSetLength_le hf a)
    fun a v _ ih ↦ by
      rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_mul,
        FreeSemigroup.length_of, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (substSetLength_le hf a) ih

/-- Exponential word-length lower bound: for any word `w : FreeSemigroup F` and letter `a : A`,
`substSetLength F ^ w.length ≤ (evalSubstWord F w (.of a)).length`. -/
theorem pow_substSetLength_le_length_evalSubstWord (F : Set (Substitution A))
    (w : FreeSemigroup F) (a : A) :
    substSetLength F ^ w.length ≤ (evalSubstWord F w (.of a)).length :=
  FreeSemigroup.recOnMul w
    (fun f ↦ by simpa [FreeSemigroup.length_of] using substSetLength_le f.2 a)
    fun f v _ ih ↦ by
      rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, Nat.add_comm 1, pow_succ,
        Nat.mul_comm _ (substSetLength F), map_mul, evalSubstWord_of,
        Combinatorics.Substitution.mul_apply]
      exact (Nat.mul_le_mul_left (substSetLength F) ih).trans
        (mul_substSetLength_le_length_apply f.2 (evalSubstWord F v (.of a)))

private lemma length_apply_of_length_eq {f : Substitution A} {r : ℕ}
    (hf : ∀ a : A, (f (.of a)).length = r) (u : FreeSemigroup A) :
    (f u).length = r * u.length :=
  FreeSemigroup.recOnMul u
    (fun a ↦ by simp [FreeSemigroup.length_of, hf a])
    fun a v _ ih ↦ by
      rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_mul, FreeSemigroup.length_of,
        hf a, ih]
      ring

/-- If every `f ∈ F` maps every letter `a : A` to a word of length `r`, then
`(evalSubstWord F w (.of a)).length = r ^ w.length` for every word `w : FreeSemigroup F` and letter
`a : A`. -/
theorem length_evalSubstWord_of_length_eq {F : Set (Substitution A)} {r : ℕ}
    (hunif : ∀ f ∈ F, ∀ a : A, (f (.of a)).length = r) (w : FreeSemigroup F) (a : A) :
    (evalSubstWord F w (.of a)).length = r ^ w.length :=
  FreeSemigroup.recOnMul w
    (fun f ↦ by simp [FreeSemigroup.length_of, hunif f.1 f.2 a])
    fun f v _ ih ↦ by
      rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, map_mul, evalSubstWord_of,
        Combinatorics.Substitution.mul_apply, length_apply_of_length_eq (hunif f.1 f.2), ih,
        Nat.add_comm 1, pow_succ, Nat.mul_comm]

end ExponentialGrowth

/-! ### 2. Substitution Cylinders and Logarithmic Hausdorff Dimension Upper Bound -/

section CylinderAndUpperBound

private def wordOfFn {X : Type*} {n : ℕ} (φ : Fin (n + 1) → X) : FreeSemigroup X :=
  wordOfList (List.ofFn φ) (by simp)

private lemma length_wordOfFn {X : Type*} {n : ℕ} (φ : Fin (n + 1) → X) :
    (wordOfFn φ).length = n + 1 := by
  simp [wordOfFn]

private def wordOfFnEquiv (X : Type*) (n : ℕ) :
    (Fin (n + 1) → X) ≃ {w : FreeSemigroup X // w.length = n + 1} where
  toFun φ := ⟨wordOfFn φ, length_wordOfFn φ⟩
  invFun w i :=
    (wordToList w.1)[i.1]'(by rw [Combinatorics.length_wordToList, w.2]; exact i.2)
  left_inv φ := by
    ext i
    simp only [wordOfFn, Combinatorics.wordToList_wordOfList, List.getElem_ofFn]
  right_inv w := by
    ext1
    dsimp only
    apply Combinatorics.wordToList_injective
    refine List.ext_getElem
      (by
        rw [wordOfFn, Combinatorics.wordToList_wordOfList, List.length_ofFn,
          Combinatorics.length_wordToList, w.2])
      fun i _ _ ↦ ?_
    simp only [wordOfFn, Combinatorics.wordToList_wordOfList, List.getElem_ofFn]

private lemma isWordPrefix_apply_of_head {A : Type*} (f : Substitution A) (u : FreeSemigroup A) :
    IsWordPrefix (f (.of u.head)) (f u) := by
  have hpref : IsWordPrefix (.of u.head) u := by
    change Combinatorics.wordToList (.of u.head) <+: Combinatorics.wordToList u
    rw [Combinatorics.wordToList_of, Combinatorics.wordToList_def]
    exact ⟨u.tail, rfl⟩
  rcases isWordPrefix_iff_eq_or_exists_mul.mp hpref with hEq | ⟨c, hEq⟩
  · rw [← hEq]
    exact List.prefix_refl _
  · rw [hEq, map_mul, isWordPrefix_iff_eq_or_exists_mul]
    exact .inr ⟨f c, rfl⟩

private lemma finite_subtype_length_le {X : Type*} [Finite X] (m : ℕ) :
    Finite {u : FreeSemigroup X // u.length ≤ m} := by
  refine Finite.of_injective (fun u : {u : FreeSemigroup X // u.length ≤ m} ↦
    fun i : Fin m ↦ (wordToList u.1)[i.1]?) fun u₁ u₂ h ↦
      Subtype.ext <| Combinatorics.wordToList_injective ?_
  refine List.ext_getElem? fun k ↦ ?_
  rcases lt_or_ge k m with hk | hk
  · exact congrFun h ⟨k, hk⟩
  · rw [List.getElem?_eq_none (by rw [Combinatorics.length_wordToList]; exact u₁.2.trans hk),
      List.getElem?_eq_none (by rw [Combinatorics.length_wordToList]; exact u₂.2.trans hk)]

private lemma half_pow_le_exp_neg_one {m : ℕ} (hm : 2 ≤ m) :
    (1 / 2 : ℝ) ^ m ≤ Real.exp (-1) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2)]
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.exp (-1) := by
    calc (1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) * (1 / 2 : ℝ) := sq (1 / 2 : ℝ)
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_self_le_mul_self (by positivity) hhalf
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hm).trans hsq

private lemma logHausdorffGauge_half_pow {t : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    MeasureTheory.logHausdorffGauge t ((1 / 2 : ℝ) ^ m) =
      1 / ((m : ℝ) * Real.log 2) ^ t := by
  rw [MeasureTheory.logHausdorffGauge_of_pos_le (by positivity) (half_pow_le_exp_neg_one hm)]
  have hinv : (1 : ℝ) / (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ m := by
    rw [one_div_pow, one_div, one_div, inv_inv]
  rw [hinv, Real.log_pow]

private lemma nonempty_of_one_lt_substSetLength {A : Type*} {F : Set (Substitution A)}
    (hr : 1 < substSetLength F) : Nonempty A := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hemp : {n : ℕ | ∃ f ∈ F, ∃ a : A, (f (.of a)).length = n} = ∅ := by
    ext n
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro _ _ a
    exact False.elim (h.false a)
  rw [substSetLength_def, hemp, Nat.sInf_empty] at hr
  omega

/-- Over a finite alphabet `A` and finite set `F` of substitutions, the cylinders
`substCylinder F w a` indexed by words `w` of length `n + 1` and letters `a : A` cover
`infForwardLimitSet (Subsemigroup.closure F)`. -/
theorem infForwardLimitSet_subset_iUnion_substCylinder {A : Type*} [Finite A]
    {F : Set (Substitution A)} (hFfin : F.Finite) (n : ℕ) :
    infForwardLimitSet (Subsemigroup.closure F) ⊆
      ⋃ (w : {w : FreeSemigroup F // w.length = n + 1}) (a : A), substCylinder F w.1 a := by
  intro x hx
  rw [infForwardLimitSet_def, forwardLimitSet_def, ← infForwardLimitSetOf_def,
    mem_infForwardLimitSetOf_iff_mem_closure] at hx
  have instFinF : Finite F := hFfin.to_subtype
  have instFinShort : Finite {u : FreeSemigroup F // u.length ≤ n + 1} :=
    finite_subtype_length_le (n + 1)
  let shortLens : Set ℕ :=
    range fun p : {u : FreeSemigroup F // u.length ≤ n + 1} × A ↦
      (evalSubstWord F p.1.1 (.of p.2)).length
  have hshort_fin : shortLens.Finite := Set.finite_range _
  let M : ℕ := hshort_fin.toFinset.sup id + 1
  have hlt_M : ∀ (u : FreeSemigroup F), u.length ≤ n + 1 → ∀ c : A,
      (evalSubstWord F u (.of c)).length < M := fun u hu c ↦ by
    have hmem : (evalSubstWord F u (.of c)).length ∈ hshort_fin.toFinset :=
      hshort_fin.mem_toFinset.mpr ⟨(⟨u, hu⟩, c), rfl⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)
  obtain ⟨y, hy_orb, hdist_M⟩ := Metric.mem_closure_iff.mp hx ((1 / 2 : ℝ) ^ M) (by positivity)
  rcases mem_letterOrbit.mp hy_orb with ⟨s, hs_mem, b, -, rfl⟩
  rcases mem_closure_iff_exists_evalSubstWord.mp hs_mem with ⟨u, rfl⟩
  rw [Substitution.actExt_ofLetter] at hdist_M
  have hu_img_gt : M < (evalSubstWord F u (.of b)).length := by
    by_contra hle
    push Not at hle
    have hdist_u : dist (WordExt.finite (evalSubstWord F u (.of b))) (WordExt.infinite x) <
        (1 / 2 : ℝ) ^ (evalSubstWord F u (.of b)).length := by
      rw [dist_comm]
      exact hdist_M.trans_le (pow_le_pow_of_le_one (by positivity) (by norm_num) hle)
    exact nomatch WordExt.eq_finite_of_dist_lt hdist_u
  have hu_len_gt : n + 1 < u.length := by
    by_contra hle
    push Not at hle
    exact (hlt_M u hle b).not_gt hu_img_gt
  obtain ⟨w, v, hw_len, rfl⟩ := Combinatorics.exists_eq_mul_of_lt_length (Nat.succ_pos n) hu_len_gt
  let a : A := (evalSubstWord F v (.of b)).head
  refine mem_iUnion.mpr ⟨⟨w, hw_len⟩, mem_iUnion.mpr ⟨a, mem_substCylinder_iff.mpr fun i hi ↦ ?_⟩⟩
  have hi_le_M : i ≤ M := (hi.trans (hlt_M w hw_len.le a)).le
  have hcoord_eq : (WordExt.infinite x).coord i =
      (WordExt.finite (evalSubstWord F (w * v) (.of b))).coord i :=
    PiNat.apply_eq_of_dist_lt (by rwa [WordExt.dist_eq_piNat] at hdist_M) hi_le_M
  have hpref : wordToList (evalSubstWord F w (.of a)) <+:
      wordToList (evalSubstWord F (w * v) (.of b)) := by
    change IsWordPrefix (evalSubstWord F w (.of a)) (evalSubstWord F (w * v) (.of b))
    rw [map_mul, Combinatorics.Substitution.mul_apply]
    exact isWordPrefix_apply_of_head (evalSubstWord F w) (evalSubstWord F v (.of b))
  have hi_l : i < (wordToList (evalSubstWord F w (.of a))).length := by
    rwa [Combinatorics.length_wordToList]
  have hi_r : i < (wordToList (evalSubstWord F (w * v) (.of b))).length :=
    hi_l.trans_le hpref.length_le
  change (Combinatorics.WordExt.infinite x).coord i =
      (Combinatorics.WordExt.finite (evalSubstWord F (w * v) (.of b))).coord i at hcoord_eq
  rw [Combinatorics.WordExt.coord_infinite, Combinatorics.WordExt.coord_finite,
    List.getElem?_eq_getElem hi_r, ← hpref.getElem hi_l] at hcoord_eq
  exact Option.some.inj hcoord_eq

/-- Upper bound on the logarithmic Hausdorff dimension of `infForwardLimitSet` in
`(ℕ → A, PiNat.metricSpace)`: if `1 < substSetLength F`, then the logarithmic Hausdorff dimension is
at most `log_{substSetLength F} (Nat.card F)`. -/
theorem logDimH_infForwardLimitSet_le {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] {F : Set (Substitution A)} (hFfin : F.Finite) (hFne : F.Nonempty)
    (hr : 1 < substSetLength F) :
    @MeasureTheory.logDimH (ℕ → A) PiNat.metricSpace.toEMetricSpace
      (infForwardLimitSet (Subsemigroup.closure F)) ≤
      ENNReal.ofReal (Real.logb (substSetLength F) (Nat.card F)) := by
  let instMetPi : MetricSpace (ℕ → A) := PiNat.metricSpace
  borelize (ℕ → A)
  have instFinF : Finite F := hFfin.to_subtype
  have instNeF : Nonempty F := hFne.to_subtype
  have instNeA : Nonempty A := nonempty_of_one_lt_substSetLength hr
  classical
  let instFintypeA : Fintype A := Fintype.ofFinite A
  let instFintypeF : Fintype F := Fintype.ofFinite F
  have hs_pos : 0 < Nat.card F := Nat.card_pos
  have hcA_pos : 1 ≤ Fintype.card A := Fintype.card_pos
  rcases eq_or_lt_of_le hcA_pos with hcA_one | hcA_gt1
  · have hsubA : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hcA_one.symm.le
    have instSubPi : Subsingleton (ℕ → A) := inferInstance
    rw [(Set.subsingleton_of_subsingleton (s := infForwardLimitSet _)).logDimH_zero]
    exact zero_le
  · have hntA : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hcA_gt1
    set r : ℕ := substSetLength F
    set s : ℕ := Nat.card F
    have hs_card : Fintype.card F = s := Fintype.card_eq_nat_card
    have hcA_card : Fintype.card A = Nat.card A := Fintype.card_eq_nat_card
    rw [MeasureTheory.logDimH_le_iff]
    intro t ht
    have ht_pos : 0 < (t : ℝ) :=
      NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (zero_le.trans_lt ht))
    have hr_gt1 : (1 : ℝ) < r := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < r := zero_lt_one.trans hr_gt1
    have hs_rpos : (0 : ℝ) < s := by exact_mod_cast hs_pos
    have hlogb_nn : 0 ≤ Real.logb r s :=
      Real.logb_nonneg hr_gt1 (by exact_mod_cast hs_pos)
    have hlogb_lt : Real.logb r s < (t : ℝ) := by
      have htr := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.coe_ne_top).mpr ht
      rwa [ENNReal.toReal_ofReal hlogb_nn, ENNReal.coe_toReal] at htr
    have hq_lt : (s : ℝ) / (r : ℝ) ^ (t : ℝ) < 1 := by
      rw [Real.logb, div_lt_iff₀ (Real.log_pos hr_gt1), ← Real.log_rpow hr_pos] at hlogb_lt
      have hs_lt_rt : (s : ℝ) < (r : ℝ) ^ (t : ℝ) := by
        simpa only [Real.exp_log hs_rpos, Real.exp_log (Real.rpow_pos_of_pos hr_pos _)] using
          Real.exp_lt_exp.mpr hlogb_lt
      exact (div_lt_one (Real.rpow_pos_of_pos hr_pos _)).mpr hs_lt_rt
    have hq_nn : 0 ≤ (s : ℝ) / (r : ℝ) ^ (t : ℝ) :=
      div_nonneg hs_rpos.le (Real.rpow_nonneg hr_pos.le _)
    let ι : ℕ → Type _ := fun n ↦ (Fin (n + 1) → F) × A
    let cov : ∀ n : ℕ, ι n → Set (ℕ → A) :=
      fun n p ↦ substCylinder F (wordOfFnEquiv F n p.1).1 p.2
    let rad : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (r ^ (n + 1)))
    have hrad_tend : Tendsto rad atTop (𝓝 0) := by
      have hrpow : Tendsto (fun n : ℕ ↦ r ^ (n + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hr).comp (tendsto_add_atTop_nat 1)
      have hreal : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (r ^ (n + 1))) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hrpow
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    have hdiam_le : ∀ n : ℕ, ∀ p : ι n, Metric.ediam (cov n p) ≤ rad n := fun n p ↦ by
      have hed : Metric.ediam (cov n p) =
          (2⁻¹ : ℝ≥0∞) ^ (evalSubstWord F (wordOfFnEquiv F n p.1).1 (.of p.2)).length :=
        ediam_substCylinder_piNatMetricSpace F _ _
      have heq_ofReal : (2⁻¹ : ℝ≥0∞) ^
          (evalSubstWord F (wordOfFnEquiv F n p.1).1 (.of p.2)).length =
          ENNReal.ofReal ((1 / 2 : ℝ) ^
            (evalSubstWord F (wordOfFnEquiv F n p.1).1 (.of p.2)).length) := by
        rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      have hlen :
          r ^ (n + 1) ≤ (evalSubstWord F (wordOfFnEquiv F n p.1).1 (.of p.2)).length := by
        simpa only [(wordOfFnEquiv F n p.1).2] using
          pow_substSetLength_le_length_evalSubstWord F (wordOfFnEquiv F n p.1).1 p.2
      rw [hed, heq_ofReal]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by positivity) (by norm_num) hlen)
    have hcov : ∀ n : ℕ, infForwardLimitSet (Subsemigroup.closure F) ⊆ ⋃ p : ι n, cov n p :=
      fun n x hx ↦ by
        rcases mem_iUnion.mp (infForwardLimitSet_subset_iUnion_substCylinder hFfin n hx)
          with ⟨w, hxw⟩
        rcases mem_iUnion.mp hxw with ⟨a, hxa⟩
        exact mem_iUnion.mpr ⟨((wordOfFnEquiv F n).symm w, a), by simpa [cov] using hxa⟩
    rw [← nonpos_iff_eq_zero, MeasureTheory.logHausdorffMeasure_def,
      MeasureTheory.gaugeHausdorffMeasure_def]
    have hmk := MeasureTheory.Measure.mkMetric_le_liminf_sum
      (infForwardLimitSet (Subsemigroup.closure F)) rad hrad_tend cov
      (Eventually.of_forall hdiam_le) (Eventually.of_forall hcov)
      (MeasureTheory.gaugeWeight (MeasureTheory.logHausdorffGauge (t : ℝ)))
    let maj : ℕ → ℝ := fun n ↦
      (Nat.card A : ℝ) / (Real.log 2) ^ (t : ℝ) * ((s : ℝ) / (r : ℝ) ^ (t : ℝ)) ^ (n + 1)
    have hsum_le : ∀ n : ℕ,
        (∑ p : ι n, MeasureTheory.gaugeWeight (MeasureTheory.logHausdorffGauge (t : ℝ))
          (Metric.ediam (cov n p))) ≤ ENNReal.ofReal (maj n) := fun n ↦ by
      have hm_ge2 : 2 ≤ r ^ (n + 1) :=
        calc 2 ≤ r ^ 1 := by rw [pow_one]; omega
          _ ≤ r ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos n)
      have hterm : ∀ p : ι n,
          MeasureTheory.gaugeWeight (MeasureTheory.logHausdorffGauge (t : ℝ))
            (Metric.ediam (cov n p)) ≤
            ENNReal.ofReal (1 / (((r ^ (n + 1) : ℕ) : ℝ) * Real.log 2) ^ (t : ℝ)) := fun p ↦ by
        calc MeasureTheory.gaugeWeight (MeasureTheory.logHausdorffGauge (t : ℝ))
              (Metric.ediam (cov n p))
            ≤ MeasureTheory.gaugeWeight (MeasureTheory.logHausdorffGauge (t : ℝ)) (rad n) :=
              MeasureTheory.gaugeWeight_mono (MeasureTheory.monotoneOn_logHausdorffGauge ht_pos)
                (hdiam_le n p)
          _ = ENNReal.ofReal (MeasureTheory.logHausdorffGauge (t : ℝ)
                ((1 / 2 : ℝ) ^ (r ^ (n + 1)))) :=
              MeasureTheory.gaugeWeight_ofReal_pos _ (by positivity)
          _ = ENNReal.ofReal (1 / (((r ^ (n + 1) : ℕ) : ℝ) * Real.log 2) ^ (t : ℝ)) := by
              rw [logHausdorffGauge_half_pow hm_ge2]
      calc (∑ p : ι n, MeasureTheory.gaugeWeight (MeasureTheory.logHausdorffGauge (t : ℝ))
              (Metric.ediam (cov n p)))
          ≤ ∑ _ : ι n, ENNReal.ofReal (1 / (((r ^ (n + 1) : ℕ) : ℝ) * Real.log 2) ^ (t : ℝ)) :=
            Finset.sum_le_sum fun p _ ↦ hterm p
        _ = (Fintype.card (ι n) : ℝ≥0∞) *
              ENNReal.ofReal (1 / (((r ^ (n + 1) : ℕ) : ℝ) * Real.log 2) ^ (t : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ENNReal.ofReal (maj n) := by
            have hcard_ι :
                (Fintype.card (ι n) : ℝ) = (s : ℝ) ^ (n + 1) * (Nat.card A : ℝ) := by
              change (Fintype.card ((Fin (n + 1) → F) × A) : ℝ) = _
              rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hs_card, hcA_card]
              push_cast
              rfl
            rw [← ENNReal.ofReal_natCast (Fintype.card (ι n)),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard_ι]
            congr 1
            have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
            have hr_pow_eq : (((r ^ (n + 1) : ℕ) : ℝ) * Real.log 2) ^ (t : ℝ) =
                ((r : ℝ) ^ (t : ℝ)) ^ (n + 1) * (Real.log 2) ^ (t : ℝ) := by
              rw [Nat.cast_pow, Real.mul_rpow (pow_nonneg hr_pos.le _) hlog2_pos.le,
                ← Real.rpow_natCast (r : ℝ) (n + 1), ← Real.rpow_mul hr_pos.le,
                mul_comm ((n + 1 : ℕ) : ℝ) (t : ℝ), Real.rpow_mul hr_pos.le, Real.rpow_natCast]
            rw [hr_pow_eq]
            dsimp [maj]
            rw [div_pow]
            have hrt_ne : ((r : ℝ) ^ (t : ℝ)) ^ (n + 1) ≠ 0 :=
              pow_ne_zero _ (Real.rpow_pos_of_pos hr_pos _).ne'
            have hlog2_ne : (Real.log 2) ^ (t : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog2_pos _).ne'
            field_simp [hrt_ne, hlog2_ne]
    have hmaj_tend : Tendsto (fun n ↦ ENNReal.ofReal (maj n)) atTop (𝓝 0) := by
      have hreal : Tendsto maj atTop (𝓝 0) := by
        simpa only [maj, Function.comp_def, mul_zero] using tendsto_const_nhds.mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).comp (tendsto_add_atTop_nat 1))
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    calc MeasureTheory.Measure.mkMetric
          (MeasureTheory.gaugeWeight (MeasureTheory.logHausdorffGauge (t : ℝ)))
          (infForwardLimitSet (Subsemigroup.closure F))
        ≤ liminf (fun n ↦ ∑ p : ι n,
            MeasureTheory.gaugeWeight (MeasureTheory.logHausdorffGauge (t : ℝ))
              (Metric.ediam (cov n p))) atTop := hmk
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (maj n)) atTop :=
          liminf_le_liminf (Eventually.of_forall hsum_le)
            (by isBoundedDefault) (by isBoundedDefault)
      _ = 0 := hmaj_tend.liminf_eq

/-- Upper bound on the logarithmic Hausdorff dimension of the forward limit set: for any finite
nonempty substitution family `F` over a finite alphabet `A` with `1 < substSetLength F`, the
forward limit set of `Subsemigroup.closure F` has logarithmic Hausdorff dimension at most
`log_{substSetLength F} (Nat.card F)`. -/
theorem logDimH_forwardLimitSet_le {A : Type*} [Finite A]
    {F : Set (Substitution A)} (hFfin : F.Finite) (hFne : F.Nonempty)
    (hr : 1 < substSetLength F) :
    MeasureTheory.logDimH (forwardLimitSet (Subsemigroup.closure F)) ≤
      ENNReal.ofReal (Real.logb (substSetLength F) (Nat.card F)) := by
  let instTopA : TopologicalSpace A := ⊥
  have instDiscA : DiscreteTopology A := ⟨rfl⟩
  let instMetPi : MetricSpace (ℕ → A) := PiNat.metricSpace
  have hiso : Isometry (WordExt.infinite (A := A)) := WordExt.isometry_infinite
  have himg : WordExt.infinite '' infForwardLimitSet (Subsemigroup.closure F) =
      forwardLimitSet (Subsemigroup.closure F) := by
    rw [infForwardLimitSet_def, forwardLimitSet_def, ← infForwardLimitSetOf_def,
      image_infinite_infForwardLimitSetOf]
  rw [← himg, hiso.logDimH_image]
  exact logDimH_infForwardLimitSet_le hFfin hFne hr

/-- For any finite nonempty substitution family `F` over a finite alphabet `A` with
`1 < substSetLength F`, the forward limit set of `Subsemigroup.closure F` has classical
Hausdorff dimension `0`. -/
theorem dimH_forwardLimitSet_eq_zero_of_one_lt_substSetLength {A : Type*} [Finite A]
    {F : Set (Substitution A)} (hFfin : F.Finite) (hFne : F.Nonempty)
    (hr : 1 < substSetLength F) :
    dimH (forwardLimitSet (Subsemigroup.closure F)) = 0 :=
  MeasureTheory.dimH_eq_zero_of_logDimH_lt_top
    ((logDimH_forwardLimitSet_le hFfin hFne hr).trans_lt ENNReal.ofReal_lt_top)

end CylinderAndUpperBound

/-! ### 3. Fibonacci Pair Specialization -/

section FibonacciPair

/-- Fibonacci substitution `0 ↦ 01`, `1 ↦ 0` on `Bool`. -/
@[expose] def fibDimF : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦
    match b with
    | false => .of false * .of true
    | true => .of false

/-- Definitional unfolding of `fibDimF`. -/
theorem fibDimF_def :
    fibDimF = Substitution.ofLetterMap fun b ↦
      match b with
      | false => .of false * .of true
      | true => .of false := rfl

@[simp, grind =]
theorem fibDimF_of_false : fibDimF (.of false) = .of false * .of true := rfl

@[simp, grind =]
theorem fibDimF_of_true : fibDimF (.of true) = .of false := rfl

/-- Companion Fibonacci substitution `0 ↦ 10`, `1 ↦ 0` on `Bool`. -/
@[expose] def fibDimG : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦
    match b with
    | false => .of true * .of false
    | true => .of false

/-- Definitional unfolding of `fibDimG`. -/
theorem fibDimG_def :
    fibDimG = Substitution.ofLetterMap fun b ↦
      match b with
      | false => .of true * .of false
      | true => .of false := rfl

@[simp, grind =]
theorem fibDimG_of_false : fibDimG (.of false) = .of true * .of false := rfl

@[simp, grind =]
theorem fibDimG_of_true : fibDimG (.of true) = .of false := rfl

/-- The generating pair `{fibDimF, fibDimG}` has substitution-set length `1`. -/
theorem substSetLength_fibDimPair :
    substSetLength ({fibDimF, fibDimG} : Set (Substitution Bool)) = 1 := by
  refine le_antisymm ?_ (one_le_substSetLength ⟨fibDimF, by simp⟩)
  exact (substSetLength_le (by simp : fibDimF ∈ ({fibDimF, fibDimG} : Set _)) true).trans_eq
    (by simp [FreeSemigroup.length_of])

/-- Squared Fibonacci generating family `{f², f ∘ g, g ∘ f, g²}` of length `2` and cardinality `4`.
-/
@[expose] def fibPairSq : Set (Substitution Bool) :=
  {fibDimF * fibDimF, fibDimF * fibDimG, fibDimG * fibDimF, fibDimG * fibDimG}

/-- Definitional unfolding of `fibPairSq`. -/
theorem fibPairSq_def :
    fibPairSq =
      {fibDimF * fibDimF, fibDimF * fibDimG, fibDimG * fibDimF, fibDimG * fibDimG} := rfl

/-- The squared Fibonacci family `fibPairSq` has substitution-set length `2`. -/
theorem substSetLength_fibPairSq : substSetLength fibPairSq = 2 := by
  apply le_antisymm
  · have hmem : fibDimF * fibDimF ∈ fibPairSq := by simp [fibPairSq_def]
    exact (substSetLength_le hmem true).trans_eq (by
      simp [FreeSemigroup.length_mul, FreeSemigroup.length_of])
  · have hne : fibPairSq.Nonempty := ⟨fibDimF * fibDimF, by simp [fibPairSq_def]⟩
    obtain ⟨h, hh, b, hlen⟩ := exists_length_eq_substSetLength hne
    rw [← hlen]
    rw [fibPairSq_def] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> cases b <;>
      simp [FreeSemigroup.length_mul, FreeSemigroup.length_of]

/-- The squared Fibonacci family `fibPairSq` consists of `4` distinct substitutions. -/
theorem card_fibPairSq : Nat.card fibPairSq = 4 := by
  have h12 : fibDimF * fibDimF ≠ fibDimF * fibDimG := fun h ↦ by
    have heq := congrArg (fun s : Substitution Bool ↦ wordToList (s (.of false))) h
    simp at heq
  have h13 : fibDimF * fibDimF ≠ fibDimG * fibDimF := fun h ↦ by
    have heq := congrArg (fun s : Substitution Bool ↦ wordToList (s (.of true))) h
    simp at heq
  have h14 : fibDimF * fibDimF ≠ fibDimG * fibDimG := fun h ↦ by
    have heq := congrArg (fun s : Substitution Bool ↦ wordToList (s (.of true))) h
    simp at heq
  have h23 : fibDimF * fibDimG ≠ fibDimG * fibDimF := fun h ↦ by
    have heq := congrArg (fun s : Substitution Bool ↦ wordToList (s (.of true))) h
    simp at heq
  have h24 : fibDimF * fibDimG ≠ fibDimG * fibDimG := fun h ↦ by
    have heq := congrArg (fun s : Substitution Bool ↦ wordToList (s (.of true))) h
    simp at heq
  have h34 : fibDimG * fibDimF ≠ fibDimG * fibDimG := fun h ↦ by
    have heq := congrArg (fun s : Substitution Bool ↦ wordToList (s (.of false))) h
    simp at heq
  rw [Nat.card_coe_set_eq, fibPairSq_def, Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
    Set.ncard_insert_of_notMem (by simp [h23, h24]), Set.ncard_insert_of_notMem (by simp [h34]),
    Set.ncard_singleton]

private lemma eq_of_word_of_length_eq_one {X : Type*} {w : FreeSemigroup X} (hw : w.length = 1) :
    w = .of w.head :=
  FreeSemigroup.recOnMul w (fun _ _ ↦ rfl)
    (fun _ v _ _ h ↦ by
      rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at h
      have hv : 1 ≤ v.length := by
        rw [← Combinatorics.length_wordToList]
        exact List.length_pos_iff.mpr (Combinatorics.wordToList_ne_nil v)
      omega) hw

private lemma pair_mul_mem_fibPairSq {f g : Substitution Bool}
    (hf : f ∈ ({fibDimF, fibDimG} : Set (Substitution Bool)))
    (hg : g ∈ ({fibDimF, fibDimG} : Set (Substitution Bool))) :
    f * g ∈ fibPairSq := by
  rw [fibPairSq_def]
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> simp

private lemma exists_word_fibPairSq_of_length_ge_two
    (w : FreeSemigroup ({fibDimF, fibDimG} : Set _)) (hw : 2 ≤ w.length) :
    (∃ w₂ : FreeSemigroup fibPairSq,
      w₂.length = w.length / 2 ∧ evalSubstWord _ w = evalSubstWord fibPairSq w₂) ∨
    (∃ (w₂ : FreeSemigroup fibPairSq) (h : Substitution Bool),
      h ∈ ({fibDimF, fibDimG} : Set _) ∧ w₂.length = w.length / 2 ∧
        evalSubstWord _ w = evalSubstWord fibPairSq w₂ * h) := by
  generalize hm : w.length = m at hw
  induction m using Nat.strongRecOn generalizing w with
  | ind m ih =>
    rcases eq_or_lt_of_le hw with rfl | hm_gt2
    · obtain ⟨u₁, u₂, hu₁, rfl⟩ :=
        Combinatorics.exists_eq_mul_of_lt_length Nat.one_pos (by omega : 1 < w.length)
      have hu₂ : u₂.length = 1 := by rw [FreeSemigroup.length_mul, hu₁] at hm; omega
      rw [eq_of_word_of_length_eq_one hu₁, eq_of_word_of_length_eq_one hu₂]
      let sq : fibPairSq := ⟨u₁.head.1 * u₂.head.1, pair_mul_mem_fibPairSq u₁.head.2 u₂.head.2⟩
      exact .inl ⟨.of sq, by simp [FreeSemigroup.length_of], by simp [sq, map_mul]⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_gt2) with rfl | hm_gt3
      · obtain ⟨u₁, rest, hu₁, rfl⟩ :=
          Combinatorics.exists_eq_mul_of_lt_length Nat.one_pos (by omega : 1 < w.length)
        have hrest_len : rest.length = 2 := by rw [FreeSemigroup.length_mul, hu₁] at hm; omega
        obtain ⟨u₂, u₃, hu₂, rfl⟩ :=
          Combinatorics.exists_eq_mul_of_lt_length Nat.one_pos (by omega : 1 < rest.length)
        have hu₃ : u₃.length = 1 := by rw [FreeSemigroup.length_mul, hu₂] at hrest_len; omega
        rw [eq_of_word_of_length_eq_one hu₁, eq_of_word_of_length_eq_one hu₂,
          eq_of_word_of_length_eq_one hu₃]
        let sq : fibPairSq := ⟨u₁.head.1 * u₂.head.1, pair_mul_mem_fibPairSq u₁.head.2 u₂.head.2⟩
        exact .inr ⟨.of sq, u₃.head.1, u₃.head.2, by simp [FreeSemigroup.length_of],
          by simp [sq, map_mul, mul_assoc]⟩
      · obtain ⟨u₁₂, rest, hu₁₂, rfl⟩ :=
          Combinatorics.exists_eq_mul_of_lt_length (by omega : 0 < 2) (by omega : 2 < w.length)
        have hrest_len : rest.length = m - 2 := by
          rw [FreeSemigroup.length_mul, hu₁₂] at hm; omega
        obtain ⟨u₁, u₂, hu₁, rfl⟩ :=
          Combinatorics.exists_eq_mul_of_lt_length Nat.one_pos (by omega : 1 < u₁₂.length)
        have hu₂ : u₂.length = 1 := by rw [FreeSemigroup.length_mul, hu₁] at hu₁₂; omega
        rw [eq_of_word_of_length_eq_one hu₁, eq_of_word_of_length_eq_one hu₂]
        let sq : fibPairSq := ⟨u₁.head.1 * u₂.head.1, pair_mul_mem_fibPairSq u₁.head.2 u₂.head.2⟩
        rcases ih (m - 2) (by omega) rest hrest_len (by omega) with
          ⟨w₂, hw₂_len, hw₂_eq⟩ | ⟨w₂, h, hh, hw₂_len, hw₂_eq⟩
        · refine .inl ⟨.of sq * w₂, ?_, ?_⟩
          · rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, hw₂_len]; omega
          · simp [sq, map_mul, hw₂_eq, mul_assoc]
        · refine .inr ⟨.of sq * w₂, h, hh, ?_, ?_⟩
          · rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, hw₂_len]; omega
          · simp [sq, map_mul, hw₂_eq, mul_assoc]

private lemma length_evalSubstWord_fibDimPair_le (w : FreeSemigroup ({fibDimF, fibDimG} : Set _))
    (b : Bool) :
    (evalSubstWord ({fibDimF, fibDimG} : Set _) w (.of b)).length ≤ 2 ^ w.length := by
  have hstep : ∀ {f : Substitution Bool}, f ∈ ({fibDimF, fibDimG} : Set _) →
      ∀ u : FreeSemigroup Bool, (f u).length ≤ 2 * u.length := by
    intro f hf u
    refine FreeSemigroup.recOnMul u
      (fun c ↦ by
        rcases hf with rfl | rfl <;> cases c <;>
          simp [FreeSemigroup.length_mul, FreeSemigroup.length_of])
      fun c v _ ih ↦ by
        have hc : (f (.of c)).length ≤ 2 := by
          rcases hf with rfl | rfl <;> cases c <;>
            simp [FreeSemigroup.length_mul, FreeSemigroup.length_of]
        rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_mul, FreeSemigroup.length_of]
        omega
  refine FreeSemigroup.recOnMul w
    (fun f ↦ by simpa [FreeSemigroup.length_of] using hstep f.2 (.of b))
    fun f v _ ih ↦ by
      rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, Nat.add_comm 1, pow_succ,
        Nat.mul_comm _ 2, map_mul, evalSubstWord_of, Combinatorics.Substitution.mul_apply]
      exact (hstep f.2 _).trans (Nat.mul_le_mul_left 2 ih)

/-- The substitution semigroups generated by `{fibDimF, fibDimG}` and by `fibPairSq` have the same
forward limit set. -/
theorem forwardLimitSet_closure_fibDimPair_eq_fibPairSq :
    forwardLimitSet (Subsemigroup.closure ({fibDimF, fibDimG} : Set (Substitution Bool))) =
      forwardLimitSet (Subsemigroup.closure fibPairSq) := by
  let F₁ : Set (Substitution Bool) := {fibDimF, fibDimG}
  apply Subset.antisymm
  · intro u hu
    rw [forwardLimitSet_def, forwardLimitSetOf_eq_closure_inter_range_infinite] at hu ⊢
    rcases hu with ⟨hcl, ⟨x, rfl⟩⟩
    refine ⟨?_, ⟨x, rfl⟩⟩
    have hx_inf : x ∈ infForwardLimitSetOf (Subsemigroup.closure F₁) univ :=
      mem_infForwardLimitSetOf_iff_mem_closure.mpr hcl
    rcases mem_infForwardLimitSetOf_iff_exists_tendsto.mp hx_inf with ⟨a, -, seq, hseq, hlim⟩
    choose w hw_eq using fun n ↦ mem_closure_iff_exists_evalSubstWord.mp (hseq n)
    have hlim_w : Tendsto (fun n ↦ WordExt.finite (evalSubstWord F₁ (w n) (.of a)))
        atTop (𝓝 (.infinite x)) := by
      simpa only [← hw_eq, Substitution.actExt_ofLetter] using hlim
    have hlen_img : Tendsto (fun n ↦ (evalSubstWord F₁ (w n) (.of a)).length) atTop atTop :=
      WordExt.tendsto_length_atTop_of_tendsto_infinite hlim_w
    have hw_len_atTop : Tendsto (fun n ↦ (w n).length) atTop atTop := by
      refine tendsto_atTop.mpr fun K ↦ ?_
      filter_upwards [hlen_img.eventually_ge_atTop (2 ^ K + 1)] with n hn
      dsimp only [F₁] at hn
      by_contra hlt
      have hle_K : (w n).length ≤ K := by omega
      have hub := (length_evalSubstWord_fibDimPair_le (w n) a).trans
        (Nat.pow_le_pow_right (by omega) hle_K)
      omega
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hw_len_atTop.eventually_ge_atTop 2)
    have hex_approx : ∀ n : ℕ, ∃ y ∈ letterOrbit (Subsemigroup.closure fibPairSq) univ,
        dist (WordExt.finite (evalSubstWord F₁ (w (n + N)) (.of a))) y ≤
          (1 / 2 : ℝ) ^ (2 ^ ((w (n + N)).length / 2)) := fun n ↦ by
      rcases exists_word_fibPairSq_of_length_ge_two (w (n + N)) (hN (n + N) (Nat.le_add_left N n))
        with ⟨w₂, _, hw₂_eq⟩ | ⟨w₂, h, _, hw₂_len, hw₂_eq⟩
      · refine ⟨(evalSubstWord fibPairSq w₂).actExt (.ofLetter a),
          mem_letterOrbit.mpr ⟨evalSubstWord fibPairSq w₂,
            evalSubstWord_mem_closure fibPairSq w₂, a, trivial, rfl⟩, ?_⟩
        rw [Substitution.actExt_ofLetter]
        dsimp only [F₁]
        rw [hw₂_eq, dist_self]
        positivity
      · let b : Bool := (h (.of a)).head
        refine ⟨(evalSubstWord fibPairSq w₂).actExt (.ofLetter b),
          mem_letterOrbit.mpr ⟨evalSubstWord fibPairSq w₂,
            evalSubstWord_mem_closure fibPairSq w₂, b, trivial, rfl⟩, ?_⟩
        have hlhs : WordExt.finite (evalSubstWord F₁ (w (n + N)) (.of a)) =
            (evalSubstWord fibPairSq w₂).actExt (WordExt.finite (h (.of a))) := by
          dsimp only [F₁]
          rw [hw₂_eq, Combinatorics.Substitution.mul_apply]
          exact (Combinatorics.Substitution.actExt_finite _ _).symm
        rw [hlhs]
        have hd := (evalSubstWord fibPairSq w₂).dist_actExt_le_two_pow_length
          (u := .finite (h (.of a))) (v := .ofLetter b) rfl
        have hfirst_b : (WordExt.finite (h (.of a))).firstLetter = b :=
          Combinatorics.WordExt.firstLetter_finite (h (.of a))
        rw [hfirst_b, ← one_div_pow] at hd
        have hlen_ge : 2 ^ ((w (n + N)).length / 2) ≤
            (evalSubstWord fibPairSq w₂ (.of b)).length := by
          simpa only [substSetLength_fibPairSq, hw₂_len] using
            pow_substSetLength_le_length_evalSubstWord fibPairSq w₂ b
        exact hd.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hlen_ge)
    choose approx happrox_mem happrox_dist using hex_approx
    have hdiv_atTop : Tendsto (fun n ↦ 2 ^ ((w (n + N)).length / 2)) atTop atTop := by
      have hhalf : Tendsto (fun n ↦ (w (n + N)).length / 2) atTop atTop := by
        refine tendsto_atTop.mpr fun K ↦ ?_
        filter_upwards [(hw_len_atTop.comp (tendsto_add_atTop_nat N)).eventually_ge_atTop (2 * K)]
          with n hn
        dsimp at hn
        omega
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hhalf
    have hdist_zero : Tendsto
        (fun n ↦ dist (approx n) (WordExt.finite (evalSubstWord F₁ (w (n + N)) (.of a))))
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ by rw [dist_comm]; exact happrox_dist n)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hdiv_atTop)
    have hlim_shift : Tendsto (fun n ↦ WordExt.finite (evalSubstWord F₁ (w (n + N)) (.of a)))
        atTop (𝓝 (.infinite x)) := hlim_w.comp (tendsto_add_atTop_nat N)
    have happrox_lim : Tendsto approx atTop (𝓝 (.infinite x)) := by
      rw [Metric.tendsto_nhds] at hlim_shift ⊢
      intro ε hε
      filter_upwards [hdist_zero.eventually (gt_mem_nhds (half_pos hε)),
        hlim_shift (ε / 2) (half_pos hε)] with n hd1 hd2
      exact (dist_triangle _ _ _).trans_lt ((add_lt_add hd1 hd2).trans_eq (add_halves ε))
    exact mem_closure_of_tendsto happrox_lim (Eventually.of_forall happrox_mem)
  · have hsub_semi : Subsemigroup.closure fibPairSq ≤ Subsemigroup.closure F₁ :=
      Subsemigroup.closure_le.mpr fun h hh ↦ by
        rw [fibPairSq_def] at hh
        have hf : fibDimF ∈ Subsemigroup.closure F₁ := Subsemigroup.subset_closure (by simp [F₁])
        have hg : fibDimG ∈ Subsemigroup.closure F₁ := Subsemigroup.subset_closure (by simp [F₁])
        rcases hh with rfl | rfl | rfl | rfl <;> exact mul_mem ‹_› ‹_›
    have horb_sub : letterOrbit (Subsemigroup.closure fibPairSq) univ ⊆
        letterOrbit (Subsemigroup.closure F₁) univ := by
      intro v hv
      rcases mem_letterOrbit.mp hv with ⟨s, hs, a, ha, rfl⟩
      exact mem_letterOrbit.mpr ⟨s, hsub_semi hs, a, ha, rfl⟩
    rw [forwardLimitSet_def, forwardLimitSet_def, forwardLimitSetOf_eq_closure_inter_range_infinite,
      forwardLimitSetOf_eq_closure_inter_range_infinite]
    exact inter_subset_inter_left _ (closure_mono horb_sub)

/-- The forward limit set of the Fibonacci substitution semigroup generated by `{fibDimF, fibDimG}`
has logarithmic Hausdorff dimension at most `2`. -/
theorem logDimH_forwardLimitSet_closure_fibDimPair_le :
    MeasureTheory.logDimH
      (forwardLimitSet (Subsemigroup.closure ({fibDimF, fibDimG} : Set (Substitution Bool)))) ≤
      2 := by
  rw [forwardLimitSet_closure_fibDimPair_eq_fibPairSq]
  have hfin : fibPairSq.Finite := by
    rw [fibPairSq_def]
    exact (((finite_singleton _).insert _).insert _).insert _
  have hne : fibPairSq.Nonempty := ⟨fibDimF * fibDimF, by simp [fibPairSq_def]⟩
  have hle := logDimH_forwardLimitSet_le hfin hne (by rw [substSetLength_fibPairSq]; omega)
  rw [substSetLength_fibPairSq, card_fibPairSq, Nat.cast_ofNat, Nat.cast_ofNat] at hle
  have hlog : Real.logb (2 : ℝ) (4 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [Real.logb, h4, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  rwa [hlog, ENNReal.ofReal_ofNat] at hle

end FibonacciPair

end Papers.arxiv_2305_00078
