module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16897.Model

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2306_16897.LawInvariance
import TauCeti.Probability.Independence.InfinitePi

/-!
# Finite-Time Survival Recursions and Disproofs of Printed Formulas

Repaired inductive recursions for real-valued and integer-valued finite-time survival probabilities
together with explicit `Measure.infinitePi` counterexamples refuting the printed unguarded formulas.

## Main declarations

- `finSurvProb_one_eq`, `finSurvProb_two_eq`, `finSurvProb_succ_eq`,
  `finSurvProb_succ_eq_of_step_iid`: repaired inductive finite-time survival integral recursions.
- `intFinSurvProb_one_eq`, `intFinSurvProb_succ_eq`: repaired integer finite-time survival
  recursions with upper summation limit `u - 1`.
- `finSurvProb_three_counterexample`, `intFinSurvProb_two_counterexample`: counterexamples on
  canonical `Measure.infinitePi` product spaces satisfying net profit.

## Source correspondence

All references are to `sn-article.tex`:
- Proposition `\ref{thm:fin_time}` (lines 246–254, 548–563): `finSurvProb_one_eq`,
  `finSurvProb_two_eq`, `finSurvProb_succ_eq`, `finSurvProb_three_counterexample`.
- Corollary `\ref{cor:fin_t}` (lines 262–269, 565–573): `intFinSurvProb_one_eq`,
  `intFinSurvProb_succ_eq`, `intFinSurvProb_two_counterexample`.

## Formalization Notes

1. Proposition `\ref{thm:fin_time}` omits intermediate survival constraints `Z_1 + ... + Z_k < u`
   for `1 ≤ k < T` when `T ≥ 3`. Repaired inductively in `finSurvProb_succ_eq` and refuted at
   `T = 3` in `finSurvProb_three_counterexample`.
2. Corollary `\ref{cor:fin_t}` prints upper summation limit `u + 1` instead of `u - 1`. Repaired
   in `intFinSurvProb_succ_eq` and refuted at `u = 0, T = 2` in `intFinSurvProb_two_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal MeasureTheory


/-! ### 2. Finite-time survival recursions and source discrepancy disproofs -/

section FiniteTimeRecursion

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One-step finite-time survival probability `finSurvProb P X θ c u 1 = μZ.real (Set.Iio u)`. -/
theorem finSurvProb_one_eq (P : Measure Ω) {X θ : ℕ → Ω → ℝ} {c : ℝ}
    (hm : AEMeasurable (fun ω ↦ X 0 ω - c * θ 0 ω) P) (u : ℝ) :
    finSurvProb P X θ c u 1 = (P.map fun ω ↦ X 0 ω - c * θ 0 ω).real (Set.Iio u) := by
  have hpre : {ω | ∀ n ∈ Finset.Icc 1 1, ∑ i ∈ Finset.range n, (X i ω - c * θ i ω) < u} =
      (fun ω ↦ X 0 ω - c * θ 0 ω) ⁻¹' Set.Iio u := by ext ω; simp
  rw [finSurvProb_def, hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hm measurableSet_Iio]


/-- Repaired finite-time survival integral at the increment level:
`finSurvProb P X θ c u (T + 1) = ∫ x in Set.Iio u, finSurvProb P X θ c (u - x) T ∂μZ`. -/
theorem finSurvProb_succ_eq_of_step_iid (P : Measure Ω) {X θ : ℕ → Ω → ℝ} {c : ℝ}
    (hZ : iIndepFun (fun n ω ↦ X n ω - c * θ n ω) P)
    (hidZ : ∀ n, IdentDistrib (fun ω ↦ X n ω - c * θ n ω) (fun ω ↦ X 0 ω - c * θ 0 ω) P P)
    (u : ℝ) (T : ℕ) :
    finSurvProb P X θ c u (T + 1) =
      ∫ x in Set.Iio u, finSurvProb P X θ c (u - x) T ∂(P.map fun ω ↦ X 0 ω - c * θ 0 ω) := by
  have := hZ.isProbabilityMeasure
  let Z : ℕ → Ω → ℝ := fun n ω ↦ X n ω - c * θ n ω
  let μZ : Measure ℝ := P.map (Z 0)
  have hmZ : ∀ n, AEMeasurable (Z n) P := fun n ↦ (hidZ n).aemeasurable_fst
  have : IsProbabilityMeasure μZ := ⟨by rw [Measure.map_apply_of_aemeasurable (hmZ 0) .univ]; simp⟩
  let W : Ω → ℕ → ℝ := fun ω n ↦ Z (n + 1) ω
  have hmW : AEMeasurable W P := aemeasurable_pi_iff.2 fun n ↦ hmZ (n + 1)
  have hshift_law : P.map W = P.map (fun ω n ↦ Z n ω) := map_tail_eq_of_iid hZ hidZ
  have hmap_pair : P.map (fun ω ↦ (Z 0 ω, W ω)) = μZ.prod (P.map W) :=
    (indepFun_head_tail_of_iIndepFun hZ hmZ).map_prod_eq_prod_map_map (hmZ 0) hmW
  let B : Set (ℝ × (ℕ → ℝ)) :=
    {p | p.1 < u ∧ ∀ m ∈ Finset.Icc 1 T, p.1 + ∑ j ∈ Finset.range m, p.2 j < u}
  have hB : MeasurableSet B := by
    have heq : B = {p : ℝ × (ℕ → ℝ) | p.1 < u} ∩
        ⋂ m ∈ Finset.Icc 1 T, {p : ℝ × (ℕ → ℝ) | p.1 + ∑ j ∈ Finset.range m, p.2 j < u} := by
      ext p; simp [B]
    rw [heq]
    exact (measurableSet_lt measurable_fst measurable_const).inter <|
      Finset.measurableSet_biInter _ fun m _ ↦ measurableSet_lt
        (measurable_fst.add
          (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd))
        measurable_const
  have hpre : {ω | ∀ n ∈ Finset.Icc 1 (T + 1), ∑ i ∈ Finset.range n, Z i ω < u} =
      (fun ω ↦ (Z 0 ω, W ω)) ⁻¹' B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, Finset.mem_Icc]
    refine ⟨fun h ↦ ⟨by simpa using h 1 ⟨le_rfl, Nat.succ_pos T⟩, fun m hm ↦ ?_⟩, ?_⟩
    · have h' := h (m + 1) ⟨Nat.le_add_left 1 m, Nat.succ_le_succ hm.2⟩
      rw [Finset.sum_range_succ', add_comm] at h'
      exact h'
    · rintro ⟨h0, htail⟩ n hn
      rcases Nat.eq_or_lt_of_le hn.1 with rfl | hgt
      · simpa using h0
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [Finset.sum_range_succ', add_comm]
        exact htail m ⟨by omega, Nat.lt_succ_iff.mp hn.2⟩
  have hP_eq : P {ω | ∀ n ∈ Finset.Icc 1 (T + 1), ∑ i ∈ Finset.range n, Z i ω < u} =
      ∫⁻ x in Set.Iio u, ENNReal.ofReal (finSurvProb P X θ c (u - x) T) ∂μZ := by
    rw [hpre, ← Measure.map_apply_of_aemeasurable ((hmZ 0).prodMk hmW) hB, hmap_pair,
      Measure.prod_apply hB, ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x < u
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 hx), hshift_law]
      have hslice : Prod.mk x ⁻¹' B =
          {w : ℕ → ℝ | ∀ m ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range m, w j < u - x} := by
        ext w; simp [B, hx, lt_sub_iff_add_lt']
      rw [hslice, Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hmZ)
        (measurableSet_finSurvSeq (u - x) T)]
      simp [finSurvProb_def, measureReal_def]
    · have hslice : Prod.mk x ⁻¹' B = ∅ := by ext w; simp [B, hx]
      rw [Set.indicator_of_notMem (Set.mem_Iio.not.2 hx), hslice, measure_empty]
  let g : ℝ → ℝ := fun x ↦ finSurvProb P X θ c (u - x) T
  have hg_anti : Antitone g := fun _ _ hab ↦ finSurvProb_mono P X θ c T (sub_le_sub_left hab u)
  have hint_eq := integral_eq_lintegral_of_nonneg_ae (μ := μZ.restrict (Set.Iio u))
    (ae_of_all _ fun x ↦ finSurvProb_nonneg _ _ _ _ _ _) hg_anti.measurable.aestronglyMeasurable
  rw [finSurvProb_def, measureReal_def, hP_eq]
  change (∫⁻ x in Set.Iio u, ENNReal.ofReal (g x) ∂μZ).toReal = ∫ x in Set.Iio u, g x ∂μZ
  rw [← hint_eq]

/-- Repaired finite-time survival integral for mutually independent i.i.d. `(X, θ)`:
`finSurvProb P X θ c u (T + 1) = ∫ x in Set.Iio u, finSurvProb P X θ c (u - x) T ∂μZ`. -/
theorem finSurvProb_succ_eq (P : Measure Ω) {X θ : ℕ → Ω → ℝ} {c : ℝ}
    (hX : iIndepFun X P) (hθ : iIndepFun θ P)
    (hXθ : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ θ n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidθ : ∀ n, IdentDistrib (θ n) (θ 0) P P)
    (u : ℝ) (T : ℕ) :
    finSurvProb P X θ c u (T + 1) =
      ∫ x in Set.Iio u, finSurvProb P X θ c (u - x) T ∂(P.map fun ω ↦ X 0 ω - c * θ 0 ω) := by
  obtain ⟨hZ, hidZ⟩ := step_iid_of_indep c hX hθ hXθ hidX hidθ
  exact finSurvProb_succ_eq_of_step_iid P hZ hidZ u T

/-- Two-step finite-time survival probability `finSurvProb P X θ c u 2` as a convolution integral
against `μZ = P.map (X 0 - c * θ 0)`. -/
theorem finSurvProb_two_eq (P : Measure Ω) {X θ : ℕ → Ω → ℝ} {c : ℝ}
    (hX : iIndepFun X P) (hθ : iIndepFun θ P)
    (hXθ : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ θ n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidθ : ∀ n, IdentDistrib (θ n) (θ 0) P P)
    (u : ℝ) :
    finSurvProb P X θ c u 2 =
      ∫ x in Set.Iio u, (P.map fun ω ↦ X 0 ω - c * θ 0 ω).real (Set.Iio (u - x)) ∂
        (P.map fun ω ↦ X 0 ω - c * θ 0 ω) := by
  rw [finSurvProb_succ_eq P hX hθ hXθ hidX hidθ u 1]
  have hm0 : AEMeasurable (fun ω ↦ X 0 ω - c * θ 0 ω) P :=
    (hidX 0).aemeasurable_fst.sub ((hidθ 0).aemeasurable_fst.const_mul c)
  simp_rw [finSurvProb_one_eq P hm0]

/-- One-step integer finite-time survival probability `intFinSurvProb P X Y u 1`. -/
theorem intFinSurvProb_one_eq (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (u : ℕ) :
    intFinSurvProb P X Y u 1 = stepCdf P (X 0) (Y 0) ((u : ℤ) - 1) := by
  rw [intFinSurvProb_def, stepCdf_def]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
  refine ⟨fun h ↦ by have h1 := h 1 ⟨le_rfl, le_rfl⟩; simp at h1; omega, fun h n hn ↦ ?_⟩
  have hn1 : n = 1 := by omega
  subst hn1; simp only [Finset.range_one, Finset.sum_singleton]; omega

/-- Repaired integer finite-time survival recursion for integer steps bounded below by `-m`:
the upper summation limit is `u - 1` (not `u + 1`). -/
theorem intFinSurvProb_succ_eq (P : Measure Ω) {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (u T : ℕ) :
    intFinSurvProb P X Y u (T + 1) =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) ((u : ℤ) - 1),
        intFinSurvProb P X Y ((u : ℤ) - k).toNat T * stepPmf P (X 0) (Y 0) k := by
  have := hX.isProbabilityMeasure
  let Z : ℕ → Ω → ℤ := fun n ω ↦ (X n ω : ℤ) - (Y n ω : ℤ)
  have hmZ : ∀ n, AEMeasurable (Z n) P := fun n ↦
    (measurable_of_countable (fun k : ℕ ↦ (k : ℤ))).comp_aemeasurable (hidX n).aemeasurable_fst
      |>.sub ((measurable_of_countable (fun k : ℕ ↦ (k : ℤ))).comp_aemeasurable
        (hidY n).aemeasurable_fst)
  have hXYm : Measurable (Function.uncurry fun x y : ℕ ↦ (x : ℤ) - (y : ℤ)) :=
    measurable_of_countable _
  have hZ : iIndepFun Z P := iIndepFun_comp_of_indepFun hX hY hXY
    (fun n ↦ (hidX n).aemeasurable_fst) (fun n ↦ (hidY n).aemeasurable_fst) hXYm
  have hidZ : ∀ n, IdentDistrib (Z n) (Z 0) P P := fun n ↦ by
    have hp : IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P := by
      refine ⟨(hidX n).aemeasurable_fst.prodMk (hidY n).aemeasurable_fst,
        (hidX 0).aemeasurable_fst.prodMk (hidY 0).aemeasurable_fst, ?_⟩
      rw [(hXY.comp (measurable_pi_apply n) (measurable_pi_apply n)).map_prod_eq_prod_map_map
          (hidX n).aemeasurable_fst (hidY n).aemeasurable_fst,
        (hXY.comp (measurable_pi_apply 0) (measurable_pi_apply 0)).map_prod_eq_prod_map_map
          (hidX 0).aemeasurable_fst (hidY 0).aemeasurable_fst,
        (hidX n).map_eq, (hidY n).map_eq]
    simpa [Function.comp_def, Z] using hp.comp hXYm
  let W : Ω → ℕ → ℤ := fun ω n ↦ Z (n + 1) ω
  have hind : IndepFun (Z 0) W P := indepFun_head_tail_of_iIndepFun hZ hmZ
  have hshift_law : P.map W = P.map (fun ω n ↦ Z n ω) := map_tail_eq_of_iid hZ hidZ
  let E : ℤ → Set Ω := fun k ↦
    {ω | Z 0 ω = k ∧ ∀ r ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range r, W ω j < (u : ℤ) - k}
  have hU : {ω | ∀ n ∈ Finset.Icc 1 (T + 1), ∑ i ∈ Finset.range n, Z i ω < (u : ℤ)} =ᵐ[P]
      ⋃ k ∈ Finset.Icc (-(m : ℤ)) ((u : ℤ) - 1), E k := by
    rw [eventuallyEqSet_iff]
    filter_upwards [hm] with ω hYm
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, E, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h0 : Z 0 ω < (u : ℤ) := by simpa using h 1 ⟨le_rfl, Nat.succ_pos T⟩
      refine ⟨Z 0 ω, ⟨by dsimp [Z]; omega, by omega⟩, rfl, fun r hr ↦ ?_⟩
      have h' := h (r + 1) ⟨Nat.le_add_left 1 r, Nat.succ_le_succ hr.2⟩
      rw [Finset.sum_range_succ'] at h'; dsimp [W]; linarith
    · rintro ⟨k, ⟨_, hku⟩, rfl, htail⟩ n hn
      rcases Nat.eq_or_lt_of_le hn.1 with rfl | hgt
      · simp only [Finset.range_one, Finset.sum_singleton]; omega
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [Finset.sum_range_succ']
        have hr := htail r ⟨by omega, Nat.lt_succ_iff.mp hn.2⟩
        dsimp [W] at hr; linarith
  have hmW : AEMeasurable W P := aemeasurable_pi_iff.2 fun n ↦ hmZ (n + 1)
  have hmE (k : ℤ) : NullMeasurableSet (E k) P := by
    have hEk : E k = (Z 0 ⁻¹' {k}) ∩
        ⋂ r ∈ Finset.Icc 1 T, {ω | ∑ j ∈ Finset.range r, W ω j < (u : ℤ) - k} := by
      ext ω; simp [E]
    rw [hEk]
    exact ((hmZ 0).nullMeasurable (measurableSet_singleton k)).inter <|
      Finset.nullMeasurableSet_biInter _ fun r _ ↦
        (Finset.aemeasurable_fun_sum _ fun j _ ↦ hmZ (j + 1)).nullMeasurable measurableSet_Iio
  have hdisj : Set.Pairwise (Finset.Icc (-(m : ℤ)) ((u : ℤ) - 1) : Set ℤ)
      fun a b ↦ AEDisjoint P (E a) (E b) := fun a _ b _ hab ↦
    (Set.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [E, Set.mem_ofPred_eq] at h1 h2
      exact hab (h1.1.symm.trans h2.1)).aedisjoint
  rw [intFinSurvProb_def, measureReal_congr hU, measureReal_def,
    measure_biUnion_finset₀ hdisj (fun k _ ↦ hmE k),
    ENNReal.toReal_sum (fun k _ ↦ measure_ne_top P (E k))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k ≤ (u : ℤ) - 1 := (Finset.mem_Icc.mp hk).2
  let S : Set (ℕ → ℤ) :=
    {w | ∀ r ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range r, w j < (((u : ℤ) - k).toNat : ℤ)}
  have hS : MeasurableSet S := by
    have heq : S = ⋂ r ∈ Finset.Icc 1 T,
        {w : ℕ → ℤ | ∑ j ∈ Finset.range r, w j < (((u : ℤ) - k).toNat : ℤ)} := by ext; simp [S]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun r _ ↦ measurableSet_lt
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) measurable_const
  have htoNat : (((u : ℤ) - k).toNat : ℤ) = (u : ℤ) - k := Int.toNat_of_nonneg (by omega)
  have hE_eq : E k = (fun ω ↦ (Z 0 ω, W ω)) ⁻¹' (({k} : Set ℤ) ×ˢ S) := by
    ext ω; simp [E, S, htoNat]
  rw [hE_eq, ← Measure.map_apply_of_aemeasurable ((hmZ 0).prodMk hmW)
      ((measurableSet_singleton k).prod hS),
    hind.map_prod_eq_prod_map_map (hmZ 0) hmW, Measure.prod_prod, ENNReal.toReal_mul, mul_comm]
  congr 1
  · rw [hshift_law, Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hmZ) hS]; rfl
  · rw [Measure.map_apply_of_aemeasurable (hmZ 0) (measurableSet_singleton k)]; rfl

/-! #### Disproofs for Proposition `\ref{thm:fin_time}` and Corollary `\ref{cor:fin_t}` -/

private lemma threeQuarters_add_oneQuarter : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
  rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Refutation of source finite-time survival integral at `T = 3` on a canonical product
probability space `Measure.infinitePi` satisfying net profit (`𝔼[c θ - X] = 1/4 > 0`) and
`θ ≡ 1` (`m = 1`): `finSurvProb = 9 / 16 ≠ 45 / 64`. -/
theorem finSurvProb_three_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X θ : ℕ → Ω → ℝ),
      iIndepFun X P ∧ iIndepFun θ P ∧ IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ θ n ω) P ∧
      (∀ n, IdentDistrib (X n) (X 0) P P) ∧ (∀ n, IdentDistrib (θ n) (θ 0) P P) ∧
      (∀ n ω, 0 ≤ X n ω) ∧ (∀ n ω, 0 ≤ θ n ω) ∧
      Integrable (X 0) P ∧ Integrable (θ 0) P ∧
      (∀ ω, θ 0 ω = 1) ∧ 0 < ∫ ω, θ 0 ω - X 0 ω ∂P ∧
      finSurvProb P X θ 1 1 3 = 9 / 16 ∧
      (∫ x in Set.Iio (1 : ℝ),
        ((P.map fun ω ↦ X 0 ω - θ 0 ω) ∗ (P.map fun ω ↦ X 0 ω - θ 0 ω)).real (Set.Iio (1 - x))
        ∂(P.map fun ω ↦ X 0 ω - θ 0 ω)) = 45 / 64 ∧
      finSurvProb P X θ 1 1 3 ≠
        ∫ x in Set.Iio (1 : ℝ),
          ((P.map fun ω ↦ X 0 ω - θ 0 ω) ∗ (P.map fun ω ↦ X 0 ω - θ 0 ω)).real (Set.Iio (1 - x))
          ∂(P.map fun ω ↦ X 0 ω - θ 0 ω) := by
  have h03 : (0 : ℕ) ≠ 3 := by omega
  let μp : PMF ℕ := twoPointNatPmf 0 3 h03 (3 / 4) (1 / 4) threeQuarters_add_oneQuarter
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ ↦ μp.toMeasure
  let X : ℕ → (ℕ → ℕ) → ℝ := fun n ω ↦ (ω n : ℝ)
  let θ : ℕ → (ℕ → ℕ) → ℝ := fun _ _ ↦ 1
  have hmeas_cast : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_of_countable _
  have hind_eval : iIndepFun (fun i (ω : ℕ → ℕ) ↦ ω i) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hX : iIndepFun X P := hind_eval.comp (fun _ k ↦ (k : ℝ)) (fun _ ↦ hmeas_cast)
  have hθ : iIndepFun θ P := hind_eval.comp (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const)
  have hXθ : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ θ n ω) P :=
    indepFun_const_right (X := fun ω n ↦ X n ω) (fun _ ↦ (1 : ℝ))
  have hidX (n : ℕ) : IdentDistrib (X n) (X 0) P P :=
    (Measure.identDistrib_eval_infinitePi μp.toMeasure n 0).comp hmeas_cast
  have hidθ (n : ℕ) : IdentDistrib (θ n) (θ 0) P P :=
    IdentDistrib.refl measurable_const.aemeasurable
  have hsupp (k : ℕ) : ∀ᵐ ω ∂P, ω k = 0 ∨ ω k = 3 :=
    ae_mem_twoPoint_infinitePi h03 threeQuarters_add_oneQuarter k
  obtain ⟨hintX, hEX⟩ := twoPointNatPmf_integral_cast h03 threeQuarters_add_oneQuarter
  have hEX' : ∫ ω, X 0 ω ∂P = 3 / 4 := by
    change ∫ ω, (ω 0 : ℝ) ∂P = 3 / 4; rw [hEX]; norm_num [ENNReal.toReal_div]
  have hmean : 0 < ∫ ω, θ 0 ω - X 0 ω ∂P := by
    rw [integral_sub (integrable_const 1) hintX, integral_const, probReal_univ, one_smul, hEX']
    norm_num
  have hfin : finSurvProb P X θ 1 1 3 = 9 / 16 := by
    have hset : {ω : ℕ → ℕ | ∀ n ∈ Finset.Icc 1 3, ∑ i ∈ Finset.range n, (X i ω - 1 * θ i ω) < 1}
        =ᵐ[P] ({ω : ℕ → ℕ | ω 0 = 0} ∩ {ω : ℕ → ℕ | ω 1 = 0}) := by
      rw [eventuallyEqSet_iff]
      filter_upwards [hsupp 0, hsupp 1, hsupp 2] with ω h0 h1 h2
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Icc, one_mul, X, θ]
      rcases h0 with h0 | h0
      · rcases h1 with h1 | h1
        · refine ⟨fun _ ↦ ⟨h0, h1⟩, fun _ n hn ↦ ?_⟩
          rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
          · simp only [Finset.sum_range_one, h0, Nat.cast_zero, zero_sub]; norm_num
          · simp only [Finset.sum_range_succ, h0, h1, Nat.cast_zero]; norm_num
          · rcases h2 with h2 | h2 <;>
              (simp only [Finset.sum_range_succ, h0, h1, h2, Nat.cast_zero, Nat.cast_ofNat];
                norm_num)
        · refine ⟨fun h ↦ False.elim ?_, fun ⟨_, hb⟩ ↦ by simp [h1] at hb⟩
          have hb := h 2 (by decide)
          simp only [Finset.sum_range_succ, h0, h1, Nat.cast_zero, Nat.cast_ofNat] at hb
          norm_num at hb
      · refine ⟨fun h ↦ False.elim ?_, fun ⟨ha, _⟩ ↦ by simp [h0] at ha⟩
        have ha := h 1 (by decide)
        simp only [Finset.sum_range_one, h0, Nat.cast_ofNat] at ha
        norm_num at ha
    rw [finSurvProb_def, measureReal_congr hset, measureReal_def]
    have hpre : ({ω : ℕ → ℕ | ω 0 = 0} ∩ {ω : ℕ → ℕ | ω 1 = 0}) =
        ((fun ω ↦ ω 0) ⁻¹' {0}) ∩ ((fun ω ↦ ω 1) ⁻¹' {0}) := rfl
    rw [hpre, (hind_eval.indepFun (by omega : (0 : ℕ) ≠ 1)).measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton 0) (measurableSet_singleton 0)]
    have hp0 (k : ℕ) : P ((fun ω : ℕ → ℕ ↦ ω k) ⁻¹' {0}) = 3 / 4 := by
      rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton 0),
        Measure.infinitePi_map_eval, μp.toMeasure_apply_singleton 0 (measurableSet_singleton 0)]
      simp [μp]
    rw [hp0 0, hp0 1, ENNReal.toReal_mul]; norm_num [ENNReal.toReal_div]
  let μZ := P.map fun ω ↦ X 0 ω - θ 0 ω
  have hsub_meas : Measurable (fun n : ℕ ↦ (n : ℝ) - 1) := hmeas_cast.sub measurable_const
  have hμZ : μZ = (3 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by
    have h1 := twoPointNatPmf_map_eval0 h03 threeQuarters_add_oneQuarter hsub_meas
    rw [show ((0 : ℕ) : ℝ) - 1 = -1 by norm_num,
      show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] at h1
    exact h1
  have hconv_val : (μZ ∗ μZ) (Set.Iio 2) = 15 / 16 := by
    rw [hμZ, Measure.conv_add, Measure.add_conv, Measure.add_conv]
    have hs1 : ∀ (c : ℝ≥0∞) (m₁ m₂ : Measure ℝ) [SFinite m₂], (c • m₁) ∗ m₂ = c • (m₁ ∗ m₂) :=
      fun c m₁ m₂ _ ↦ Measure.conv_smul_left m₁ m₂ c
    have hs2 : ∀ (c : ℝ≥0∞) (m₁ m₂ : Measure ℝ) [SFinite m₁] [SFinite m₂],
        m₁ ∗ (c • m₂) = c • (m₁ ∗ m₂) := fun c m₁ m₂ _ _ ↦ by
      rw [Measure.conv_comm, Measure.conv_smul_left, Measure.conv_comm]
    simp_rw [hs1, hs2, Measure.dirac_conv_dirac]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iio, smul_eq_mul]
    norm_num; simp only [div_eq_mul_inv]
    rw [show (15 : ℝ≥0∞) = 3 * 3 + 3 + 3 by norm_num, show (16 : ℝ≥0∞) = 4 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    ring
  have hconv : (∫ x in Set.Iio (1 : ℝ),
        ((P.map fun ω ↦ X 0 ω - θ 0 ω) ∗ (P.map fun ω ↦ X 0 ω - θ 0 ω)).real (Set.Iio (1 - x))
        ∂(P.map fun ω ↦ X 0 ω - θ 0 ω)) = 45 / 64 := by
    change ∫ x in Set.Iio (1 : ℝ), (μZ ∗ μZ).real (Set.Iio (1 - x)) ∂μZ = 45 / 64
    have hrest : μZ.restrict (Set.Iio (1 : ℝ)) = (3 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) := by
      ext s hs
      simp only [Measure.restrict_apply hs, hμZ, add_apply, smul_apply,
        Measure.dirac_apply' _ (hs.inter measurableSet_Iio), Measure.dirac_apply' _ hs, smul_eq_mul]
      by_cases h : (-1 : ℝ) ∈ s <;> simp [h]
    rw [hrest, integral_smul_measure, integral_dirac, show (1 : ℝ) - (-1) = 2 by norm_num,
      measureReal_def, hconv_val]
    norm_num [ENNReal.toReal_div]
  refine ⟨ℕ → ℕ, inferInstance, P, inferInstance, X, θ, hX, hθ, hXθ, hidX, hidθ,
    fun n ω ↦ Nat.cast_nonneg (ω n), fun _ _ ↦ zero_le_one, hintX, integrable_const 1,
    fun _ ↦ rfl, hmean, hfin, hconv, by rw [hfin, hconv]; norm_num⟩

/-- Refutation of the printed integer finite-time survival recursion with upper bound `u + 1` at
`u = 0, T = 2` on a canonical `Measure.infinitePi` space (`m = 1, Y ≡ 1, X ∈ {0, 1}` with weights
`3/4, 1/4`). -/
theorem intFinSurvProb_two_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : ℕ → Ω → ℕ),
      iIndepFun X P ∧ iIndepFun Y P ∧ IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P ∧
      (∀ n, IdentDistrib (X n) (X 0) P P) ∧ (∀ n, IdentDistrib (Y n) (Y 0) P P) ∧
      (∀ ω, Y 0 ω = 1) ∧ 0 < ∫ ω, (Y 0 ω : ℝ) - (X 0 ω : ℝ) ∂P ∧
      intFinSurvProb P X Y 0 2 = 3 / 4 ∧
      (∑ k ∈ Finset.Icc (-1 : ℤ) (0 + 1),
        finSurvProb P (fun n ω ↦ (X n ω : ℝ)) (fun n ω ↦ (Y n ω : ℝ)) 1 ((0 : ℝ) - (k : ℝ)) 1 *
          stepPmf P (X 0) (Y 0) k) = 15 / 16 ∧
      intFinSurvProb P X Y 0 2 ≠
        ∑ k ∈ Finset.Icc (-1 : ℤ) (0 + 1),
          finSurvProb P (fun n ω ↦ (X n ω : ℝ)) (fun n ω ↦ (Y n ω : ℝ)) 1 ((0 : ℝ) - (k : ℝ)) 1 *
            stepPmf P (X 0) (Y 0) k := by
  have h01 : (0 : ℕ) ≠ 1 := by omega
  let μp : PMF ℕ := twoPointNatPmf 0 1 h01 (3 / 4) (1 / 4) threeQuarters_add_oneQuarter
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ ↦ μp.toMeasure
  let X : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
  let Y : ℕ → (ℕ → ℕ) → ℕ := fun _ _ ↦ 1
  have hind_eval : iIndepFun (fun i (ω : ℕ → ℕ) ↦ ω i) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hY : iIndepFun Y P := hind_eval.comp (fun _ _ ↦ (1 : ℕ)) (fun _ ↦ measurable_const)
  have hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P :=
    indepFun_const_right (X := fun ω n ↦ X n ω) (fun _ ↦ (1 : ℕ))
  have hidX (n : ℕ) : IdentDistrib (X n) (X 0) P P := Measure.identDistrib_eval_infinitePi _ n 0
  have hidY (n : ℕ) : IdentDistrib (Y n) (Y 0) P P :=
    IdentDistrib.refl measurable_const.aemeasurable
  have hsupp (k : ℕ) : ∀ᵐ ω ∂P, ω k = 0 ∨ ω k = 1 :=
    ae_mem_twoPoint_infinitePi h01 threeQuarters_add_oneQuarter k
  obtain ⟨hintX, hEX⟩ := twoPointNatPmf_integral_cast h01 threeQuarters_add_oneQuarter
  have hEX' : ∫ ω, (X 0 ω : ℝ) ∂P = 1 / 4 := by
    change ∫ ω, (ω 0 : ℝ) ∂P = 1 / 4; rw [hEX]; norm_num [ENNReal.toReal_div]
  have hmean : 0 < ∫ ω, (Y 0 ω : ℝ) - (X 0 ω : ℝ) ∂P := by
    rw [show (fun ω ↦ (Y 0 ω : ℝ) - (X 0 ω : ℝ)) = fun ω ↦ 1 - (X 0 ω : ℝ) by simp [Y],
      integral_sub (integrable_const 1) hintX, integral_const, probReal_univ, one_smul, hEX']
    norm_num
  obtain ⟨hp0, hp1⟩ := twoPointNatPmf_eval0_real h01 threeQuarters_add_oneQuarter 0
  change P.real {ω | ω 0 = 0} = (3 / 4 : ℝ≥0∞).toReal at hp0
  change P.real {ω | ω 0 = 1} = (1 / 4 : ℝ≥0∞).toReal at hp1
  norm_num [ENNReal.toReal_div] at hp0 hp1
  have hfin : intFinSurvProb P X Y 0 2 = 3 / 4 := by
    have hset : {ω : ℕ → ℕ | ∀ n ∈ Finset.Icc 1 2, ∑ i ∈ Finset.range n,
        ((X i ω : ℤ) - (Y i ω : ℤ)) < 0} =ᵐ[P] {ω : ℕ → ℕ | ω 0 = 0} := by
      rw [eventuallyEqSet_iff]
      filter_upwards [hsupp 0, hsupp 1] with ω h0 h1
      simp only [Finset.mem_Icc, X, Y]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      all_goals
        refine ⟨fun h ↦ by have := h 1 (by decide); simp_all, fun h n hn ↦ ?_⟩
        have : n = 1 ∨ n = 2 := by omega
        rcases this with rfl | rfl <;> simp_all [Finset.sum_range_succ]
    rw [intFinSurvProb_def]; simp only [Nat.cast_zero]; rw [measureReal_congr hset, hp0]
  have hsum : (∑ k ∈ Finset.Icc (-1 : ℤ) (0 + 1),
        finSurvProb P (fun n ω ↦ (X n ω : ℝ)) (fun n ω ↦ (Y n ω : ℝ)) 1 ((0 : ℝ) - (k : ℝ)) 1 *
          stepPmf P (X 0) (Y 0) k) = 15 / 16 := by
    have hIcc : Finset.Icc (-1 : ℤ) (0 + 1) = {-1, 0, 1} := by decide
    have hf_neg1 : stepPmf P (X 0) (Y 0) (-1) = 3 / 4 := by
      rw [stepPmf_def, ← hp0]; refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hsupp 0] with ω h; rcases h with h | h <;> simp [X, Y, h]
    have hf_0 : stepPmf P (X 0) (Y 0) 0 = 1 / 4 := by
      rw [stepPmf_def, ← hp1]; refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hsupp 0] with ω h; rcases h with h | h <;> simp [X, Y, h]
    have hf_1 : stepPmf P (X 0) (Y 0) 1 = 0 := by
      rw [stepPmf_def, measureReal_def, measure_mono_null
        (fun ω hω ↦ by simp only [Set.mem_ofPred_eq, X, Y] at hω ⊢; omega)
        (ae_iff.1 (hsupp 0)), ENNReal.toReal_zero]
    have hs1 : finSurvProb P (fun n ω ↦ (X n ω : ℝ)) (fun n ω ↦ (Y n ω : ℝ)) 1
        ((0 : ℝ) - (-1 : ℤ)) 1 = 1 := by
      rw [finSurvProb_def, ← probReal_univ (μ := P)]
      refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hsupp 0] with ω h0
      simp only [Set.mem_univ, iff_true, Finset.mem_Icc]
      intro n hn; have : n = 1 := by omega
      subst this; rcases h0 with h | h <;> simp [X, Y, h]
    have hs0 : finSurvProb P (fun n ω ↦ (X n ω : ℝ)) (fun n ω ↦ (Y n ω : ℝ)) 1
        ((0 : ℝ) - (0 : ℤ)) 1 = 3 / 4 := by
      rw [finSurvProb_def, ← hp0]
      refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hsupp 0] with ω h0
      simp only [Finset.mem_Icc]
      refine ⟨fun h ↦ by
          have h1 := h 1 (by decide); simp [X, Y] at h1
          rcases h0 with h0 | h0 <;> simp_all,
        fun h n hn ↦ by
          obtain rfl : n = 1 := by omega
          simp [X, Y, h]⟩
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hf_neg1, hf_0, hf_1, hs1, hs0]
    norm_num
  refine ⟨ℕ → ℕ, inferInstance, P, inferInstance, X, Y, hind_eval, hY, hXY, hidX, hidY,
    fun _ ↦ rfl, hmean, hfin, hsum, by rw [hfin, hsum]; norm_num⟩

end FiniteTimeRecursion

end Papers.arxiv_2306_16897
