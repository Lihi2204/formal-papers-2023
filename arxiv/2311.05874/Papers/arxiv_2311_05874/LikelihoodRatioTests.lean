module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05874.ChernoffExponents

import Mathlib.MeasureTheory.Order.Lattice

/-!
# Generalized Likelihood Ratio Test (GLRT) and Theorem 3 (arXiv:2311.05874)

Formalization of the generalized likelihood ratio test (GLRT, `\eqref{eqn:testscanmain}`),
its non-asymptotic Type-I/Type-II error and worst-case risk bounds, and Theorem 3
on strong detection admissibility from Sections 3 and 5.1 (`main.tex` lines 357--378, 928--981) of
Vered Paslev and Wasim Huleihel, *Testing Dependency of Unlabeled Databases* (arXiv:2311.05874v1).

## Main declarations

- **GLRT statistic & test**: `Papers.arxiv_2311_05874.glrtStat`,
  `Papers.arxiv_2311_05874.glrtTest`, `Papers.arxiv_2311_05874.glrtTest_eq_one_iff`,
  `Papers.arxiv_2311_05874.glrtTest_eq_zero_iff`,
  `Papers.arxiv_2311_05874.measurable_glrtStat`,
  `Papers.arxiv_2311_05874.measurable_glrtTest`,
  `Papers.arxiv_2311_05874.glrtStat_rowPermuteDb`,
  `Papers.arxiv_2311_05874.glrtTest_rowPermuteDb`.
- **Error bounds & Theorem 3**:
  `Papers.arxiv_2311_05874.nullDbMeasure_real_glrtTest_eq_one_le_factorial`,
  `Papers.arxiv_2311_05874.nullDbMeasure_real_glrtTest_eq_one_le`,
  `Papers.arxiv_2311_05874.sup'_altDbMeasure_real_glrtTest_eq_zero_le`,
  `Papers.arxiv_2311_05874.worstCaseRisk_glrtTest_le`,
  `Papers.arxiv_2311_05874.tendsto_worstCaseRisk_glrtTest_zero`,
  `Papers.arxiv_2311_05874.isStrongDetectionAdmissible_glrtTest`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.05874v1`):
- Section 3 (`\eqref{eqn:testscanmain}`, Theorem 3 `\label{thm:2}`, lines 357--378) and Section 5.1
  (lines 928--981): `glrtStat`, `glrtTest`, `nullDbMeasure_real_glrtTest_eq_one_le_factorial`,
  `nullDbMeasure_real_glrtTest_eq_one_le`, `sup'_altDbMeasure_real_glrtTest_eq_zero_le`,
  `worstCaseRisk_glrtTest_le`, `tendsto_worstCaseRisk_glrtTest_zero`,
  `isStrongDetectionAdmissible_glrtTest`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05874

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-! ### Generalized likelihood ratio test (GLRT) and Theorem 3 -/

section GLRT

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Normalized scan log-likelihood ratio statistic of the GLRT (`\eqref{eqn:testscanmain}`). -/
noncomputable def glrtStat (n d : ℕ) (Q P : Measure (α × β)) (z : DbPair α β n d) : ℝ :=
  if n = 0 ∨ d = 0 then 0
  else ((d * n : ℝ)⁻¹) *
    Finset.univ.sup' Finset.univ_nonempty fun π : Equiv.Perm (Fin n) ↦
      ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (π i) l)

/-- Definitional unfolding of `glrtStat`. -/
theorem glrtStat_def (n d : ℕ) (Q P : Measure (α × β)) (z : DbPair α β n d) :
    glrtStat n d Q P z =
      if n = 0 ∨ d = 0 then 0
      else ((d * n : ℝ)⁻¹) *
        Finset.univ.sup' Finset.univ_nonempty fun π : Equiv.Perm (Fin n) ↦
          ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (π i) l) := by rfl

/-- At `n = 0`, `glrtStat` vanishes. -/
@[simp, grind =]
theorem glrtStat_zero_left (d : ℕ) (Q P : Measure (α × β)) (z : DbPair α β 0 d) :
    glrtStat 0 d Q P z = 0 := by
  rw [glrtStat_def, ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim]

/-- At `d = 0`, `glrtStat` vanishes. -/
@[simp, grind =]
theorem glrtStat_zero_right (n : ℕ) (Q P : Measure (α × β)) (z : DbPair α β n 0) :
    glrtStat n 0 Q P z = 0 := by
  rw [glrtStat_def, ite_eq_left_iff.mpr fun h ↦ (h (Or.inr rfl)).elim]

/-- Evaluation of `glrtStat` when `1 ≤ n` and `1 ≤ d`. -/
theorem glrtStat_of_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (Q P : Measure (α × β))
    (z : DbPair α β n d) :
    glrtStat n d Q P z =
      ((d * n : ℝ)⁻¹) *
        Finset.univ.sup' Finset.univ_nonempty fun π : Equiv.Perm (Fin n) ↦
          ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (π i) l) := by
  rw [glrtStat_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Generalized likelihood ratio test `\phi_{\mathrm{GLRT}}` (`\eqref{eqn:testscanmain}`). -/
noncomputable def glrtTest (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ)
    (z : DbPair α β n d) : Fin 2 :=
  let _ := Classical.propDecidable
  if τ ≤ glrtStat n d Q P z then 1 else 0

/-- Definitional unfolding of `glrtTest`. -/
theorem glrtTest_def (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    glrtTest n d Q P τ z =
      @ite _ (τ ≤ glrtStat n d Q P z) (Classical.propDecidable _) 1 0 := by rfl

/-- Acceptance characterization of `glrtTest`. -/
@[simp, grind =]
theorem glrtTest_eq_one_iff (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    glrtTest n d Q P τ z = 1 ↔ τ ≤ glrtStat n d Q P z := by
  classical
  rw [glrtTest_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 Fin.zero_ne_one, fun h' ↦ (h h').elim⟩

/-- Rejection characterization of `glrtTest`. -/
@[simp, grind =]
theorem glrtTest_eq_zero_iff (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    glrtTest n d Q P τ z = 0 ↔ glrtStat n d Q P z < τ := by
  classical
  rw [glrtTest_def]; split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 Fin.zero_ne_one.symm, fun hlt ↦ (not_le.mpr hlt h).elim⟩
  · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩

/-- Measurability of `glrtStat`. -/
theorem measurable_glrtStat (n d : ℕ) (Q P : Measure (α × β)) :
    Measurable (glrtStat n d Q P) := by
  by_cases h : n = 0 ∨ d = 0
  · have hconst : glrtStat n d Q P = fun _ ↦ 0 :=
      funext fun z ↦ by rw [glrtStat_def, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]
    rw [hconst]; exact measurable_const
  · have heq : glrtStat n d Q P = fun z ↦ ((d * n : ℝ)⁻¹) *
        Finset.univ.sup' Finset.univ_nonempty fun π : Equiv.Perm (Fin n) ↦
          ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (π i) l) :=
      funext fun z ↦ by rw [glrtStat_def, ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    rw [heq]
    refine Measurable.const_mul ?_ _
    have hsup : (fun z : DbPair α β n d ↦ Finset.univ.sup' Finset.univ_nonempty
          fun π : Equiv.Perm (Fin n) ↦
            ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (π i) l)) =
        Finset.univ.sup' Finset.univ_nonempty
          fun (π : Equiv.Perm (Fin n)) (z : DbPair α β n d) ↦
            ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (π i) l) := by
      ext z; simp [Finset.sup'_apply]
    rw [hsup]
    refine Finset.measurable_sup' Finset.univ_nonempty fun π _ ↦ ?_
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun l _ ↦ ?_
    exact (MeasureTheory.measurable_llr P Q).comp
      (((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply l).comp ((measurable_pi_apply (π i)).comp measurable_snd)))

/-- Measurability of `glrtTest`. -/
theorem measurable_glrtTest (n d : ℕ) (Q P : Measure (α × β)) (τ : ℝ) :
    Measurable (glrtTest n d Q P τ) := by
  classical
  have heq : glrtTest n d Q P τ = fun z ↦ if τ ≤ glrtStat n d Q P z then 1 else 0 :=
    funext fun z ↦ glrtTest_def n d Q P τ z
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const (measurable_glrtStat n d Q P))
    measurable_const measurable_const

/-- Row-permutation invariance of `glrtStat`. -/
theorem glrtStat_rowPermuteDb {n d : ℕ} (Q P : Measure (α × β))
    (σ : Equiv.Perm (Fin n)) (z : DbPair α β n d) :
    glrtStat n d Q P (rowPermuteDb σ z) = glrtStat n d Q P z := by
  by_cases h : n = 0 ∨ d = 0
  · rw [glrtStat_def, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim,
      glrtStat_def, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]
  · rw [glrtStat_def, ite_eq_right_iff.mpr fun h' ↦ (h h').elim,
      glrtStat_def, ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    congr 1
    let f : Equiv.Perm (Fin n) → ℝ := fun π ↦
      ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (π i) l)
    have hmap : Finset.univ.map (Equiv.mulLeft σ).toEmbedding = Finset.univ := by
      ext π; simp
    simpa [f, hmap, rowPermuteDb_apply, Equiv.Perm.mul_apply, Function.comp_def] using
      Finset.sup'_comp_eq_map (s := Finset.univ) (f := (Equiv.mulLeft σ).toEmbedding)
        f Finset.univ_nonempty

/-- Row-permutation invariance of `glrtTest`. -/
theorem glrtTest_rowPermuteDb {n d : ℕ} (Q P : Measure (α × β)) (τ : ℝ)
    (σ : Equiv.Perm (Fin n)) (z : DbPair α β n d) :
    glrtTest n d Q P τ (rowPermuteDb σ z) = glrtTest n d Q P τ z := by
  classical
  rw [glrtTest_def, glrtTest_def, glrtStat_rowPermuteDb]

/-- Type-I error bound for `glrtTest` (factorial form). -/
theorem nullDbMeasure_real_glrtTest_eq_one_le_factorial {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {μX : Measure α} {μY : Measure β} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {P : Measure (α × β)} [IsProbabilityMeasure P] (hQP : μX.prod μY ≪ P)
    (hintQ : Integrable (llr (μX.prod μY) P) (μX.prod μY)) {τ : ℝ}
    (hτ : -(InformationTheory.klDiv (μX.prod μY) P).toReal ≤ τ)
    (hfin : cramerRate (llr P (μX.prod μY)) (μX.prod μY) τ ≠ ⊤) :
    (nullDbMeasure n d (μX.prod μY)).real {z | glrtTest n d (μX.prod μY) P τ z = 1} ≤
      (n.factorial : ℝ) *
        Real.exp (-(d * n : ℝ) * (cramerRate (llr P (μX.prod μY)) (μX.prod μY) τ).toReal) := by
  set Q := μX.prod μY
  have hdn_pos : (0 : ℝ) < (d * n : ℝ) := mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hn)
  let S : Equiv.Perm (Fin n) → DbPair α β n d → ℝ := fun π z ↦
    ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (π i) l)
  have hunion : {z | glrtTest n d Q P τ z = 1} =
      ⋃ π : Equiv.Perm (Fin n), {z | (d * n : ℝ) * τ ≤ S π z} := by
    ext z
    simp only [mem_ofPred_eq, glrtTest_eq_one_iff, glrtStat_of_pos hn hd, mem_iUnion]
    rw [inv_mul_eq_div, le_div_iff₀' hdn_pos]
    exact Finset.le_sup'_iff Finset.univ_nonempty |>.trans
      ⟨fun ⟨π, _, h⟩ ↦ ⟨π, h⟩, fun ⟨π, h⟩ ↦ ⟨π, Finset.mem_univ π, h⟩⟩
  have hmeas_S1 : NullMeasurableSet {z | (d * n : ℝ) * τ ≤ S 1 z} (nullDbMeasure n d Q) := by
    refine (measurableSet_le measurable_const ?_).nullMeasurableSet
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun l _ ↦ ?_
    exact (MeasureTheory.measurable_llr P Q).comp
      (((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_snd)))
  have hperm_eq : ∀ π : Equiv.Perm (Fin n),
      (nullDbMeasure n d Q).real {z | (d * n : ℝ) * τ ≤ S π z} =
        (nullDbMeasure n d Q).real {z | (d * n : ℝ) * τ ≤ S 1 z} := by
    intro π
    have hpre : {z | (d * n : ℝ) * τ ≤ S π z} =
        rowPermuteDb π ⁻¹' {z | (d * n : ℝ) * τ ≤ S 1 z} := by
      ext z; simp [S, rowPermuteDb_apply]
    rw [hpre, (measurePreserving_rowPermuteDb_nullDbMeasure n d μX μY π).measureReal_preimage
      hmeas_S1]
  have hrate := cramerRate_llr_Q_eq_cramerRatePos P Q hQP hintQ hτ
  have hchern : (nullDbMeasure n d Q).real {z | (d * n : ℝ) * τ ≤ S 1 z} ≤
      Real.exp (-(d * n : ℝ) * (cramerRate (llr P Q) Q τ).toReal) := by
    rw [nullDbMeasure_def, hrate]
    exact alignedDbMeasure_real_sum_ge_le_exp
      (MeasureTheory.measurable_llr P Q).aemeasurable hn hd τ (hrate ▸ hfin)
  calc (nullDbMeasure n d Q).real {z | glrtTest n d Q P τ z = 1}
    _ = (nullDbMeasure n d Q).real (⋃ π : Equiv.Perm (Fin n), {z | (d * n : ℝ) * τ ≤ S π z}) := by
        rw [hunion]
    _ ≤ ∑ π : Equiv.Perm (Fin n), (nullDbMeasure n d Q).real {z | (d * n : ℝ) * τ ≤ S π z} :=
        measureReal_iUnion_fintype_le _
    _ = (n.factorial : ℝ) * (nullDbMeasure n d Q).real {z | (d * n : ℝ) * τ ≤ S 1 z} := by
        simp_rw [hperm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ (n.factorial : ℝ) * Real.exp (-(d * n : ℝ) * (cramerRate (llr P Q) Q τ).toReal) :=
        mul_le_mul_of_nonneg_left hchern (Nat.cast_nonneg _)

/-- Type-I error bound for `glrtTest` using Stirling's upper bound on `n!`. -/
theorem nullDbMeasure_real_glrtTest_eq_one_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {μX : Measure α} {μY : Measure β} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {P : Measure (α × β)} [IsProbabilityMeasure P] (hPQ : P ≪ μX.prod μY) (hQP : μX.prod μY ≪ P)
    (hintP : Integrable (llr P (μX.prod μY)) P)
    (hintQ : Integrable (llr (μX.prod μY) P) (μX.prod μY)) {τ : ℝ}
    (hτ : τ ∈ Icc (-(InformationTheory.klDiv (μX.prod μY) P).toReal)
      ((InformationTheory.klDiv P (μX.prod μY)).toReal)) :
    (nullDbMeasure n d (μX.prod μY)).real {z | glrtTest n d (μX.prod μY) P τ z = 1} ≤
      Real.exp ((n : ℝ) * Real.log ((n : ℝ) / Real.exp 1) + Real.log (n : ℝ) + 1 -
        (d * n : ℝ) * (cramerRate (llr P (μX.prod μY)) (μX.prod μY) τ).toReal) := by
  have hfin := cramerRate_llr_Q_ne_top_of_mem_Icc P (μX.prod μY) hPQ hQP hintP hintQ hτ
  refine (nullDbMeasure_real_glrtTest_eq_one_le_factorial hn hd hQP hintQ hτ.1 hfin).trans ?_
  calc (n.factorial : ℝ) *
        Real.exp (-(d * n : ℝ) * (cramerRate (llr P (μX.prod μY)) (μX.prod μY) τ).toReal)
    _ ≤ Real.exp ((n : ℝ) * Real.log ((n : ℝ) / Real.exp 1) + Real.log (n : ℝ) + 1) *
          Real.exp (-(d * n : ℝ) * (cramerRate (llr P (μX.prod μY)) (μX.prod μY) τ).toReal) :=
        mul_le_mul_of_nonneg_right (stirling_factorial_le hn) (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * Real.log ((n : ℝ) / Real.exp 1) + Real.log (n : ℝ) + 1 -
          (d * n : ℝ) * (cramerRate (llr P (μX.prod μY)) (μX.prod μY) τ).toReal) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Worst-case Type-II error bound for `glrtTest`. -/
theorem sup'_altDbMeasure_real_glrtTest_eq_zero_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (Q : Measure (α × β)) [IsProbabilityMeasure Q] {P : Measure (α × β)} [IsProbabilityMeasure P]
    (hPQ : P ≪ Q) (hintP : Integrable (llr P Q) P) {τ : ℝ}
    (hτ : τ ≤ (InformationTheory.klDiv P Q).toReal)
    (hfin : cramerRate (llr P Q) P τ ≠ ⊤) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
        (fun σ ↦ (altDbMeasure n d P σ).real {z | glrtTest n d Q P τ z = 0}) ≤
      Real.exp (-(d * n : ℝ) * (cramerRate (llr P Q) P τ).toReal) := by
  have hdn_pos : (0 : ℝ) < (d * n : ℝ) := mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hn)
  have hrate := cramerRate_llr_P_eq_cramerRateNeg P Q hPQ hintP hτ
  let Ealign : Set (DbPair α β n d) :=
    {z | ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 i l) ≤ (d * n : ℝ) * τ}
  have hEalign_meas : NullMeasurableSet Ealign (alignedDbMeasure n d P) := by
    refine (measurableSet_le ?_ measurable_const).nullMeasurableSet
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun l _ ↦ ?_
    exact (MeasureTheory.measurable_llr P Q).comp
      (((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_snd)))
  refine Finset.sup'_le _ _ fun σ _ ↦ ?_
  have hsub : {z | glrtTest n d Q P τ z = 0} ⊆ rowPermuteDb σ ⁻¹' Ealign := by
    intro z hz
    simp only [mem_ofPred_eq, glrtTest_eq_zero_iff, glrtStat_of_pos hn hd] at hz
    have hle_sup : (∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (σ i) l)) ≤
        Finset.univ.sup' Finset.univ_nonempty fun π : Equiv.Perm (Fin n) ↦
          ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (π i) l) :=
      Finset.le_sup' (fun π : Equiv.Perm (Fin n) ↦
        ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (π i) l)) (Finset.mem_univ σ)
    have hlt : ((d * n : ℝ)⁻¹) * ∑ i : Fin n, ∑ l : Fin d, llr P Q (z.1 i l, z.2 (σ i) l) < τ :=
      (mul_le_mul_of_nonneg_left hle_sup (inv_nonneg.mpr hdn_pos.le)).trans_lt hz
    rw [inv_mul_eq_div, div_lt_iff₀' hdn_pos] at hlt
    exact hlt.le
  have hmp : MeasurePreserving (rowPermuteDb σ) (altDbMeasure n d P σ) (alignedDbMeasure n d P) :=
    ⟨(rowPermuteDb σ).measurable, map_rowPermuteDb_altDbMeasure n d P σ⟩
  refine (measureReal_mono hsub).trans ?_
  rw [hmp.measureReal_preimage hEalign_meas, hrate]
  exact alignedDbMeasure_real_sum_le_le_exp
    (MeasureTheory.measurable_llr P Q).aemeasurable hn hd τ (hrate ▸ hfin)

/-- Non-asymptotic worst-case risk bound for `glrtTest`. -/
theorem worstCaseRisk_glrtTest_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {μX : Measure α} {μY : Measure β} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {P : Measure (α × β)} [IsProbabilityMeasure P] (hPQ : P ≪ μX.prod μY) (hQP : μX.prod μY ≪ P)
    (hintP : Integrable (llr P (μX.prod μY)) P)
    (hintQ : Integrable (llr (μX.prod μY) P) (μX.prod μY)) {τ : ℝ}
    (hτ : τ ∈ Icc (-(InformationTheory.klDiv (μX.prod μY) P).toReal)
      ((InformationTheory.klDiv P (μX.prod μY)).toReal)) :
    worstCaseRisk n d (μX.prod μY) P (glrtTest n d (μX.prod μY) P τ) ≤
      Real.exp ((n : ℝ) * Real.log ((n : ℝ) / Real.exp 1) + Real.log (n : ℝ) + 1 -
        (d * n : ℝ) * (cramerRate (llr P (μX.prod μY)) (μX.prod μY) τ).toReal) +
      Real.exp (-(d * n : ℝ) * (cramerRate (llr P (μX.prod μY)) P τ).toReal) := by
  rw [worstCaseRisk_def]
  exact add_le_add (nullDbMeasure_real_glrtTest_eq_one_le hn hd hPQ hQP hintP hintQ hτ)
    (sup'_altDbMeasure_real_glrtTest_eq_zero_le hn hd (μX.prod μY) hPQ hintP hτ.2
      (cramerRate_llr_P_ne_top_of_mem_Icc P (μX.prod μY) hPQ hQP hintP hintQ hτ))

/-- **Theorem 3 (`\label{thm:2}`, GLRT strong detection)**: under the Cramér exponent conditions
`\eqref{eqn:GLRTcond1}` and `\eqref{eqn:GLRTcond2}`, the worst-case risk of `glrtTest` vanishes
as `n, d → ∞`. -/
theorem tendsto_worstCaseRisk_glrtTest_zero {α β : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    {n d : ℕ → ℕ} {μX : ∀ k, Measure (α k)} {μY : ∀ k, Measure (β k)}
    [∀ k, IsProbabilityMeasure (μX k)] [∀ k, IsProbabilityMeasure (μY k)]
    {Q P : ∀ k, Measure (α k × β k)} [∀ k, IsProbabilityMeasure (P k)] {τ : ℕ → ℝ}
    (hQ : ∀ k, Q k = (μX k).prod (μY k))
    (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop)
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k) (hQP : ∀ᶠ k in atTop, Q k ≪ P k)
    (hintP : ∀ᶠ k in atTop, Integrable (llr (P k) (Q k)) (P k))
    (hintQ : ∀ᶠ k in atTop, Integrable (llr (Q k) (P k)) (Q k))
    (hτ : ∀ᶠ k in atTop, τ k ∈ Ioo (-(InformationTheory.klDiv (Q k) (P k)).toReal)
      ((InformationTheory.klDiv (P k) (Q k)).toReal))
    (hEQ : Tendsto (fun k ↦ (d k * n k : ℝ) *
      (cramerRate (llr (P k) (Q k)) (Q k) (τ k)).toReal -
      ((n k : ℝ) * Real.log ((n k : ℝ) / Real.exp 1) + Real.log (n k : ℝ) + 1)) atTop atTop)
    (hEP : Tendsto (fun k ↦ (d k * n k : ℝ) *
      (cramerRate (llr (P k) (Q k)) (P k) (τ k)).toReal) atTop atTop) :
    Tendsto (fun k ↦ worstCaseRisk (n k) (d k) (Q k) (P k)
      (glrtTest (n k) (d k) (Q k) (P k) (τ k))) atTop (𝓝 0) := by
  have hev : ∀ᶠ k in atTop,
      worstCaseRisk (n k) (d k) (Q k) (P k) (glrtTest (n k) (d k) (Q k) (P k) (τ k)) ≤
        Real.exp (-((d k * n k : ℝ) *
          (cramerRate (llr (P k) (Q k)) (Q k) (τ k)).toReal -
          ((n k : ℝ) * Real.log ((n k : ℝ) / Real.exp 1) + Real.log (n k : ℝ) + 1))) +
        Real.exp (-(d k * n k : ℝ) *
          (cramerRate (llr (P k) (Q k)) (P k) (τ k)).toReal) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1), hd.eventually (eventually_ge_atTop 1),
      hPQ, hQP, hintP, hintQ, hτ] with k hnk hdk hPQk hQPk hintPk hintQk hτk
    have hQk := hQ k
    rw [hQk] at hPQk hQPk hintPk hintQk hτk ⊢
    refine (worstCaseRisk_glrtTest_le hnk hdk hPQk hQPk hintPk hintQk
      (Ioo_subset_Icc_self hτk)).trans_eq ?_
    congr 2; ring
  have hlim1 : Tendsto (fun k ↦ Real.exp (-((d k * n k : ℝ) *
      (cramerRate (llr (P k) (Q k)) (Q k) (τ k)).toReal -
      ((n k : ℝ) * Real.log ((n k : ℝ) / Real.exp 1) + Real.log (n k : ℝ) + 1)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hEQ)
  have hlim2 : Tendsto (fun k ↦ Real.exp (-(d k * n k : ℝ) *
      (cramerRate (llr (P k) (Q k)) (P k) (τ k)).toReal)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun k ↦ -(d k * n k : ℝ) *
        (cramerRate (llr (P k) (Q k)) (P k) (τ k)).toReal) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hEP).congr fun k ↦ (neg_mul _ _).symm
    exact Real.tendsto_exp_atBot.comp hneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun k ↦ worstCaseRisk_nonneg _ _ _ _ _) hev
  simpa using hlim1.add hlim2

/-- Strong detection admissibility corollary for `glrtTest`. -/
theorem isStrongDetectionAdmissible_glrtTest {α β : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    {n d : ℕ → ℕ} {μX : ∀ k, Measure (α k)} {μY : ∀ k, Measure (β k)}
    [∀ k, IsProbabilityMeasure (μX k)] [∀ k, IsProbabilityMeasure (μY k)]
    {Q P : ∀ k, Measure (α k × β k)} [∀ k, IsProbabilityMeasure (P k)] {τ : ℕ → ℝ}
    (hQ : ∀ k, Q k = (μX k).prod (μY k))
    (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop)
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k) (hQP : ∀ᶠ k in atTop, Q k ≪ P k)
    (hintP : ∀ᶠ k in atTop, Integrable (llr (P k) (Q k)) (P k))
    (hintQ : ∀ᶠ k in atTop, Integrable (llr (Q k) (P k)) (Q k))
    (hτ : ∀ᶠ k in atTop, τ k ∈ Ioo (-(InformationTheory.klDiv (Q k) (P k)).toReal)
      ((InformationTheory.klDiv (P k) (Q k)).toReal))
    (hEQ : Tendsto (fun k ↦ (d k * n k : ℝ) *
      (cramerRate (llr (P k) (Q k)) (Q k) (τ k)).toReal -
      ((n k : ℝ) * Real.log ((n k : ℝ) / Real.exp 1) + Real.log (n k : ℝ) + 1)) atTop atTop)
    (hEP : Tendsto (fun k ↦ (d k * n k : ℝ) *
      (cramerRate (llr (P k) (Q k)) (P k) (τ k)).toReal) atTop atTop) :
    IsStrongDetectionAdmissible n d Q P :=
  isStrongDetectionAdmissible_of_tendsto_worstCaseRisk
    (fun k ↦ measurable_glrtTest (n k) (d k) (Q k) (P k) (τ k))
    (tendsto_worstCaseRisk_glrtTest_zero hQ hn hd hPQ hQP hintP hintQ hτ hEQ hEP)

end GLRT

end Papers.arxiv_2311_05874
