module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.NonasympCSUpper

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Process.StoppedValue

/-!
# Betting Confidence Sequence Effective-Width Upper Bound (arXiv:2310.01547, §5.2, App. D.2)

Continuation of `Papers.arxiv_2310_01547.NonasympCSUpper`, proving:
- Bounded Wald optional stopping + Jensen bounds for oracle stopping times
  (`oracleStopPlus_min_wald_bound`, `oracleStopMinus_min_wald_bound`).
- Effective-width upper bound (`prop:betting-cs-width`, `newMain.tex:472–480, 1460–1529`) for
  general concave-regret betting strategies (`prop_betting_cs_width_of_regret`) and the uniform
  mixture betting strategy (`prop_betting_cs_width_log_succ`, `prop_betting_cs_width`).

## Source correspondence

* `prop:betting-cs-width` (`newMain.tex:472–480, 1460–1529`): `oracleStopPlus_min_wald_bound`,
  `oracleStopMinus_min_wald_bound`, `prop_betting_cs_width_of_regret`,
  `prop_betting_cs_width_log_succ`, `prop_betting_cs_width`.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Finset

namespace Papers.arxiv_2310_01547

section BettingCSUpperBound

private lemma isProb_map_one_sub_measure (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) :=
  ⟨by rw [Measure.map_apply (by fun_prop : Measurable (fun t : ℝ ↦ 1 - t)) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma identDistrib_one_sub_seq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) id PΩ P) (k : ℕ) :
    IdentDistrib (fun ω ↦ 1 - X k ω) id PΩ (P.map (fun t : ℝ ↦ 1 - t)) := by
  have h1 := (hident k).comp (by fun_prop : Measurable (fun t : ℝ ↦ 1 - t))
  exact ⟨h1.aemeasurable_fst, aemeasurable_id, by rw [Measure.map_id]; exact h1.map_eq⟩

private lemma ae_forall_mem_Icc_of_identDistrib {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} {P : Measure ℝ} {A B : ℝ} (hsupp : StrictSupportIcc P A B)
    {X : ℕ → Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) id PΩ P) :
    ∀ᵐ ω ∂PΩ, ∀ k, X k ω ∈ Set.Icc A B := by
  rw [ae_all_iff]
  intro k
  have h0' : PΩ (X k ⁻¹' (Set.Icc A B)ᶜ) = 0 := by
    have h1 := (hident k).measure_mem_eq (s := (Set.Icc A B)ᶜ) measurableSet_Icc.compl
    simpa [Set.preimage_id] using h1.trans (ae_iff.mp hsupp.ae_mem)
  exact ae_iff.mpr h0'

private lemma integral_comp_untopA_le_of_concaveOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {ℱ : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} {N : ℕ} (hτ : IsStoppingTime ℱ τ)
    (h1 : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) (hbdd : ∀ ω, τ ω ≤ (N : WithTop ℕ))
    {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g) :
    Integrable (fun ω ↦ g ((τ ω).untopA : ℝ)) PΩ ∧
      ∫ ω, g ((τ ω).untopA : ℝ) ∂PΩ ≤ g (∫ ω, ((τ ω).untopA : ℝ) ∂PΩ) := by
  have hτ_meas : Measurable τ := (hτ.measurable_of_le hbdd).mono (ℱ.le N) le_rfl
  let S : ℕ → Set Ω := fun k ↦ {ω | (τ ω).untopA = k}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ hτ_meas.untopA (measurableSet_singleton k)
  have hmem : ∀ ω, (τ ω).untopA ∈ Finset.Icc 1 N := fun ω ↦ by
    have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hbdd ω)
    have hlo : 1 ≤ (τ ω).untopA := (WithTop.le_untopA_iff hne).mpr (h1 ω)
    exact Finset.mem_Icc.mpr ⟨hlo, WithTop.untopA_le (hbdd ω)⟩
  have hdecomp : ∀ (φ : ℕ → ℝ),
      Integrable (fun ω ↦ φ (τ ω).untopA) PΩ ∧
        ∫ ω, φ (τ ω).untopA ∂PΩ = ∑ k ∈ Finset.Icc 1 N, PΩ.real (S k) * φ k := fun φ ↦ by
    have hpt : (fun ω ↦ φ (τ ω).untopA) =
        fun ω ↦ ∑ k ∈ Finset.Icc 1 N, (S k).indicator (fun _ ↦ φ k) ω := by
      ext ω
      rw [Finset.sum_eq_single (τ ω).untopA]
      · simp [S]
      · intro k _ hk
        exact Set.indicator_of_notMem
          (show ω ∉ S k from fun h ↦ hk (Eq.symm (Set.mem_ofPred.mp h))) _
      · intro hnot; exact absurd (hmem ω) hnot
    have hint_k : ∀ k ∈ Finset.Icc 1 N, Integrable ((S k).indicator (fun _ ↦ φ k)) PΩ :=
      fun k _ ↦ (integrable_const (φ k)).indicator (hS_meas k)
    refine ⟨by rw [hpt]; exact integrable_finsetSum _ hint_k, ?_⟩
    rw [hpt, integral_finsetSum _ hint_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _ (hS_meas k), smul_eq_mul]
  have hsum1 : ∑ k ∈ Finset.Icc 1 N, PΩ.real (S k) = 1 := by
    have h := (hdecomp (fun _ ↦ (1 : ℝ))).2
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
    exact h.symm
  have hid := hdecomp (fun k ↦ (k : ℝ))
  have hg := hdecomp (fun k ↦ g (k : ℝ))
  refine ⟨hg.1, ?_⟩
  rw [hg.2, hid.2]
  simpa only [smul_eq_mul] using hg_conc.le_map_sum (t := Finset.Icc 1 N)
    (w := fun k ↦ PΩ.real (S k)) (p := fun k ↦ (k : ℝ))
    (fun _ _ ↦ measureReal_nonneg) hsum1 (fun k _ ↦ Nat.cast_nonneg k)

/-- **Step 2 (bounded Wald + Jensen bound)** (`prop:betting-cs-width`, `newMain.tex:1494–1508`):
for any `m < 1`, concave nondecreasing regret `g` on `[0, ∞)` with `0 ≤ g 0`, and truncation
horizon `N ≥ 1`, letting `u = E[τ^+ ∧ N]` we have
`(u - 1) * klInfPlusUnit P m ≤ log (1 / α) + g u + log ((1 - A) / (1 - B))`. -/
theorem oracleStopPlus_min_wald_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : ℝ} (hsupp : StrictSupportIcc P A B) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X PΩ) (hident : ∀ k, IdentDistrib (X k) id PΩ P)
    {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : m < 1)
    {g : ℝ → ℝ} (hg0 : 0 ≤ g 0) (hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g) {N : ℕ} (hN : 1 ≤ N) :
    let τ := oracleStopPlus P X m α (fun t ↦ g t)
    let u := (∫⁻ ω, ENat.toENNReal (min (τ ω) (N : WithTop ℕ)) ∂PΩ).toReal
    (u - 1) * klInfPlusUnit P m ≤
      Real.log (1 / α) + g u + Real.log ((1 - A) / (1 - B)) := by
  intro τ u
  set ℱ := prefixFiltration X hX
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 + optBetPlus P m * (x - m))
  have hφ_meas : Measurable φ := by fun_prop
  let Z : ℕ → Ω → ℝ := fun k ω ↦ φ (X k ω)
  have hZ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k) := fun k ↦
    (hφ_meas.comp (measurable_prefixFiltration_succ X hX k)).stronglyMeasurable
  have hZ_int : ∀ k, Integrable (Z k) PΩ := fun k ↦
    ((hident k).comp hφ_meas).integrable_iff.mpr
      (integrable_log_one_add_of_strictSupportIcc hsupp hm (optBetPlus_mem_Icc P hm))
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂PΩ = klInfPlusUnit P m := fun k ↦ by
    change ∫ ω, (φ ∘ X k) ω ∂PΩ = klInfPlusUnit P m
    rw [((hident k).comp hφ_meas).integral_eq]
    simpa [φ, dualPayoffObj_def] using
      dualPayoffObj_optBetPlus_eq_klInfPlusUnit hsupp.ae_mem_Icc hm
  have hZ_cond : ∀ k, PΩ[Z k | ℱ k] =ᵐ[PΩ] fun _ ↦ klInfPlusUnit P m := fun k ↦ by
    filter_upwards [condExp_comp_of_indep
      (fun j ↦ (measurable_prefixFiltration_succ X hX j).stronglyMeasurable)
      (fun j ↦ hindep.indep_prefixFiltration hX j) φ hφ_meas k] with ω hω
    simpa [Z, hZ_mean k] using hω
  let τN : Ω → WithTop ℕ := fun ω ↦ min (τ ω) (N : WithTop ℕ)
  have hτN : IsStoppingTime ℱ τN :=
    (isStoppingTime_oracleStopPlus P hX m α (fun t ↦ g t)).min_const N
  have hbdd : ∀ ω, τN ω ≤ (N : WithTop ℕ) := fun _ ↦ min_le_right _ _
  have h1 : ∀ ω, (1 : WithTop ℕ) ≤ τN ω := fun ω ↦
    le_min (one_le_oracleStopPlus P X m α (fun t ↦ g t) ω) (WithTop.coe_le_coe.mpr hN)
  have hwald := integral_stoppedValue_partialSumProcess_of_le hZ_meas hZ_int hZ_cond hτN hbdd
  have hS_int : Integrable (stoppedValue (partialSumProcess Z) τN) PΩ :=
    integrable_stoppedValue ℕ hτN (integrable_partialSumProcess hZ_int) hbdd
  obtain ⟨_, hcast_eq⟩ := hτN.integral_untopA_eq_toReal_lintegral_of_le (P := PΩ) hbdd
  obtain ⟨hg_int, hg_jensen⟩ :=
    integral_comp_untopA_le_of_concaveOn (PΩ := PΩ) hτN h1 hbdd hg_conc
  have hpt : ∀ᵐ ω ∂PΩ, stoppedValue (partialSumProcess Z) τN ω ≤
      Real.log (1 / α) + g ((τN ω).untopA : ℝ) +
        klInfPlusUnit P m + Real.log ((1 - A) / (1 - B)) := by
    filter_upwards [ae_forall_mem_Icc_of_identDistrib hsupp hident] with ω hX_ω
    set k := (τN ω).untopA
    have hne : τN ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hbdd ω)
    have hcoe : (k : WithTop ℕ) = τN ω := by
      dsimp [k]; rw [WithTop.untopA_eq_untop hne]
      exact_mod_cast WithTop.coe_untop (τN ω) hne
    have hk1 : 1 ≤ k := (WithTop.le_untopA_iff hne).mpr (h1 ω)
    have hstop_eq : stoppedValue (partialSumProcess Z) τN ω =
        partialSumProcess Z (k - 1) ω + Z (k - 1) ω := by
      change partialSumProcess Z k ω = partialSumProcess Z (k - 1) ω + Z (k - 1) ω
      conv_lhs => rw [(Nat.sub_add_cancel hk1).symm]
      exact partialSumProcess_succ Z (k - 1) ω
    have hZ_last : Z (k - 1) ω ≤ klInfPlusUnit P m + Real.log ((1 - A) / (1 - B)) := by
      linarith [(abs_le.mp (abs_log_one_add_optBetPlus_sub_klInfPlusUnit_le hsupp hm
        (hX_ω (k - 1)))).2]
    have hS_prev : partialSumProcess Z (k - 1) ω ≤ Real.log (1 / α) + g (k : ℝ) := by
      by_cases hk_one : k = 1
      · rw [hk_one, Nat.sub_self, partialSumProcess_zero, Nat.cast_one]
        have hlog1 : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα0 hα1)
        have hg1 : 0 ≤ g (1 : ℝ) := hg0.trans (hg_mono le_rfl (by norm_num) (by norm_num))
        exact add_nonneg hlog1.le hg1
      · have hk1' : 1 ≤ k - 1 := by omega
        have hlt_k_nat : k - 1 < k := by omega
        have hlt_k : ((k - 1 : ℕ) : WithTop ℕ) < (k : WithTop ℕ) := by
          exact_mod_cast hlt_k_nat
        have hlt_τ : ((k - 1 : ℕ) : WithTop ℕ) < τ ω :=
          hlt_k.trans_le (hcoe.le.trans (min_le_left _ _))
        have hlog_lt : Real.log (oracleWealthPlus P X m (k - 1) ω) <
            Real.log (1 / α) + g ((k - 1 : ℕ) : ℝ) := by
          by_contra hge; push Not at hge
          exact hlt_τ.not_ge (oracleStopPlus_le hm hk1' hge)
        have hsum_eq : partialSumProcess Z (k - 1) ω =
            Real.log (oracleWealthPlus P X m (k - 1) ω) := by
          rw [partialSumProcess_def, oracleWealthPlus_def, Real.log_prod]
          exact fun i _ ↦ (one_add_mul_sub_pos_of_mem_Icc (A := A) hsupp.lt_one hm
            (optBetPlus_mem_Icc P hm) (hX_ω i)).ne'
        have hg_le : g ((k - 1 : ℕ) : ℝ) ≤ g (k : ℝ) :=
          hg_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le k 1))
        linarith
    rw [hstop_eq]; linarith
  have hrhs1_int : Integrable (fun ω ↦ Real.log (1 / α) + g ((τN ω).untopA : ℝ)) PΩ :=
    (integrable_const _).add hg_int
  have hrhs2_int : Integrable
      (fun ω ↦ Real.log (1 / α) + g ((τN ω).untopA : ℝ) + klInfPlusUnit P m) PΩ :=
    hrhs1_int.add (integrable_const _)
  have hrhs_int : Integrable (fun ω ↦ Real.log (1 / α) + g ((τN ω).untopA : ℝ) +
      klInfPlusUnit P m + Real.log ((1 - A) / (1 - B))) PΩ :=
    hrhs2_int.add (integrable_const _)
  have hint_le := integral_mono_ae hS_int hrhs_int hpt
  have hrhs_val : ∫ ω, (Real.log (1 / α) + g ((τN ω).untopA : ℝ) +
        klInfPlusUnit P m + Real.log ((1 - A) / (1 - B))) ∂PΩ =
      Real.log (1 / α) + ∫ ω, g ((τN ω).untopA : ℝ) ∂PΩ +
        klInfPlusUnit P m + Real.log ((1 - A) / (1 - B)) := by
    rw [integral_add hrhs2_int (integrable_const _),
      integral_add hrhs1_int (integrable_const _),
      integral_add (integrable_const _) hg_int]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hτN_u : (∫⁻ ω, ENat.toENNReal (τN ω) ∂PΩ).toReal = u := rfl
  rw [hτN_u, mul_comm (klInfPlusUnit P m) u] at hwald
  rw [hcast_eq, hτN_u] at hg_jensen
  linarith [hwald, hint_le, hrhs_val, hg_jensen]

/-- **Step 2 (symmetric bounded Wald + Jensen bound)** for `oracleStopMinus`. -/
theorem oracleStopMinus_min_wald_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : ℝ} (hsupp : StrictSupportIcc P A B) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X PΩ) (hident : ∀ k, IdentDistrib (X k) id PΩ P)
    {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    {g : ℝ → ℝ} (hg0 : 0 ≤ g 0) (hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g) {N : ℕ} (hN : 1 ≤ N) :
    let τ := oracleStopMinus P X m α (fun t ↦ g t)
    let u := (∫⁻ ω, ENat.toENNReal (min (τ ω) (N : WithTop ℕ)) ∂PΩ).toReal
    (u - 1) * klInfMinusUnit P m ≤ Real.log (1 / α) + g u + Real.log (B / A) := by
  intro τ u
  dsimp only [τ, u]
  have : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub_measure P
  have h := oracleStopPlus_min_wald_bound hsupp.map_one_sub
    (fun k ↦ (hX k).const_sub (1 : ℝ))
    (hindep.comp (fun _ t ↦ 1 - t) (fun _ ↦ by fun_prop))
    (identDistrib_one_sub_seq hident) hα0 hα1 (m := 1 - m) (by linarith) hg0 hg_mono hg_conc hN
  dsimp only at h
  have hratio : (1 - (1 - B)) / (1 - (1 - A)) = B / A := by ring
  have hD_eq : klInfPlusUnit (P.map (fun t : ℝ ↦ 1 - t)) (1 - m) = klInfMinusUnit P m :=
    (klInfMinusUnit_eq_klInfPlusUnit_map_one_sub P m).symm
  simp_rw [oracleStopMinus_eq_oracleStopPlus_one_sub, ← hD_eq, ← hratio]
  exact h

private lemma lintegral_oracleStopPlus_le_half {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : ℝ} (hsupp : StrictSupportIcc P A B) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X PΩ) (hident : ∀ k, IdentDistrib (X k) id PΩ P)
    {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : m < 1)
    {g : ℝ → ℝ} (hg0 : 0 ≤ g 0) (hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g) {n : ℕ} (hn : 1 ≤ n)
    (hb_lt : (2 * Real.log (1 / α) + 2 * g n + 2 * bettingCSConst A B) / n <
      2 * max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A)))
    (hD_ge : (2 * Real.log (1 / α) + 2 * g n + 2 * bettingCSConst A B) / n ≤
      klInfPlusUnit P m) :
    ∫⁻ ω, ENat.toENNReal (oracleStopPlus P X m α (fun t ↦ g t) ω) ∂PΩ ≤
      ENNReal.ofReal ((n : ℝ) / 2) := by
  set C := bettingCSConst A B
  set K := max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A))
  set b := (2 * Real.log (1 / α) + 2 * g n + 2 * C) / n
  set D := klInfPlusUnit P m
  change b < 2 * K at hb_lt
  change b ≤ D at hD_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogα : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα0 hα1)
  have hgn_nn : 0 ≤ g n := hg0.trans (hg_mono le_rfl (Nat.cast_nonneg n) (Nat.cast_nonneg n))
  have hC_pos : 0 < C := bettingCSConst_pos hsupp.pos hsupp.le hsupp.lt_one
  have h3K_le_C : 3 * K ≤ C := by
    dsimp only [C, K]; rw [bettingCSConst_def]; exact le_max_right _ _
  have hb_pos : 0 < b := div_pos (by linarith) hn_pos
  have hK_pos : 0 < K := by linarith
  have ht0_ge2 : (2 : ℝ) ≤ (n : ℝ) / 2 := by
    have h6 : 6 * K / (n : ℝ) < 2 * K :=
      lt_of_le_of_lt ((div_le_div_iff_of_pos_right hn_pos).mpr (by linarith)) hb_lt
    rw [div_lt_iff₀ hn_pos] at h6
    have hn4 : (4 : ℕ) ≤ n := by
      have : (3 : ℕ) < n := Nat.cast_lt.mp (show (3 : ℝ) < (n : ℝ) by nlinarith)
      omega
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hτ := isStoppingTime_oracleStopPlus P hX m α (fun t ↦ g t)
  refine le_of_tendsto (hτ.tendsto_lintegral_min_toENNReal PΩ) (Eventually.of_forall fun N ↦ ?_)
  by_cases hN0 : N = 0
  · subst hN0
    exact (lintegral_mono fun _ ↦ (ENat.toENNReal_mono (min_le_right _ _)).trans_eq
      (by rw [Nat.cast_zero, ENat.toENNReal_zero] :
        ENat.toENNReal ((0 : ℕ) : ℕ∞) = 0)).trans (by simp)
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    set u := (∫⁻ ω, ENat.toENNReal (min (oracleStopPlus P X m α (fun t ↦ g t) ω)
      (N : WithTop ℕ)) ∂PΩ).toReal
    have hfin : ∫⁻ ω, ENat.toENNReal (min (oracleStopPlus P X m α (fun t ↦ g t) ω)
        (N : WithTop ℕ)) ∂PΩ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) ?_
      calc _ ≤ ∫⁻ _ω, (N : ℝ≥0∞) ∂PΩ := lintegral_mono fun ω ↦
              (ENat.toENNReal_mono (min_le_right _ _)).trans_eq (ENat.toENNReal_coe N)
        _ = (N : ℝ≥0∞) := by simp
    have hu_le : u ≤ (n : ℝ) / 2 := by
      have hwald := oracleStopPlus_min_wald_bound hsupp hX hindep hident hα0 hα1 hm hg0 hg_mono
        hg_conc hN1
      have hK_ge : Real.log ((1 - A) / (1 - B)) ≤ K := le_max_left _ _
      by_contra hgt; push Not at hgt
      set t₀ := (n : ℝ) / 2
      have ht0_pos : 0 < t₀ := by linarith
      have hu_pos : 0 < u := ht0_pos.trans hgt
      have hgt0_le : g t₀ ≤ g n :=
        hg_mono ht0_pos.le (Nat.cast_nonneg n) (by dsimp [t₀]; linarith)
      have hgu_le : g u ≤ (u / t₀) * g n := by
        have ha_nn : 0 ≤ t₀ / u := div_nonneg ht0_pos.le hu_pos.le
        have hb_nn : 0 ≤ 1 - t₀ / u := sub_nonneg.mpr ((div_le_one hu_pos).mpr hgt.le)
        have hcomb : (t₀ / u) * u + (1 - t₀ / u) * 0 = t₀ := by field_simp [hu_pos.ne']; ring
        have hconc := hg_conc.2 hu_pos.le le_rfl ha_nn hb_nn (by ring)
        simp only [smul_eq_mul] at hconc; rw [hcomb] at hconc
        have h1 : t₀ * g u / u ≤ g t₀ := by
          rw [← div_mul_eq_mul_div]; nlinarith [mul_nonneg hb_nn hg0]
        rw [div_le_iff₀ hu_pos] at h1
        have h2 : g u ≤ (u / t₀) * g t₀ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ ht0_pos]; linarith
        exact h2.trans (mul_le_mul_of_nonneg_left hgt0_le (div_nonneg hu_pos.le ht0_pos.le))
      have ht0b : t₀ * b = Real.log (1 / α) + g n + C := by
        dsimp [t₀, b]; field_simp [hn_pos.ne']
      have hslope_pos : 0 < D - g n / t₀ := by
        have : g n / t₀ < b := by rw [div_lt_iff₀ ht0_pos]; linarith
        linarith
      have hstrict := mul_lt_mul_of_pos_right hgt hslope_pos
      have hlhs : t₀ * (D - g n / t₀) = t₀ * D - g n := by
        rw [mul_sub, mul_div_cancel₀ _ ht0_pos.ne']
      have hrhs : u * (D - g n / t₀) ≤ Real.log (1 / α) + K + D := by
        have : u * (g n / t₀) = (u / t₀) * g n := by ring
        nlinarith
      have hlow : Real.log (1 / α) + g n + K < (t₀ - 1) * D := by
        have := mul_le_mul_of_nonneg_left hD_ge (show 0 ≤ t₀ - 1 by linarith)
        nlinarith
      linarith
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hu_le

private lemma ae_oracleStopPlus_le_of_two_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : ℝ} (hsupp : StrictSupportIcc P A B) {X : ℕ → Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) id PΩ P)
    {α m : ℝ} (hm : m < 1) {g : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hb_ge : 2 * max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A)) ≤
      (2 * Real.log (1 / α) + 2 * g n + 2 * bettingCSConst A B) / n)
    (hD_ge : (2 * Real.log (1 / α) + 2 * g n + 2 * bettingCSConst A B) / n ≤
      klInfPlusUnit P m) :
    ∀ᵐ ω ∂PΩ, oracleStopPlus P X m α (fun t ↦ g t) ω ≤ (n : WithTop ℕ) := by
  set C := bettingCSConst A B
  set K := max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A))
  set b := (2 * Real.log (1 / α) + 2 * g n + 2 * C) / n
  set D := klInfPlusUnit P m
  change 2 * K ≤ b at hb_ge
  change b ≤ D at hD_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hC_pos : 0 < C := bettingCSConst_pos hsupp.pos hsupp.le hsupp.lt_one
  have hnb : (n : ℝ) * (b / 2) = Real.log (1 / α) + g n + C := by
    dsimp [b]; field_simp [hn_pos.ne']
  filter_upwards [ae_forall_mem_Icc_of_identDistrib hsupp hident] with ω hX_ω
  refine oracleStopPlus_le hm hn ?_
  rw [oracleWealthPlus_def, Real.log_prod]
  · have hsum_ge : ∑ _i ∈ Finset.range n, (D - K) ≤
        ∑ i ∈ Finset.range n, Real.log (1 + optBetPlus P m * (X i ω - m)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habs := abs_log_one_add_optBetPlus_sub_klInfPlusUnit_le hsupp hm (hX_ω i)
      have hK_ge : Real.log ((1 - A) / (1 - B)) ≤ K := le_max_left _ _
      linarith [(abs_le.mp habs).1]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
    have hmul := mul_le_mul_of_nonneg_left (show b / 2 ≤ D - K by linarith) hn_pos.le
    linarith
  · exact fun i _ ↦ (one_add_mul_sub_pos_of_mem_Icc (A := A) hsupp.lt_one hm
      (optBetPlus_mem_Icc P hm) (hX_ω i)).ne'

private lemma lintegral_oracleStopMinus_le_half {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : ℝ} (hsupp : StrictSupportIcc P A B) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X PΩ) (hident : ∀ k, IdentDistrib (X k) id PΩ P)
    {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    {g : ℝ → ℝ} (hg0 : 0 ≤ g 0) (hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g) {n : ℕ} (hn : 1 ≤ n)
    (hb_lt : (2 * Real.log (1 / α) + 2 * g n + 2 * bettingCSConst A B) / n <
      2 * max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A)))
    (hD_ge : (2 * Real.log (1 / α) + 2 * g n + 2 * bettingCSConst A B) / n ≤
      klInfMinusUnit P m) :
    ∫⁻ ω, ENat.toENNReal (oracleStopMinus P X m α (fun t ↦ g t) ω) ∂PΩ ≤
      ENNReal.ofReal ((n : ℝ) / 2) := by
  have : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub_measure P
  have hK : max (Real.log ((1 - (1 - B)) / (1 - (1 - A)))) (Real.log ((1 - A) / (1 - B))) =
      max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A)) := by
    rw [show (1 - (1 - B)) / (1 - (1 - A)) = B / A by ring, max_comm]
  have hC := bettingCSConst_symm A B
  have hD := (klInfMinusUnit_eq_klInfPlusUnit_map_one_sub P m).symm
  simp_rw [oracleStopMinus_eq_oracleStopPlus_one_sub]
  exact lintegral_oracleStopPlus_le_half hsupp.map_one_sub (fun k ↦ (hX k).const_sub (1 : ℝ))
    (hindep.comp (fun _ t ↦ 1 - t) (fun _ ↦ measurable_const.sub measurable_id))
    (identDistrib_one_sub_seq hident) hα0 hα1 (by linarith) hg0 hg_mono hg_conc hn
    (by rwa [hC, hK]) (by rwa [hC, hD])

private lemma ae_oracleStopMinus_le_of_two_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : ℝ} (hsupp : StrictSupportIcc P A B) {X : ℕ → Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) id PΩ P)
    {α m : ℝ} (hm : 0 < m) {g : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hb_ge : 2 * max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A)) ≤
      (2 * Real.log (1 / α) + 2 * g n + 2 * bettingCSConst A B) / n)
    (hD_ge : (2 * Real.log (1 / α) + 2 * g n + 2 * bettingCSConst A B) / n ≤
      klInfMinusUnit P m) :
    ∀ᵐ ω ∂PΩ, oracleStopMinus P X m α (fun t ↦ g t) ω ≤ (n : WithTop ℕ) := by
  have : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub_measure P
  have hK : max (Real.log ((1 - (1 - B)) / (1 - (1 - A)))) (Real.log ((1 - A) / (1 - B))) =
      max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A)) := by
    rw [show (1 - (1 - B)) / (1 - (1 - A)) = B / A by ring, max_comm]
  have hC := bettingCSConst_symm A B
  have hD := (klInfMinusUnit_eq_klInfPlusUnit_map_one_sub P m).symm
  simp_rw [oracleStopMinus_eq_oracleStopPlus_one_sub]
  exact ae_oracleStopPlus_le_of_two_mul_le hsupp.map_one_sub (identDistrib_one_sub_seq hident)
    (by linarith) hn (by rwa [hC, hK]) (by rwa [hC, hD])

/-- **Betting CS effective-width upper bound for general concave-regret strategies**
(`prop:betting-cs-width`, `newMain.tex:472–480, 1460–1529`): under `StrictSupportIcc P A B`,
for any real wealth process `W` with concave nondecreasing regret `g` on `[0, ∞)` (`0 ≤ g 0`)
and any `n ≥ 1`,
`effectiveWidth PΩ CS n ≤ 2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b)`
where `b = (2 * log (1 / α) + 2 * g n + 2 * bettingCSConst A B) / n`. -/
theorem prop_betting_cs_width_of_regret {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : ℝ} (hsupp : StrictSupportIcc P A B) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X PΩ) (hident : ∀ k, IdentDistrib (X k) id PΩ P)
    (W : ℝ → ℕ → Ω → ℝ) {g : ℝ → ℝ} (hg0 : 0 ≤ g 0)
    (hg_mono : MonotoneOn g (Set.Ici (0 : ℝ))) (hg_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n)
    (hW_pos : ∀ᵐ ω ∂PΩ, ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1, 0 < W m t ω)
    (hreg : ∀ᵐ ω ∂PΩ, ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1,
      sSup ((fun l : ℝ ↦ Real.log (∏ i ∈ Finset.range t, (1 + l * (X i ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) - Real.log (W m t ω) ≤ g t) :
    let μ := ∫ x, x ∂P
    let b := (2 * Real.log (1 / α) + 2 * g n + 2 * bettingCSConst A B) / n
    let CS := ProbabilityTheory.runningIntersection (bettingCIExt (wealthExtOfReal X W) α)
    effectiveWidth PΩ CS n ≤
      2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b) := by
  intro μ b CS
  set C := bettingCSConst A B
  set K := max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A))
  set r : ℕ → ℝ := fun t ↦ g t
  have hμ_Ioo : μ ∈ Set.Ioo (0 : ℝ) 1 := hsupp.integral_mem_Ioo
  have hμ_Icc : μ ∈ Set.Icc (0 : ℝ) 1 := ⟨hμ_Ioo.1.le, hμ_Ioo.2.le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogα : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα0 hα1)
  have hC_pos : 0 < C := bettingCSConst_pos hsupp.pos hsupp.le hsupp.lt_one
  have hgn_nn : 0 ≤ g n := hg0.trans (hg_mono le_rfl (Nat.cast_nonneg n) (Nat.cast_nonneg n))
  have hb_pos : 0 < b := by
    have hC' : 0 < bettingCSConst A B := hC_pos
    exact div_pos (by linarith) hn_pos
  have hr_pos : ∀ t ≥ 1, 0 < Real.log (1 / α) + r t := fun t _ ↦ by
    linarith [hg0.trans (hg_mono le_rfl (Nat.cast_nonneg t) (Nat.cast_nonneg t))]
  have hw0_pos : 0 < 2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b) :=
    mul_pos two_pos (lt_of_lt_of_le (sub_pos.mpr
      (integral_lt_klInfPlusUnitInv hsupp.ae_mem_Icc hμ_Ioo.2 hb_pos)) (le_max_left _ _))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set w := 2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b) + ε
  have hw_pos : 0 < w := by linarith
  refine effectiveWidth_le_of_lintegral_le hw_pos ?_
  have hle_max : ∀ᵐ ω ∂PΩ, stoppingTimeWidth CS w ω ≤
      max (oracleStopPlus P X (μ + w / 2) α r ω) (oracleStopMinus P X (μ - w / 2) α r ω) := by
    filter_upwards [ae_forall_mem_Icc_of_identDistrib hsupp hident, hW_pos, hreg] with
      ω hX_ω hWp hrg
    have hX01 : ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨hsupp.pos.le.trans (hX_ω i).1, (hX_ω i).2.trans hsupp.lt_one.le⟩
    exact lemma_oracle_stopping_time_of_regret P X W r hα0 hα1 hw_pos hμ_Icc hr_pos hX01 hWp hrg
  have hplus_gt : klInfPlusUnitInv P b < μ + w / 2 := by
    have := le_max_left (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b)
    dsimp [w]; linarith
  have hminus_lt : μ - w / 2 < klInfMinusUnitInv P b := by
    have := le_max_right (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b)
    dsimp [w]; linarith
  rcases le_or_gt (2 * K) b with hb_ge | hb_lt
  · have hplus_ae : ∀ᵐ ω ∂PΩ, oracleStopPlus P X (μ + w / 2) α r ω ≤ (n : WithTop ℕ) := by
      by_cases hm : μ + w / 2 < 1
      · exact ae_oracleStopPlus_le_of_two_mul_le hsupp hident hm hn hb_ge
          (le_klInfPlusUnit_of_klInfPlusUnitInv_lt hsupp.ae_mem_Icc hplus_gt hm)
      · exact Eventually.of_forall fun ω ↦ by
          rw [oracleStopPlus_def, ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp hm) h)]
          exact_mod_cast hn
    have hminus_ae : ∀ᵐ ω ∂PΩ, oracleStopMinus P X (μ - w / 2) α r ω ≤ (n : WithTop ℕ) := by
      by_cases hm : 0 < μ - w / 2
      · exact ae_oracleStopMinus_le_of_two_mul_le hsupp hident hm hn hb_ge
          (le_klInfMinusUnit_of_lt_klInfMinusUnitInv hsupp.ae_mem_Icc hm hminus_lt)
      · exact Eventually.of_forall fun ω ↦ by
          rw [oracleStopMinus_def, ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp hm) h)]
          exact_mod_cast hn
    calc ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth CS w ω) ∂PΩ
        ≤ ∫⁻ _ω, (n : ℝ≥0∞) ∂PΩ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hle_max, hplus_ae, hminus_ae] with ω hm hp hmi
          exact (ENat.toENNReal_mono (hm.trans (max_le hp hmi))).trans_eq (ENat.toENNReal_coe n)
      _ = (n : ℝ≥0∞) := by simp
  · have h3K_le_C : 3 * K ≤ C := by
      dsimp only [C, K]; rw [bettingCSConst_def]; exact le_max_right _ _
    have hK_pos : 0 < K := by linarith
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
      have h6 : 6 * K / (n : ℝ) < 2 * K := by
        have h6_le : 6 * K ≤ 2 * Real.log (1 / α) + 2 * g n + 2 * bettingCSConst A B := by
          dsimp only [C] at h3K_le_C; linarith
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right h6_le hn_pos.le) hb_lt
      rw [div_lt_iff₀ hn_pos] at h6; nlinarith
    have hplus_int : ∫⁻ ω, ENat.toENNReal (oracleStopPlus P X (μ + w / 2) α r ω) ∂PΩ ≤
        ENNReal.ofReal ((n : ℝ) / 2) := by
      by_cases hm : μ + w / 2 < 1
      · exact lintegral_oracleStopPlus_le_half hsupp hX hindep hident hα0 hα1 hm hg0 hg_mono
          hg_conc hn hb_lt (le_klInfPlusUnit_of_klInfPlusUnitInv_lt hsupp.ae_mem_Icc hplus_gt hm)
      · have hconst : (fun ω ↦ ENat.toENNReal (oracleStopPlus P X (μ + w / 2) α r ω)) =
            fun _ ↦ (1 : ℝ≥0∞) := by
          ext ω; rw [oracleStopPlus_def, ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp hm) h)]
          exact ENat.toENNReal_one
        rw [hconst, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hminus_int : ∫⁻ ω, ENat.toENNReal (oracleStopMinus P X (μ - w / 2) α r ω) ∂PΩ ≤
        ENNReal.ofReal ((n : ℝ) / 2) := by
      by_cases hm : 0 < μ - w / 2
      · exact lintegral_oracleStopMinus_le_half hsupp hX hindep hident hα0 hα1 hm hg0 hg_mono
          hg_conc hn hb_lt
          (le_klInfMinusUnit_of_lt_klInfMinusUnitInv hsupp.ae_mem_Icc hm hminus_lt)
      · have hconst : (fun ω ↦ ENat.toENNReal (oracleStopMinus P X (μ - w / 2) α r ω)) =
            fun _ ↦ (1 : ℝ≥0∞) := by
          ext ω; rw [oracleStopMinus_def, ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp hm) h)]
          exact ENat.toENNReal_one
        rw [hconst, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hmeas_p : Measurable (fun ω ↦ ENat.toENNReal (oracleStopPlus P X (μ + w / 2) α r ω)) :=
      (measurable_of_countable (f := fun x : WithTop ℕ ↦ ENat.toENNReal x)).comp
        (isStoppingTime_oracleStopPlus P hX (μ + w / 2) α r).measurable'
    calc ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth CS w ω) ∂PΩ
        ≤ ∫⁻ ω, (ENat.toENNReal (oracleStopPlus P X (μ + w / 2) α r ω) +
            ENat.toENNReal (oracleStopMinus P X (μ - w / 2) α r ω)) ∂PΩ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hle_max] with ω hle
          rcases le_total (oracleStopPlus P X (μ + w / 2) α r ω)
              (oracleStopMinus P X (μ - w / 2) α r ω) with hpm | hmp
          · rw [max_eq_right hpm] at hle
            exact (ENat.toENNReal_mono hle).trans le_add_self
          · rw [max_eq_left hmp] at hle
            exact (ENat.toENNReal_mono hle).trans le_self_add
      _ = (∫⁻ ω, ENat.toENNReal (oracleStopPlus P X (μ + w / 2) α r ω) ∂PΩ) +
            (∫⁻ ω, ENat.toENNReal (oracleStopMinus P X (μ - w / 2) α r ω) ∂PΩ) :=
          lintegral_add_left hmeas_p _
      _ ≤ ENNReal.ofReal ((n : ℝ) / 2) + ENNReal.ofReal ((n : ℝ) / 2) :=
          add_le_add hplus_int hminus_int
      _ = (n : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves,
            ENNReal.ofReal_natCast]

private lemma concaveOn_log_add_one :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ Real.log (t + 1)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hx1 : 0 < x + 1 := by linarith [Set.mem_Ici.mp hx]
  have hy1 : 0 < y + 1 := by linarith [Set.mem_Ici.mp hy]
  have hz : 0 < a * x + b * y + 1 := by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx1 hz)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy1 hz)
  rw [Real.log_div hx1.ne' hz.ne'] at h1
  rw [Real.log_div hy1.ne' hz.ne'] at h2
  have hcomb : a * ((x + 1) / (a * x + b * y + 1) - 1) +
      b * ((y + 1) / (a * x + b * y + 1) - 1) = 0 := by
    field_simp [hz.ne']; nlinarith
  have hsum := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlog_eq : a * Real.log (a * x + b * y + 1) + b * Real.log (a * x + b * y + 1) =
      Real.log (a * x + b * y + 1) := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Betting CS effective-width upper bound for the uniform mixture CS** (sharp `log (n + 1)`
regret form, valid for all `n ≥ 1`):
`effectiveWidth PΩ CS n ≤ 2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b)`
with `b = (2 * log (1 / α) + 2 * log (n + 1) + 2 * bettingCSConst A B) / n`. -/
theorem prop_betting_cs_width_log_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : ℝ} (hsupp : StrictSupportIcc P A B) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X PΩ) (hident : ∀ k, IdentDistrib (X k) id PΩ P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    let μ := ∫ x, x ∂P
    let b := (2 * Real.log (1 / α) + 2 * Real.log ((n : ℝ) + 1) + 2 * bettingCSConst A B) / n
    let CS := ProbabilityTheory.runningIntersection (bettingCIExt (mixtureWealthExt X) α)
    effectiveWidth PΩ CS n ≤
      2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b) := by
  intro μ b CS
  have hg0 : 0 ≤ Real.log ((0 : ℝ) + 1) := by simp
  have hg_mono : MonotoneOn (fun t : ℝ ↦ Real.log (t + 1)) (Set.Ici (0 : ℝ)) :=
    fun x hx _ _ hxy ↦ Real.log_le_log (by linarith [Set.mem_Ici.mp hx]) (by linarith)
  have hX01 : ∀ᵐ ω ∂PΩ, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_forall_mem_Icc_of_identDistrib hsupp hident] with ω hω i
    exact ⟨hsupp.pos.le.trans (hω i).1, (hω i).2.trans hsupp.lt_one.le⟩
  have hW_pos : ∀ᵐ ω ∂PΩ, ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1, 0 < mixtureWealth X m t ω := by
    filter_upwards [hX01] with ω hω m hm t _; exact mixtureWealth_pos X hm (fun i _ ↦ hω i)
  have hreg : ∀ᵐ ω ∂PΩ, ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1,
      sSup ((fun l : ℝ ↦ Real.log (∏ i ∈ Finset.range t, (1 + l * (X i ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) - Real.log (mixtureWealth X m t ω) ≤
          Real.log ((t : ℝ) + 1) := by
    filter_upwards [hX01] with ω hω m hm t _
    have hb := bettingRegret_mixtureBet_le_log_succ X hm t (fun i _ ↦ hω i)
    rwa [bettingRegret_def, bettingWealth_mixtureBet_eq X hm (fun i _ ↦ hω i)] at hb
  have h := prop_betting_cs_width_of_regret hsupp hX hindep hident (mixtureWealth X)
    hg0 hg_mono concaveOn_log_add_one hα0 hα1 hn hW_pos hreg
  simpa only [wealthExtOfReal_mixtureWealth_eq] using h

private lemma oracleStopPlus_le_one_of_le {Ω : Type*} {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B m α : ℝ} (hsupp : StrictSupportIcc P A B) (hm : m < 1) {X : ℕ → Ω → ℝ} {ω : Ω}
    (hx : X 0 ω ∈ Set.Icc A B)
    (hD : Real.log (1 / α) + Real.log 2 + Real.log ((1 - A) / (1 - B)) ≤ klInfPlusUnit P m) :
    oracleStopPlus P X m α (fun t ↦ Real.log ((t : ℝ) + 1)) ω ≤ (1 : WithTop ℕ) := by
  refine oracleStopPlus_le (t := 1) hm le_rfl ?_
  have habs := abs_log_one_add_optBetPlus_sub_klInfPlusUnit_le hsupp hm hx
  rw [oracleWealthPlus_def, Finset.prod_range_one, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num]
  linarith [(abs_le.mp habs).1]

/-- **Theorem 3 (`prop:betting-cs-width`, `newMain.tex:472–480`)**: under
`StrictSupportIcc P A B`, for every `n ≥ 1` and `α ∈ (0, 1)`, the effective width of the uniform
mixture betting CS satisfies
`effectiveWidth PΩ CS n ≤ 2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b)`
with `b = (2 * log (n ^ 2 / α) + 2 * bettingCSConst A B) / n`. -/
theorem prop_betting_cs_width {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : ℝ} (hsupp : StrictSupportIcc P A B) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X PΩ) (hident : ∀ k, IdentDistrib (X k) id PΩ P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    let μ := ∫ x, x ∂P
    let b := (2 * Real.log ((n : ℝ) ^ 2 / α) + 2 * bettingCSConst A B) / n
    let CS := ProbabilityTheory.runningIntersection (bettingCIExt (mixtureWealthExt X) α)
    effectiveWidth PΩ CS n ≤
      2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b) := by
  intro μ b CS
  by_cases hn1 : n = 1
  · subst hn1
    set C := bettingCSConst A B
    have hμ_Ioo : μ ∈ Set.Ioo (0 : ℝ) 1 := hsupp.integral_mem_Ioo
    have hlogα : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα0 hα1)
    have hC_pos : 0 < C := bettingCSConst_pos hsupp.pos hsupp.le hsupp.lt_one
    have hb_eq : b = 2 * Real.log (1 / α) + 2 * C := by dsimp [b, C]; simp
    have hb_pos : 0 < b := by linarith
    have hl1 : Real.log 2 + Real.log ((1 - A) / (1 - B)) ≤ C := by
      have h1B : 0 < 1 - B := sub_pos.mpr hsupp.lt_one
      have h1A : 0 < 1 - A := by linarith [hsupp.le, hsupp.lt_one]
      rw [← Real.log_mul two_ne_zero (div_pos h1A h1B).ne', mul_div_assoc']
      dsimp only [C]; rw [bettingCSConst_def]; exact (le_max_left _ _).trans (le_max_left _ _)
    have hl2 : Real.log 2 + Real.log (B / A) ≤ C := by
      have hB0 : 0 < B := lt_of_lt_of_le hsupp.pos hsupp.le
      rw [← Real.log_mul two_ne_zero (div_pos hB0 hsupp.pos).ne', mul_div_assoc']
      dsimp only [C]; rw [bettingCSConst_def]; exact (le_max_right _ _).trans (le_max_left _ _)
    have hw0_pos : 0 < 2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b) :=
      mul_pos two_pos (lt_of_lt_of_le (sub_pos.mpr
        (integral_lt_klInfPlusUnitInv hsupp.ae_mem_Icc hμ_Ioo.2 hb_pos)) (le_max_left _ _))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set w := 2 * max (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b) + ε
    have hw_pos : 0 < w := by linarith
    refine effectiveWidth_le_of_lintegral_le hw_pos ?_
    have hplus_gt : klInfPlusUnitInv P b < μ + w / 2 := by
      have := le_max_left (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b)
      dsimp [w]; linarith
    have hminus_lt : μ - w / 2 < klInfMinusUnitInv P b := by
      have := le_max_right (klInfPlusUnitInv P b - μ) (μ - klInfMinusUnitInv P b)
      dsimp [w]; linarith
    have hstop1 : ∀ᵐ ω ∂PΩ, stoppingTimeWidth CS w ω ≤ (1 : WithTop ℕ) := by
      filter_upwards [ae_forall_mem_Icc_of_identDistrib hsupp hident] with ω hX_ω
      have hX01 : ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
        ⟨hsupp.pos.le.trans (hX_ω i).1, (hX_ω i).2.trans hsupp.lt_one.le⟩
      have hdom := lemma_oracle_stopping_time P X hα0 hα1 hw_pos ⟨hμ_Ioo.1.le, hμ_Ioo.2.le⟩ hX01
      have hp1 : oracleStopPlus P X (μ + w / 2) α (fun t ↦ Real.log ((t : ℝ) + 1)) ω ≤ 1 := by
        by_cases hm : μ + w / 2 < 1
        · have hD := le_klInfPlusUnit_of_klInfPlusUnitInv_lt hsupp.ae_mem_Icc hplus_gt hm
          exact oracleStopPlus_le_one_of_le hsupp hm (hX_ω 0) (by linarith)
        · rw [oracleStopPlus_def, ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp hm) h)]
      have hmi1 : oracleStopMinus P X (μ - w / 2) α (fun t ↦ Real.log ((t : ℝ) + 1)) ω ≤ 1 := by
        by_cases hm : 0 < μ - w / 2
        · have : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub_measure P
          have hD := le_klInfMinusUnit_of_lt_klInfMinusUnitInv hsupp.ae_mem_Icc hm hminus_lt
          rw [klInfMinusUnit_eq_klInfPlusUnit_map_one_sub] at hD
          rw [oracleStopMinus_eq_oracleStopPlus_one_sub]
          refine oracleStopPlus_le_one_of_le hsupp.map_one_sub (by linarith)
            ⟨by linarith [(hX_ω 0).2], by linarith [(hX_ω 0).1]⟩ ?_
          rw [show (1 - (1 - B)) / (1 - (1 - A)) = B / A by ring]; linarith
        · rw [oracleStopMinus_def, ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp hm) h)]
      exact hdom.trans (max_le hp1 hmi1)
    calc ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth CS w ω) ∂PΩ
        ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂PΩ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hstop1] with ω h1
          exact (ENat.toENNReal_mono h1).trans_eq ENat.toENNReal_one
      _ = ((1 : ℕ) : ℝ≥0∞) := by simp
  · have hn2 : 2 ≤ n := by omega
    have hbase := prop_betting_cs_width_log_succ hsupp hX hindep hident hα0 hα1 hn
    set b₁ := (2 * Real.log (1 / α) + 2 * Real.log ((n : ℝ) + 1) + 2 * bettingCSConst A B) / n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_le : Real.log (1 / α) + Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2 / α) := by
      have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlog_sq : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_div (pow_ne_zero 2 hn_pos.ne') hα0.ne', Real.log_div one_ne_zero hα0.ne',
        Real.log_one]
      linarith
    have hb_le : b₁ ≤ b := (div_le_div_iff_of_pos_right hn_pos).mpr (by linarith)
    refine hbase.trans (mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) two_pos.le)
    · linarith [klInfPlusUnitInv_mono P hb_le]
    · linarith [klInfMinusUnitInv_anti P hb_le]

end BettingCSUpperBound

end Papers.arxiv_2310_01547
