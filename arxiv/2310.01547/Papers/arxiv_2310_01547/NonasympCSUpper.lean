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

public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Papers.arxiv_2310_01547.InfoProjectionLocal
public import Papers.arxiv_2310_01547.MixtureStrategy
public import Papers.arxiv_2310_01547.NonasympCS

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Betting CS Upper Bound: Oracle Stopping Times (arXiv:2310.01547, §5.2, App. D.2)

First part of the non-asymptotic effective-width upper bound for betting confidence sequences from
Shekhar and Ramdas (2023), building on `Papers.arxiv_2310_01547.NonasympCS`:
- Strict interior support assumption `StrictSupportIcc` (`assump:support`, `newMain.tex:467–470`).
- Oracle wealth processes `oracleWealthPlus`/`oracleWealthMinus`, oracle stopping times
  `oracleStopPlus`/`oracleStopMinus`, their measurability as stopping times
  `isStoppingTime_oracleStopPlus`/`isStoppingTime_oracleStopMinus`, and the deterministic
  domination `T_w ≤ max τ_w^+ τ_w^-` (`lemma:oracle-stopping-time`,
  `newMain.tex:1479–1488, 1531–1588`).
- Support-dependent constant `bettingCSConst` and local boundedness/integrability lemmas for the
  Wald + Jensen upper bound in `Papers.arxiv_2310_01547.NonasympCSUpperMain`.

## Source correspondence

* `assump:support` (`newMain.tex:467–470`): `StrictSupportIcc`.
* `lemma:oracle-stopping-time` (`newMain.tex:1479–1488, 1531–1588`): `wealthExtOfReal`,
  `oracleWealthPlus`, `oracleWealthMinus`, `oracleStopPlus`, `oracleStopMinus`,
  `isStoppingTime_oracleStopPlus`, `isStoppingTime_oracleStopMinus`,
  `lemma_oracle_stopping_time_of_regret`, `lemma_oracle_stopping_time`.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Finset

namespace Papers.arxiv_2310_01547

/-! ### 4. Betting CS Effective-Width Upper Bound (`prop:betting-cs-width`) -/

section BettingCSUpperBound

/-- Strict interior support assumption `supp P ⊆ [A, B] ⊂ (0, 1)` (`assump:support`,
`newMain.tex:467–470`). -/
def StrictSupportIcc (P : Measure ℝ) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ B < 1 ∧ ∀ᵐ x ∂P, x ∈ Set.Icc A B

lemma strictSupportIcc_def (P : Measure ℝ) (A B : ℝ) :
    StrictSupportIcc P A B = (0 < A ∧ A ≤ B ∧ B < 1 ∧ ∀ᵐ x ∂P, x ∈ Set.Icc A B) := by
  rfl

lemma strictSupportIcc_iff (P : Measure ℝ) (A B : ℝ) :
    StrictSupportIcc P A B ↔ 0 < A ∧ A ≤ B ∧ B < 1 ∧ ∀ᵐ x ∂P, x ∈ Set.Icc A B :=
  Iff.rfl

lemma StrictSupportIcc.pos {P : Measure ℝ} {A B : ℝ} (h : StrictSupportIcc P A B) : 0 < A := h.1

lemma StrictSupportIcc.le {P : Measure ℝ} {A B : ℝ} (h : StrictSupportIcc P A B) : A ≤ B := h.2.1

lemma StrictSupportIcc.lt_one {P : Measure ℝ} {A B : ℝ} (h : StrictSupportIcc P A B) : B < 1 :=
  h.2.2.1

lemma StrictSupportIcc.ae_mem {P : Measure ℝ} {A B : ℝ} (h : StrictSupportIcc P A B) :
    ∀ᵐ x ∂P, x ∈ Set.Icc A B := h.2.2.2

lemma StrictSupportIcc.ae_mem_Icc {P : Measure ℝ} {A B : ℝ} (h : StrictSupportIcc P A B) :
    ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1 :=
  h.2.2.2.mono fun _ hx ↦ ⟨h.1.le.trans hx.1, hx.2.trans h.2.2.1.le⟩

lemma StrictSupportIcc.ae_mem_Ico {P : Measure ℝ} {A B : ℝ} (h : StrictSupportIcc P A B) :
    ∀ᵐ x ∂P, x ∈ Set.Ico (0 : ℝ) 1 :=
  h.2.2.2.mono fun _ hx ↦ ⟨h.1.le.trans hx.1, hx.2.trans_lt h.2.2.1⟩

lemma StrictSupportIcc.integrable_id {P : Measure ℝ} [IsFiniteMeasure P] {A B : ℝ}
    (h : StrictSupportIcc P A B) : Integrable id P := by
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [h.ae_mem_Icc] with x hx
  rw [id_eq, Real.norm_of_nonneg hx.1]
  exact hx.2

lemma StrictSupportIcc.integral_mem_Icc {P : Measure ℝ} [IsProbabilityMeasure P] {A B : ℝ}
    (h : StrictSupportIcc P A B) : ∫ x, x ∂P ∈ Set.Icc A B := by
  have hid : Integrable (fun x : ℝ ↦ x) P := h.integrable_id
  refine ⟨?_, ?_⟩
  · calc A = ∫ _x, A ∂P := by simp
      _ ≤ ∫ x, x ∂P := integral_mono_ae (integrable_const A) hid (h.2.2.2.mono fun _ hx ↦ hx.1)
  · calc ∫ x, x ∂P ≤ ∫ _x, B ∂P :=
        integral_mono_ae hid (integrable_const B) (h.2.2.2.mono fun _ hx ↦ hx.2)
      _ = B := by simp

lemma StrictSupportIcc.integral_mem_Ioo {P : Measure ℝ} [IsProbabilityMeasure P] {A B : ℝ}
    (h : StrictSupportIcc P A B) : ∫ x, x ∂P ∈ Set.Ioo (0 : ℝ) 1 :=
  let hm := h.integral_mem_Icc
  ⟨h.1.trans_le hm.1, hm.2.trans_lt h.2.2.1⟩

lemma StrictSupportIcc.map_one_sub {P : Measure ℝ} {A B : ℝ} (h : StrictSupportIcc P A B) :
    StrictSupportIcc (P.map (fun t : ℝ ↦ 1 - t)) (1 - B) (1 - A) := by
  refine ⟨sub_pos.mpr h.2.2.1, by linarith [h.2.1], by linarith [h.1], ?_⟩
  refine (ae_map_iff (by fun_prop : Measurable (fun t : ℝ ↦ 1 - t)).aemeasurable
    measurableSet_Icc).mpr ?_
  filter_upwards [h.2.2.2] with x hx
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Boundary-extended wealth in `ℝ≥0∞` associated with a real wealth process `W` on `(0, 1)` and
exact endpoint checks at `m = 0` and `m = 1`. -/
noncomputable def wealthExtOfReal {Ω : Type*} (X : ℕ → Ω → ℝ) (W : ℝ → ℕ → Ω → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if m = 0 then if ∀ i < t, X i ω = 0 then 1 else ⊤
  else if m = 1 then if ∀ i < t, X i ω = 1 then 1 else ⊤
  else ENNReal.ofReal (W m t ω)

lemma wealthExtOfReal_def {Ω : Type*} (X : ℕ → Ω → ℝ) (W : ℝ → ℕ → Ω → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) :
    wealthExtOfReal X W m t ω =
      if m = 0 then if ∀ i < t, X i ω = 0 then 1 else ⊤
      else if m = 1 then if ∀ i < t, X i ω = 1 then 1 else ⊤
      else ENNReal.ofReal (W m t ω) := by
  rfl

lemma wealthExtOfReal_of_mem_Ioo {Ω : Type*} (X : ℕ → Ω → ℝ) (W : ℝ → ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) (ω : Ω) :
    wealthExtOfReal X W m t ω = ENNReal.ofReal (W m t ω) := by
  rw [wealthExtOfReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm.1.ne'),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hm.2.ne)]

lemma wealthExtOfReal_mixtureWealth_eq {Ω : Type*} (X : ℕ → Ω → ℝ) :
    wealthExtOfReal X (mixtureWealth X) = mixtureWealthExt X := by
  ext m t ω
  rw [wealthExtOfReal_def, mixtureWealthExt_def]

/-- Right-sided oracle wealth `W_t^{*,+}(m) = ∏_{i < t} (1 + λ_+^*(m) (X_i - m))`. -/
noncomputable def oracleWealthPlus {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.range t, (1 + optBetPlus P m * (X i ω - m))

lemma oracleWealthPlus_def {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) :
    oracleWealthPlus P X m t ω = ∏ i ∈ Finset.range t, (1 + optBetPlus P m * (X i ω - m)) := by
  rfl

@[simp]
lemma oracleWealthPlus_zero {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    oracleWealthPlus P X m 0 ω = 1 := by
  simp [oracleWealthPlus_def]

lemma oracleWealthPlus_succ {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ)
    (ω : Ω) :
    oracleWealthPlus P X m (t + 1) ω =
      oracleWealthPlus P X m t ω * (1 + optBetPlus P m * (X t ω - m)) := by
  simp [oracleWealthPlus_def, Finset.prod_range_succ]

/-- Left-sided oracle wealth `W_t^{*,-}(m) = ∏_{i < t} (1 + λ_-^*(m) (X_i - m))`. -/
noncomputable def oracleWealthMinus {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.range t, (1 + optBetMinus P m * (X i ω - m))

lemma oracleWealthMinus_def {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) :
    oracleWealthMinus P X m t ω = ∏ i ∈ Finset.range t, (1 + optBetMinus P m * (X i ω - m)) := by
  rfl

@[simp]
lemma oracleWealthMinus_zero {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    oracleWealthMinus P X m 0 ω = 1 := by
  simp [oracleWealthMinus_def]

lemma oracleWealthMinus_succ {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ)
    (ω : Ω) :
    oracleWealthMinus P X m (t + 1) ω =
      oracleWealthMinus P X m t ω * (1 + optBetMinus P m * (X t ω - m)) := by
  simp [oracleWealthMinus_def, Finset.prod_range_succ]

/-- Right-sided oracle stopping time `τ^+`, defaulting to `1` when `1 ≤ m` (`(m, 1] = ∅`). -/
noncomputable def oracleStopPlus {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m α : ℝ) (r : ℕ → ℝ) (ω : Ω) : WithTop ℕ :=
  if 1 ≤ m then 1
  else ⨅ (t : ℕ) (_ : 1 ≤ t)
    (_ : Real.log (1 / α) + r t ≤ Real.log (oracleWealthPlus P X m t ω)), (t : WithTop ℕ)

lemma oracleStopPlus_def {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m α : ℝ) (r : ℕ → ℝ) (ω : Ω) :
    oracleStopPlus P X m α r ω =
      if 1 ≤ m then 1
      else ⨅ (t : ℕ) (_ : 1 ≤ t)
        (_ : Real.log (1 / α) + r t ≤ Real.log (oracleWealthPlus P X m t ω)),
        (t : WithTop ℕ) := by
  rfl

/-- Left-sided oracle stopping time `τ^-`, defaulting to `1` when `m ≤ 0` (`[0, m) = ∅`). -/
noncomputable def oracleStopMinus {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m α : ℝ) (r : ℕ → ℝ) (ω : Ω) : WithTop ℕ :=
  if m ≤ 0 then 1
  else ⨅ (t : ℕ) (_ : 1 ≤ t)
    (_ : Real.log (1 / α) + r t ≤ Real.log (oracleWealthMinus P X m t ω)), (t : WithTop ℕ)

lemma oracleStopMinus_def {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m α : ℝ) (r : ℕ → ℝ) (ω : Ω) :
    oracleStopMinus P X m α r ω =
      if m ≤ 0 then 1
      else ⨅ (t : ℕ) (_ : 1 ≤ t)
        (_ : Real.log (1 / α) + r t ≤ Real.log (oracleWealthMinus P X m t ω)),
        (t : WithTop ℕ) := by
  rfl

lemma one_le_oracleStopPlus {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m α : ℝ) (r : ℕ → ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ oracleStopPlus P X m α r ω := by
  rw [oracleStopPlus_def]
  split_ifs
  · exact le_rfl
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun _ ↦ ?_
    exact_mod_cast ht

lemma one_le_oracleStopMinus {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m α : ℝ) (r : ℕ → ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ oracleStopMinus P X m α r ω := by
  rw [oracleStopMinus_def]
  split_ifs
  · exact le_rfl
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun _ ↦ ?_
    exact_mod_cast ht

lemma oracleStopPlus_le {Ω : Type*} {P : Measure ℝ} {X : ℕ → Ω → ℝ} {m α : ℝ} {r : ℕ → ℝ}
    {ω : Ω} {t : ℕ} (hm : m < 1) (ht : 1 ≤ t)
    (hlog : Real.log (1 / α) + r t ≤ Real.log (oracleWealthPlus P X m t ω)) :
    oracleStopPlus P X m α r ω ≤ (t : WithTop ℕ) := by
  rw [oracleStopPlus_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hm))]
  exact iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le hlog le_rfl))

lemma oracleStopPlus_le_iff_of_lt_one {Ω : Type*} {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    {m α : ℝ} {r : ℕ → ℝ} {ω : Ω} {k : ℕ} (hm : m < 1) :
    oracleStopPlus P X m α r ω ≤ (k : WithTop ℕ) ↔
      ∃ t ≤ k, 1 ≤ t ∧ Real.log (1 / α) + r t ≤ Real.log (oracleWealthPlus P X m t ω) := by
  refine ⟨fun hle ↦ ?_, fun ⟨t, htk, ht1, hlog⟩ ↦
    (oracleStopPlus_le hm ht1 hlog).trans (Nat.cast_le.mpr htk)⟩
  by_contra hnot
  push Not at hnot
  have hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ oracleStopPlus P X m α r ω := by
    rw [oracleStopPlus_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hm))]
    refine le_iInf fun t ↦ le_iInf fun ht1 ↦ le_iInf fun hlog ↦ ?_
    have ht_gt : k + 1 ≤ t := by
      by_contra hlt
      exact (hnot t (by omega) ht1).not_ge hlog
    exact_mod_cast ht_gt
  have hcontr : k + 1 ≤ k := by exact_mod_cast hk1.trans hle
  omega

private lemma oracleStopPlus_eq_coe_cond {Ω : Type*} {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    {m α : ℝ} {r : ℕ → ℝ} {ω : Ω} {t : ℕ} (hm : m < 1)
    (heq : oracleStopPlus P X m α r ω = (t : WithTop ℕ)) :
    1 ≤ t ∧ Real.log (1 / α) + r t ≤ Real.log (oracleWealthPlus P X m t ω) := by
  have hle : oracleStopPlus P X m α r ω ≤ (t : WithTop ℕ) := le_of_eq heq
  obtain ⟨s, hst, hs1, hlog⟩ := (oracleStopPlus_le_iff_of_lt_one hm).mp hle
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact ⟨hs1, hlog⟩
  · exfalso
    have hle_s : oracleStopPlus P X m α r ω ≤ (s : WithTop ℕ) := oracleStopPlus_le hm hs1 hlog
    rw [heq] at hle_s
    have hts : t ≤ s := by exact_mod_cast hle_s
    omega

lemma oracleStopMinus_le {Ω : Type*} {P : Measure ℝ} {X : ℕ → Ω → ℝ} {m α : ℝ} {r : ℕ → ℝ}
    {ω : Ω} {t : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    (hlog : Real.log (1 / α) + r t ≤ Real.log (oracleWealthMinus P X m t ω)) :
    oracleStopMinus P X m α r ω ≤ (t : WithTop ℕ) := by
  rw [oracleStopMinus_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hm))]
  exact iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le hlog le_rfl))

lemma oracleStopMinus_le_iff_of_pos {Ω : Type*} {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    {m α : ℝ} {r : ℕ → ℝ} {ω : Ω} {k : ℕ} (hm : 0 < m) :
    oracleStopMinus P X m α r ω ≤ (k : WithTop ℕ) ↔
      ∃ t ≤ k, 1 ≤ t ∧ Real.log (1 / α) + r t ≤ Real.log (oracleWealthMinus P X m t ω) := by
  refine ⟨fun hle ↦ ?_, fun ⟨t, htk, ht1, hlog⟩ ↦
    (oracleStopMinus_le hm ht1 hlog).trans (Nat.cast_le.mpr htk)⟩
  by_contra hnot
  push Not at hnot
  have hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ oracleStopMinus P X m α r ω := by
    rw [oracleStopMinus_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hm))]
    refine le_iInf fun t ↦ le_iInf fun ht1 ↦ le_iInf fun hlog ↦ ?_
    have ht_gt : k + 1 ≤ t := by
      by_contra hlt
      exact (hnot t (by omega) ht1).not_ge hlog
    exact_mod_cast ht_gt
  have hcontr : k + 1 ≤ k := by exact_mod_cast hk1.trans hle
  omega

private lemma oracleStopMinus_eq_coe_cond {Ω : Type*} {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    {m α : ℝ} {r : ℕ → ℝ} {ω : Ω} {t : ℕ} (hm : 0 < m)
    (heq : oracleStopMinus P X m α r ω = (t : WithTop ℕ)) :
    1 ≤ t ∧ Real.log (1 / α) + r t ≤ Real.log (oracleWealthMinus P X m t ω) := by
  have hle : oracleStopMinus P X m α r ω ≤ (t : WithTop ℕ) := le_of_eq heq
  obtain ⟨s, hst, hs1, hlog⟩ := (oracleStopMinus_le_iff_of_pos hm).mp hle
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact ⟨hs1, hlog⟩
  · exfalso
    have hle_s : oracleStopMinus P X m α r ω ≤ (s : WithTop ℕ) := oracleStopMinus_le hm hs1 hlog
    rw [heq] at hle_s
    have hts : t ≤ s := by exact_mod_cast hle_s
    omega

lemma oracleWealthMinus_eq_oracleWealthPlus_one_sub {Ω : Type*} (P : Measure ℝ)
    (X : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    oracleWealthMinus P X m t ω =
      oracleWealthPlus (P.map (fun u : ℝ ↦ 1 - u)) (fun i ω' ↦ 1 - X i ω') (1 - m) t ω := by
  rw [oracleWealthMinus_def, oracleWealthPlus_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [optBetMinus_def]
  ring

lemma oracleStopMinus_eq_oracleStopPlus_one_sub {Ω : Type*} (P : Measure ℝ)
    (X : ℕ → Ω → ℝ) (m α : ℝ) (r : ℕ → ℝ) (ω : Ω) :
    oracleStopMinus P X m α r ω =
      oracleStopPlus (P.map (fun u : ℝ ↦ 1 - u)) (fun i ω' ↦ 1 - X i ω') (1 - m) α r ω := by
  rw [oracleStopMinus_def, oracleStopPlus_def]
  have hiff : m ≤ 0 ↔ 1 ≤ 1 - m := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hiff, oracleWealthMinus_eq_oracleWealthPlus_one_sub]

theorem isStoppingTime_oracleStopPlus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure ℝ) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (m α : ℝ) (r : ℕ → ℝ) :
    IsStoppingTime (prefixFiltration X hX) (oracleStopPlus P X m α r) := by
  set ℱ := prefixFiltration X hX
  intro k
  by_cases hm : 1 ≤ m
  · have heq : {ω | oracleStopPlus P X m α r ω ≤ (k : WithTop ℕ)} =
        if 1 ≤ k then Set.univ else ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, oracleStopPlus_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
      split_ifs with hk
      · simp [hk]
      · simp [show ¬ ((1 : WithTop ℕ) ≤ (k : WithTop ℕ)) from fun h ↦ hk (by exact_mod_cast h)]
    have hmeas : MeasurableSet[ℱ k] (if 1 ≤ k then Set.univ else ∅) := by
      split_ifs
      · exact @MeasurableSet.univ Ω (ℱ k)
      · exact @MeasurableSet.empty Ω (ℱ k)
    convert hmeas using 1
  · have hm_lt : m < 1 := lt_of_not_ge hm
    have heq : {ω | oracleStopPlus P X m α r ω ≤ (k : WithTop ℕ)} =
        ⋃ t ∈ Set.Icc 1 k,
          {ω | Real.log (1 / α) + r t ≤ Real.log (oracleWealthPlus P X m t ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, oracleStopPlus_le_iff_of_lt_one hm_lt, Set.mem_iUnion,
        Set.mem_Icc, exists_prop]
      exact ⟨fun ⟨t, htk, ht1, hlog⟩ ↦ ⟨t, ⟨ht1, htk⟩, hlog⟩,
        fun ⟨t, ⟨ht1, htk⟩, hlog⟩ ↦ ⟨t, htk, ht1, hlog⟩⟩
    have hmeas : MeasurableSet[ℱ k] (⋃ t ∈ Set.Icc 1 k,
        {ω | Real.log (1 / α) + r t ≤ Real.log (oracleWealthPlus P X m t ω)}) := by
      refine MeasurableSet.biUnion (Set.to_countable _) fun t ht ↦ ?_
      have hw_meas : Measurable[ℱ k] (oracleWealthPlus P X m t) := by
        have hfn : oracleWealthPlus P X m t =
            fun ω ↦ ∏ i ∈ Finset.range t, (1 + optBetPlus P m * (X i ω - m)) := by
          ext ω; exact oracleWealthPlus_def P X m t ω
        rw [hfn]
        refine Finset.measurable_prod _ fun i hi ↦ ?_
        have hik : i < k := (Finset.mem_range.mp hi).trans_le ht.2
        have hXi : Measurable[ℱ k] (X i) := measurable_prefixFiltration_of_lt X hX hik
        exact measurable_const.add (measurable_const.mul (hXi.sub_const m))
      exact measurableSet_le measurable_const (Real.measurable_log.comp hw_meas)
    convert hmeas using 1

/-- Support-dependent constant
`C(A, B) = max (max (log (2 (1 - A) / (1 - B))) (log (2 B / A)))`
`(3 * max (log ((1 - A) / (1 - B))) (log (B / A)))` (`prop:betting-cs-width`). -/
noncomputable def bettingCSConst (A B : ℝ) : ℝ :=
  max (max (Real.log (2 * (1 - A) / (1 - B))) (Real.log (2 * B / A)))
    (3 * max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A)))

lemma bettingCSConst_def (A B : ℝ) :
    bettingCSConst A B =
      max (max (Real.log (2 * (1 - A) / (1 - B))) (Real.log (2 * B / A)))
        (3 * max (Real.log ((1 - A) / (1 - B))) (Real.log (B / A))) := by
  rfl

lemma bettingCSConst_pos {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hB : B < 1) :
    0 < bettingCSConst A B := by
  rw [bettingCSConst_def]
  have h1B : 0 < 1 - B := sub_pos.mpr hB
  have hge2 : (2 : ℝ) ≤ 2 * (1 - A) / (1 - B) := by
    rw [le_div_iff₀ h1B]; nlinarith
  have hlog2 : 0 < Real.log (2 * (1 - A) / (1 - B)) := Real.log_pos (by linarith)
  exact lt_of_lt_of_le hlog2 (le_trans (le_max_left _ _) (le_max_left _ _))

lemma bettingCSConst_symm (A B : ℝ) : bettingCSConst (1 - B) (1 - A) = bettingCSConst A B := by
  rw [bettingCSConst_def, bettingCSConst_def]
  have h1 : 2 * (1 - (1 - B)) / (1 - (1 - A)) = 2 * B / A := by ring
  have h3 : (1 - (1 - B)) / (1 - (1 - A)) = B / A := by ring
  rw [h1, h3]
  rw [max_comm (Real.log (2 * B / A)) _, max_comm (Real.log (B / A)) _]

private lemma prod_one_add_bddAbove {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (t : ℕ) (ω : Ω)
    (hX_ω : ∀ i < t, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove ((fun l : ℝ ↦ Real.log (∏ i ∈ Finset.range t, (1 + l * (X i ω - m)))) ''
      Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
  let M : ℝ := 1 + max (1 - m)⁻¹ m⁻¹
  have hM1 : 1 ≤ M := by
    have hnn : 0 ≤ max (1 - m)⁻¹ m⁻¹ := le_max_of_le_right (inv_nonneg.mpr hm.1.le)
    linarith
  refine ⟨Real.log (M ^ t), ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  dsimp only
  have hfac_le : ∀ i ∈ Finset.range t, 1 + l * (X i ω - m) ≤ M := fun i hi ↦ by
    have hxi := hX_ω i (Finset.mem_range.mp hi)
    have hxm : |X i ω - m| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hxi.1, hm.2], by linarith [hxi.2, hm.1]⟩
    have hl_abs : |l| ≤ max (1 - m)⁻¹ m⁻¹ :=
      abs_le.mpr ⟨by linarith [hl.1, le_max_left (1 - m)⁻¹ m⁻¹],
        hl.2.trans (le_max_right _ _)⟩
    have hprod : l * (X i ω - m) ≤ |l| * |X i ω - m| :=
      (le_abs_self _).trans (by rw [abs_mul])
    have hbound : |l| * |X i ω - m| ≤ max (1 - m)⁻¹ m⁻¹ :=
      (mul_le_mul hl_abs hxm (abs_nonneg _)
        (le_max_of_le_right (inv_nonneg.mpr hm.1.le))).trans_eq (mul_one _)
    dsimp [M]; linarith
  have hfac_nn : ∀ i ∈ Finset.range t, 0 ≤ 1 + l * (X i ω - m) := fun i hi ↦ by
    have hxi := hX_ω i (Finset.mem_range.mp hi)
    have hm0 : 0 < m := hm.1
    have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
    rcases le_total (X i ω - m) 0 with hneg | hnn
    · have h1 : m⁻¹ * (X i ω - m) ≤ l * (X i ω - m) := mul_le_mul_of_nonpos_right hl.2 hneg
      have h2 : m⁻¹ * (-m) ≤ m⁻¹ * (X i ω - m) :=
        mul_le_mul_of_nonneg_left (by linarith [hxi.1]) (inv_pos.mpr hm0).le
      have h3 : m⁻¹ * (-m) = -1 := by rw [mul_neg, inv_mul_cancel₀ hm0.ne']
      linarith
    · have h1 : -(1 - m)⁻¹ * (X i ω - m) ≤ l * (X i ω - m) := mul_le_mul_of_nonneg_right hl.1 hnn
      have h2 : -(1 - m)⁻¹ * (1 - m) ≤ -(1 - m)⁻¹ * (X i ω - m) := by
        nlinarith [inv_pos.mpr hm1, hxi.2]
      have h3 : -(1 - m)⁻¹ * (1 - m) = -1 := by rw [neg_mul, inv_mul_cancel₀ hm1.ne']
      linarith
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range t, (1 + l * (X i ω - m)) := Finset.prod_nonneg hfac_nn
  rcases hprod_nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact Real.log_nonneg (one_le_pow₀ hM1)
  · refine Real.log_le_log hpos ?_
    calc ∏ i ∈ Finset.range t, (1 + l * (X i ω - m))
        ≤ ∏ _i ∈ Finset.range t, M := Finset.prod_le_prod₀ hfac_nn hfac_le
      _ = M ^ t := by simp

private lemma one_add_optBetPlus_nonneg (P : Measure ℝ) {m x : ℝ} (hm : m < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ 1 + optBetPlus P m * (x - m) := by
  have hlam := optBetPlus_mem_Icc P hm
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  rcases le_total (x - m) 0 with hle0 | hge0
  · nlinarith [hlam.2]
  · have h1 := mul_le_mul_of_nonneg_right hlam.1 hge0
    have h2 : -(1 - m)⁻¹ * (1 - m) ≤ -(1 - m)⁻¹ * (x - m) := by nlinarith [inv_pos.mpr h1m, hx.2]
    have h3 : -(1 - m)⁻¹ * (1 - m) = -1 := by rw [neg_mul, inv_mul_cancel₀ h1m.ne']
    linarith

private lemma oracleStopPlus_ge_reject_plus {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (W : ℝ → ℕ → Ω → ℝ) (r : ℕ → ℝ) {α μ w₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hw₁ : 0 ≤ w₁)
    (hr_pos : ∀ t ≥ 1, 0 < Real.log (1 / α) + r t)
    {ω : Ω} (hX_ω : ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hW_pos : ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1, 0 < W m t ω)
    (hreg : ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1,
      sSup ((fun l : ℝ ↦ Real.log (∏ i ∈ Finset.range t, (1 + l * (X i ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) - Real.log (W m t ω) ≤ r t)
    {t : ℕ} (ht : oracleStopPlus P X (μ + w₁ / 2) α r ω = (t : WithTop ℕ)) :
    ∀ m ∈ Set.Ioc (μ + w₁ / 2) 1,
      m ∉ ProbabilityTheory.runningIntersection (bettingCIExt (wealthExtOfReal X W) α) t ω := by
  intro m hm hmem
  have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hμ.1, hm.1], hm.2⟩
  have hm_ci : m ∈ bettingCIExt (wealthExtOfReal X W) α t ω :=
    ProbabilityTheory.runningIntersection_subset _ t ω hmem
  rw [mem_bettingCIExt_iff] at hm_ci
  have hlt1 : μ + w₁ / 2 < 1 := lt_of_lt_of_le hm.1 hm.2
  obtain ⟨ht1, hlog⟩ := oracleStopPlus_eq_coe_cond hlt1 ht
  have hthr_pos : 0 < Real.log (1 / α) + r t := hr_pos t ht1
  have hfac_nn : ∀ i ∈ Finset.range t,
      0 ≤ 1 + optBetPlus P (μ + w₁ / 2) * (X i ω - (μ + w₁ / 2)) :=
    fun i _ ↦ one_add_optBetPlus_nonneg P hlt1 (hX_ω i)
  have hW_nn : 0 ≤ oracleWealthPlus P X (μ + w₁ / 2) t ω := Finset.prod_nonneg hfac_nn
  have hW_gt1 : 1 < oracleWealthPlus P X (μ + w₁ / 2) t ω :=
    (Real.log_pos_iff hW_nn).mp (hthr_pos.trans_le hlog)
  rcases eq_or_lt_of_le hm.2 with rfl | hm_lt1
  · have hwealth_lt := hm_ci.2
    rw [wealthExtOfReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hwealth_lt
    have hall1 : ∀ i < t, X i ω = 1 := by
      by_contra hnot
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hwealth_lt
      exact not_top_lt hwealth_lt
    have hprod_le1 : oracleWealthPlus P X (μ + w₁ / 2) t ω ≤ 1 := by
      rw [oracleWealthPlus_def]
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ)) hfac_nn (fun i hi ↦ ?_)).trans_eq
        (by simp)
      rw [hall1 i (Finset.mem_range.mp hi)]
      have hlam := optBetPlus_mem_Icc P hlt1
      have h1m : 0 < 1 - (μ + w₁ / 2) := sub_pos.mpr hlt1
      nlinarith [hlam.2]
    linarith
  · have hm_Ioo : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hμ.1, hm.1], hm_lt1⟩
    have hlam_mem : optBetPlus P (μ + w₁ / 2) ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹ := by
      have hlam := optBetPlus_mem_Icc P hlt1
      have h1m₀ : 0 < 1 - (μ + w₁ / 2) := sub_pos.mpr hlt1
      have h1m : 0 < 1 - m := sub_pos.mpr hm_lt1
      have hinv_le : (1 - (μ + w₁ / 2))⁻¹ ≤ (1 - m)⁻¹ :=
        (inv_le_inv₀ h1m₀ h1m).mpr (by linarith [hm.1])
      refine ⟨by linarith [hlam.1], hlam.2.trans (inv_nonneg.mpr hm_Ioo.1.le)⟩
    have hfac_le : ∀ i ∈ Finset.range t,
        1 + optBetPlus P (μ + w₁ / 2) * (X i ω - (μ + w₁ / 2)) ≤
          1 + optBetPlus P (μ + w₁ / 2) * (X i ω - m) := fun i _ ↦ by
      have hlam2 := (optBetPlus_mem_Icc P hlt1).2
      nlinarith [hm.1]
    have hprod_le : oracleWealthPlus P X (μ + w₁ / 2) t ω ≤
        ∏ i ∈ Finset.range t, (1 + optBetPlus P (μ + w₁ / 2) * (X i ω - m)) := by
      rw [oracleWealthPlus_def]
      exact Finset.prod_le_prod₀ hfac_nn hfac_le
    have hlog_le : Real.log (oracleWealthPlus P X (μ + w₁ / 2) t ω) ≤
        Real.log (∏ i ∈ Finset.range t, (1 + optBetPlus P (μ + w₁ / 2) * (X i ω - m))) :=
      Real.log_le_log (zero_lt_one.trans hW_gt1) hprod_le
    have hsup_ge :
        Real.log (∏ i ∈ Finset.range t, (1 + optBetPlus P (μ + w₁ / 2) * (X i ω - m))) ≤
          sSup ((fun l : ℝ ↦ Real.log (∏ i ∈ Finset.range t, (1 + l * (X i ω - m)))) ''
            Set.Icc (-(1 - m)⁻¹) m⁻¹) :=
      le_csSup (prod_one_add_bddAbove X hm_Ioo t ω (fun i _ ↦ hX_ω i))
        ⟨optBetPlus P (μ + w₁ / 2), hlam_mem, rfl⟩
    have hreg_m := hreg m hm_Ioo t ht1
    have hlog_W : Real.log (1 / α) ≤ Real.log (W m t ω) := by linarith
    have hW_ge : 1 / α ≤ W m t ω :=
      (Real.log_le_log_iff (one_div_pos.mpr hα0) (hW_pos m hm_Ioo t ht1)).mp hlog_W
    have hwealth_lt := hm_ci.2
    rw [wealthExtOfReal_of_mem_Ioo X W hm_Ioo,
      ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hα0)] at hwealth_lt
    linarith

private lemma oracleStopMinus_ge_reject_minus {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (W : ℝ → ℕ → Ω → ℝ) (r : ℕ → ℝ) {α μ w₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hw₂ : 0 ≤ w₂)
    (hr_pos : ∀ t ≥ 1, 0 < Real.log (1 / α) + r t)
    {ω : Ω} (hX_ω : ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hW_pos : ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1, 0 < W m t ω)
    (hreg : ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1,
      sSup ((fun l : ℝ ↦ Real.log (∏ i ∈ Finset.range t, (1 + l * (X i ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) - Real.log (W m t ω) ≤ r t)
    {t : ℕ} (ht : oracleStopMinus P X (μ - w₂ / 2) α r ω = (t : WithTop ℕ)) :
    ∀ m ∈ Set.Ico 0 (μ - w₂ / 2),
      m ∉ ProbabilityTheory.runningIntersection (bettingCIExt (wealthExtOfReal X W) α) t ω := by
  intro m hm hmem
  have hm_ci : m ∈ bettingCIExt (wealthExtOfReal X W) α t ω :=
    ProbabilityTheory.runningIntersection_subset _ t ω hmem
  rw [mem_bettingCIExt_iff] at hm_ci
  have hm0_pos : 0 < μ - w₂ / 2 := lt_of_le_of_lt hm.1 hm.2
  have hm0_le1 : μ - w₂ / 2 ≤ 1 := by linarith [hμ.2]
  obtain ⟨ht1, hlog⟩ := oracleStopMinus_eq_coe_cond hm0_pos ht
  have hthr_pos : 0 < Real.log (1 / α) + r t := hr_pos t ht1
  have hfac_nn : ∀ i ∈ Finset.range t,
      0 ≤ 1 + optBetMinus P (μ - w₂ / 2) * (X i ω - (μ - w₂ / 2)) := fun i _ ↦ by
    have hlam := optBetMinus_mem_Icc P hm0_pos
    rcases le_total (X i ω - (μ - w₂ / 2)) 0 with hle0 | hge0
    · have h1 := mul_le_mul_of_nonpos_right hlam.2 hle0
      have h2 : (μ - w₂ / 2)⁻¹ * (-(μ - w₂ / 2)) ≤
          (μ - w₂ / 2)⁻¹ * (X i ω - (μ - w₂ / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [(hX_ω i).1]) (inv_pos.mpr hm0_pos).le
      have h3 : (μ - w₂ / 2)⁻¹ * (-(μ - w₂ / 2)) = -1 := by
        rw [mul_neg, inv_mul_cancel₀ hm0_pos.ne']
      linarith
    · nlinarith [hlam.1]
  have hW_nn : 0 ≤ oracleWealthMinus P X (μ - w₂ / 2) t ω := Finset.prod_nonneg hfac_nn
  have hW_gt1 : 1 < oracleWealthMinus P X (μ - w₂ / 2) t ω := by
    refine (Real.log_pos_iff hW_nn).mp ?_
    exact hthr_pos.trans_le hlog
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · have hwealth_lt := hm_ci.2
    rw [wealthExtOfReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hwealth_lt
    have hall0 : ∀ i < t, X i ω = 0 := by
      by_contra hnot
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hwealth_lt
      exact not_top_lt hwealth_lt
    have hprod_le1 : oracleWealthMinus P X (μ - w₂ / 2) t ω ≤ 1 := by
      rw [oracleWealthMinus_def]
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ)) (fun i hi ↦ hfac_nn i hi)
        (fun i hi ↦ ?_)).trans_eq (by simp)
      rw [hall0 i (Finset.mem_range.mp hi)]
      have hlam := optBetMinus_mem_Icc P hm0_pos
      nlinarith [hlam.1]
    linarith
  · have hm_lt1 : m < 1 := hm.2.trans_le hm0_le1
    have hm_Ioo : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm_pos, hm_lt1⟩
    have hlam_mem : optBetMinus P (μ - w₂ / 2) ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹ := by
      have hlam := optBetMinus_mem_Icc P hm0_pos
      have hinv_le : (μ - w₂ / 2)⁻¹ ≤ m⁻¹ := (inv_le_inv₀ hm0_pos hm_pos).mpr hm.2.le
      refine ⟨(neg_nonpos.mpr (inv_nonneg.mpr (sub_pos.mpr hm_lt1).le)).trans hlam.1,
        hlam.2.trans hinv_le⟩
    have hfac_le : ∀ i ∈ Finset.range t,
        1 + optBetMinus P (μ - w₂ / 2) * (X i ω - (μ - w₂ / 2)) ≤
          1 + optBetMinus P (μ - w₂ / 2) * (X i ω - m) := fun i _ ↦ by
      have hlam1 := (optBetMinus_mem_Icc P hm0_pos).1
      nlinarith [hm.2]
    have hprod_le : oracleWealthMinus P X (μ - w₂ / 2) t ω ≤
        ∏ i ∈ Finset.range t, (1 + optBetMinus P (μ - w₂ / 2) * (X i ω - m)) := by
      rw [oracleWealthMinus_def]
      exact Finset.prod_le_prod₀ hfac_nn hfac_le
    have hlog_le : Real.log (oracleWealthMinus P X (μ - w₂ / 2) t ω) ≤
        Real.log (∏ i ∈ Finset.range t, (1 + optBetMinus P (μ - w₂ / 2) * (X i ω - m))) :=
      Real.log_le_log (zero_lt_one.trans hW_gt1) hprod_le
    have hsup_ge :
        Real.log (∏ i ∈ Finset.range t, (1 + optBetMinus P (μ - w₂ / 2) * (X i ω - m))) ≤
          sSup ((fun l : ℝ ↦ Real.log (∏ i ∈ Finset.range t, (1 + l * (X i ω - m)))) ''
            Set.Icc (-(1 - m)⁻¹) m⁻¹) :=
      le_csSup (prod_one_add_bddAbove X hm_Ioo t ω (fun i _ ↦ hX_ω i))
        ⟨optBetMinus P (μ - w₂ / 2), hlam_mem, rfl⟩
    have hreg_m := hreg m hm_Ioo t ht1
    have hlog_W : Real.log (1 / α) ≤ Real.log (W m t ω) := by linarith
    have hW_ge : 1 / α ≤ W m t ω :=
      (Real.log_le_log_iff (one_div_pos.mpr hα0) (hW_pos m hm_Ioo t ht1)).mp hlog_W
    have hwealth_lt := hm_ci.2
    rw [wealthExtOfReal_of_mem_Ioo X W hm_Ioo,
      ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hα0)] at hwealth_lt
    linarith

private lemma stoppingTimeWidth_le_max_oracle_two {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (W : ℝ → ℕ → Ω → ℝ) (r : ℕ → ℝ) {α μ w₁ w₂ w : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₁_le : w₁ ≤ w) (hw₂_le : w₂ ≤ w) (hw : 0 < w)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hr_pos : ∀ t ≥ 1, 0 < Real.log (1 / α) + r t)
    {ω : Ω} (hX_ω : ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hW_pos : ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1, 0 < W m t ω)
    (hreg : ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1,
      sSup ((fun l : ℝ ↦ Real.log (∏ i ∈ Finset.range t, (1 + l * (X i ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) - Real.log (W m t ω) ≤ r t) :
    let C := ProbabilityTheory.runningIntersection (bettingCIExt (wealthExtOfReal X W) α)
    stoppingTimeWidth C w ω ≤
      max (oracleStopPlus P X (μ + w₁ / 2) α r ω) (oracleStopMinus P X (μ - w₂ / 2) α r ω) := by
  intro C
  cases hτ1 : oracleStopPlus P X (μ + w₁ / 2) α r ω with
  | top => simp
  | coe t₁ =>
    cases hτ2 : oracleStopMinus P X (μ - w₂ / 2) α r ω with
    | top => simp
    | coe t₂ =>
      have ht1 : 1 ≤ t₁ := by
        have h1 := one_le_oracleStopPlus P X (μ + w₁ / 2) α r ω
        rw [hτ1] at h1
        simpa using h1
      have ht2 : 1 ≤ t₂ := by
        have h1 := one_le_oracleStopMinus P X (μ - w₂ / 2) α r ω
        rw [hτ2] at h1
        simpa using h1
      have hplus := oracleStopPlus_ge_reject_plus P X W r hα0 hα1 hμ hw₁ hr_pos hX_ω hW_pos
        hreg hτ1
      have hminus := oracleStopMinus_ge_reject_minus P X W r hα0 hα1 hμ hw₂ hr_pos hX_ω hW_pos
        hreg hτ2
      let t := max t₁ t₂
      have ht_ge1 : 1 ≤ t := ht1.trans (le_max_left t₁ t₂)
      have hsub : C t ω ⊆ Set.Icc (μ - w / 2) (μ + w / 2) := by
        intro m hm
        have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 :=
          (mem_bettingCIExt_iff.mp (ProbabilityTheory.runningIntersection_subset _ t ω hm)).1
        have hm_t1 : m ∈ C t₁ ω :=
          ProbabilityTheory.runningIntersection_antitone _ (le_max_left t₁ t₂) ω hm
        have hm_t2 : m ∈ C t₂ ω :=
          ProbabilityTheory.runningIntersection_antitone _ (le_max_right t₁ t₂) ω hm
        have hm_lo : μ - w / 2 ≤ m := by
          by_contra hlt
          push Not at hlt
          exact hminus m ⟨hm_Icc.1, by linarith⟩ hm_t2
        have hm_hi : m ≤ μ + w / 2 := by
          by_contra hgt
          push Not at hgt
          exact hplus m ⟨by linarith, hm_Icc.2⟩ hm_t1
        exact ⟨hm_lo, hm_hi⟩
      have hwidth : ciWidth (C t ω) ≤ w :=
        (ciWidth_le_sub (by linarith) hsub).trans_eq (by ring)
      have hstop := stoppingTimeWidth_le ht_ge1 (bddBelow_Icc.mono hsub) (bddAbove_Icc.mono hsub)
        hwidth
      refine hstop.trans_eq ?_
      change ((max t₁ t₂ : ℕ) : WithTop ℕ) = max (t₁ : WithTop ℕ) (t₂ : WithTop ℕ)
      exact WithTop.coe_max t₁ t₂

/-- **Oracle stopping-time bound for general regret-bounded betting strategies**
(`lemma:oracle-stopping-time`): `T_w ≤ max τ_w^+ τ_w^-`. -/
theorem lemma_oracle_stopping_time_of_regret {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (W : ℝ → ℕ → Ω → ℝ) (r : ℕ → ℝ) {α μ w : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hw : 0 < w) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hr_pos : ∀ t ≥ 1, 0 < Real.log (1 / α) + r t)
    {ω : Ω} (hX_ω : ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hW_pos : ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1, 0 < W m t ω)
    (hreg : ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1,
      sSup ((fun l : ℝ ↦ Real.log (∏ i ∈ Finset.range t, (1 + l * (X i ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) - Real.log (W m t ω) ≤ r t) :
    let C := ProbabilityTheory.runningIntersection (bettingCIExt (wealthExtOfReal X W) α)
    stoppingTimeWidth C w ω ≤
      max (oracleStopPlus P X (μ + w / 2) α r ω) (oracleStopMinus P X (μ - w / 2) α r ω) :=
  stoppingTimeWidth_le_max_oracle_two P X W r hα0 hα1 hw.le hw.le le_rfl le_rfl hw hμ hr_pos
    hX_ω hW_pos hreg

/-- **Oracle stopping-time bound for the uniform mixture CS** (`lemma:oracle-stopping-time`,
`newMain.tex:1479–1488, 1531–1588`): `T_w ≤ max τ_w^+ τ_w^-`. -/
theorem lemma_oracle_stopping_time {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    {α μ w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 < w) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    {ω : Ω} (hX_ω : ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    let C := ProbabilityTheory.runningIntersection (bettingCIExt (mixtureWealthExt X) α)
    let r : ℕ → ℝ := fun t ↦ Real.log ((t : ℝ) + 1)
    stoppingTimeWidth C w ω ≤
      max (oracleStopPlus P X (μ + w / 2) α r ω) (oracleStopMinus P X (μ - w / 2) α r ω) := by
  intro C r
  have hr_pos : ∀ t ≥ 1, 0 < Real.log (1 / α) + r t := fun t ht ↦ by
    have hlog1 : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα0 hα1)
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    have hlog2 : 0 ≤ r t := Real.log_nonneg (by linarith)
    linarith
  have hW_pos : ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1, 0 < mixtureWealth X m t ω :=
    fun m hm t _ ↦ mixtureWealth_pos X hm (fun i _ ↦ hX_ω i)
  have hreg : ∀ m ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1,
      sSup ((fun l : ℝ ↦ Real.log (∏ i ∈ Finset.range t, (1 + l * (X i ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) - Real.log (mixtureWealth X m t ω) ≤ r t := by
    intro m hm t _
    have hb := bettingRegret_mixtureBet_le_log_succ X hm t (fun i _ ↦ hX_ω i)
    rwa [bettingRegret_def, bettingWealth_mixtureBet_eq X hm (fun i _ ↦ hX_ω i)] at hb
  have h := lemma_oracle_stopping_time_of_regret P X (mixtureWealth X) r hα0 hα1 hw hμ hr_pos
    hX_ω hW_pos hreg
  rwa [wealthExtOfReal_mixtureWealth_eq] at h

lemma one_add_mul_sub_pos_of_mem_Icc {A B m lam x : ℝ} (hB : B < 1) (hm : m < 1)
    (hlam : lam ∈ Set.Icc (-(1 - m)⁻¹) 0) (hx : x ∈ Set.Icc A B) :
    0 < 1 + lam * (x - m) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  rcases le_total x m with hxm | hmx
  · nlinarith [hlam.2]
  · have h1B : 0 < 1 - B := sub_pos.mpr hB
    have hxm_lt : x - m < 1 - m := by linarith [hx.2]
    have h1 : -(1 - m)⁻¹ * (x - m) ≤ lam * (x - m) :=
      mul_le_mul_of_nonneg_right hlam.1 (sub_nonneg.mpr hmx)
    have h2 : -(1 - m)⁻¹ * (1 - m) < -(1 - m)⁻¹ * (x - m) :=
      mul_lt_mul_of_neg_left hxm_lt (neg_lt_zero.mpr (inv_pos.mpr h1m))
    have h3 : -(1 - m)⁻¹ * (1 - m) = -1 := by rw [neg_mul, inv_mul_cancel₀ h1m.ne']
    linarith

private lemma log_one_add_sub_log_one_add_le {A B m lam x y : ℝ} (hAB : A ≤ B) (hB : B < 1)
    (hm : m < 1) (hlam : lam ∈ Set.Icc (-(1 - m)⁻¹) 0)
    (hx : x ∈ Set.Icc A B) (hy : y ∈ Set.Icc A B) :
    Real.log (1 + lam * (x - m)) - Real.log (1 + lam * (y - m)) ≤
      Real.log ((1 - A) / (1 - B)) := by
  have hpx := one_add_mul_sub_pos_of_mem_Icc hB hm hlam hx
  have hpy := one_add_mul_sub_pos_of_mem_Icc hB hm hlam hy
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have h1B : 0 < 1 - B := sub_pos.mpr hB
  have h1A : 0 < 1 - A := by linarith
  have hlam1m : 0 ≤ 1 + lam * (1 - m) := by
    have h := mul_le_mul_of_nonneg_right hlam.1 h1m.le
    rw [neg_mul, inv_mul_cancel₀ h1m.ne'] at h
    linarith
  have hpx_le : 1 + lam * (x - m) ≤ 1 + lam * (A - m) := by nlinarith [hlam.2, hx.1]
  have hpy_ge : 1 + lam * (B - m) ≤ 1 + lam * (y - m) := by nlinarith [hlam.2, hy.2]
  have hid : (1 - A) * (1 + lam * (B - m)) - (1 - B) * (1 + lam * (A - m)) =
      (B - A) * (1 + lam * (1 - m)) := by ring
  have hprod_le : (1 - B) * (1 + lam * (x - m)) ≤ (1 - A) * (1 + lam * (y - m)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAB) hlam1m]
  have hdiv : (1 + lam * (x - m)) / (1 + lam * (y - m)) ≤ (1 - A) / (1 - B) := by
    rw [div_le_div_iff₀ hpy h1B]
    linarith
  rw [← Real.log_div hpx.ne' hpy.ne']
  exact Real.log_le_log (div_pos hpx hpy) hdiv

lemma integrable_log_one_add_of_strictSupportIcc {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B m lam : ℝ} (hsupp : StrictSupportIcc P A B) (hm : m < 1)
    (hlam : lam ∈ Set.Icc (-(1 - m)⁻¹) 0) :
    Integrable (fun x : ℝ ↦ Real.log (1 + lam * (x - m))) P := by
  have hpA := one_add_mul_sub_pos_of_mem_Icc hsupp.2.2.1 hm hlam ⟨le_rfl, hsupp.2.1⟩
  have hpB := one_add_mul_sub_pos_of_mem_Icc hsupp.2.2.1 hm hlam ⟨hsupp.2.1, le_rfl⟩
  let M := max |Real.log (1 + lam * (B - m))| |Real.log (1 + lam * (A - m))|
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) M ?_
  filter_upwards [hsupp.2.2.2] with x hx
  have hlo : 1 + lam * (B - m) ≤ 1 + lam * (x - m) := by nlinarith [hlam.2, hx.2]
  have hhi : 1 + lam * (x - m) ≤ 1 + lam * (A - m) := by nlinarith [hlam.2, hx.1]
  have hpx := lt_of_lt_of_le hpB hlo
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [Real.log_le_log hpB hlo, neg_abs_le (Real.log (1 + lam * (B - m))),
      le_max_left |Real.log (1 + lam * (B - m))| |Real.log (1 + lam * (A - m))|],
    by linarith [Real.log_le_log hpx hhi, le_abs_self (Real.log (1 + lam * (A - m))),
      le_max_right |Real.log (1 + lam * (B - m))| |Real.log (1 + lam * (A - m))|]⟩

lemma abs_log_one_add_optBetPlus_sub_klInfPlusUnit_le {P : Measure ℝ}
    [IsProbabilityMeasure P] {A B m x : ℝ} (hsupp : StrictSupportIcc P A B) (hm : m < 1)
    (hx : x ∈ Set.Icc A B) :
    |Real.log (1 + optBetPlus P m * (x - m)) - klInfPlusUnit P m| ≤
      Real.log ((1 - A) / (1 - B)) := by
  have hlam := optBetPlus_mem_Icc P hm
  have hint := integrable_log_one_add_of_strictSupportIcc hsupp hm hlam
  have hatt := dualPayoffObj_optBetPlus_eq_klInfPlusUnit hsupp.ae_mem_Icc hm
  rw [dualPayoffObj_def] at hatt
  have hup : Real.log (1 + optBetPlus P m * (x - m)) - klInfPlusUnit P m ≤
      Real.log ((1 - A) / (1 - B)) := by
    rw [← hatt]
    calc Real.log (1 + optBetPlus P m * (x - m)) -
          ∫ y, Real.log (1 + optBetPlus P m * (y - m)) ∂P
        = ∫ y, (Real.log (1 + optBetPlus P m * (x - m)) -
            Real.log (1 + optBetPlus P m * (y - m))) ∂P := by
          rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ ∫ _y, Real.log ((1 - A) / (1 - B)) ∂P := by
          refine integral_mono_ae ((integrable_const _).sub hint) (integrable_const _) ?_
          filter_upwards [hsupp.2.2.2] with y hy
          exact log_one_add_sub_log_one_add_le hsupp.2.1 hsupp.2.2.1 hm hlam hx hy
      _ = Real.log ((1 - A) / (1 - B)) := by simp
  have hlo : klInfPlusUnit P m - Real.log (1 + optBetPlus P m * (x - m)) ≤
      Real.log ((1 - A) / (1 - B)) := by
    rw [← hatt]
    calc (∫ y, Real.log (1 + optBetPlus P m * (y - m)) ∂P) -
          Real.log (1 + optBetPlus P m * (x - m))
        = ∫ y, (Real.log (1 + optBetPlus P m * (y - m)) -
            Real.log (1 + optBetPlus P m * (x - m))) ∂P := by
          rw [integral_sub hint (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ ∫ _y, Real.log ((1 - A) / (1 - B)) ∂P := by
          refine integral_mono_ae (hint.sub (integrable_const _)) (integrable_const _) ?_
          filter_upwards [hsupp.2.2.2] with y hy
          exact log_one_add_sub_log_one_add_le hsupp.2.1 hsupp.2.2.1 hm hlam hy hx
      _ = Real.log ((1 - A) / (1 - B)) := by simp
  exact abs_le.mpr ⟨by linarith, by linarith⟩


theorem isStoppingTime_oracleStopMinus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure ℝ) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (m α : ℝ) (r : ℕ → ℝ) :
    IsStoppingTime (prefixFiltration X hX) (oracleStopMinus P X m α r) := by
  have hX' : ∀ k, Measurable (fun ω ↦ 1 - X k ω) := fun k ↦ (hX k).const_sub (1 : ℝ)
  have hst := isStoppingTime_oracleStopPlus (P.map (fun u : ℝ ↦ 1 - u)) hX' (1 - m) α r
  have hle : prefixFiltration (fun k ω ↦ 1 - X k ω) hX' ≤ prefixFiltration X hX :=
    prefixFiltration_comp_le X hX (fun _ u ↦ 1 - u) (fun _ ↦ measurable_const.sub measurable_id)
  intro k
  have heq : oracleStopMinus P X m α r =
      oracleStopPlus (P.map (fun u : ℝ ↦ 1 - u)) (fun i ω' ↦ 1 - X i ω') (1 - m) α r := by
    ext ω; exact oracleStopMinus_eq_oracleStopPlus_one_sub P X m α r ω
  rw [heq]; exact hle k _ (hst k)

end BettingCSUpperBound

end Papers.arxiv_2310_01547
