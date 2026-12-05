module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.MatchingAE

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Invariant Measures, Ergodicity, and Uniqueness

This module formalizes Section 3 (introduction and Subsection 3.1) of Dajani and Sanderson
(arXiv:2301.08623):
- explicit densities `fUnnorm`, `fDensity`, `gDensity` and invariant probability measures
  `nuMeasure α` and `muMeasure α` for `S_α` and `T_α` across `α ∈ [1, β]`,
- explicit boundary case `α = 1` relating `nuMeasure 1` to Parry's measure and `muMeasure 1`
  to normalized Lebesgue measure,
- the Perron–Frobenius operator `pfOp`, telescoping identity for `hTerm`, fixed-point equation
  `pfOp_fUnnorm_ae`, and `S_α`-invariance `measurePreserving_S_nuMeasure`,
- `S_α^2` Lasota–Yorke bounded-variation inequality, finite-variation regularity of `L¹` fixed
  points, local eventual ontoness (`S_locally_eventually_onto`), ergodicity (`ergodic_S_nuMeasure`),
  and uniqueness (`unique_acipm_S`) of `nuMeasure α` for `α ∈ (1, β]`,
- jump-measure identity Eq. (12) (`muMeasure_apply_eq`), `T_α`-invariance, uniqueness via Eq. (13),
  ergodicity, and Theorem 3.1 (`mu_alpha_thm`).
-/

@[expose] public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Explicit densities and measures `ν_α` and `μ_α` -/

/-- The `t`-th symmetric pair of interval indicators in Eq. (11). -/
noncomputable def hTerm (α : ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  (Ico ((S α)^[t] (-1)) ((S α)^[t] (α - 1))).indicator 1 x +
    (Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1)).indicator 1 x

/-- The unnormalized invariant density series `∑_{t ≥ 0} β^{-(t+1)} hTerm α t x`. -/
noncomputable def fUnnorm (α x : ℝ) : ℝ :=
  ∑' t : ℕ, (1 / β ^ (t + 1)) * hTerm α t x

/-- The normalizing constant `C(α) = ∫_{[-1, 1]} fUnnorm α`. -/
noncomputable def normConst (α : ℝ) : ℝ :=
  ∫ x in Icc (-1 : ℝ) 1, fUnnorm α x

/-- The invariant probability density `f_α` of `S_α` on `[-1, 1]`. -/
noncomputable def fDensity (α x : ℝ) : ℝ :=
  if α = 1 then
    if x ∈ Icc (-1 : ℝ) 1 then
      if |x| < 1 / β then (5 + 3 * Real.sqrt 5) / 20 else (5 + Real.sqrt 5) / 20
    else 0
  else (1 / normConst α) * fUnnorm α x

/-- The `S_α`-invariant probability measure `ν_α = f_α dλ` on `[-1, 1]`. -/
noncomputable def nuMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (fDensity α x))

/-- The invariant probability density `g_α` of `T_α` on `[-1, 1]`. -/
noncomputable def gDensity (α x : ℝ) : ℝ :=
  if α = 1 then (if x ∈ Icc (-1 : ℝ) 1 then 1 / 2 else 0)
  else fDensity α (x / β) / (β * (nuMeasure α).real J_zero)

/-- The `T_α`-invariant probability measure `μ_α = g_α dλ` on `[-1, 1]`. -/
noncomputable def muMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gDensity α x))

/-! ### Basic properties of `hTerm`, `fUnnorm`, `normConst`, `fDensity`, and `nuMeasure` -/

private lemma tsum_inv_β_succ : ∑' t : ℕ, (1 : ℝ) / β ^ (t + 1) = β := by
  have hfn : (fun t : ℕ => (1 : ℝ) / β ^ (t + 1)) = fun t => (1 / β) * (1 / β) ^ t := by
    ext t; rw [one_div_pow, pow_succ']; ring
  rw [hfn, tsum_mul_left, tsum_geometric_of_lt_one inv_β_pos.le inv_β_lt_one, inv_β_eq]
  have hne : 1 - (β - 1) ≠ 0 := by linarith [β_lt_two]
  field_simp [hne]; linarith [β_sq]

private lemma summable_inv_β_succ : Summable (fun t : ℕ => (1 : ℝ) / β ^ (t + 1)) := by
  have hfn : (fun t : ℕ => (1 : ℝ) / β ^ (t + 1)) = fun t => (1 / β) * (1 / β) ^ t := by
    ext t; rw [one_div_pow, pow_succ']; ring
  rw [hfn]; exact (summable_geometric_of_lt_one inv_β_pos.le inv_β_lt_one).mul_left _

private lemma hTerm_nonneg (α : ℝ) (t : ℕ) (x : ℝ) : 0 ≤ hTerm α t x :=
  add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)

private lemma hTerm_le_two (α : ℝ) (t : ℕ) (x : ℝ) : hTerm α t x ≤ 2 := by
  have h1 (s : Set ℝ) : s.indicator (1 : ℝ → ℝ) x ≤ 1 := by by_cases hx : x ∈ s <;> simp [hx]
  unfold hTerm; linarith [h1 (Ico ((S α)^[t] (-1)) ((S α)^[t] (α - 1))),
    h1 (Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1))]

private lemma summable_fUnnorm_term (α x : ℝ) :
    Summable (fun t : ℕ => (1 / β ^ (t + 1)) * hTerm α t x) :=
  Summable.of_nonneg_of_le (fun t => mul_nonneg (by positivity [β_pos]) (hTerm_nonneg α t x))
    (fun t => mul_le_mul_of_nonneg_left (hTerm_le_two α t x) (by positivity [β_pos]))
    (summable_inv_β_succ.mul_right 2)

private lemma S_iterate_one_sub_le_one {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (t : ℕ) :
    (S α)^[t] (1 - α) ≤ (S α)^[t] 1 := by
  have hd := difference_of_orbits hα t
  have hα0 : 0 < α := by linarith [hα.1]
  simp only [mem_insert_iff, mem_singleton_iff] at hd
  rcases hd with h | h | h | h <;> linarith [div_pos hα0 β_pos, mul_pos β_pos hα0]

private lemma S_iterate_neg_one_eq (α : ℝ) (t : ℕ) : (S α)^[t] (-1) = -(S α)^[t] 1 :=
  S_iterate_neg α t 1

private lemma S_iterate_α_sub_one_eq (α : ℝ) (t : ℕ) :
    (S α)^[t] (α - 1) = -(S α)^[t] (1 - α) := by
  rw [show α - 1 = -(1 - α) by ring, S_iterate_neg]

private lemma one_sub_α_mem_Icc' {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) : 1 - α ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [hα.2, β_lt_two], by linarith [hα.1]⟩

lemma J_zero_subset_Icc : J_zero ⊆ Icc (-1 : ℝ) 1 := fun _ hx =>
  ⟨by linarith [hx.1, inv_β_lt_one], by linarith [hx.2, inv_β_lt_one]⟩

private lemma J_split (B : Set ℝ) :
    B ∩ Icc (-1 : ℝ) 1 = (B ∩ J_neg) ∪ (B ∩ J_zero) ∪ (B ∩ J_pos) := by
  rw [← J_union_eq]; ext x; simp only [mem_inter_iff, mem_union]; tauto

private lemma disjoint_J_n_0 (B : Set ℝ) : Disjoint (B ∩ J_neg) (B ∩ J_zero) :=
  Disjoint.mono inter_subset_right inter_subset_right
    (disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1])

private lemma disjoint_J_n0_p (B : Set ℝ) : Disjoint ((B ∩ J_neg) ∪ (B ∩ J_zero)) (B ∩ J_pos) :=
  disjoint_left.mpr fun _ h1 h2 => by rcases h1 with h | h <;> linarith [h.2.2, h2.2.1, inv_β_pos]

private lemma ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

lemma fUnnorm_nonneg (α x : ℝ) : 0 ≤ fUnnorm α x :=
  tsum_nonneg fun t => mul_nonneg (by positivity [β_pos]) (hTerm_nonneg α t x)

lemma fUnnorm_le (α x : ℝ) : fUnnorm α x ≤ 2 * β := by
  calc fUnnorm α x ≤ ∑' t : ℕ, (1 / β ^ (t + 1)) * 2 :=
        (summable_fUnnorm_term α x).tsum_le_tsum
          (fun t => mul_le_mul_of_nonneg_left (hTerm_le_two α t x) (by positivity [β_pos]))
          (summable_inv_β_succ.mul_right 2)
    _ = 2 * β := by rw [tsum_mul_right, tsum_inv_β_succ, mul_comm]

lemma fUnnorm_ge_of_mem_Ico {α x : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) (hx : x ∈ Ico (-1 : ℝ) 1) :
    1 / β ≤ fUnnorm α x := by
  have h0 : 1 ≤ hTerm α 0 x := by
    unfold hTerm; simp only [Function.iterate_zero_apply]
    by_cases hlt : x < α - 1
    · rw [indicator_of_mem (show x ∈ Ico (-1 : ℝ) (α - 1) from ⟨hx.1, hlt⟩), Pi.one_apply]
      linarith [indicator_nonneg (s := Ico (1 - α) 1) (f := (1 : ℝ → ℝ)) (fun _ _ => zero_le_one) x]
    · push Not at hlt
      rw [indicator_of_mem (show x ∈ Ico (1 - α) 1 from ⟨by linarith [hα.1], hx.2⟩), Pi.one_apply]
      linarith [indicator_nonneg (s := Ico (-1 : ℝ) (α - 1)) (f := (1 : ℝ → ℝ))
        (fun _ _ => zero_le_one) x]
  calc 1 / β = (1 / β ^ (0 + 1)) * 1 := by simp
    _ ≤ (1 / β ^ (0 + 1)) * hTerm α 0 x := mul_le_mul_of_nonneg_left h0 (by positivity [β_pos])
    _ ≤ fUnnorm α x := (summable_fUnnorm_term α x).le_tsum 0 fun t _ =>
        mul_nonneg (by positivity [β_pos]) (hTerm_nonneg α t x)

lemma fUnnorm_eq_zero_of_notMem_Ico {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β)
    (hx : x ∉ Ico (-1 : ℝ) 1) : fUnnorm α x = 0 := by
  have h0 (t : ℕ) : hTerm α t x = 0 := by
    have h1 := S_iterate_mem_Icc hα (x := 1) ⟨by norm_num, le_rfl⟩ t
    have h2 := S_iterate_mem_Icc hα (one_sub_α_mem_Icc' hα) t
    have hm1 : x ∉ Ico (-(S α)^[t] 1) (-(S α)^[t] (1 - α)) := fun h =>
      hx ⟨by linarith [h1.2, h.1], by linarith [h2.1, h.2]⟩
    have hm2 : x ∉ Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1) := fun h =>
      hx ⟨h2.1.trans h.1, h.2.trans_le h1.2⟩
    unfold hTerm; rw [S_iterate_neg_one_eq, S_iterate_α_sub_one_eq,
      indicator_of_notMem hm1, indicator_of_notMem hm2, add_zero]
  simp [fUnnorm, h0]

lemma measurable_hTerm (α : ℝ) (t : ℕ) : Measurable (hTerm α t) :=
  (measurable_const.indicator measurableSet_Ico).add (measurable_const.indicator measurableSet_Ico)

lemma measurable_fUnnorm (α : ℝ) : Measurable (fUnnorm α) :=
  Measurable.tsum fun t => measurable_const.mul (measurable_hTerm α t)

lemma fUnnorm_eq_finset_sum_of_matching {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {m : ℕ}
    (hm : matchingIndex α = (m : ℕ∞)) (x : ℝ) :
    fUnnorm α x = ∑ t ∈ Finset.range m, (1 / β ^ (t + 1)) * hTerm α t x := by
  obtain ⟨_, hmeq, _⟩ := S_iterate_matchingIndex_eq hα hm
  refine tsum_eq_sum fun t ht => ?_
  have hge : m ≤ t := by simp only [Finset.mem_range, not_lt] at ht; exact ht
  have heq : (S α)^[t] 1 = (S α)^[t] (1 - α) := by
    rw [← Nat.sub_add_cancel hge, Function.iterate_add_apply, Function.iterate_add_apply, hmeq]
  simp [hTerm, S_iterate_neg_one_eq, S_iterate_α_sub_one_eq, heq]

lemma setIntegral_hTerm_left_eq_right {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (t : ℕ) :
    ∫ x in Icc (-1 : ℝ) 1, (Ico ((S α)^[t] (-1)) ((S α)^[t] (α - 1))).indicator (1 : ℝ → ℝ) x =
      ∫ x in Icc (-1 : ℝ) 1, (Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1)).indicator (1 : ℝ → ℝ) x := by
  have h1 := S_iterate_mem_Icc hα (x := 1) ⟨by norm_num, le_rfl⟩ t
  have h2 := S_iterate_mem_Icc hα (one_sub_α_mem_Icc' hα) t
  have hsub1 : Ico ((S α)^[t] (-1)) ((S α)^[t] (α - 1)) ⊆ Icc (-1 : ℝ) 1 := by
    rw [S_iterate_neg_one_eq, S_iterate_α_sub_one_eq]
    exact fun _ hy => ⟨by linarith [h1.2, hy.1], by linarith [h2.1, hy.2]⟩
  have hsub2 : Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1) ⊆ Icc (-1 : ℝ) 1 :=
    fun _ hy => ⟨h2.1.trans hy.1, hy.2.le.trans h1.2⟩
  rw [setIntegral_indicator measurableSet_Ico, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr hsub1, inter_eq_right.mpr hsub2]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico,
    S_iterate_neg_one_eq, S_iterate_α_sub_one_eq]
  congr 1; ring

lemma normConst_eq_tsum {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    normConst α = 2 * ∑' t : ℕ, (1 / β ^ (t + 1)) * ((S α)^[t] 1 - (S α)^[t] (1 - α)) := by
  have h1 (t : ℕ) := S_iterate_mem_Icc hα (x := 1) ⟨by norm_num, le_rfl⟩ t
  have h2 (t : ℕ) := S_iterate_mem_Icc hα (one_sub_α_mem_Icc' hα) t
  have hint_t (t : ℕ) :
      ∫ x in Icc (-1 : ℝ) 1, hTerm α t x = 2 * ((S α)^[t] 1 - (S α)^[t] (1 - α)) := by
    unfold hTerm
    have hi1 : IntegrableOn ((Ico ((S α)^[t] (-1)) ((S α)^[t] (α - 1))).indicator (1 : ℝ → ℝ))
        (Icc (-1 : ℝ) 1) volume := (integrableOn_const (by simp)).indicator measurableSet_Ico
    have hi2 : IntegrableOn ((Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1)).indicator (1 : ℝ → ℝ))
        (Icc (-1 : ℝ) 1) volume := (integrableOn_const (by simp)).indicator measurableSet_Ico
    have hsub2 : Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1) ⊆ Icc (-1 : ℝ) 1 :=
      fun _ hy => ⟨(h2 t).1.trans hy.1, hy.2.le.trans (h1 t).2⟩
    rw [integral_add hi1 hi2, setIntegral_hTerm_left_eq_right hα t, ← two_mul,
      setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub2]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr (S_iterate_one_sub_le_one hα t))]
  have hfin : ∑' t : ℕ, ∫⁻ x in Icc (-1 : ℝ) 1, ‖(1 / β ^ (t + 1)) * hTerm α t x‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (4 * β)) ENNReal.ofReal_ne_top ?_
    calc ∑' t : ℕ, ∫⁻ x in Icc (-1 : ℝ) 1, ‖(1 / β ^ (t + 1)) * hTerm α t x‖ₑ
        ≤ ∑' t : ℕ, ENNReal.ofReal ((1 / β ^ (t + 1)) * 4) := tsum_le_tsum fun t => by
          refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal ((1 / β ^ (t + 1)) * 2))
            measurableSet_Icc fun x _ => ?_).trans ?_
          · rw [Real.eNorm_eq_ofReal (mul_nonneg (by positivity [β_pos]) (hTerm_nonneg α t x))]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (hTerm_le_two α t x) (by positivity [β_pos]))
          · rw [setLIntegral_const, Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num,
              ← ENNReal.ofReal_mul (by positivity [β_pos])]
            exact le_of_eq (by congr 1; ring)
      _ = ENNReal.ofReal (4 * β) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity [β_pos])
            (summable_inv_β_succ.mul_right 4), tsum_mul_right, tsum_inv_β_succ, mul_comm]
  unfold normConst fUnnorm
  rw [integral_tsum (f := fun t x => (1 / β ^ (t + 1)) * hTerm α t x)
    (fun t => (measurable_const.mul (measurable_hTerm α t)).aestronglyMeasurable) hfin]
  simp_rw [integral_const_mul, hint_t, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc]
  rw [tsum_mul_left]

lemma integrableOn_fUnnorm (α : ℝ) : IntegrableOn (fUnnorm α) (Icc (-1 : ℝ) 1) volume :=
  (integrableOn_const (C := 2 * β) (hs := by simp) (hC := eNorm_ne_top)).mono'
    (measurable_fUnnorm α).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (fUnnorm_nonneg α x)]; exact fUnnorm_le α x)

lemma normConst_ge {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) : 2 / β ≤ normConst α := by
  unfold normConst; rw [setIntegral_congr_set Ico_ae_eq_Icc.symm]
  calc 2 / β = ∫ _ in Ico (-1 : ℝ) 1, (1 / β) := by
        simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ico]; norm_num; ring
    _ ≤ ∫ x in Ico (-1 : ℝ) 1, fUnnorm α x := setIntegral_mono_on (integrableOn_const (by simp))
        ((integrableOn_fUnnorm α).mono_set Ico_subset_Icc_self) measurableSet_Ico
        fun _ hx => fUnnorm_ge_of_mem_Ico hα hx

lemma normConst_le (α : ℝ) : normConst α ≤ 4 * β := by
  unfold normConst
  calc ∫ x in Icc (-1 : ℝ) 1, fUnnorm α x ≤ ∫ _ in Icc (-1 : ℝ) 1, (2 * β) :=
        setIntegral_mono_on (integrableOn_fUnnorm α)
          (integrableOn_const (hs := by simp) (hC := eNorm_ne_top))
          measurableSet_Icc fun x _ => fUnnorm_le α x
    _ = 4 * β := by simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num; ring

lemma normConst_pos {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) : 0 < normConst α :=
  (div_pos zero_lt_two β_pos).trans_le (normConst_ge hα)

lemma fDensity_nonneg {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (x : ℝ) : 0 ≤ fDensity α x := by
  unfold fDensity; split_ifs with h1
  · positivity
  · positivity
  · exact le_rfl
  · exact mul_nonneg (div_nonneg zero_le_one (normConst_pos ⟨lt_of_le_of_ne hα.1 (Ne.symm h1),
      hα.2⟩).le) (fUnnorm_nonneg α x)

lemma fDensity_le {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (x : ℝ) : fDensity α x ≤ β ^ 2 := by
  have hs5 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hβ2 : (2 : ℝ) < β ^ 2 := by rw [β_sq]; linarith [one_lt_β]
  unfold fDensity; split_ifs with h1
  · linarith
  · linarith
  · positivity
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    calc (1 / normConst α) * fUnnorm α x ≤ (1 / (2 / β)) * (2 * β) :=
          mul_le_mul (one_div_le_one_div_of_le (div_pos zero_lt_two β_pos) (normConst_ge hα'))
            (fUnnorm_le α x) (fUnnorm_nonneg α x) (by positivity [β_pos])
      _ = β ^ 2 := by field_simp [β_ne_zero]

lemma fDensity_pos_of_mem_Ico {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ Ico (-1 : ℝ) 1) :
    0 < fDensity α x := by
  unfold fDensity; split_ifs with h1 h2
  · positivity
  · positivity
  · exact (h2 ⟨hx.1, hx.2.le⟩).elim
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    exact mul_pos (div_pos zero_lt_one (normConst_pos hα'))
      (inv_β_pos.trans_le (fUnnorm_ge_of_mem_Ico hα' hx))

lemma fDensity_ge_of_mem_Ico {α x : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) (hx : x ∈ Ico (-1 : ℝ) 1) :
    1 / (4 * β ^ 2) ≤ fDensity α x := by
  unfold fDensity; simp only [ne_of_gt hα.1, ↓reduceIte]
  have hcp := normConst_pos hα
  calc 1 / (4 * β ^ 2) = (1 / (4 * β)) * (1 / β) := by field_simp [β_ne_zero]
    _ ≤ (1 / normConst α) * fUnnorm α x :=
        mul_le_mul (one_div_le_one_div_of_le hcp (normConst_le α))
          (fUnnorm_ge_of_mem_Ico hα hx) inv_β_pos.le (by positivity [hcp])

lemma measurable_fDensity (α : ℝ) : Measurable (fDensity α) := by
  unfold fDensity; split_ifs
  · exact Measurable.ite measurableSet_Icc
      (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
        measurable_const measurable_const) measurable_const
  · exact measurable_const.mul (measurable_fUnnorm α)

lemma integrableOn_fDensity {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    IntegrableOn (fDensity α) (Icc (-1 : ℝ) 1) volume :=
  (integrableOn_const (C := β ^ 2) (hs := by simp) (hC := eNorm_ne_top)).mono'
    (measurable_fDensity α).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (fDensity_nonneg hα x)]; exact fDensity_le hα x)

/-! ### Symmetry of `fUnnorm`, `fDensity`, and `nuMeasure` -/

lemma fUnnorm_neg_ae (α : ℝ) : (fun x => fUnnorm α (-x)) =ᵐ[volume] fUnnorm α := by
  have hind (a b x : ℝ) (ha : x ≠ -a) (hb : x ≠ -b) :
      (Ico a b).indicator (1 : ℝ → ℝ) (-x) = (Ico (-b) (-a)).indicator (1 : ℝ → ℝ) x := by
    have hiff : -x ∈ Ico a b ↔ x ∈ Ico (-b) (-a) := by
      simp only [mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, lt_of_le_of_ne (by linarith) ha⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, lt_of_le_of_ne (by linarith) fun h => hb (by linarith)⟩⟩
    by_cases h : x ∈ Ico (-b) (-a)
    · rw [indicator_of_mem (hiff.mpr h), indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (mt hiff.mp h), indicator_of_notMem h]
  have hterm_ae (t : ℕ) : (fun x => hTerm α t (-x)) =ᵐ[volume] hTerm α t := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (t := ({(S α)^[t] 1, (S α)^[t] (1 - α),
        -(S α)^[t] 1, -(S α)^[t] (1 - α)} : Set ℝ)) (fun x hx => ?_)
      (Set.Finite.measure_zero (Set.toFinite _) volume)
    by_contra hnot; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    apply hx; unfold hTerm; rw [S_iterate_neg_one_eq, S_iterate_α_sub_one_eq]
    rw [hind _ _ x (by simpa using hnot.1) (by simpa using hnot.2.1),
      hind _ _ x hnot.2.2.2 hnot.2.2.1, neg_neg, neg_neg, add_comm]
  filter_upwards [ae_all_iff.mpr hterm_ae] with x hx
  unfold fUnnorm; congr 1 with t; rw [hx t]

lemma fDensity_neg_ae (α : ℝ) : (fun x => fDensity α (-x)) =ᵐ[volume] fDensity α := by
  by_cases h1 : α = 1
  · subst h1; refine Eventually.of_forall fun x => ?_
    have hmem : -x ∈ Icc (-1 : ℝ) 1 ↔ x ∈ Icc (-1 : ℝ) 1 := by
      simp only [mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    unfold fDensity; simp only [↓reduceIte, hmem, abs_neg]
  · filter_upwards [fUnnorm_neg_ae α] with x hx; unfold fDensity; simp only [h1, ↓reduceIte, hx]

lemma nuMeasure_preimage_neg (α : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    nuMeasure α (Neg.neg ⁻¹' A) = nuMeasure α A := by
  rw [nuMeasure, withDensity_apply _ (hA.preimage measurable_neg), withDensity_apply _ hA,
    Measure.restrict_restrict (hA.preimage measurable_neg), Measure.restrict_restrict hA,
    ← lintegral_indicator ((hA.preimage measurable_neg).inter measurableSet_Icc),
    ← lintegral_indicator (hA.inter measurableSet_Icc), ← lintegral_neg_eq_self]
  refine lintegral_congr_ae ?_
  filter_upwards [fDensity_neg_ae α] with x hx
  have hmem : -x ∈ Icc (-1 : ℝ) 1 ↔ x ∈ Icc (-1 : ℝ) 1 := by
    simp only [mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  by_cases h : x ∈ A ∩ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem (show -x ∈ Neg.neg ⁻¹' A ∩ Icc (-1 : ℝ) 1 from
      ⟨by simpa using h.1, hmem.mpr h.2⟩), indicator_of_mem h, hx]
  · rw [indicator_of_notMem (fun (hm : -x ∈ Neg.neg ⁻¹' A ∩ Icc (-1 : ℝ) 1) =>
      h ⟨by simpa using hm.1, hmem.mp hm.2⟩), indicator_of_notMem h]

/-! ### Boundary case `α = 1`: Parry relation, probability, and invariance -/

private lemma fDensity_one_eq_half_parry {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    fDensity 1 x = (1 / 2) * Dynamics.parryDensity β x := by
  rw [parryDensity_β_eq hx]; unfold fDensity
  simp only [↓reduceIte, show x ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hx.1], hx.2.le⟩,
    abs_of_nonneg hx.1]
  split_ifs <;> ring

lemma nuMeasure_one_restrict_Ico_zero_one :
    (nuMeasure 1).restrict (Ico (0 : ℝ) 1) = (1 / 2 : ℝ≥0∞) • Dynamics.parryMeasure β := by
  ext A hA
  rw [Measure.restrict_apply hA, nuMeasure, withDensity_apply _ (hA.inter measurableSet_Ico),
    Measure.restrict_restrict (hA.inter measurableSet_Ico),
    show A ∩ Ico (0 : ℝ) 1 ∩ Icc (-1 : ℝ) 1 = A ∩ Ico (0 : ℝ) 1 from
      inter_eq_left.mpr (inter_subset_right.trans fun x hx => ⟨by linarith [hx.1], hx.2.le⟩),
    smul_apply, smul_eq_mul, Dynamics.parryMeasure_def, withDensity_apply _ hA,
    Measure.restrict_restrict hA, ← lintegral_const_mul _
      ((Dynamics.antitone_parryDensity one_lt_β).measurable.ennreal_ofReal)]
  refine setLIntegral_congr_fun (hA.inter measurableSet_Ico) fun x hx => ?_
  rw [fDensity_one_eq_half_parry hx.2, ENNReal.ofReal_mul (by norm_num), ofReal_half]

lemma Ioo_union_Ioo_ae_eq_Icc :
    (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Icc (-1 : ℝ) 1 := by
  have hsub : Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 :=
    union_subset (fun _ h => ⟨h.1.le, by linarith [h.2]⟩) (fun _ h => ⟨by linarith [h.1], h.2.le⟩)
  rw [ae_eq_set]
  refine ⟨by rw [sdiff_eq_empty.mpr hsub, measure_empty],
    measure_mono_null (t := ({-1, 0, 1} : Set ℝ)) (fun x ⟨h1, h2⟩ => ?_)
      (Set.Finite.measure_zero (Set.toFinite _) volume)⟩
  simp only [mem_Icc, mem_union, mem_Ioo, not_or, not_and_or, not_lt] at h1 h2
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases lt_trichotomy x 0 with h | rfl | h
  · left; rcases h2.1 with h' | h' <;> linarith
  · right; left; rfl
  · right; right; rcases h2.2 with h' | h' <;> linarith

lemma nuMeasure_one_eq_parry_add_neg :
    nuMeasure 1 = (1 / 2 : ℝ≥0∞) • Dynamics.parryMeasure β +
      (1 / 2 : ℝ≥0∞) • (Dynamics.parryMeasure β).map Neg.neg := by
  have h1 : (nuMeasure 1).restrict (Ioo (0 : ℝ) 1) =
      (1 / 2 : ℝ≥0∞) • Dynamics.parryMeasure β := by
    rw [← nuMeasure_one_restrict_Ico_zero_one]
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, nuMeasure,
      withDensity_apply _ (hA.inter measurableSet_Ioo),
      withDensity_apply _ (hA.inter measurableSet_Ico),
      Measure.restrict_restrict (hA.inter measurableSet_Ioo),
      Measure.restrict_restrict (hA.inter measurableSet_Ico)]
    exact setLIntegral_congr (EventuallyEqSet.inter
      (EventuallyEqSet.inter (Eventually.of_forall (fun _ => Iff.rfl) : A =ᵐ[volume] A)
        Ioo_ae_eq_Ico)
      (Eventually.of_forall (fun _ => Iff.rfl) : Icc (-1 : ℝ) 1 =ᵐ[volume] Icc (-1 : ℝ) 1))
  have h2 : (nuMeasure 1).restrict (Ioo (-1 : ℝ) 0) =
      (1 / 2 : ℝ≥0∞) • (Dynamics.parryMeasure β).map Neg.neg := by
    ext A hA
    rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul, Measure.map_apply measurable_neg hA,
      ← nuMeasure_preimage_neg 1 (hA.inter measurableSet_Ioo), preimage_inter,
      show Neg.neg ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 by
        ext x; simp only [mem_preimage, mem_Ioo]
        exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩]
    simpa only [Measure.restrict_apply (hA.preimage measurable_neg), smul_apply, smul_eq_mul] using
      congrArg (fun μ : Measure ℝ => μ (Neg.neg ⁻¹' A)) h1
  ext A hA
  rw [add_apply, ← h1, ← h2, Measure.restrict_apply hA, Measure.restrict_apply hA,
    ← measure_union (Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_left.mpr fun _ h1 h2 => by linarith [h1.1, h2.2]))
      (hA.inter measurableSet_Ioo), ← inter_union_distrib_left, union_comm,
    nuMeasure, withDensity_apply _ hA,
    withDensity_apply _ (hA.inter (measurableSet_Ioo.union measurableSet_Ioo)),
    Measure.restrict_restrict hA,
    Measure.restrict_restrict (hA.inter (measurableSet_Ioo.union measurableSet_Ioo))]
  refine setLIntegral_congr ?_
  have hsub : Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 :=
    union_subset (fun _ h => ⟨h.1.le, by linarith [h.2]⟩) (fun _ h => ⟨by linarith [h.1], h.2.le⟩)
  rw [inter_assoc, inter_eq_left.mpr hsub]
  exact EventuallyEqSet.inter (Eventually.of_forall (fun _ => Iff.rfl) : A =ᵐ[volume] A)
    Ioo_union_Ioo_ae_eq_Icc.symm

lemma integral_fDensity_Icc {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    ∫ x in Icc (-1 : ℝ) 1, fDensity α x = 1 := by
  by_cases h1 : α = 1
  · subst h1
    have : IsProbabilityMeasure (Dynamics.parryMeasure β) :=
      Dynamics.isProbabilityMeasure_parryMeasure one_lt_β
    have hprob : nuMeasure 1 univ = 1 := by
      rw [nuMeasure_one_eq_parry_add_neg, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, Measure.map_apply measurable_neg .univ, preimage_univ, measure_univ, mul_one,
        ← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    have hof := ofReal_integral_eq_lintegral_ofReal (integrableOn_fDensity hα)
      (Eventually.of_forall fun x => fDensity_nonneg hα x)
    rw [show ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (fDensity 1 x) = 1 by
      simpa [nuMeasure, withDensity_apply _ .univ] using hprob] at hof
    exact ENNReal.ofReal_eq_one.mp hof
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    have hfn : ∀ x, fDensity α x = (1 / normConst α) * fUnnorm α x := fun _ => by
      unfold fDensity; simp [h1]
    simp_rw [hfn, integral_const_mul]; exact one_div_mul_cancel (normConst_pos hα').ne'

lemma isProbabilityMeasure_nuMeasure {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    IsProbabilityMeasure (nuMeasure α) := ⟨by
  rw [nuMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_fDensity hα)
      (Eventually.of_forall fun x => fDensity_nonneg hα x),
    integral_fDensity_Icc hα, ENNReal.ofReal_one]⟩

lemma nuMeasure_equiv_volume {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    nuMeasure α ≪ volume.restrict (Icc (-1 : ℝ) 1) ∧
      volume.restrict (Icc (-1 : ℝ) 1) ≪ nuMeasure α := by
  refine ⟨withDensity_absolutelyContinuous _ _, Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
  rw [nuMeasure, withDensity_apply _ hA, Measure.restrict_restrict hA,
    lintegral_eq_zero_iff (measurable_fDensity α).ennreal_ofReal] at h0
  rw [Measure.restrict_apply hA]
  have hae : ∀ᵐ x ∂(volume.restrict (A ∩ Icc (-1 : ℝ) 1)), x ∉ Ico (-1 : ℝ) 1 :=
    h0.mono fun _ hx hxI => (ENNReal.ofReal_pos.mpr (fDensity_pos_of_mem_Ico hα hxI)).ne' hx
  rw [ae_iff, Measure.restrict_apply' (hA.inter measurableSet_Icc)] at hae
  refine measure_mono_null (fun x hx => ?_) (measure_union_null hae (measure_singleton 1))
  by_cases hx1 : x = 1
  · exact Or.inr hx1
  · exact Or.inl ⟨not_not.mpr ⟨hx.2.1, lt_of_le_of_ne hx.2.2 hx1⟩, hx⟩

lemma nuMeasure_J_zero_pos {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    0 < (nuMeasure α).real J_zero := by
  have : IsProbabilityMeasure (nuMeasure α) := isProbabilityMeasure_nuMeasure hα
  rw [Measure.real_def, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr fun h0 => ?_, measure_lt_top _ _⟩
  have hvol := (nuMeasure_equiv_volume hα).2 h0
  rw [Measure.restrict_apply measurableSet_J_zero,
    inter_eq_left.mpr J_zero_subset_Icc, J_zero_def, Real.volume_Icc,
    ENNReal.ofReal_eq_zero] at hvol
  linarith [inv_β_pos]

lemma nuMeasure_one_J_zero : (nuMeasure 1).real J_zero = (5 + Real.sqrt 5) / 10 := by
  have h1 : Dynamics.parryMeasure β J_zero = Dynamics.parryMeasure β (Ico (0 : ℝ) (1 / β)) := by
    rw [Dynamics.parryMeasure_def, withDensity_apply _ measurableSet_J_zero,
      withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_J_zero,
      Measure.restrict_restrict measurableSet_Ico]
    refine setLIntegral_congr ?_
    have hsub : Ico (0 : ℝ) (1 / β) ⊆ J_zero ∩ Ico (0 : ℝ) 1 := fun _ hx =>
      ⟨⟨by linarith [hx.1, inv_β_pos], hx.2.le⟩, hx.1, hx.2.trans inv_β_lt_one⟩
    rw [inter_eq_left.mpr (Ico_subset_Ico_right inv_β_lt_one.le), ae_eq_set]
    refine ⟨measure_mono_null (t := {1 / β}) (fun x ⟨⟨hxJ, hxI⟩, hn⟩ => ?_) (measure_singleton _),
      by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
    simp only [J_zero_def, mem_Icc, mem_Ico, not_and_or, not_le, not_lt] at hxJ hxI hn
    rcases hn with h | h <;> [linarith; exact le_antisymm hxJ.2 h]
  have h2 : (Dynamics.parryMeasure β).map Neg.neg J_zero = Dynamics.parryMeasure β J_zero := by
    rw [Measure.map_apply measurable_neg measurableSet_J_zero]
    congr 1; ext _; exact neg_mem_J_zero_iff
  have hval : nuMeasure 1 J_zero = Dynamics.parryMeasure β (Ico (0 : ℝ) (1 / β)) := by
    rw [nuMeasure_one_eq_parry_add_neg, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, h2, h1, ← two_mul, ← mul_assoc, one_div,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [Measure.real_def, hval, ← Measure.real_def, parryMeasure_β_Ico_inv_β]

lemma muMeasure_one_J_zero : (muMeasure 1).real J_zero = 1 / β := by
  have hval : muMeasure 1 J_zero = ENNReal.ofReal (1 / β) := by
    rw [muMeasure, withDensity_apply _ measurableSet_J_zero,
      Measure.restrict_restrict measurableSet_J_zero, inter_eq_left.mpr J_zero_subset_Icc,
      setLIntegral_congr_fun measurableSet_J_zero (g := fun _ => ENNReal.ofReal (1 / 2))
        fun _ hx => by unfold gDensity; simp [J_zero_subset_Icc hx],
      setLIntegral_const, J_zero_def, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [Measure.real_def, hval, ENNReal.toReal_ofReal inv_β_pos.le]

lemma measurePreserving_S_nuMeasure_one :
    MeasurePreserving (S 1) (nuMeasure 1) (nuMeasure 1) := by
  have hSB : S 1 =ᵐ[Dynamics.parryMeasure β] B := by
    have hae : S 1 =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] B := by
      rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ico]
      refine measure_mono_null (t := {1 / β}) (fun x ⟨hne, hxI⟩ => ?_) (measure_singleton _)
      by_contra hxne; apply hne; rw [B_eq_of_mem_Icc ⟨hxI.1, hxI.2.le⟩]
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · rw [S_of_mem_J_zero ⟨by linarith [hxI.1, inv_β_pos], hlt.le⟩]
        rw [digitB_def]; simp only [hlt, ↓reduceIte]; norm_num
      · rw [S_of_mem_J_pos ⟨hgt, hxI.2.le⟩]
        rw [digitB_def]; simp only [not_lt.mpr hgt.le, ↓reduceIte]; norm_num
    exact (withDensity_absolutelyContinuous _ _) hae
  have hmp_p : MeasurePreserving (S 1) (Dynamics.parryMeasure β) (Dynamics.parryMeasure β) :=
    (Dynamics.measurePreserving_betaMap_parryMeasure one_lt_β).congr (measurable_S 1) hSB.symm
  have hmp_n : MeasurePreserving (S 1) ((Dynamics.parryMeasure β).map Neg.neg)
      ((Dynamics.parryMeasure β).map Neg.neg) := ⟨measurable_S 1, Measure.ext fun A hA => by
    rw [Measure.map_apply (measurable_S 1) hA,
      Measure.map_apply measurable_neg (hA.preimage (measurable_S 1)),
      Measure.map_apply measurable_neg hA,
      show Neg.neg ⁻¹' (S 1 ⁻¹' A) = S 1 ⁻¹' (Neg.neg ⁻¹' A) by ext _; simp [S_neg],
      hmp_p.measure_preimage (hA.preimage measurable_neg).nullMeasurableSet]⟩
  refine ⟨measurable_S 1, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (measurable_S 1) hA, nuMeasure_one_eq_parry_add_neg, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hmp_p.measure_preimage hA.nullMeasurableSet,
    hmp_n.measure_preimage hA.nullMeasurableSet]

lemma measurePreserving_T_muMeasure_one :
    MeasurePreserving (T 1) (muMeasure 1) (muMeasure 1) := by
  have hmu1 : muMeasure 1 = ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1 : ℝ) 1) := by
    ext A hA
    rw [muMeasure, withDensity_apply _ hA, Measure.restrict_restrict hA, smul_apply, smul_eq_mul,
      Measure.restrict_apply hA, setLIntegral_congr_fun (hA.inter measurableSet_Icc)
        (g := fun _ => ENNReal.ofReal (1 / 2)) fun _ hx => by unfold gDensity; simp [hx.2],
      setLIntegral_const, mul_comm]
  refine ⟨measurable_T 1, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (measurable_T 1) hA, hmu1, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply (hA.preimage (measurable_T 1)), Measure.restrict_apply hA]
  congr 1
  have hmT := hA.preimage (measurable_T 1)
  rw [J_split, measure_union (disjoint_J_n0_p _) (hmT.inter measurableSet_J_pos),
    measure_union (disjoint_J_n_0 _) (hmT.inter measurableSet_J_zero)]
  have haff (c a : ℝ) (ha : 0 < a) (B : Set ℝ) :
      volume ((fun x : ℝ => a * x + c) ⁻¹' B) = ENNReal.ofReal (1 / a) * volume B := by
    rw [show (fun x : ℝ => a * x + c) ⁻¹' B =
        (fun x => a * x) ⁻¹' ((fun y => y + c) ⁻¹' B) from rfl,
      Real.volume_preimage_mul_left ha.ne', measure_preimage_add_right,
      abs_of_pos (inv_pos.mpr ha), one_div]
  have hβ1 : β * (1 / β) = 1 := mul_one_div_cancel β_ne_zero
  have hβ2 : β ^ 2 - β = 1 := by linarith [β_sq]
  have hmul : β ^ 2 * (1 / β) = β := by field_simp [β_ne_zero]
  have hneg : (T 1 ⁻¹' A) ∩ J_neg = (fun x => β ^ 2 * x + β) ⁻¹' (A ∩ Ico (-1 : ℝ) 0) := by
    ext x; simp only [mem_inter_iff, mem_preimage, J_neg_def, mem_Ico]
    exact ⟨fun ⟨hA', h1, h2⟩ => ⟨by simpa [T_of_mem_J_neg ⟨h1, h2⟩] using hA',
        by nlinarith [pow_pos β_pos 2], by nlinarith [pow_pos β_pos 2]⟩,
      fun ⟨hA', h1, h2⟩ => let hx : x ∈ J_neg := ⟨by nlinarith [pow_pos β_pos 2],
        by rw [lt_neg, ← mul_lt_mul_iff_right₀ (pow_pos β_pos 2)]; nlinarith⟩
        ⟨by simpa [T_of_mem_J_neg hx] using hA', hx⟩⟩
  have hzero : (T 1 ⁻¹' A) ∩ J_zero = (fun x => β * x + 0) ⁻¹' (A ∩ Icc (-1 : ℝ) 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, J_zero_def, mem_Icc, add_zero]
    exact ⟨fun ⟨hA', h1, h2⟩ => ⟨by simpa [T_of_mem_J_zero ⟨h1, h2⟩] using hA',
        by nlinarith [β_pos], by nlinarith [β_pos]⟩,
      fun ⟨hA', h1, h2⟩ => let hx : x ∈ J_zero := ⟨by nlinarith [β_pos], by nlinarith [β_pos]⟩
        ⟨by simpa [T_of_mem_J_zero hx] using hA', hx⟩⟩
  have hpos : (T 1 ⁻¹' A) ∩ J_pos = (fun x => β ^ 2 * x + (-β)) ⁻¹' (A ∩ Ioc (0 : ℝ) 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, J_pos_def, mem_Ioc, ← sub_eq_add_neg]
    exact ⟨fun ⟨hA', h1, h2⟩ => ⟨by simpa [T_of_mem_J_pos ⟨h1, h2⟩] using hA',
        by nlinarith [pow_pos β_pos 2], by nlinarith [pow_pos β_pos 2]⟩,
      fun ⟨hA', h1, h2⟩ => let hx : x ∈ J_pos := ⟨by nlinarith [pow_pos β_pos 2],
        by nlinarith [pow_pos β_pos 2]⟩
        ⟨by simpa [T_of_mem_J_pos hx] using hA', hx⟩⟩
  have hunion : volume (A ∩ Ico (-1 : ℝ) 0) + volume (A ∩ Ioc (0 : ℝ) 1) =
      volume (A ∩ Icc (-1 : ℝ) 1) := by
    rw [← measure_union (Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1])) (hA.inter measurableSet_Ioc),
      ← inter_union_distrib_left]
    refine measure_congr (EventuallyEqSet.inter
      (Eventually.of_forall (fun _ => Iff.rfl) : A =ᵐ[volume] A) ?_)
    have hsub : Ico (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 :=
      union_subset (fun _ h => ⟨h.1, by linarith [h.2]⟩) (fun _ h => ⟨by linarith [h.1], h.2⟩)
    rw [ae_eq_set]
    exact ⟨by rw [sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null (t := {0}) (fun x ⟨hx, hn⟩ => by
        simp only [mem_Icc, mem_union, mem_Ico, mem_Ioc, not_or, not_and_or,
          not_le, not_lt] at hx hn
        rcases lt_trichotomy x 0 with h | rfl | h
        · rcases hn.1 with h' | h' <;> linarith
        · rfl
        · rcases hn.2 with h' | h' <;> linarith) (measure_singleton 0)⟩
  rw [hneg, hzero, hpos, haff β (β ^ 2) (pow_pos β_pos 2), haff 0 β β_pos,
    haff (-β) (β ^ 2) (pow_pos β_pos 2), add_right_comm, ← mul_add, hunion, ← add_mul,
    ← ENNReal.ofReal_add (by positivity [β_pos]) (by positivity [β_pos]),
    add_comm (1 / β ^ 2), inv_β_add_inv_β_sq, ENNReal.ofReal_one, one_mul]

/-! ### Perron–Frobenius operator `pfOp` and `S_α`-invariance of `nuMeasure α` -/

/-- The Perron–Frobenius transfer operator `P_α` of `S_α` on `[-1, 1]`. -/
noncomputable def pfOp (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / β) * ((Icc (-1 : ℝ) 1).indicator (fun y => g (y / β)) x +
    (Ico (α - β) (α - 1)).indicator (fun y => g ((y - α) / β)) x +
    (Ioc (1 - α) (β - α)).indicator (fun y => g ((y + α) / β)) x)

lemma pfOp_add (α : ℝ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    pfOp α (fun y => g₁ y + g₂ y) x = pfOp α g₁ x + pfOp α g₂ x := by
  have h (s : Set ℝ) (f₁ f₂ : ℝ → ℝ) :
      s.indicator (fun y => f₁ y + f₂ y) x = s.indicator f₁ x + s.indicator f₂ x := by
    by_cases hx : x ∈ s <;> simp [hx]
  unfold pfOp; rw [h, h, h]; ring

lemma pfOp_sub (α : ℝ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    pfOp α (fun y => g₁ y - g₂ y) x = pfOp α g₁ x - pfOp α g₂ x := by
  have h (s : Set ℝ) (f₁ f₂ : ℝ → ℝ) :
      s.indicator (fun y => f₁ y - f₂ y) x = s.indicator f₁ x - s.indicator f₂ x := by
    by_cases hx : x ∈ s <;> simp [hx]
  unfold pfOp; rw [h, h, h]; ring

lemma pfOp_const_mul (α c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    pfOp α (fun y => c * g y) x = c * pfOp α g x := by
  have h (s : Set ℝ) (f : ℝ → ℝ) : s.indicator (fun y => c * f y) x = c * s.indicator f x := by
    by_cases hx : x ∈ s <;> simp [hx]
  unfold pfOp; rw [h, h, h]; ring

lemma abs_pfOp_le (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    |pfOp α g x| ≤ pfOp α (fun y => |g y|) x := by
  have h (s : Set ℝ) (f : ℝ → ℝ) : |s.indicator f x| = s.indicator (fun y => |f y|) x := by
    by_cases hx : x ∈ s <;> simp [hx]
  unfold pfOp; rw [abs_mul, abs_of_pos inv_β_pos]
  refine mul_le_mul_of_nonneg_left ?_ inv_β_pos.le
  calc _ ≤ |(Icc (-1 : ℝ) 1).indicator (fun y => g (y / β)) x +
            (Ico (α - β) (α - 1)).indicator (fun y => g ((y - α) / β)) x| +
          |(Ioc (1 - α) (β - α)).indicator (fun y => g ((y + α) / β)) x| := abs_add_le _ _
    _ ≤ |(Icc (-1 : ℝ) 1).indicator (fun y => g (y / β)) x| +
          |(Ico (α - β) (α - 1)).indicator (fun y => g ((y - α) / β)) x| +
          |(Ioc (1 - α) (β - α)).indicator (fun y => g ((y + α) / β)) x| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = _ := by rw [h, h, h]

lemma measurable_pfOp (α : ℝ) {g : ℝ → ℝ} (hg : Measurable g) : Measurable (pfOp α g) :=
  measurable_const.mul <|
    (((hg.comp (measurable_id.div_const β)).indicator measurableSet_Icc).add
      ((hg.comp ((measurable_id.sub measurable_const).div_const β)).indicator
        measurableSet_Ico)).add
      ((hg.comp ((measurable_id.add measurable_const).div_const β)).indicator measurableSet_Ioc)

private lemma setLIntegral_preimage_affine {a c : ℝ} (ha : 0 < a) {B : Set ℝ}
    (hB : MeasurableSet B) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in (fun y : ℝ => a * y + c) ⁻¹' B, f x =
      ENNReal.ofReal (1 / a) * ∫⁻ y in B, f ((y - c) / a) := by
  let h : ℝ → ℝ≥0∞ := B.indicator fun y => f ((y - c) / a)
  have hm : Measurable h := (hf.comp ((measurable_id.sub_const c).div_const a)).indicator hB
  have hpt (x : ℝ) : ((fun y : ℝ => a * y + c) ⁻¹' B).indicator f x = h (a * x + c) := by
    by_cases hx : a * x + c ∈ B
    · rw [indicator_of_mem (show x ∈ (fun y => a * y + c) ⁻¹' B from hx)]
      simp [h, indicator_of_mem hx, mul_div_cancel_left₀ x ha.ne']
    · rw [indicator_of_notMem (show x ∉ (fun y => a * y + c) ⁻¹' B from hx)]
      simp [h, indicator_of_notMem hx]
  rw [← lintegral_indicator (hB.preimage ((measurable_const_mul a).add_const c))]
  simp_rw [hpt]
  rw [← lintegral_map (f := fun z => h (z + c)) (hm.comp (measurable_id.add_const c))
      (measurable_const_mul a), Real.map_volume_mul_left ha.ne', lintegral_smul_measure,
    smul_eq_mul, abs_of_pos (inv_pos.mpr ha), one_div, lintegral_add_right_eq_self h c,
    lintegral_indicator hB]

lemma S_preimage_J_branches (α : ℝ) (A : Set ℝ) :
    ((S α) ⁻¹' A ∩ J_zero = (fun y => β * y + 0) ⁻¹' (A ∩ Icc (-1 : ℝ) 1)) ∧
    ((S α) ⁻¹' A ∩ J_neg = (fun y => β * y + α) ⁻¹' (A ∩ Ico (α - β) (α - 1))) ∧
    ((S α) ⁻¹' A ∩ J_pos = (fun y => β * y + (-α)) ⁻¹' (A ∩ Ioc (1 - α) (β - α))) := by
  have hβ1 : β * (1 / β) = 1 := mul_one_div_cancel β_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [mem_inter_iff, mem_preimage, J_zero_def, mem_Icc, add_zero]
    exact ⟨fun ⟨hA, h1, h2⟩ => ⟨by rwa [S_of_mem_J_zero ⟨h1, h2⟩] at hA,
        by nlinarith [β_pos], by nlinarith [β_pos]⟩,
      fun ⟨hA, h1, h2⟩ => let hx : x ∈ J_zero := ⟨by nlinarith [β_pos], by nlinarith [β_pos]⟩
        ⟨by rwa [S_of_mem_J_zero hx], hx⟩⟩
  · ext x; simp only [mem_inter_iff, mem_preimage, J_neg_def, mem_Ico]
    exact ⟨fun ⟨hA, h1, h2⟩ => ⟨by rwa [S_of_mem_J_neg ⟨h1, h2⟩] at hA,
        by nlinarith [β_pos], by nlinarith [β_pos]⟩,
      fun ⟨hA, h1, h2⟩ => let hx : x ∈ J_neg := ⟨by nlinarith [β_pos], by nlinarith [β_pos]⟩
        ⟨by rwa [S_of_mem_J_neg hx], hx⟩⟩
  · ext x; simp only [mem_inter_iff, mem_preimage, J_pos_def, mem_Ioc, ← sub_eq_add_neg]
    exact ⟨fun ⟨hA, h1, h2⟩ => ⟨by rwa [S_of_mem_J_pos ⟨h1, h2⟩] at hA,
        by nlinarith [β_pos], by nlinarith [β_pos]⟩,
      fun ⟨hA, h1, h2⟩ => let hx : x ∈ J_pos := ⟨by nlinarith [β_pos], by nlinarith [β_pos]⟩
        ⟨by rwa [S_of_mem_J_pos hx], hx⟩⟩

private lemma Ico_α_sub_β_subset_Icc {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    Ico (α - β) (α - 1) ⊆ Icc (-1 : ℝ) 1 := fun _ h =>
  ⟨by linarith [h.1, hα.1, β_lt_two], by linarith [h.2, hα.2, β_lt_two]⟩

private lemma Ioc_one_sub_α_subset_Icc {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    Ioc (1 - α) (β - α) ⊆ Icc (-1 : ℝ) 1 := fun _ h =>
  ⟨by linarith [h.1, hα.2, β_lt_two], by linarith [h.2, hα.1, β_lt_two]⟩

lemma setLIntegral_preimage_S {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {g : ℝ → ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ x in (S α) ⁻¹' A ∩ Icc (-1 : ℝ) 1, ENNReal.ofReal (g x) =
      ∫⁻ x in A ∩ Icc (-1 : ℝ) 1, ENNReal.ofReal (pfOp α g x) := by
  obtain ⟨hJ0, hJn, hJp⟩ := S_preimage_J_branches α A
  have hmS := hA.preimage (measurable_S α)
  rw [J_split, lintegral_union (hmS.inter measurableSet_J_pos) (disjoint_J_n0_p _),
    lintegral_union (hmS.inter measurableSet_J_zero) (disjoint_J_n_0 _), hJ0, hJn, hJp,
    setLIntegral_preimage_affine β_pos (hA.inter measurableSet_Ico) hg.ennreal_ofReal,
    setLIntegral_preimage_affine β_pos (hA.inter measurableSet_Icc) hg.ennreal_ofReal,
    setLIntegral_preimage_affine β_pos (hA.inter measurableSet_Ioc) hg.ennreal_ofReal]
  have hrew (I : Set ℝ) (hI : MeasurableSet I) (hIsub : I ⊆ Icc (-1 : ℝ) 1) (f : ℝ → ℝ) :
      ∫⁻ y in A ∩ I, ENNReal.ofReal (f y) =
        ∫⁻ y in A ∩ Icc (-1 : ℝ) 1, ENNReal.ofReal (I.indicator f y) := by
    rw [← lintegral_indicator (hA.inter hI), ← lintegral_indicator (hA.inter measurableSet_Icc)]
    congr 1; ext y
    by_cases hyI : y ∈ I <;> by_cases hyA : y ∈ A
    · simp [hyA, hyI, hIsub hyI]
    · simp [hyA, hyI]
    · by_cases hyC : y ∈ Icc (-1 : ℝ) 1 <;> simp [hyA, hyI, hyC]
    · simp [hyA, hyI]
  simp only [sub_zero, sub_neg_eq_add]
  rw [hrew _ measurableSet_Ico (Ico_α_sub_β_subset_Icc hα),
    hrew _ measurableSet_Ioc (Ioc_one_sub_α_subset_Icc hα),
    hrew (Icc (-1 : ℝ) 1) measurableSet_Icc Subset.rfl (fun z => g (z / β)), ← mul_add, ← mul_add]
  have hm0 : Measurable fun y =>
      ENNReal.ofReal ((Icc (-1 : ℝ) 1).indicator (fun z => g (z / β)) y) :=
    ((hg.comp (measurable_id.div_const β)).indicator measurableSet_Icc).ennreal_ofReal
  have hmn : Measurable fun y => ENNReal.ofReal
      ((Ico (α - β) (α - 1)).indicator (fun z => g ((z - α) / β)) y) :=
    ((hg.comp ((measurable_id.sub_const α).div_const β)).indicator measurableSet_Ico).ennreal_ofReal
  have hmp : Measurable fun y => ENNReal.ofReal
      ((Ioc (1 - α) (β - α)).indicator (fun z => g ((z + α) / β)) y) :=
    ((hg.comp ((measurable_id.add_const α).div_const β)).indicator measurableSet_Ioc).ennreal_ofReal
  have hm0n : Measurable fun y =>
      ENNReal.ofReal ((Icc (-1 : ℝ) 1).indicator (fun z => g (z / β)) y) +
        ENNReal.ofReal ((Ico (α - β) (α - 1)).indicator (fun z => g ((z - α) / β)) y) := hm0.add hmn
  have hm0np : Measurable fun y =>
      ENNReal.ofReal ((Icc (-1 : ℝ) 1).indicator (fun z => g (z / β)) y) +
        ENNReal.ofReal ((Ico (α - β) (α - 1)).indicator (fun z => g ((z - α) / β)) y) +
        ENNReal.ofReal ((Ioc (1 - α) (β - α)).indicator (fun z => g ((z + α) / β)) y) :=
    hm0n.add hmp
  rw [add_comm (∫⁻ y in A ∩ Icc (-1 : ℝ) 1, _), ← lintegral_add_left hm0,
    ← lintegral_add_left hm0n, ← lintegral_const_mul _ hm0np]
  refine setLIntegral_congr_fun (hA.inter measurableSet_Icc) fun y _ => ?_
  unfold pfOp
  rw [ENNReal.ofReal_mul inv_β_pos.le,
    ENNReal.ofReal_add (add_nonneg (indicator_nonneg (fun _ _ => hg0 _) _)
      (indicator_nonneg (fun _ _ => hg0 _) _)) (indicator_nonneg (fun _ _ => hg0 _) _),
    ENNReal.ofReal_add (indicator_nonneg (fun _ _ => hg0 _) _)
      (indicator_nonneg (fun _ _ => hg0 _) _)]

lemma lintegral_enorm_pfOp_le {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ x in Icc (-1 : ℝ) 1, ‖pfOp α g x‖ₑ ≤ ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ := by
  have habs : Measurable fun y => |g y| := continuous_abs.measurable.comp hg
  calc ∫⁻ x in Icc (-1 : ℝ) 1, ‖pfOp α g x‖ₑ
      ≤ ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (pfOp α (fun y => |g y|) x) :=
        lintegral_mono fun x => by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (abs_pfOp_le α g x)
    _ = ∫⁻ x in (S α) ⁻¹' univ ∩ Icc (-1 : ℝ) 1, ENNReal.ofReal |g x| := by
        simpa [univ_inter] using
          (setLIntegral_preimage_S hα habs (fun _ => abs_nonneg _) MeasurableSet.univ).symm
    _ = ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ := by
        simp_rw [preimage_univ, univ_inter, Real.eNorm_eq_ofReal_abs]

lemma pfOp_congr_ae {α : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] g) :
    pfOp α f =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] pfOp α g := by
  have hbr (I : Set ℝ) (c : ℝ) (hmap : ∀ y ∈ I, (y - c) / β ∈ Icc (-1 : ℝ) 1) :
      I.indicator (fun y => f ((y - c) / β)) =ᵐ[volume]
        I.indicator (fun y => g ((y - c) / β)) := by
    rw [EventuallyEq, ae_iff] at hfg ⊢
    rw [Measure.restrict_apply' measurableSet_Icc] at hfg
    refine measure_mono_null (t := (fun y : ℝ => (1 / β) * y + (-c / β)) ⁻¹'
      ({z | f z ≠ g z} ∩ Icc (-1 : ℝ) 1)) (fun y hy => ?_) ?_
    · by_cases hyI : y ∈ I
      · simp only [mem_ofPred_eq, indicator_of_mem hyI] at hy
        have heq : (1 / β) * y + -c / β = (y - c) / β := by ring
        rw [mem_preimage, heq]; exact ⟨hy, hmap y hyI⟩
      · exact (hy (by simp [hyI])).elim
    · rw [show (fun y : ℝ => (1 / β) * y + (-c / β)) ⁻¹' ({z | f z ≠ g z} ∩ Icc (-1 : ℝ) 1) =
          (fun y => (1 / β) * y) ⁻¹' ((fun z => z + (-c / β)) ⁻¹'
            ({z | f z ≠ g z} ∩ Icc (-1 : ℝ) 1)) from rfl,
        Real.volume_preimage_mul_left inv_β_pos.ne', measure_preimage_add_right, hfg, mul_zero]
  have h0 := hbr (Icc (-1 : ℝ) 1) 0 fun y hy => by
    rw [sub_zero]
    exact ⟨(le_div_iff₀ β_pos).mpr (by linarith [hy.1, one_lt_β]),
      (div_le_iff₀ β_pos).mpr (by linarith [hy.2, one_lt_β])⟩
  have hn := hbr (Ico (α - β) (α - 1)) α fun y hy =>
    ⟨(le_div_iff₀ β_pos).mpr (by linarith [hy.1]),
      (div_le_iff₀ β_pos).mpr (by linarith [hy.2, one_lt_β])⟩
  have hp := hbr (Ioc (1 - α) (β - α)) (-α) fun y hy => by
    rw [sub_neg_eq_add]
    exact ⟨(le_div_iff₀ β_pos).mpr (by linarith [hy.1, one_lt_β]),
      (div_le_iff₀ β_pos).mpr (by linarith [hy.2])⟩
  simp only [sub_zero, sub_neg_eq_add] at h0 hp
  filter_upwards [ae_restrict_of_ae h0, ae_restrict_of_ae hn, ae_restrict_of_ae hp] with
    x h0x hnx hpx
  unfold pfOp; rw [h0x, hnx, hpx]

lemma integrableOn_pfOp {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (-1 : ℝ) 1) volume) :
    IntegrableOn (pfOp α g) (Icc (-1 : ℝ) 1) volume := by
  let g' := hg.aestronglyMeasurable.mk g
  have hgm : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : g =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hpfae : pfOp α g =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] pfOp α g' := pfOp_congr_ae hae
  refine ⟨(measurable_pfOp α hgm).aestronglyMeasurable.congr hpfae.symm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae (hpfae.mono fun _ hx => congrArg (‖·‖ₑ) hx)]
  calc ∫⁻ x in Icc (-1 : ℝ) 1, ‖pfOp α g' x‖ₑ ≤ ∫⁻ x in Icc (-1 : ℝ) 1, ‖g' x‖ₑ :=
        lintegral_enorm_pfOp_le hα hgm
    _ = ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ :=
        lintegral_congr_ae (hae.symm.mono fun _ hx => congrArg (‖·‖ₑ) hx)
    _ < ⊤ := hg.2

lemma setIntegral_preimage_S {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (-1 : ℝ) 1) volume) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ x in (S α) ⁻¹' A ∩ Icc (-1 : ℝ) 1, g x = ∫ x in A ∩ Icc (-1 : ℝ) 1, pfOp α g x := by
  have hnn (h : ℝ → ℝ) (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) :
      ∫ x in (S α) ⁻¹' A ∩ Icc (-1 : ℝ) 1, h x = ∫ x in A ∩ Icc (-1 : ℝ) 1, pfOp α h x := by
    have hp0 (x : ℝ) : 0 ≤ pfOp α h x := mul_nonneg inv_β_pos.le
      (add_nonneg (add_nonneg (indicator_nonneg (fun _ _ => h0 _) _)
        (indicator_nonneg (fun _ _ => h0 _) _)) (indicator_nonneg (fun _ _ => h0 _) _))
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp0)
        (measurable_pfOp α hm).aestronglyMeasurable,
      setLIntegral_preimage_S hα hm h0 hA]
  let g' := hg.aestronglyMeasurable.mk g
  have hgm : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : g =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg' : IntegrableOn g' (Icc (-1 : ℝ) 1) volume := hg.congr_fun_ae hae
  have hpos_m : Measurable fun x => max (g' x) 0 := hgm.max measurable_const
  have hneg_m : Measurable fun x => max (-g' x) 0 := hgm.neg.max measurable_const
  have hpos_i : IntegrableOn (fun x => max (g' x) 0) (Icc (-1 : ℝ) 1) volume :=
    hg'.norm.mono' hpos_m.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))
  have hneg_i : IntegrableOn (fun x => max (-g' x) 0) (Icc (-1 : ℝ) 1) volume :=
    hg'.norm.mono' hneg_m.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _))
  have hdecomp : g' = fun x => max (g' x) 0 - max (-g' x) 0 := by
    ext x; rcases le_total 0 (g' x) with h | h <;> simp [h]
  have hmSA : MeasurableSet ((S α) ⁻¹' A ∩ Icc (-1 : ℝ) 1) :=
    (hA.preimage (measurable_S α)).inter measurableSet_Icc
  have hmAI : MeasurableSet (A ∩ Icc (-1 : ℝ) 1) := hA.inter measurableSet_Icc
  rw [setIntegral_congr_ae hmSA ((ae_restrict_iff' hmSA).mp
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right hae)),
    setIntegral_congr_ae hmAI ((ae_restrict_iff' hmAI).mp
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (pfOp_congr_ae (α := α) hae))),
    hdecomp]
  simp_rw [pfOp_sub]
  rw [integral_sub (hpos_i.mono_set inter_subset_right) (hneg_i.mono_set inter_subset_right),
    integral_sub ((integrableOn_pfOp hα hpos_i).mono_set inter_subset_right)
      ((integrableOn_pfOp hα hneg_i).mono_set inter_subset_right),
    hnn _ hpos_m (fun _ => le_max_right _ _), hnn _ hneg_m (fun _ => le_max_right _ _)]

private lemma pfOp_indL {α y x : ℝ} (_hα : α ∈ Ioc (1 : ℝ) β) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hx : x ∈ Ico (-1 : ℝ) 1) (hxne : x ≠ 1 - α) :
    β * pfOp α ((Ico (-1 : ℝ) y).indicator 1) x =
      (Ico (-1 : ℝ) (S α y)).indicator (1 : ℝ → ℝ) x -
      (Ico (-1 : ℝ) (α - β)).indicator (1 : ℝ → ℝ) x +
      (if 0 ≤ digitT y then (Ico (-1 : ℝ) (α - 1)).indicator (1 : ℝ → ℝ) x else 0) +
      (if digitT y = 1 then (Ico (1 - α) 1).indicator (1 : ℝ → ℝ) x else 0) := by
  unfold pfOp
  rw [← mul_assoc, mul_one_div_cancel β_ne_zero, one_mul,
    indicator_of_mem (show x ∈ Icc (-1 : ℝ) 1 from ⟨hx.1, hx.2.le⟩)]
  have hβ1 : β * (1 / β) = 1 := mul_one_div_cancel β_ne_zero
  have hind (b : ℝ) : (Ico (-1 : ℝ) b).indicator (1 : ℝ → ℝ) x = if x < b then 1 else 0 := by
    by_cases h : x < b
    · rw [indicator_of_mem (show x ∈ Ico (-1 : ℝ) b from ⟨hx.1, h⟩)]; simp [h]
    · rw [indicator_of_notMem fun (hm : x ∈ Ico (-1 : ℝ) b) => h hm.2]; simp [h]
  have hind2 : (Ico (1 - α) 1).indicator (1 : ℝ → ℝ) x = if 1 - α < x then 1 else 0 := by
    by_cases h : 1 - α < x
    · rw [indicator_of_mem (show x ∈ Ico (1 - α) 1 from ⟨h.le, hx.2⟩)]; simp [h]
    · rw [indicator_of_notMem fun (hm : x ∈ Ico (1 - α) 1) =>
        h (lt_of_le_of_ne hm.1 hxne.symm)]; simp [h]
  have ht0 : (Ico (-1 : ℝ) y).indicator (1 : ℝ → ℝ) (x / β) = if x < β * y then 1 else 0 := by
    have hge : -1 ≤ x / β := (le_div_iff₀ β_pos).mpr (by linarith [hx.1, one_lt_β])
    by_cases hlt : x < β * y
    · rw [indicator_of_mem (show x / β ∈ Ico (-1 : ℝ) y from
        ⟨hge, (div_lt_iff₀ β_pos).mpr (by linarith)⟩)]; simp [hlt]
    · rw [indicator_of_notMem fun (h : x / β ∈ Ico (-1 : ℝ) y) =>
        hlt (by linarith [(div_lt_iff₀ β_pos).mp h.2])]; simp [hlt]
  have htn : (Ico (α - β) (α - 1)).indicator
      (fun z => (Ico (-1 : ℝ) y).indicator (1 : ℝ → ℝ) ((z - α) / β)) x =
      if α - β ≤ x ∧ x < α - 1 ∧ x < β * y + α then 1 else 0 := by
    by_cases h : α - β ≤ x ∧ x < α - 1
    · rw [indicator_of_mem h]
      have hge : -1 ≤ (x - α) / β := (le_div_iff₀ β_pos).mpr (by linarith [h.1])
      by_cases hlt : x < β * y + α
      · rw [indicator_of_mem (show (x - α) / β ∈ Ico (-1 : ℝ) y from
          ⟨hge, (div_lt_iff₀ β_pos).mpr (by linarith)⟩)]; simp [h.1, h.2, hlt]
      · rw [indicator_of_notMem fun (hm : (x - α) / β ∈ Ico (-1 : ℝ) y) =>
          hlt (by linarith [(div_lt_iff₀ β_pos).mp hm.2])]; simp [h.1, h.2, hlt]
    · have hn : ¬(α - β ≤ x ∧ x < α - 1 ∧ x < β * y + α) := fun hm => h ⟨hm.1, hm.2.1⟩
      rw [indicator_of_notMem h]; simp only [hn, ↓reduceIte]
  have htp : (Ioc (1 - α) (β - α)).indicator
      (fun z => (Ico (-1 : ℝ) y).indicator (1 : ℝ → ℝ) ((z + α) / β)) x =
      if 1 - α < x ∧ x ≤ β - α ∧ x < β * y - α then 1 else 0 := by
    by_cases h : 1 - α < x ∧ x ≤ β - α
    · rw [indicator_of_mem h]
      have hge : -1 ≤ (x + α) / β := (le_div_iff₀ β_pos).mpr (by linarith [h.1, one_lt_β])
      by_cases hlt : x < β * y - α
      · rw [indicator_of_mem (show (x + α) / β ∈ Ico (-1 : ℝ) y from
          ⟨hge, (div_lt_iff₀ β_pos).mpr (by linarith)⟩)]; simp [h.1, h.2, hlt]
      · rw [indicator_of_notMem fun (hm : (x + α) / β ∈ Ico (-1 : ℝ) y) =>
          hlt (by linarith [(div_lt_iff₀ β_pos).mp hm.2])]; simp [h.1, h.2, hlt]
    · have hn : ¬(1 - α < x ∧ x ≤ β - α ∧ x < β * y - α) := fun hm => h ⟨hm.1, hm.2.1⟩
      rw [indicator_of_notMem h]; simp only [hn, ↓reduceIte]
  rw [ht0, htn, htp, hind, hind, hind, hind2]
  rcases digitT_mem y with hd | hd | hd
  · have hy' : y < -(1 / β) := digitT_eq_neg_one_iff.mp hd
    rw [S_of_mem_J_neg ⟨hy.1, hy'⟩, hd]
    have h1 : ¬ x < β * y := by nlinarith [hx.1, β_pos]
    have h2 : ¬ (1 - α < x ∧ x ≤ β - α ∧ x < β * y - α) := by rintro ⟨_, _, c⟩; nlinarith [β_pos]
    have h3 : α - β ≤ β * y + α := by nlinarith [hy.1, β_pos]
    have h4 : β * y + α < α - 1 := by nlinarith [β_pos]
    have hiff : (α - β ≤ x ∧ x < α - 1 ∧ x < β * y + α) ↔ (α - β ≤ x ∧ x < β * y + α) :=
      ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, c.trans h4, c⟩⟩
    simp only [h1, h2, hiff, ↓reduceIte, zero_add, add_zero, show ¬((0 : ℤ) ≤ -1) by omega,
      show ¬((-1 : ℤ) = 1) by omega]
    by_cases ha : x < α - β <;> by_cases hb : x < β * y + α
    all_goals simp only [ha, hb, show α - β ≤ x ↔ ¬ x < α - β from not_lt.symm,
      not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte]
    all_goals linarith
  · have hy' : y ∈ J_zero := digitT_eq_zero_iff.mp hd
    rw [S_of_mem_J_zero hy', hd]
    have h1 : α - 1 ≤ β * y + α := by nlinarith [hy'.1, β_pos]
    have h2 : ¬ (1 - α < x ∧ x ≤ β - α ∧ x < β * y - α) := by
      rintro ⟨_, _, c⟩; nlinarith [hy'.2, β_pos]
    have hiff : (α - β ≤ x ∧ x < α - 1 ∧ x < β * y + α) ↔ (α - β ≤ x ∧ x < α - 1) :=
      ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, b.trans_le h1⟩⟩
    simp only [h2, hiff, ↓reduceIte, add_zero, show (0 : ℤ) ≤ 0 by omega,
      show ¬((0 : ℤ) = 1) by omega]
    by_cases ha : x < α - β <;> by_cases hb : x < α - 1
    all_goals simp only [ha, hb, show α - β ≤ x ↔ ¬ x < α - β from not_lt.symm,
      not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte]
    all_goals linarith [one_lt_β]
  · have hy' : 1 / β < y := digitT_eq_one_iff.mp hd
    rw [S_of_mem_J_pos ⟨hy', hy.2⟩, hd]
    have h1 : x < β * y := by nlinarith [hx.2, β_pos]
    have h2 : α - 1 < β * y + α := by nlinarith [β_pos]
    have h3 : β * y - α ≤ β - α := by nlinarith [hy.2, β_pos]
    have h4 : 1 - α < β * y - α := by nlinarith [β_pos]
    simp only [h1, ↓reduceIte, show (0 : ℤ) ≤ 1 by omega]
    have hiff1 : (α - β ≤ x ∧ x < α - 1 ∧ x < β * y + α) ↔ (α - β ≤ x ∧ x < α - 1) :=
      ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, b.trans h2⟩⟩
    have hiff2 : (1 - α < x ∧ x ≤ β - α ∧ x < β * y - α) ↔ (1 - α < x ∧ x < β * y - α) :=
      ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, c.le.trans h3, c⟩⟩
    simp only [hiff1, hiff2]
    by_cases ha : x < α - β <;> by_cases hb : x < α - 1 <;>
      by_cases hc : 1 - α < x <;> by_cases hd' : x < β * y - α
    all_goals simp only [ha, hb, hc, hd', show α - β ≤ x ↔ ¬ x < α - β from not_lt.symm,
      not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte]
    all_goals linarith [one_lt_β]

lemma pfOp_hTerm_ae {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) (t : ℕ) :
    (fun x => β * pfOp α (hTerm α t) x) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)]
      fun x => hTerm α (t + 1) x + ((dSeq α t - eSeq α t : ℤ) : ℝ) * hTerm α 0 x := by
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  set u := (S α)^[t] 1; set v := (S α)^[t] (1 - α)
  have huI : u ∈ Icc (-1 : ℝ) 1 := S_iterate_mem_Icc hαIcc (x := 1) ⟨by norm_num, le_rfl⟩ t
  have hvI : v ∈ Icc (-1 : ℝ) 1 := S_iterate_mem_Icc hαIcc (one_sub_α_mem_Icc' hαIcc) t
  have hvu : v ≤ u := S_iterate_one_sub_le_one hαIcc t
  have hneg_u : -u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [huI.2], by linarith [huI.1]⟩
  have hneg_v : -v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hvI.2], by linarith [hvI.1]⟩
  have hind_sub (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) :
      (Ico a b).indicator (1 : ℝ → ℝ) =
        fun x => (Ico (-1 : ℝ) b).indicator 1 x - (Ico (-1 : ℝ) a).indicator 1 x := by
    ext x; by_cases h1 : x ∈ Ico a b
    · rw [indicator_of_mem h1,
        indicator_of_mem (show x ∈ Ico (-1 : ℝ) b from ⟨ha.trans h1.1, h1.2⟩),
        indicator_of_notMem fun (h : x ∈ Ico (-1 : ℝ) a) => not_lt_of_ge h1.1 h.2]; norm_num
    · rw [indicator_of_notMem h1]; by_cases h2 : x ∈ Ico (-1 : ℝ) b
      · rw [indicator_of_mem h2, indicator_of_mem
          (show x ∈ Ico (-1 : ℝ) a from ⟨h2.1, lt_of_not_ge fun h => h1 ⟨h, h2.2⟩⟩), sub_self]
      · rw [indicator_of_notMem h2,
          indicator_of_notMem fun (h : x ∈ Ico (-1 : ℝ) a) => h2 ⟨h.1, h.2.trans_le hab⟩, sub_self]
  have hh_eq : hTerm α t = fun x =>
      ((Ico (-1 : ℝ) (-v)).indicator 1 x - (Ico (-1 : ℝ) (-u)).indicator 1 x) +
      ((Ico (-1 : ℝ) u).indicator 1 x - (Ico (-1 : ℝ) v).indicator 1 x) := by
    ext x; unfold hTerm; rw [S_iterate_neg_one_eq, S_iterate_α_sub_one_eq,
      hind_sub (-u) (-v) hneg_u.1 (by linarith), hind_sub v u hvI.1 hvu]
  have hh_succ : hTerm α (t + 1) = fun x =>
      ((Ico (-1 : ℝ) (S α (-v))).indicator 1 x - (Ico (-1 : ℝ) (S α (-u))).indicator 1 x) +
      ((Ico (-1 : ℝ) (S α u)).indicator 1 x - (Ico (-1 : ℝ) (S α v)).indicator 1 x) := by
    ext x; unfold hTerm
    rw [S_iterate_neg_one_eq, S_iterate_α_sub_one_eq, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ← S_neg α u, ← S_neg α v]
    have hvu' : S α v ≤ S α u := by
      simpa [u, v, Function.iterate_succ_apply'] using S_iterate_one_sub_le_one hαIcc (t + 1)
    rw [hind_sub (S α (-u)) (S α (-v)) (S_mem_Icc hαIcc hneg_u).1 (by rw [S_neg, S_neg]; linarith),
      hind_sub (S α v) (S α u) (S_mem_Icc hαIcc hvI).1 hvu']
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc]
  refine measure_mono_null (t := ({1 - α, 1} : Set ℝ)) (fun x ⟨hne, hxIcc⟩ => ?_)
    (Set.Finite.measure_zero (Set.toFinite _) volume)
  by_contra hnot; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
  apply hne
  have hxIco : x ∈ Ico (-1 : ℝ) 1 := ⟨hxIcc.1, lt_of_le_of_ne hxIcc.2 hnot.2⟩
  rw [hh_eq, pfOp_add, pfOp_sub, pfOp_sub, mul_add, mul_sub, mul_sub,
    pfOp_indL hα hneg_v hxIco hnot.1, pfOp_indL hα hneg_u hxIco hnot.1,
    pfOp_indL hα huI hxIco hnot.1, pfOp_indL hα hvI hxIco hnot.1, hh_succ]
  set A : ℝ := (Ico (-1 : ℝ) (α - 1)).indicator 1 x
  set R : ℝ := (Ico (1 - α) 1).indicator 1 x
  have hAB : hTerm α 0 x = A + R := by unfold hTerm; simp [A, R]
  have hdiff_z (z : ℝ) :
      ((if 0 ≤ digitT z then A else 0) + (if digitT z = 1 then R else 0)) -
      ((if 0 ≤ digitT (-z) then A else 0) + (if digitT (-z) = 1 then R else 0)) =
      (digitT z : ℝ) * (A + R) := by
    rw [digitT_neg]; rcases digitT_mem z with hz | hz | hz <;> simp [hz]
  have hdu : _ = (dSeq α t : ℝ) * (A + R) := hdiff_z u
  have hev : _ = (eSeq α t : ℝ) * (A + R) := hdiff_z v
  rw [hAB]; push_cast; linarith

private lemma tsum_dSeq_sub_eSeq {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    ∑' t : ℕ, ((dSeq α t - eSeq α t : ℤ) : ℝ) / β ^ (t + 1) = 1 := by
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  have hα0 : α ≠ 0 := by linarith [hα.1]
  have hsub := ((hasSum_S_expansion hαIcc (x := 1) ⟨by norm_num, le_rfl⟩).div_const α).sub
    ((hasSum_S_expansion hαIcc (one_sub_α_mem_Icc' hαIcc)).div_const α)
  change HasSum (fun t : ℕ => α * ((dSeq α t : ℝ) / β ^ (t + 1)) / α -
      α * ((eSeq α t : ℝ) / β ^ (t + 1)) / α) (1 / α - (1 - α) / α) at hsub
  have hfn : (fun t : ℕ => α * ((dSeq α t : ℝ) / β ^ (t + 1)) / α -
      α * ((eSeq α t : ℝ) / β ^ (t + 1)) / α) =
      fun t => ((dSeq α t - eSeq α t : ℤ) : ℝ) / β ^ (t + 1) := by
    ext t; push_cast; field_simp [hα0]
  rw [hfn, show (1 : ℝ) / α - (1 - α) / α = 1 by field_simp [hα0]; ring] at hsub
  exact hsub.tsum_eq

lemma pfOp_fUnnorm_ae {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    pfOp α (fUnnorm α) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] fUnnorm α := by
  filter_upwards [ae_all_iff.mpr fun t => pfOp_hTerm_ae hα t] with x hx
  have hind_tsum (s : Set ℝ) (φ : ℝ → ℝ) :
      s.indicator (fun z => fUnnorm α (φ z)) x =
        ∑' t : ℕ, (1 / β ^ (t + 1)) * s.indicator (fun z => hTerm α t (φ z)) x ∧
      Summable fun t : ℕ => (1 / β ^ (t + 1)) * s.indicator (fun z => hTerm α t (φ z)) x := by
    by_cases h : x ∈ s
    · exact ⟨by simp [h, fUnnorm], by simpa [h] using summable_fUnnorm_term α (φ x)⟩
    · exact ⟨by simp [h], by simp [h]⟩
  obtain ⟨h1, hs1⟩ := hind_tsum (Icc (-1 : ℝ) 1) (fun z => z / β)
  obtain ⟨h2, hs2⟩ := hind_tsum (Ico (α - β) (α - 1)) (fun z => (z - α) / β)
  obtain ⟨h3, hs3⟩ := hind_tsum (Ioc (1 - α) (β - α)) (fun z => (z + α) / β)
  have hcomm : pfOp α (fUnnorm α) x = ∑' t : ℕ, (1 / β ^ (t + 1)) * pfOp α (hTerm α t) x := by
    unfold pfOp
    rw [h1, h2, h3, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3, ← tsum_mul_left]
    congr 1 with t; ring
  have hstep (t : ℕ) : (1 / β ^ (t + 1)) * pfOp α (hTerm α t) x =
      (1 / β ^ (t + 1 + 1)) * hTerm α (t + 1) x +
      (((dSeq α t - eSeq α t : ℤ) : ℝ) / β ^ (t + 1)) * ((1 / β) * hTerm α 0 x) := by
    have hxt : pfOp α (hTerm α t) x =
        (1 / β) * (hTerm α (t + 1) x + ((dSeq α t - eSeq α t : ℤ) : ℝ) * hTerm α 0 x) := by
      rw [← hx t, ← mul_assoc, one_div_mul_cancel β_ne_zero, one_mul]
    rw [hxt, pow_succ]; have hβ := β_ne_zero; field_simp; ring
  have hs_shift : Summable fun t : ℕ => (1 / β ^ (t + 1 + 1)) * hTerm α (t + 1) x :=
    (summable_fUnnorm_term α x).comp_injective (add_left_injective 1)
  have hdig : Summable fun t : ℕ => ((dSeq α t - eSeq α t : ℤ) : ℝ) / β ^ (t + 1) := by
    refine Summable.of_norm_bounded (summable_inv_β_succ.mul_left 2) fun t => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos β_pos _), mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg β_pos.le _)
    have hle1 : |(dSeq α t : ℝ)| ≤ 1 := abs_digitT_le_one ((S α)^[t] 1)
    have hle2 : |(eSeq α t : ℝ)| ≤ 1 := abs_digitT_le_one ((S α)^[t] (1 - α))
    push_cast; exact (abs_sub _ _).trans (by linarith)
  have hs_dig : Summable fun t : ℕ =>
      (((dSeq α t - eSeq α t : ℤ) : ℝ) / β ^ (t + 1)) * ((1 / β) * hTerm α 0 x) :=
    hdig.mul_right _
  rw [hcomm]; simp_rw [hstep]
  rw [hs_shift.tsum_add hs_dig, tsum_mul_right, tsum_dSeq_sub_eSeq hα, one_mul, add_comm]
  have h0 := (summable_fUnnorm_term α x).tsum_eq_zero_add
  rw [zero_add, pow_one] at h0
  unfold fUnnorm; exact h0.symm

lemma pfOp_fDensity_ae {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    pfOp α (fDensity α) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] fDensity α := by
  have hfn : fDensity α = fun x => (1 / normConst α) * fUnnorm α x := by
    ext x; unfold fDensity; simp [ne_of_gt hα.1]
  rw [hfn]; filter_upwards [pfOp_fUnnorm_ae hα] with x hx; rw [pfOp_const_mul, hx]

/-- For every `α ∈ [1, β]`, `S_α` preserves the probability measure `ν_α`. -/
theorem measurePreserving_S_nuMeasure {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    MeasurePreserving (S α) (nuMeasure α) (nuMeasure α) := by
  by_cases h1 : α = 1
  · subst h1; exact measurePreserving_S_nuMeasure_one
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    refine ⟨measurable_S α, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply (measurable_S α) hA, nuMeasure,
      withDensity_apply _ (hA.preimage (measurable_S α)), withDensity_apply _ hA,
      Measure.restrict_restrict (hA.preimage (measurable_S α)), Measure.restrict_restrict hA,
      setLIntegral_preimage_S hα (measurable_fDensity α) (fDensity_nonneg hα) hA]
    exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_right
      ((pfOp_fDensity_ae hα').mono fun _ hx => congrArg ENNReal.ofReal hx))


/-! ### Definitional unfolding API -/

lemma hTerm_def (α : ℝ) (t : ℕ) (x : ℝ) :
    hTerm α t x =
      (Ico ((S α)^[t] (-1)) ((S α)^[t] (α - 1))).indicator 1 x +
        (Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1)).indicator 1 x := rfl

lemma fUnnorm_def (α x : ℝ) : fUnnorm α x = ∑' t : ℕ, (1 / β ^ (t + 1)) * hTerm α t x := rfl

lemma normConst_def (α : ℝ) : normConst α = ∫ x in Icc (-1 : ℝ) 1, fUnnorm α x := rfl

lemma fDensity_def (α x : ℝ) :
    fDensity α x =
      if α = 1 then
        if x ∈ Icc (-1 : ℝ) 1 then
          if |x| < 1 / β then (5 + 3 * Real.sqrt 5) / 20 else (5 + Real.sqrt 5) / 20
        else 0
      else (1 / normConst α) * fUnnorm α x := rfl

lemma nuMeasure_def (α : ℝ) :
    nuMeasure α =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (fDensity α x)) :=
  rfl

lemma gDensity_def (α x : ℝ) :
    gDensity α x =
      if α = 1 then (if x ∈ Icc (-1 : ℝ) 1 then 1 / 2 else 0)
      else fDensity α (x / β) / (β * (nuMeasure α).real J_zero) := rfl

lemma muMeasure_def (α : ℝ) :
    muMeasure α =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gDensity α x)) :=
  rfl

lemma pfOp_def (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    pfOp α g x =
      (1 / β) * ((Icc (-1 : ℝ) 1).indicator (fun y => g (y / β)) x +
        (Ico (α - β) (α - 1)).indicator (fun y => g ((y - α) / β)) x +
        (Ioc (1 - α) (β - α)).indicator (fun y => g ((y + α) / β)) x) := rfl

end Papers.arxiv_2301_08623
