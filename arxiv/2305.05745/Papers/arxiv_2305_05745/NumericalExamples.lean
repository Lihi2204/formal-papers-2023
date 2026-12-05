module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanina Y. Shkel, Anuj Kumar Yadav,
   "Information Spectrum Converse for Minimum Entropy Couplings and Functional Representations",
   arXiv:2305.05745 (v1), https://arxiv.org/abs/2305.05745v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.InformationSpectrum.Greedy
public import Papers.arxiv_2305_05745.CouplingEquivalence
public import Papers.arxiv_2305_05745.SpectrumConverse

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Numerical Comparisons for Minimum Entropy Couplings and Functional Representations

Formalization of the discrete numerical benchmark distributions and parametric binary families
comparing the greedy information-spectrum maximal lower bound, the direct information-spectrum
converse lower bound, the Cicalese–Vaccaro majorization greatest-lower-bound benchmark, and exact
minimum base-$2$ Rényi entropy functional representations and couplings under standard Lean axioms.

## Main declarations

- Six-state three-branch benchmark: `Papers.arxiv_2305_05745.example1Cond`,
  `Papers.arxiv_2305_05745.example1Cond_zero_apply`,
  `Papers.arxiv_2305_05745.example1Cond_one_apply`,
  `Papers.arxiv_2305_05745.example1Cond_two_apply`, `Papers.arxiv_2305_05745.example1Joint`,
  `Papers.arxiv_2305_05745.example1Joint_apply`,
  `Papers.arxiv_2305_05745.example1Joint_snd_apply`,
  `Papers.arxiv_2305_05745.example1Joint_snd_ne_zero`,
  `Papers.arxiv_2305_05745.condPMF_example1Joint`,
  `Papers.arxiv_2305_05745.example1ExplicitGLB`,
  `Papers.arxiv_2305_05745.example1ExplicitGLB_apply`,
  `Papers.arxiv_2305_05745.example1ExplicitQStar`,
  `Papers.arxiv_2305_05745.example1ExplicitQStar_apply`,
  `Papers.arxiv_2305_05745.example1_majorizationGLB_values`,
  `Papers.arxiv_2305_05745.example1_greedyInfoMaximal_values`,
  `Papers.arxiv_2305_05745.example1_greedyInfoMaximal_le_minEntropyFunctionalRep`,
  `Papers.arxiv_2305_05745.example1_spectrumLowerBound_ne_one`,
  `Papers.arxiv_2305_05745.example1_low_alpha_comparison`,
  `Papers.arxiv_2305_05745.example1_high_alpha_crossover`.
- Parametric binary benchmark (`p ∈ [0, 1/2]`): `Papers.arxiv_2305_05745.example2Cond`,
  `Papers.arxiv_2305_05745.example2Cond_false_apply`,
  `Papers.arxiv_2305_05745.example2Cond_true_apply`, `Papers.arxiv_2305_05745.example2Joint`,
  `Papers.arxiv_2305_05745.example2Joint_apply`,
  `Papers.arxiv_2305_05745.example2Joint_snd_apply`,
  `Papers.arxiv_2305_05745.example2Joint_snd_ne_zero`,
  `Papers.arxiv_2305_05745.condPMF_example2Joint`,
  `Papers.arxiv_2305_05745.example2ExplicitQStar`,
  `Papers.arxiv_2305_05745.example2ExplicitQStar_apply`,
  `Papers.arxiv_2305_05745.example2ExplicitQStar_apply_le`,
  `Papers.arxiv_2305_05745.example2ExplicitQStar_apply_gt`,
  `Papers.arxiv_2305_05745.example2Decoder`, `Papers.arxiv_2305_05745.example2Decoder_def`,
  `Papers.arxiv_2305_05745.example2_majorizationGLB_le`,
  `Papers.arxiv_2305_05745.example2_majorizationGLB_gt`,
  `Papers.arxiv_2305_05745.example2_pmfRenyiEntropyBits_majorizationGLB_eq_max`,
  `Papers.arxiv_2305_05745.example2_greedyInfoMaximal_le`,
  `Papers.arxiv_2305_05745.example2_greedyInfoMaximal_gt`,
  `Papers.arxiv_2305_05745.example2_greedyInfoMaximal_sortedMass_eq`,
  `Papers.arxiv_2305_05745.example2_pmfRenyiEntropyBits_greedyInfoMaximal_eq`,
  `Papers.arxiv_2305_05745.example2_isFunctionalRep_explicitQStar`,
  `Papers.arxiv_2305_05745.example2_minEntropyFunctionalRep_eq_greedyInfoMaximal`,
  `Papers.arxiv_2305_05745.example2_minEntropyCoupling_eq_greedyInfoMaximal`,
  `Papers.arxiv_2305_05745.example2_minEntropyFunctionalRep_eq_explicitQStar`,
  `Papers.arxiv_2305_05745.example2_majorizationGLB_shannon_lt_iff`.

## Source correspondence

In `main.tex` (arXiv:2305.05745v1, Section IV-B):
- Six-state three-branch Rényi entropy comparison:
  `example1Cond`, `example1Cond_zero_apply`, `example1Cond_one_apply`, `example1Cond_two_apply`,
  `example1Joint`, `example1Joint_apply`, `example1Joint_snd_apply`, `example1Joint_snd_ne_zero`,
  `condPMF_example1Joint`, `example1ExplicitGLB`, `example1ExplicitGLB_apply`,
  `example1ExplicitQStar`, `example1ExplicitQStar_apply`, `example1_majorizationGLB_values`,
  `example1_greedyInfoMaximal_values`, `example1_greedyInfoMaximal_le_minEntropyFunctionalRep`,
  `example1_spectrumLowerBound_ne_one`, `example1_low_alpha_comparison`,
  `example1_high_alpha_crossover`.
- Parametric binary support-enlargement family and exact Shannon/Rényi optimality:
  `example2Cond`, `example2Cond_false_apply`,
  `example2Cond_true_apply`, `example2Joint`, `example2Joint_apply`, `example2Joint_snd_apply`,
  `example2Joint_snd_ne_zero`, `condPMF_example2Joint`, `example2ExplicitQStar`,
  `example2ExplicitQStar_apply`, `example2ExplicitQStar_apply_le`,
  `example2ExplicitQStar_apply_gt`, `example2Decoder`, `example2Decoder_def`,
  `example2_majorizationGLB_le`, `example2_majorizationGLB_gt`,
  `example2_pmfRenyiEntropyBits_majorizationGLB_eq_max`, `example2_greedyInfoMaximal_le`,
  `example2_greedyInfoMaximal_gt`, `example2_greedyInfoMaximal_sortedMass_eq`,
  `example2_pmfRenyiEntropyBits_greedyInfoMaximal_eq`, `example2_isFunctionalRep_explicitQStar`,
  `example2_minEntropyFunctionalRep_eq_greedyInfoMaximal`,
  `example2_minEntropyCoupling_eq_greedyInfoMaximal`,
  `example2_minEntropyFunctionalRep_eq_explicitQStar`, `example2_majorizationGLB_shannon_lt_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory PaperLib PaperLib.InformationTheory

namespace Papers.arxiv_2305_05745

section Helpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma ite_true {α : Type*} {p : Prop} [Decidable p] (hp : p) {a b : α} :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma ite_false {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) {a b : α} :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma upperTail_fintype_eq {X : Type*} [Fintype X] (p : PMF X) (u : ℝ) :
    (∑' x : X, if u ≤ (p x).toReal then p x else 0).toReal =
      ∑ x : X, if u ≤ (p x).toReal then (p x).toReal else 0 := by
  rw [tsum_fintype, show (∑ x : X, if u ≤ (p x).toReal then p x else 0) =
      ∑ x : X, ENNReal.ofReal (if u ≤ (p x).toReal then (p x).toReal else 0) from
    Finset.sum_congr rfl fun x _ ↦ by
      split_ifs <;> [exact (ENNReal.ofReal_toReal (p.apply_ne_top x)).symm;
        exact ENNReal.ofReal_zero.symm],
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by split_ifs <;> positivity,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)]

private lemma antitone_fin_of_succ_le {n : ℕ} {f : Fin (n + 1) → ℝ}
    (h : ∀ i : Fin n, f i.succ ≤ f i.castSucc) : Antitone f := by
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val = a.val + d := ⟨b.val - a.val, (Nat.add_sub_of_le hab).symm⟩
  induction d generalizing a b with
  | zero => exact (Fin.ext (by omega) : a = b) ▸ le_rfl
  | succ d ih =>
    have ha_lt : a.val + d < n := by omega
    have hbc : b = (⟨a.val + d, ha_lt⟩ : Fin n).succ := Fin.ext (by simp [hd]; omega)
    exact (hbc ▸ h ⟨a.val + d, ha_lt⟩).trans
      (@ih a ⟨a.val + d, by omega⟩ (Fin.le_def.mpr (Nat.le_add_right _ _)) rfl)

private lemma sortedMass_of_antitone_fin {n : ℕ} (p : PMF (Fin n))
    (hanti : Antitone (fun i : Fin n ↦ (p i).toReal)) (k : ℕ) :
    p.sortedMass k = if hk : k < n then (p ⟨k, hk⟩).toReal else 0 := by
  split_ifs with hk
  · let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
    have h := p.sortedMass_eq_decSort_of_fintype e ⟨k, by simpa using hk⟩
    rwa [TauCeti.decSort_eq_self_of_antitone fun i j hij ↦ hanti (by simpa [e] using hij)] at h
  · exact p.sortedMass_eq_zero_of_card_le (by simpa using Nat.le_of_not_lt hk)

private lemma majorizedBy_and_renyi_eq_of_sortedMass_eq {X Y : Type*} (q : PMF Y) (p : PMF X)
    (h : q.sortedMass = p.sortedMass) :
    q.MajorizedBy p ∧ p.MajorizedBy q ∧
      ∀ α : ℝ≥0∞, pmfRenyiEntropyBits α q = pmfRenyiEntropyBits α p := by
  have hqp : q.MajorizedBy p := by rw [PMF.majorizedBy_iff, h]; intro _; exact le_rfl
  have hpq : p.MajorizedBy q := by rw [PMF.majorizedBy_iff, h]; intro _; exact le_rfl
  exact ⟨hqp, hpq, fun α ↦ le_antisymm (pmfRenyiEntropyBits_le_of_majorizedBy hpq α)
    (pmfRenyiEntropyBits_le_of_majorizedBy hqp α)⟩

private lemma pmfRenyiEntropyBits_zero_of_pos_fin {n : ℕ} (hn : 0 < n) (p : PMF (Fin n))
    (hpos : ∀ i : Fin n, 0 < (p i).toReal) :
    pmfRenyiEntropyBits 0 p = ENNReal.ofReal (Real.log n / Real.log 2) := by
  have hsupp : p.support = Set.univ := by
    ext i; simp only [Set.mem_univ, iff_true, p.mem_support_iff]
    intro h0; have := hpos i; simp [h0] at this
  rw [pmfRenyiEntropyBits_zero, pmfHartleyEntropy_def, hsupp,
    show (Set.univ : Set (Fin n)).encard.toENNReal = (n : ℝ≥0∞) by simp,
    ENNReal.log_pos_real (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n),
    ENNReal.toReal_natCast, EReal.real_coe_toENNReal,
    ← ENNReal.ofReal_mul (inv_pos.mpr log_two_pos).le]
  congr 1; ring

private lemma pmfRenyiEntropyBits_one_fintype {X : Type*} [Fintype X] (μ : PMF X) :
    pmfRenyiEntropyBits 1 μ = ENNReal.ofReal (pmfShannonEntropyReal μ / Real.log 2) := by
  rw [pmfRenyiEntropyBits_one, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ← ENNReal.ofReal_mul (inv_pos.mpr log_two_pos).le]
  congr 1; ring

private lemma iInf_fin_three (f : Fin 3 → ℝ) :
    (⨅ i : Fin 3, f i) = min (f 0) (min (f 1) (f 2)) := by
  have hb : BddBelow (Set.range f) := Set.Finite.bddBelow (Set.finite_range f)
  refine le_antisymm (le_min (ciInf_le hb 0) (le_min (ciInf_le hb 1) (ciInf_le hb 2)))
    (le_ciInf fun i ↦ ?_)
  fin_cases i <;> [exact min_le_left _ _; exact (min_le_right _ _).trans (min_le_left _ _);
    exact (min_le_right _ _).trans (min_le_right _ _)]

private lemma iInf_bool (f : Bool → ℝ) : (⨅ b : Bool, f b) = min (f false) (f true) := by
  have hb : BddBelow (Set.range f) := Set.Finite.bddBelow (Set.finite_range f)
  refine le_antisymm (le_min (ciInf_le hb false) (ciInf_le hb true)) (le_ciInf fun b ↦ ?_)
  cases b <;> [exact min_le_left _ _; exact min_le_right _ _]

private lemma max_one_sub (a b : ℝ) : max (1 - a) (1 - b) = 1 - min a b := by
  rcases le_total a b with h | h <;> [rw [min_eq_left h, max_eq_left (by linarith)];
    rw [min_eq_right h, max_eq_right (by linarith)]]

private lemma majorizationGLB_toReal {ι : Type*} [Fintype ι] [Nonempty ι] {S : ι → Type*}
    (P : ∀ i, PMF (S i)) (k : ℕ) :
    (PMF.majorizationGLB P k).toReal = (PMF.majorizationGLB P).sortedMass k := by
  rw [PMF.majorizationGLB_apply, ← PMF.majorizationGLB_sortedMass]
  exact ENNReal.toReal_ofReal ((PMF.majorizationGLB P).sortedMass_nonneg k)

private lemma greedyStep_eq_of_bound {ι : Type*} [Fintype ι] [Nonempty ι] {S : ι → Type*}
    (P : ∀ i, PMF (S i)) {k : ℕ} {s v : ℝ} (hs : ∑ j ∈ Finset.range k, PMF.greedyStep P j = s)
    (hv : 0 < v) (hcap : k = 0 ∨ v ≤ PMF.greedyStep P (k - 1))
    (hfeas : s + v ≤ PMF.infoSpectrumEnvelope P v)
    (hub : (k ≠ 0 ∧ PMF.greedyStep P (k - 1) ≤ v) ∨
      ∀ u, v < u → PMF.infoSpectrumEnvelope P u ≤ s + v) :
    PMF.greedyStep P k = v := by
  refine PMF.greedyStep_eq_of_mem_of_le P ?_ fun u hu ↦ ?_
  · have hs0 : 0 ≤ s := hs ▸ Finset.sum_nonneg fun j _ ↦ PMF.greedyStep_nonneg P j
    have hv1 : v ≤ 1 := by linarith [hfeas, PMF.infoSpectrumEnvelope_le_one P v]
    rw [PMF.mem_greedyFeasibleSet, hs]
    exact ⟨hv, by rcases hcap with rfl | hc <;> [simp [hv1]; (split_ifs <;> assumption)], hfeas⟩
  · rw [PMF.mem_greedyFeasibleSet, hs] at hu
    rcases hub with ⟨hk0, hle⟩ | htail
    · exact (ite_false hk0 ▸ hu.2.1).trans hle
    · by_contra hlt; linarith [hu.2.2, htail u (not_le.mp hlt)]

private lemma greedyStep_eq_zero_of_sum_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → Type*} (P : ∀ i, PMF (S i)) {m : ℕ}
    (hsum : ∑ j ∈ Finset.range m, PMF.greedyStep P j = 1) {k : ℕ} (hk : m ≤ k) :
    PMF.greedyStep P k = 0 := by
  have hsm : PMF.greedyStep P m = 0 := by
    refine le_antisymm ?_ (PMF.greedyStep_nonneg P m)
    by_contra hpos
    obtain ⟨u, hu⟩ := (PMF.greedyStep_pos_iff_nonempty P m).mp (not_le.mp hpos)
    rw [PMF.mem_greedyFeasibleSet, hsum] at hu
    linarith [PMF.infoSpectrumEnvelope_le_one P u]
  exact le_antisymm (hsm ▸ PMF.greedyStep_antitone P hk) (PMF.greedyStep_nonneg P k)

private lemma pmfSpectrumStrict_fintype_toReal {X : Type*} [Finite X] (p : PMF X) {t : ℝ}
    (ht : 0 ≤ t) :
    (pmfSpectrumStrict p t).toReal =
      1 - (∑' x : X, if (2 : ℝ) ^ (-t) ≤ (p x).toReal then p x else 0).toReal := by
  let _ := Fintype.ofFinite X
  rw [pmfSpectrumStrict_eq_tsum_lt ht, tsum_fintype, upperTail_fintype_eq,
    show (∑ x : X, if (p x).toReal < (2 : ℝ) ^ (-t) then p x else 0) =
      ∑ x : X, ENNReal.ofReal (if (p x).toReal < (2 : ℝ) ^ (-t) then (p x).toReal else 0) from
      Finset.sum_congr rfl fun x _ ↦ by
        split_ifs <;> [exact (ENNReal.ofReal_toReal (p.apply_ne_top x)).symm;
          exact ENNReal.ofReal_zero.symm],
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by split_ifs <;> positivity,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)]
  have h1 : ∑ x : X, (p x).toReal = 1 := by
    have hc : (∑ x : X, p x) = 1 := by simpa using p.tsum_coe
    have hof : (∑ x : X, p x) = ∑ x : X, ENNReal.ofReal (p x).toReal :=
      Finset.sum_congr rfl fun x _ ↦ (ENNReal.ofReal_toReal (p.apply_ne_top x)).symm
    rw [hof, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg] at hc
    exact (ENNReal.ofReal_eq_one.mp hc)
  have hpart : ∀ x : X,
      (if (p x).toReal < (2 : ℝ) ^ (-t) then (p x).toReal else 0) +
      (if (2 : ℝ) ^ (-t) ≤ (p x).toReal then (p x).toReal else 0) = (p x).toReal := fun x ↦ by
    by_cases hx : (p x).toReal < (2 : ℝ) ^ (-t) <;>
      [simp [hx, not_le.mpr hx]; simp [hx, not_lt.mp hx]]
  linarith [Finset.sum_add_distrib (f := fun x : X ↦
      if (p x).toReal < (2 : ℝ) ^ (-t) then (p x).toReal else 0)
    (g := fun x : X ↦ if (2 : ℝ) ^ (-t) ≤ (p x).toReal then (p x).toReal else 0)
    (s := Finset.univ) ▸ Finset.sum_congr rfl fun x _ ↦ hpart x]

private lemma integrableOn_indicator_Iio_exp {a T : ℝ} :
    IntegrableOn ((Set.Iio T).indicator (fun t ↦ a * Real.exp (a * t))) (Set.Ioi (0 : ℝ)) := by
  change Integrable ((Set.Iio T).indicator (fun t ↦ a * Real.exp (a * t)))
    (volume.restrict (Set.Ioi (0 : ℝ)))
  rw [integrable_indicator_iff measurableSet_Iio]
  change Integrable (fun t : ℝ ↦ a * Real.exp (a * t))
    ((volume.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Iio T))
  rw [Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
  exact ((by fun_prop : Continuous (fun t : ℝ ↦ a * Real.exp (a * t))).integrableOn_Ioc).mono_set
    Set.Ioo_subset_Ioc_self

private lemma integral_Ioi_indicator_Iio_exp {a T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Set.Ioi (0 : ℝ), (Set.Iio T).indicator (fun t ↦ a * Real.exp (a * t)) t =
      Real.exp (a * T) - 1 := by
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, Set.Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT]
  have hd : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (a * y)) (a * Real.exp (a * t)) t :=
    fun t ↦ ((Real.hasDerivAt_exp (a * t)).comp t ((hasDerivAt_id t).const_mul a)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous (fun t : ℝ ↦ a * Real.exp (a * t))).intervalIntegrable 0 T)]
  simp

private lemma integral_sum_indicator_Iio_neg_log {n : ℕ} (c u : Fin n → ℝ)
    (hu0 : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1) (α : ℝ) :
    let F : ℝ → ℝ := fun t ↦ Real.log 2 * (1 - α) *
      (∑ i : Fin n, c i * (Set.Iio (-Real.log (u i) / Real.log 2)).indicator 1 t) *
      (2 : ℝ) ^ ((1 - α) * t)
    IntegrableOn F (Set.Ioi (0 : ℝ)) ∧
      ∫ t in Set.Ioi (0 : ℝ), F t = ∑ i : Fin n, c i * ((u i) ^ (α - 1) - 1) := by
  let a : ℝ := (1 - α) * Real.log 2
  let g : Fin n → ℝ → ℝ := fun i t ↦
    c i * (Set.Iio (-Real.log (u i) / Real.log 2)).indicator (fun s ↦ a * Real.exp (a * s)) t
  have hF_eq : ∀ t : ℝ, Real.log 2 * (1 - α) *
      (∑ i : Fin n, c i * (Set.Iio (-Real.log (u i) / Real.log 2)).indicator 1 t) *
      (2 : ℝ) ^ ((1 - α) * t) = ∑ i : Fin n, g i t := fun t ↦ by
    rw [show (2 : ℝ) ^ ((1 - α) * t) = Real.exp (a * t) by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp only [a]; ring,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ht : t ∈ Set.Iio (-Real.log (u i) / Real.log 2) <;> simp [g, ht, a]; ring
  have hsum : ∀ s : Finset (Fin n), IntegrableOn (fun t ↦ ∑ i ∈ s, g i t) (Set.Ioi (0 : ℝ)) ∧
      ∫ t in Set.Ioi (0 : ℝ), (∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in Set.Ioi (0 : ℝ), g i t :=
    fun s ↦ Finset.induction_on s ⟨by simp, by simp⟩ fun j s hj ih ↦ by
      have hgj : IntegrableOn (g j) (Set.Ioi (0 : ℝ)) :=
        integrableOn_indicator_Iio_exp.const_mul (c j)
      simp only [Finset.sum_insert hj]
      exact ⟨hgj.add ih.1, by rw [integral_add hgj ih.1, ih.2]⟩
  refine ⟨(hsum Finset.univ).1.congr_fun (fun t _ ↦ (hF_eq t).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ hF_eq t), (hsum Finset.univ).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hT : 0 ≤ -Real.log (u i) / Real.log 2 :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hu0 i).le (hu1 i))) log_two_pos.le
  have hexp : Real.exp (a * (-Real.log (u i) / Real.log 2)) = (u i) ^ (α - 1) := by
    have hlog2 : Real.log 2 ≠ 0 := log_two_pos.ne'
    rw [show a * (-Real.log (u i) / Real.log 2) = Real.log (u i) * (α - 1) by
      dsimp only [a]; field_simp; ring, ← Real.rpow_def_of_pos (hu0 i)]
  dsimp only [g]; rw [integral_const_mul, integral_Ioi_indicator_Iio_exp hT, hexp]

end Helpers

/-! ### Six-State Three-Branch Rényi Entropy Benchmark -/

section Example1

/-- Conditional probability mass functions on `Fin 6` indexed by `Fin 3` with atom vectors
`[1/2, 1/8, 1/8, 1/8, 1/8, 0]`, `[2/5, 2/5, 1/10, 1/10, 0, 0]`, and
`[7/20, 7/20, 1/4, 1/25, 1/200, 1/200]`. -/
def example1Cond : Fin 3 → PMF (Fin 6)
  | 0 => PMF.ofFintype (fun j ↦ ENNReal.ofReal (![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 0] j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by fin_cases j <;> norm_num]
      norm_num [Fin.sum_univ_six])
  | 1 => PMF.ofFintype (fun j ↦ ENNReal.ofReal (![2 / 5, 2 / 5, 1 / 10, 1 / 10, 0, 0] j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by fin_cases j <;> norm_num]
      norm_num [Fin.sum_univ_six])
  | 2 => PMF.ofFintype
      (fun j ↦ ENNReal.ofReal (![7 / 20, 7 / 20, 1 / 4, 1 / 25, 1 / 200, 1 / 200] j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by fin_cases j <;> norm_num]
      norm_num [Fin.sum_univ_six])

/-- Pointwise evaluation of `example1Cond 0`. -/
@[simp, grind =]
lemma example1Cond_zero_apply (j : Fin 6) :
    example1Cond 0 j = ENNReal.ofReal (![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 0] j) := by
  rw [example1Cond, PMF.ofFintype_apply]

/-- Pointwise evaluation of `example1Cond 1`. -/
@[simp, grind =]
lemma example1Cond_one_apply (j : Fin 6) :
    example1Cond 1 j = ENNReal.ofReal (![2 / 5, 2 / 5, 1 / 10, 1 / 10, 0, 0] j) := by
  rw [example1Cond, PMF.ofFintype_apply]

/-- Pointwise evaluation of `example1Cond 2`. -/
@[simp, grind =]
lemma example1Cond_two_apply (j : Fin 6) :
    example1Cond 2 j =
      ENNReal.ofReal (![7 / 20, 7 / 20, 1 / 4, 1 / 25, 1 / 200, 1 / 200] j) := by
  rw [example1Cond, PMF.ofFintype_apply]

/-- Joint probability mass function on `Fin 6 × Fin 3` with uniform `Fin 3` second marginal and
conditional distributions `example1Cond`. -/
def example1Joint : PMF (Fin 6 × Fin 3) :=
  PMF.ofFintype (fun xy ↦ (3 : ℝ≥0∞)⁻¹ * example1Cond xy.2 xy.1) (by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrow : ∀ y : Fin 3, ∑ x : Fin 6, (3 : ℝ≥0∞)⁻¹ * example1Cond y x = (3 : ℝ≥0∞)⁻¹ :=
      fun y ↦ by rw [← Finset.mul_sum, show ∑ x : Fin 6, example1Cond y x = 1 from by
        simpa using (example1Cond y).tsum_coe, mul_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Pointwise evaluation of `example1Joint`. -/
@[simp, grind =]
lemma example1Joint_apply (xy : Fin 6 × Fin 3) :
    example1Joint xy = (3 : ℝ≥0∞)⁻¹ * example1Cond xy.2 xy.1 := by
  rw [example1Joint, PMF.ofFintype_apply]

/-- Uniform second marginal `example1Joint.map Prod.snd y = 3⁻¹`. -/
lemma example1Joint_snd_apply (y : Fin 3) : example1Joint.map Prod.snd y = (3 : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_snd_apply, tsum_fintype]
  simp only [example1Joint_apply, ← Finset.mul_sum,
    show ∑ x : Fin 6, example1Cond y x = 1 from by simpa using (example1Cond y).tsum_coe, mul_one]

/-- Every element of `Fin 3` has nonzero second-marginal mass under `example1Joint`. -/
theorem example1Joint_snd_ne_zero (y : Fin 3) : example1Joint.map Prod.snd y ≠ 0 := by
  rw [example1Joint_snd_apply]; exact ENNReal.inv_ne_zero.mpr (by norm_num)

/-- The conditional distributions of `example1Joint` equal `example1Cond`. -/
@[simp, grind =]
theorem condPMF_example1Joint (y : Fin 3) :
    condPMF example1Joint y (example1Joint_snd_ne_zero y) = example1Cond y := by
  ext x; rw [condPMF_apply, example1Joint_apply, example1Joint_snd_apply, mul_comm, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr (by norm_num))
      (ENNReal.inv_ne_top.mpr (by norm_num)), one_mul]

/-- Explicit 6-atom realization `[7/20, 11/40, 1/8, 1/8, 3/25, 1/200]` of the majorization
greatest lower bound of `example1Cond`. -/
def example1ExplicitGLB : PMF (Fin 6) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (![7 / 20, 11 / 40, 1 / 8, 1 / 8, 3 / 25, 1 / 200] j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by fin_cases j <;> norm_num]
    norm_num [Fin.sum_univ_six])

/-- Pointwise evaluation of `example1ExplicitGLB`. -/
@[simp, grind =]
lemma example1ExplicitGLB_apply (j : Fin 6) :
    example1ExplicitGLB j =
      ENNReal.ofReal (![7 / 20, 11 / 40, 1 / 8, 1 / 8, 3 / 25, 1 / 200] j) := by
  rw [example1ExplicitGLB, PMF.ofFintype_apply]

/-- Explicit 9-atom realization `[7/20, 3/20, 1/8, 1/8, 1/10, 1/10, 1/25, 1/200, 1/200]` of the
greedy information-spectrum maximal distribution of `example1Cond`. -/
def example1ExplicitQStar : PMF (Fin 9) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal
      (![7 / 20, 3 / 20, 1 / 8, 1 / 8, 1 / 10, 1 / 10, 1 / 25, 1 / 200, 1 / 200] j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by fin_cases j <;> norm_num]
    simp [Fin.sum_univ_succ]; norm_num)

/-- Pointwise evaluation of `example1ExplicitQStar`. -/
@[simp, grind =]
lemma example1ExplicitQStar_apply (j : Fin 9) :
    example1ExplicitQStar j = ENNReal.ofReal
      (![7 / 20, 3 / 20, 1 / 8, 1 / 8, 1 / 10, 1 / 10, 1 / 25, 1 / 200, 1 / 200] j) := by
  rw [example1ExplicitQStar, PMF.ofFintype_apply]

private lemma example1Cond_sortedMass (i : Fin 3) (k : ℕ) :
    (example1Cond i).sortedMass k = if hk : k < 6 then (example1Cond i ⟨k, hk⟩).toReal else 0 :=
  sortedMass_of_antitone_fin _
    (antitone_fin_of_succ_le fun j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num) k

private lemma example1_prefix_iInf (m : ℕ) :
    (⨅ i : Fin 3, ∑ j ∈ Finset.range m, (example1Cond i).sortedMass j) =
      match m with
      | 0 => 0 | 1 => 7 / 20 | 2 => 5 / 8 | 3 => 3 / 4 | 4 => 7 / 8 | 5 => 199 / 200
      | _ + 6 => 1 := by
  rw [iInf_fin_three]
  have hs : ∀ i : Fin 3, ∀ m ≥ 6, ∑ j ∈ Finset.range m, (example1Cond i).sortedMass j = 1 :=
    fun i m hm ↦ by
      rw [← (example1Cond i).tsum_sortedMass_eq_one]
      exact (tsum_eq_sum fun j hj ↦ (example1Cond i).sortedMass_eq_zero_of_card_le
        (by simpa using le_trans hm (not_lt.mp (Finset.mem_range.not.mp hj)))).symm
  rcases m with _ | _ | _ | _ | _ | _ | m'
  · simp
  · simp [example1Cond_sortedMass]; norm_num
  · simp [Finset.sum_range_succ, example1Cond_sortedMass]; norm_num
  · simp [Finset.sum_range_succ, example1Cond_sortedMass]; norm_num
  · simp [Finset.sum_range_succ, example1Cond_sortedMass]; norm_num
  · simp [Finset.sum_range_succ, example1Cond_sortedMass]; norm_num
  · rw [hs 0 (m' + 6) (by omega), hs 1 (m' + 6) (by omega), hs 2 (m' + 6) (by omega)]; norm_num

/-- Exact closed-form evaluation of `PMF.majorizationGLB example1Cond`: its atoms and sorted masses
equal `[7/20, 11/40, 1/8, 1/8, 3/25, 1/200]` on `0..5` and vanish for `k ≥ 6`. -/
theorem example1_majorizationGLB_values :
    let R := PMF.majorizationGLB example1Cond
    (R 0).toReal = 7 / 20 ∧ (R 1).toReal = 11 / 40 ∧ (R 2).toReal = 1 / 8 ∧
      (R 3).toReal = 1 / 8 ∧ (R 4).toReal = 3 / 25 ∧ (R 5).toReal = 1 / 200 ∧
      (∀ k ≥ 6, (R k).toReal = 0) ∧ R.sortedMass = example1ExplicitGLB.sortedMass := by
  dsimp only
  have hs : ∀ k : ℕ, (PMF.majorizationGLB example1Cond).sortedMass k =
      if hk : k < 6 then (example1ExplicitGLB ⟨k, hk⟩).toReal else 0 := fun k ↦ by
    rw [PMF.majorizationGLB_sortedMass, example1_prefix_iInf (k + 1), example1_prefix_iInf k]
    rcases k with _ | _ | _ | _ | _ | _ | k' <;> simp <;> norm_num
  have hr := majorizationGLB_toReal example1Cond
  refine ⟨by rw [hr, hs 0]; norm_num, by rw [hr, hs 1]; norm_num, by rw [hr, hs 2]; norm_num,
    by rw [hr, hs 3]; norm_num, by rw [hr, hs 4]; norm_num, by rw [hr, hs 5]; norm_num,
    fun k hk ↦ by rw [hr, hs k]; split_ifs with hlt <;> [omega; rfl], ?_⟩
  ext k; rw [hs k, sortedMass_of_antitone_fin example1ExplicitGLB
    (antitone_fin_of_succ_le fun j ↦ by fin_cases j <;> simp <;> norm_num) k]

private lemma example1_infoSpectrumEnvelope (u : ℝ) :
    PMF.infoSpectrumEnvelope example1Cond u =
      if u ≤ 1 / 200 then 1 else if u ≤ 1 / 25 then 99 / 100 else if u ≤ 1 / 10 then 19 / 20
      else if u ≤ 1 / 8 then 4 / 5 else if u ≤ 7 / 20 then 1 / 2 else 0 := by
  have ht0 : (∑' s : Fin 6, if u ≤ (example1Cond 0 s).toReal then example1Cond 0 s else 0).toReal =
      if u ≤ 1 / 8 then 1 else if u ≤ 1 / 2 then 1 / 2 else 0 := by
    rw [upperTail_fintype_eq, Fin.sum_univ_six]
    simp only [example1Cond_zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num [ENNReal.toReal_ofReal]; split_ifs <;> linarith
  have ht1 : (∑' s : Fin 6, if u ≤ (example1Cond 1 s).toReal then example1Cond 1 s else 0).toReal =
      if u ≤ 1 / 10 then 1 else if u ≤ 2 / 5 then 4 / 5 else 0 := by
    rw [upperTail_fintype_eq, Fin.sum_univ_six]
    simp only [example1Cond_one_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num [ENNReal.toReal_ofReal]; split_ifs <;> linarith
  have ht2 : (∑' s : Fin 6, if u ≤ (example1Cond 2 s).toReal then example1Cond 2 s else 0).toReal =
      if u ≤ 1 / 200 then 1 else if u ≤ 1 / 25 then 99 / 100 else if u ≤ 1 / 4 then 19 / 20
      else if u ≤ 7 / 20 then 7 / 10 else 0 := by
    rw [upperTail_fintype_eq, Fin.sum_univ_six]
    simp only [example1Cond_two_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num [ENNReal.toReal_ofReal]; split_ifs <;> linarith
  rw [PMF.infoSpectrumEnvelope_def, iInf_fin_three, ht0, ht1, ht2]
  by_cases h : u ≤ 1 / 8
  · simp only [ite_true h, ite_true (show u ≤ 1 / 4 by linarith),
      ite_true (show u ≤ 7 / 20 by linarith), ite_true (show u ≤ 2 / 5 by linarith),
      ite_true (show u ≤ 1 / 2 by linarith)]
    split_ifs <;> norm_num <;> linarith
  · simp only [ite_false h, ite_false (show ¬ u ≤ 1 / 200 by linarith),
      ite_false (show ¬ u ≤ 1 / 25 by linarith), ite_false (show ¬ u ≤ 1 / 10 by linarith)]
    split_ifs <;> norm_num <;> linarith

/-- Exact closed-form evaluation of `PMF.greedyInfoMaximal example1Cond`: the greedy
information-spectrum maximal distribution has the 9 atoms
`[7/20, 3/20, 1/8, 1/8, 1/10, 1/10, 1/25, 1/200, 1/200]` on `0..8` and vanishes for `k ≥ 9`. -/
theorem example1_greedyInfoMaximal_values :
    let Q_star := PMF.greedyInfoMaximal example1Cond (fun _ ↦ Set.toFinite _)
    (Q_star 0).toReal = 7 / 20 ∧ (Q_star 1).toReal = 3 / 20 ∧ (Q_star 2).toReal = 1 / 8 ∧
      (Q_star 3).toReal = 1 / 8 ∧ (Q_star 4).toReal = 1 / 10 ∧ (Q_star 5).toReal = 1 / 10 ∧
      (Q_star 6).toReal = 1 / 25 ∧ (Q_star 7).toReal = 1 / 200 ∧ (Q_star 8).toReal = 1 / 200 ∧
      (∀ k ≥ 9, (Q_star k).toReal = 0) ∧ Q_star.sortedMass = example1ExplicitQStar.sortedMass := by
  dsimp only
  have hs0 : PMF.greedyStep example1Cond 0 = 7 / 20 :=
    greedyStep_eq_of_bound example1Cond (Finset.sum_range_zero _) (by norm_num) (Or.inl rfl)
      (by rw [example1_infoSpectrumEnvelope]; norm_num)
      (Or.inr fun u hu ↦ by rw [example1_infoSpectrumEnvelope]; split_ifs <;> linarith)
  have hs1 : PMF.greedyStep example1Cond 1 = 3 / 20 :=
    greedyStep_eq_of_bound example1Cond (by rw [Finset.sum_range_one, hs0]) (by norm_num)
      (Or.inr (by rw [hs0]; norm_num)) (by rw [example1_infoSpectrumEnvelope]; norm_num)
      (Or.inr fun u hu ↦ by rw [example1_infoSpectrumEnvelope]; split_ifs <;> linarith)
  have hsum2 : ∑ j ∈ Finset.range 2, PMF.greedyStep example1Cond j = 1 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1]; norm_num
  have hs2 : PMF.greedyStep example1Cond 2 = 1 / 8 :=
    greedyStep_eq_of_bound example1Cond hsum2 (by norm_num) (Or.inr (by rw [hs1]; norm_num))
      (by rw [example1_infoSpectrumEnvelope]; norm_num)
      (Or.inr fun u hu ↦ by rw [example1_infoSpectrumEnvelope]; split_ifs <;> linarith)
  have hsum3 : ∑ j ∈ Finset.range 3, PMF.greedyStep example1Cond j = 5 / 8 := by
    rw [Finset.sum_range_succ, hsum2, hs2]; norm_num
  have hs3 : PMF.greedyStep example1Cond 3 = 1 / 8 :=
    greedyStep_eq_of_bound example1Cond hsum3 (by norm_num) (Or.inr (by rw [hs2]))
      (by rw [example1_infoSpectrumEnvelope]; norm_num) (Or.inl ⟨by omega, by rw [hs2]⟩)
  have hsum4 : ∑ j ∈ Finset.range 4, PMF.greedyStep example1Cond j = 3 / 4 := by
    rw [Finset.sum_range_succ, hsum3, hs3]; norm_num
  have hs4 : PMF.greedyStep example1Cond 4 = 1 / 10 :=
    greedyStep_eq_of_bound example1Cond hsum4 (by norm_num) (Or.inr (by rw [hs3]; norm_num))
      (by rw [example1_infoSpectrumEnvelope]; norm_num)
      (Or.inr fun u hu ↦ by rw [example1_infoSpectrumEnvelope]; split_ifs <;> linarith)
  have hsum5 : ∑ j ∈ Finset.range 5, PMF.greedyStep example1Cond j = 17 / 20 := by
    rw [Finset.sum_range_succ, hsum4, hs4]; norm_num
  have hs5 : PMF.greedyStep example1Cond 5 = 1 / 10 :=
    greedyStep_eq_of_bound example1Cond hsum5 (by norm_num) (Or.inr (by rw [hs4]))
      (by rw [example1_infoSpectrumEnvelope]; norm_num) (Or.inl ⟨by omega, by rw [hs4]⟩)
  have hsum6 : ∑ j ∈ Finset.range 6, PMF.greedyStep example1Cond j = 19 / 20 := by
    rw [Finset.sum_range_succ, hsum5, hs5]; norm_num
  have hs6 : PMF.greedyStep example1Cond 6 = 1 / 25 :=
    greedyStep_eq_of_bound example1Cond hsum6 (by norm_num) (Or.inr (by rw [hs5]; norm_num))
      (by rw [example1_infoSpectrumEnvelope]; norm_num)
      (Or.inr fun u hu ↦ by rw [example1_infoSpectrumEnvelope]; split_ifs <;> linarith)
  have hsum7 : ∑ j ∈ Finset.range 7, PMF.greedyStep example1Cond j = 99 / 100 := by
    rw [Finset.sum_range_succ, hsum6, hs6]; norm_num
  have hs7 : PMF.greedyStep example1Cond 7 = 1 / 200 :=
    greedyStep_eq_of_bound example1Cond hsum7 (by norm_num) (Or.inr (by rw [hs6]; norm_num))
      (by rw [example1_infoSpectrumEnvelope]; norm_num)
      (Or.inr fun u hu ↦ by rw [example1_infoSpectrumEnvelope]; split_ifs <;> linarith)
  have hsum8 : ∑ j ∈ Finset.range 8, PMF.greedyStep example1Cond j = 199 / 200 := by
    rw [Finset.sum_range_succ, hsum7, hs7]; norm_num
  have hs8 : PMF.greedyStep example1Cond 8 = 1 / 200 :=
    greedyStep_eq_of_bound example1Cond hsum8 (by norm_num) (Or.inr (by rw [hs7]))
      (by rw [example1_infoSpectrumEnvelope]; norm_num) (Or.inl ⟨by omega, by rw [hs7]⟩)
  have hsum9 : ∑ j ∈ Finset.range 9, PMF.greedyStep example1Cond j = 1 := by
    rw [Finset.sum_range_succ, hsum8, hs8]; norm_num
  have hs_ge9 : ∀ k ≥ 9, PMF.greedyStep example1Cond k = 0 :=
    fun k hk ↦ greedyStep_eq_zero_of_sum_eq_one example1Cond hsum9 hk
  let hfin : ∀ i : Fin 3, (example1Cond i).support.Finite := fun _ ↦ Set.toFinite _
  have hr : ∀ k : ℕ, (PMF.greedyInfoMaximal example1Cond hfin k).toReal =
      PMF.greedyStep example1Cond k := fun k ↦ by
    rw [PMF.greedyInfoMaximal_apply]; exact ENNReal.toReal_ofReal (PMF.greedyStep_nonneg _ k)
  refine ⟨by rw [hr, hs0], by rw [hr, hs1], by rw [hr, hs2], by rw [hr, hs3], by rw [hr, hs4],
    by rw [hr, hs5], by rw [hr, hs6], by rw [hr, hs7], by rw [hr, hs8],
    fun k hk ↦ by rw [hr, hs_ge9 k hk], ?_⟩
  ext k; rw [PMF.greedyInfoMaximal_sortedMass, hr, sortedMass_of_antitone_fin example1ExplicitQStar
    (antitone_fin_of_succ_le fun j ↦ by fin_cases j <;> simp <;> norm_num) k]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  · simp [hs0]; norm_num
  · simp [hs1]; norm_num
  · simp [hs2]
  · simp [hs3]
  · simp [hs4]
  · simp [hs5]
  · simp [hs6]
  · simp [hs7]
  · simp [hs8]
  · rw [hs_ge9 (k' + 9) (by omega)]; split_ifs with hlt <;> [omega; rfl]

/-- Across all orders `α ≥ 0`, the base-2 Rényi entropy of `PMF.greedyInfoMaximal example1Cond`
lower-bounds `minEntropyFunctionalRep α example1Joint` and `minEntropyCoupling α example1Cond`. -/
theorem example1_greedyInfoMaximal_le_minEntropyFunctionalRep {α : ℝ} (hα : 0 ≤ α) :
    pmfRenyiEntropyBits (ENNReal.ofReal α)
        (PMF.greedyInfoMaximal example1Cond (fun _ ↦ Set.toFinite _)) ≤
      minEntropyFunctionalRep α example1Joint ∧
    minEntropyFunctionalRep α example1Joint = minEntropyCoupling α example1Cond := by
  refine ⟨?_, ?_⟩
  · rw [le_minEntropyFunctionalRep_iff]; intro Z pZ g hrep
    refine pmfRenyiEntropyBits_greedyInfoMaximal_le example1Cond (fun _ ↦ Set.toFinite _) pZ
      (fun y ↦ ?_) (ENNReal.ofReal α)
    rw [PMF.infoSpectrumLe_iff]; intro t ht
    simpa [condPMF_example1Joint] using
      spectrumConverse_strict_at hrep (example1Joint_snd_ne_zero y) ht
  · simpa [funext condPMF_example1Joint] using
      minEntropyFunctionalRep_eq_minEntropyCoupling_of_support α hα example1Joint
        example1Joint_snd_ne_zero

private lemma supSpectrumReal_example1Joint_decomp {t : ℝ} (ht : 0 ≤ t) :
    supSpectrumReal example1Joint t =
      ∑ i : Fin 5, (![1 / 2, 3 / 10, 3 / 20, 1 / 25, 1 / 100] i) *
        (Set.Iio (-Real.log (![7 / 20, 1 / 8, 1 / 10, 1 / 25, 1 / 200] i) / Real.log 2)).indicator
          1 t := by
  have hsup : supSpectrumReal example1Joint t =
      1 - PMF.infoSpectrumEnvelope example1Cond ((2 : ℝ) ^ (-t)) := by
    rw [supSpectrumReal_def, supSpectrumStrict_def, PMF.infoSpectrumEnvelope_def, iInf_fin_three]
    have hsup_eq : (⨆ y : {y : Fin 3 // example1Joint.map Prod.snd y ≠ 0},
          pmfSpectrumStrict (condPMF example1Joint y.1 y.2) t) =
        max (pmfSpectrumStrict (example1Cond 0) t)
          (max (pmfSpectrumStrict (example1Cond 1) t) (pmfSpectrumStrict (example1Cond 2) t)) := by
      refine le_antisymm (iSup_le fun ⟨y, hy⟩ ↦ ?_) (max_le
        (le_iSup_of_le ⟨0, example1Joint_snd_ne_zero 0⟩ (by simp))
        (max_le (le_iSup_of_le ⟨1, example1Joint_snd_ne_zero 1⟩ (by simp))
          (le_iSup_of_le ⟨2, example1Joint_snd_ne_zero 2⟩ (by simp))))
      rw [show condPMF example1Joint y hy = example1Cond y from condPMF_example1Joint y]
      fin_cases y <;> [exact le_max_left _ _; exact (le_max_left _ _).trans (le_max_right _ _);
        exact (le_max_right _ _).trans (le_max_right _ _)]
    have hne : ∀ i : Fin 3, pmfSpectrumStrict (example1Cond i) t ≠ ∞ := fun i ↦
      ((pmfSpectrumStrict_le_one (example1Cond i) t).trans_lt ENNReal.one_lt_top).ne
    have hm : ∀ a b : ℝ≥0∞, a ≠ ∞ → b ≠ ∞ → (max a b).toReal = max a.toReal b.toReal :=
      fun a b ha hb ↦ by
        rcases le_total a b with hab | hba <;>
          [rw [max_eq_right hab, max_eq_right (ENNReal.toReal_mono hb hab)];
           rw [max_eq_left hba, max_eq_left (ENNReal.toReal_mono ha hba)]]
    rw [hsup_eq, hm _ _ (hne 0) (max_lt (hne 1).lt_top (hne 2).lt_top).ne, hm _ _ (hne 1) (hne 2),
      pmfSpectrumStrict_fintype_toReal _ ht, pmfSpectrumStrict_fintype_toReal _ ht,
      pmfSpectrumStrict_fintype_toReal _ ht, max_one_sub, max_one_sub]
  have hrpow : ∀ {u : ℝ}, 0 < u → (t < -Real.log u / Real.log 2 ↔ ¬ (2 : ℝ) ^ (-t) ≤ u) := by
    intro u hu; rw [← not_le]; refine not_congr ?_
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.log_le_log_iff (Real.exp_pos _) hu, Real.log_exp]
    exact ⟨fun h ↦ by have := (div_le_iff₀ log_two_pos).mp h; linarith,
      fun h ↦ by rw [div_le_iff₀ log_two_pos]; linarith⟩
  rw [hsup, example1_infoSpectrumEnvelope, Fin.sum_univ_five]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Set.indicator_apply, Set.mem_Iio, Pi.one_apply,
    hrpow (by norm_num : (0 : ℝ) < 7 / 20), hrpow (by norm_num : (0 : ℝ) < 1 / 8),
    hrpow (by norm_num : (0 : ℝ) < 1 / 10), hrpow (by norm_num : (0 : ℝ) < 1 / 25),
    hrpow (by norm_num : (0 : ℝ) < 1 / 200)]
  split_ifs <;> linarith

/-- Exact closed-form evaluation of the direct information-spectrum lower bound
`spectrumLowerBound α example1Joint` for every order `α ≠ 1`:
`K_α = (1 - α)⁻¹ log_2 ((1/2)(7/20)^{α-1} + (3/10)(1/8)^{α-1} + (3/20)(1/10)^{α-1} +
(1/25)(1/25)^{α-1} + (1/100)(1/200)^{α-1})`. -/
theorem example1_spectrumLowerBound_ne_one {α : ℝ} (h1 : α ≠ 1) :
    spectrumLowerBound α example1Joint =
      ENNReal.ofReal ((1 - α)⁻¹ * (Real.log
        ((1 / 2) * (7 / 20 : ℝ) ^ (α - 1) + (3 / 10) * (1 / 8 : ℝ) ^ (α - 1) +
          (3 / 20) * (1 / 10 : ℝ) ^ (α - 1) + (1 / 25) * (1 / 25 : ℝ) ^ (α - 1) +
          (1 / 100) * (1 / 200 : ℝ) ^ (α - 1)) / Real.log 2)) := by
  let c : Fin 5 → ℝ := ![1 / 2, 3 / 10, 3 / 20, 1 / 25, 1 / 100]
  let u : Fin 5 → ℝ := ![7 / 20, 1 / 8, 1 / 10, 1 / 25, 1 / 200]
  obtain ⟨hF_int, hF_val⟩ := integral_sum_indicator_Iio_neg_log c u
    (fun i ↦ by fin_cases i <;> norm_num [u]) (fun i ↦ by fin_cases i <;> norm_num [u]) α
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ), spectrumIntegrandJ α example1Joint t =
      Real.log 2 * (1 - α) *
        (∑ i : Fin 5, c i * (Set.Iio (-Real.log (u i) / Real.log 2)).indicator 1 t) *
        (2 : ℝ) ^ ((1 - α) * t) := fun t ht ↦ by
    rw [spectrumIntegrandJ_def, supSpectrumReal_example1Joint_decomp (Set.mem_Ioi.mp ht).le]
  have hintJ := hF_int.congr_fun (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioi
  have hint_eq : 1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α example1Joint t =
      (1 / 2) * (7 / 20 : ℝ) ^ (α - 1) + (3 / 10) * (1 / 8 : ℝ) ^ (α - 1) +
        (3 / 20) * (1 / 10 : ℝ) ^ (α - 1) + (1 / 25) * (1 / 25 : ℝ) ^ (α - 1) +
        (1 / 100) * (1 / 200 : ℝ) ^ (α - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hF_val, Fin.sum_univ_five]
    simp only [c, u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [spectrumLowerBound_ne_one_eq_ofReal h1 example1Joint hintJ (by rw [hint_eq]; positivity),
    hint_eq]

/-- Low-order regime at `α = 0`: the Cicalese–Vaccaro majorization GLB has Hartley entropy
`log_2 6`, the direct spectrum lower bound equals `log_2 (583 / 70)`, and the greedy
information-spectrum maximal distribution has Hartley entropy `log_2 9`, demonstrating strict
support-size enlargement `H_0(R) < K_0 < H_0(Q^\ast)`. -/
theorem example1_low_alpha_comparison :
    let R := PMF.majorizationGLB example1Cond
    let Q_star := PMF.greedyInfoMaximal example1Cond (fun _ ↦ Set.toFinite _)
    pmfRenyiEntropyBits 0 R = ENNReal.ofReal (Real.log 6 / Real.log 2) ∧
      spectrumLowerBound 0 example1Joint = ENNReal.ofReal (Real.log (583 / 70) / Real.log 2) ∧
      pmfRenyiEntropyBits 0 Q_star = ENNReal.ofReal (Real.log 9 / Real.log 2) ∧
      pmfRenyiEntropyBits 0 R < spectrumLowerBound 0 example1Joint ∧
      spectrumLowerBound 0 example1Joint < pmfRenyiEntropyBits 0 Q_star := by
  dsimp only
  have hR : pmfRenyiEntropyBits 0 (PMF.majorizationGLB example1Cond) =
      ENNReal.ofReal (Real.log 6 / Real.log 2) := by
    rw [(majorizedBy_and_renyi_eq_of_sortedMass_eq _ _
      example1_majorizationGLB_values.2.2.2.2.2.2.2).2.2 0]
    simpa using pmfRenyiEntropyBits_zero_of_pos_fin (by omega) example1ExplicitGLB
      (fun j ↦ by fin_cases j <;> simp <;> norm_num)
  have hQ : pmfRenyiEntropyBits 0 (PMF.greedyInfoMaximal example1Cond (fun _ ↦ Set.toFinite _)) =
      ENNReal.ofReal (Real.log 9 / Real.log 2) := by
    rw [(majorizedBy_and_renyi_eq_of_sortedMass_eq _ _
      example1_greedyInfoMaximal_values.2.2.2.2.2.2.2.2.2.2).2.2 0]
    simpa using pmfRenyiEntropyBits_zero_of_pos_fin (by omega) example1ExplicitQStar
      (fun j ↦ by fin_cases j <;> simp <;> norm_num)
  have hK : spectrumLowerBound 0 example1Joint =
      ENNReal.ofReal (Real.log (583 / 70) / Real.log 2) := by
    rw [example1_spectrumLowerBound_ne_one (by norm_num)]; congr 1; norm_num
  refine ⟨hR, hK, hQ, ?_, ?_⟩
  · rw [hR, hK, ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.log_pos (by norm_num)) log_two_pos)]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) log_two_pos
  · rw [hK, hQ, ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.log_pos (by norm_num)) log_two_pos)]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) log_two_pos

/-- High-order crossover regime at `α = 4`: the Cicalese–Vaccaro majorization GLB strictly
outperforms the direct information-spectrum lower bound `K_4`, while the greedy
information-spectrum maximal distribution `Q^\ast` strictly outperforms both:
`K_4 < H_4(R) < H_4(Q^\ast)`. -/
theorem example1_high_alpha_crossover :
    let R := PMF.majorizationGLB example1Cond
    let Q_star := PMF.greedyInfoMaximal example1Cond (fun _ ↦ Set.toFinite _)
    spectrumLowerBound 4 example1Joint =
        ENNReal.ofReal (-Real.log (17740799 / 800000000) / (3 * Real.log 2)) ∧
      pmfRenyiEntropyBits 4 R =
        ENNReal.ofReal (-Real.log (8568413 / 400000000) / (3 * Real.log 2)) ∧
      pmfRenyiEntropyBits 4 Q_star =
        ENNReal.ofReal (-Real.log (6481337 / 400000000) / (3 * Real.log 2)) ∧
      spectrumLowerBound 4 example1Joint < pmfRenyiEntropyBits 4 R ∧
      pmfRenyiEntropyBits 4 R < pmfRenyiEntropyBits 4 Q_star := by
  dsimp only
  have hK4 : spectrumLowerBound 4 example1Joint =
      ENNReal.ofReal (-Real.log (17740799 / 800000000) / (3 * Real.log 2)) := by
    rw [example1_spectrumLowerBound_ne_one (by norm_num)]; congr 1; norm_num; ring
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have hR4 : pmfRenyiEntropyBits 4 (PMF.majorizationGLB example1Cond) =
      ENNReal.ofReal (-Real.log (8568413 / 400000000) / (3 * Real.log 2)) := by
    rw [(majorizedBy_and_renyi_eq_of_sortedMass_eq _ _
      example1_majorizationGLB_values.2.2.2.2.2.2.2).2.2 4,
      pmfRenyiEntropyBits_fintype (by norm_num) (by norm_num) (by norm_num), h4,
      show ∑ x : Fin 6, (example1ExplicitGLB x).toReal ^ (4 : ℝ) = 8568413 / 400000000 by
        simp [Fin.sum_univ_six]; norm_num]; congr 1; ring
  have hQ4 : pmfRenyiEntropyBits 4 (PMF.greedyInfoMaximal example1Cond (fun _ ↦ Set.toFinite _)) =
      ENNReal.ofReal (-Real.log (6481337 / 400000000) / (3 * Real.log 2)) := by
    rw [(majorizedBy_and_renyi_eq_of_sortedMass_eq _ _
      example1_greedyInfoMaximal_values.2.2.2.2.2.2.2.2.2.2).2.2 4,
      pmfRenyiEntropyBits_fintype (by norm_num) (by norm_num) (by norm_num), h4,
      show ∑ x : Fin 9, (example1ExplicitQStar x).toReal ^ (4 : ℝ) = 6481337 / 400000000 by
        simp [Fin.sum_univ_succ]; norm_num]; congr 1; ring
  have hpR : 0 < -Real.log (8568413 / 400000000) / (3 * Real.log 2) :=
    div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) (by positivity)
  have hpQ : 0 < -Real.log (6481337 / 400000000) / (3 * Real.log 2) :=
    div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) (by positivity)
  refine ⟨hK4, hR4, hQ4, ?_, ?_⟩
  · rw [hK4, hR4, ENNReal.ofReal_lt_ofReal_iff hpR]
    exact div_lt_div_of_pos_right
      (neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))) (by positivity)
  · rw [hR4, hQ4, ENNReal.ofReal_lt_ofReal_iff hpQ]
    exact div_lt_div_of_pos_right
      (neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))) (by positivity)

end Example1

/-! ### Parametric Binary Family and Exact Functional-Representation Optimality -/

section Example2

/-- Parametric binary conditional distributions indexed by `Bool` for `p ∈ [0, 1/2]`:
`false ↦ [9/10, 1/10]` (`true ↦ 9/10`, `false ↦ 1/10`) and
`true ↦ [1 - p, p]` (`true ↦ 1 - p`, `false ↦ p`). -/
def example2Cond (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) : Bool → PMF Bool
  | false => PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then 9 / 10 else 1 / 10)) (by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  | true => PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then 1 - p else p)) (by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by linarith) hp0]; norm_num)

/-- Pointwise evaluation of `example2Cond p hp0 hp1 false`. -/
@[simp, grind =]
lemma example2Cond_false_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (b : Bool) :
    example2Cond p hp0 hp1 false b = ENNReal.ofReal (if b then 9 / 10 else 1 / 10) := by
  rw [example2Cond, PMF.ofFintype_apply]

/-- Pointwise evaluation of `example2Cond p hp0 hp1 true`. -/
@[simp, grind =]
lemma example2Cond_true_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (b : Bool) :
    example2Cond p hp0 hp1 true b = ENNReal.ofReal (if b then 1 - p else p) := by
  rw [example2Cond, PMF.ofFintype_apply]

/-- Parametric joint distribution on `Bool × Bool` with uniform `Bool` second marginal and
conditional distributions `example2Cond p hp0 hp1`. -/
def example2Joint (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun xy ↦ (2 : ℝ≥0∞)⁻¹ * example2Cond p hp0 hp1 xy.2 xy.1) (by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrow : ∀ y : Bool,
        ∑ x : Bool, (2 : ℝ≥0∞)⁻¹ * example2Cond p hp0 hp1 y x = (2 : ℝ≥0∞)⁻¹ := fun y ↦ by
      rw [← Finset.mul_sum, show ∑ x : Bool, example2Cond p hp0 hp1 y x = 1 from by
        simpa using (example2Cond p hp0 hp1 y).tsum_coe, mul_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Pointwise evaluation of `example2Joint p hp0 hp1`. -/
@[simp, grind =]
lemma example2Joint_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (xy : Bool × Bool) :
    example2Joint p hp0 hp1 xy = (2 : ℝ≥0∞)⁻¹ * example2Cond p hp0 hp1 xy.2 xy.1 := by
  rw [example2Joint, PMF.ofFintype_apply]

/-- Uniform second marginal `(example2Joint p hp0 hp1).map Prod.snd y = 2⁻¹`. -/
lemma example2Joint_snd_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (y : Bool) :
    (example2Joint p hp0 hp1).map Prod.snd y = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_snd_apply, tsum_fintype]
  simp only [example2Joint_apply, ← Finset.mul_sum,
    show ∑ x : Bool, example2Cond p hp0 hp1 y x = 1 from by
      simpa using (example2Cond p hp0 hp1 y).tsum_coe, mul_one]

/-- Both `Bool` outcomes have nonzero second-marginal mass under `example2Joint p hp0 hp1`. -/
theorem example2Joint_snd_ne_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (y : Bool) :
    (example2Joint p hp0 hp1).map Prod.snd y ≠ 0 := by
  rw [example2Joint_snd_apply]; exact ENNReal.inv_ne_zero.mpr (by norm_num)

/-- The conditional distributions of `example2Joint p hp0 hp1` equal `example2Cond p hp0 hp1`. -/
@[simp, grind =]
theorem condPMF_example2Joint (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (y : Bool) :
    condPMF (example2Joint p hp0 hp1) y (example2Joint_snd_ne_zero p hp0 hp1 y) =
      example2Cond p hp0 hp1 y := by
  ext x; rw [condPMF_apply, example2Joint_apply, example2Joint_snd_apply, mul_comm, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr (by norm_num))
      (ENNReal.inv_ne_top.mpr (by norm_num)), one_mul]

private lemma sortedMass_bool_of_le (q : PMF Bool) (hq : (q false).toReal ≤ (q true).toReal)
    (k : ℕ) :
    q.sortedMass k = match k with | 0 => (q true).toReal | 1 => (q false).toReal | _ + 2 => 0 := by
  let e : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ if b then 0 else 1, invFun := fun i ↦ if i = 0 then true else false
      left_inv := fun b ↦ by cases b <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hmap : ∀ i : Fin 2, q.map e i = q (e.symm i) := fun i ↦ by
    rw [PMF.map_apply]
    refine (tsum_eq_single (e.symm i) fun b hb ↦ ?_).trans (by simp)
    simp [show i ≠ e b from fun h ↦ hb (by rw [h, e.symm_apply_apply])]
  rw [← PMF.sortedMass_map_equiv e q k, sortedMass_of_antitone_fin (q.map e)
    (antitone_fin_of_succ_le fun i ↦ by fin_cases i; simpa [hmap, e] using hq) k]
  rcases k with _ | _ | k'
  · simp only [Nat.zero_lt_succ, ↓reduceDIte, hmap]; rfl
  · simp only [show (1 : ℕ) < 2 by omega, ↓reduceDIte, hmap]; rfl
  · split_ifs with hlt <;> [omega; rfl]

private lemma example2_majorizationGLB_sortedMass_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (k : ℕ) :
    (PMF.majorizationGLB (example2Cond p hp0 hp1)).sortedMass k =
      match k with
      | 0 => min (9 / 10) (1 - p) | 1 => 1 - min (9 / 10) (1 - p) | _ + 2 => 0 := by
  have hf : ∀ j, (example2Cond p hp0 hp1 false).sortedMass j =
      match j with | 0 => 9 / 10 | 1 => 1 / 10 | _ + 2 => 0 := fun j ↦ by
    rw [sortedMass_bool_of_le _ (by simp; norm_num)]
    rcases j with _ | _ | j' <;> [(simp; norm_num); simp; rfl]
  have ht : ∀ j, (example2Cond p hp0 hp1 true).sortedMass j =
      match j with | 0 => 1 - p | 1 => p | _ + 2 => 0 := fun j ↦ by
    have h1 : (example2Cond p hp0 hp1 true true).toReal = 1 - p := by
      rw [example2Cond_true_apply]; simp only [↓reduceIte]
      exact ENNReal.toReal_ofReal (by linarith)
    have h0 : (example2Cond p hp0 hp1 true false).toReal = p := by
      rw [example2Cond_true_apply]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ENNReal.toReal_ofReal hp0
    rw [sortedMass_bool_of_le _ (by linarith)]
    rcases j with _ | _ | j' <;> [exact h1; exact h0; rfl]
  have hpref : ∀ m : ℕ,
      (⨅ y : Bool, ∑ j ∈ Finset.range m, (example2Cond p hp0 hp1 y).sortedMass j) =
        match m with | 0 => 0 | 1 => min (9 / 10) (1 - p) | _ + 2 => 1 := fun m ↦ by
    rw [iInf_bool]
    have hsum : ∀ y : Bool, ∀ m ≥ 2,
        ∑ j ∈ Finset.range m, (example2Cond p hp0 hp1 y).sortedMass j = 1 := fun y m hm ↦ by
      rw [← (example2Cond p hp0 hp1 y).tsum_sortedMass_eq_one]
      exact (tsum_eq_sum fun j hj ↦ (example2Cond p hp0 hp1 y).sortedMass_eq_zero_of_card_le
        (by simpa using le_trans hm (not_lt.mp (Finset.mem_range.not.mp hj)))).symm
    rcases m with _ | _ | m'
    · simp
    · simp [hf, ht]
    · rw [hsum false (m' + 2) (by omega), hsum true (m' + 2) (by omega), min_self]
  rw [PMF.majorizationGLB_sortedMass, hpref (k + 1), hpref k]
  rcases k with _ | _ | k' <;> simp

/-- For `p ≤ 1/10`, the majorization GLB of `example2Cond p hp0 hp1` has atoms `(9/10, 1/10)` on
`0, 1`, vanishes for `k ≥ 2`, and shares the exact sorted-mass profile of the `false` branch. -/
theorem example2_majorizationGLB_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hp : p ≤ 1 / 10) :
    let R := PMF.majorizationGLB (example2Cond p hp0 hp1)
    (R 0).toReal = 9 / 10 ∧ (R 1).toReal = 1 / 10 ∧ (∀ k ≥ 2, (R k).toReal = 0) ∧
      R.sortedMass = (example2Cond p hp0 hp1 false).sortedMass := by
  dsimp only
  have hf : ∀ k, (example2Cond p hp0 hp1 false).sortedMass k =
      match k with | 0 => 9 / 10 | 1 => 1 / 10 | _ + 2 => 0 := fun k ↦ by
    rw [sortedMass_bool_of_le _ (by simp; norm_num)]
    rcases k with _ | _ | k' <;> [(simp; norm_num); simp; rfl]
  have hs : (PMF.majorizationGLB (example2Cond p hp0 hp1)).sortedMass =
      (example2Cond p hp0 hp1 false).sortedMass := by
    ext k; rw [example2_majorizationGLB_sortedMass_eq, hf]
    rcases k with _ | _ | k' <;>
      simp [min_eq_left (show (9 / 10 : ℝ) ≤ 1 - p by linarith)]; norm_num
  have hr := majorizationGLB_toReal (example2Cond p hp0 hp1)
  refine ⟨by rw [hr, hs, hf], by rw [hr, hs, hf], fun k hk ↦ ?_, hs⟩
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  rw [hr, hs, show 2 + m = m + 2 by omega, hf]

/-- For `1/10 < p`, the majorization GLB of `example2Cond p hp0 hp1` has atoms `(1 - p, p)` on
`0, 1`, vanishes for `k ≥ 2`, and shares the exact sorted-mass profile of the `true` branch. -/
theorem example2_majorizationGLB_gt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hp : 1 / 10 < p) :
    let R := PMF.majorizationGLB (example2Cond p hp0 hp1)
    (R 0).toReal = 1 - p ∧ (R 1).toReal = p ∧ (∀ k ≥ 2, (R k).toReal = 0) ∧
      R.sortedMass = (example2Cond p hp0 hp1 true).sortedMass := by
  dsimp only
  have ht : ∀ k, (example2Cond p hp0 hp1 true).sortedMass k =
      match k with | 0 => 1 - p | 1 => p | _ + 2 => 0 := fun k ↦ by
    have h1 : (example2Cond p hp0 hp1 true true).toReal = 1 - p := by
      rw [example2Cond_true_apply]; simp only [↓reduceIte]
      exact ENNReal.toReal_ofReal (by linarith)
    have h0 : (example2Cond p hp0 hp1 true false).toReal = p := by
      rw [example2Cond_true_apply]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ENNReal.toReal_ofReal hp0
    rw [sortedMass_bool_of_le _ (by linarith)]
    rcases k with _ | _ | k' <;> [exact h1; exact h0; rfl]
  have hs : (PMF.majorizationGLB (example2Cond p hp0 hp1)).sortedMass =
      (example2Cond p hp0 hp1 true).sortedMass := by
    ext k; rw [example2_majorizationGLB_sortedMass_eq, ht]
    rcases k with _ | _ | k' <;> simp [min_eq_right (show 1 - p ≤ (9 / 10 : ℝ) by linarith)]
  have hr := majorizationGLB_toReal (example2Cond p hp0 hp1)
  refine ⟨by rw [hr, hs, ht], by rw [hr, hs, ht], fun k hk ↦ ?_, hs⟩
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  rw [hr, hs, show 2 + m = m + 2 by omega, ht]

/-- Across all Rényi orders `α ∈ [0, ∞]` and `p ∈ [0, 1/2]`, the Cicalese–Vaccaro majorization GLB
entropy equals the maximum of the two conditional Rényi entropies. -/
theorem example2_pmfRenyiEntropyBits_majorizationGLB_eq_max (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (α : ℝ≥0∞) :
    pmfRenyiEntropyBits α (PMF.majorizationGLB (example2Cond p hp0 hp1)) =
      max (pmfRenyiEntropyBits α (example2Cond p hp0 hp1 false))
        (pmfRenyiEntropyBits α (example2Cond p hp0 hp1 true)) := by
  refine le_antisymm ?_ (max_le
    (pmfRenyiEntropyBits_le_of_majorizedBy
      (PMF.majorizationGLB_majorizedBy (example2Cond p hp0 hp1) false) α)
    (pmfRenyiEntropyBits_le_of_majorizedBy
      (PMF.majorizationGLB_majorizedBy (example2Cond p hp0 hp1) true) α))
  by_cases hp : p ≤ 1 / 10
  · rw [(majorizedBy_and_renyi_eq_of_sortedMass_eq _ _
      (example2_majorizationGLB_le p hp0 hp1 hp).2.2.2).2.2 α]; exact le_max_left _ _
  · rw [(majorizedBy_and_renyi_eq_of_sortedMass_eq _ _
      (example2_majorizationGLB_gt p hp0 hp1 (not_le.mp hp)).2.2.2).2.2 α]; exact le_max_right _ _

/-- Explicit 3-atom distribution on `Fin 3` matching the closed-form greedy information-spectrum
maximal distribution: `[9/10, 1/10 - p, p]` for `p ≤ 1/10` and `[1 - p, p - 1/10, 1/10]` for
`1/10 < p`. -/
def example2ExplicitQStar (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) : PMF (Fin 3) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal
      (if p ≤ 1 / 10 then ![9 / 10, 1 / 10 - p, p] j else ![1 - p, p - 1 / 10, 1 / 10] j)) (by
    rw [Fin.sum_univ_three]
    by_cases hp : p ≤ 1 / 10
    · simp only [ite_true hp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← ENNReal.ofReal_add (by norm_num) (by linarith), ← ENNReal.ofReal_add (by linarith) hp0,
        show (9 / 10 : ℝ) + (1 / 10 - p) + p = 1 by ring, ENNReal.ofReal_one]
    · simp only [ite_false hp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by norm_num),
        show 1 - p + (p - 1 / 10) + 1 / 10 = 1 by ring, ENNReal.ofReal_one])

/-- Pointwise evaluation of `example2ExplicitQStar p hp0 hp1`. -/
@[simp, grind =]
lemma example2ExplicitQStar_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (j : Fin 3) :
    example2ExplicitQStar p hp0 hp1 j = ENNReal.ofReal
      (if p ≤ 1 / 10 then ![9 / 10, 1 / 10 - p, p] j else ![1 - p, p - 1 / 10, 1 / 10] j) := by
  rw [example2ExplicitQStar, PMF.ofFintype_apply]

/-- Pointwise evaluation of `example2ExplicitQStar p hp0 hp1` when `p ≤ 1 / 10`. -/
lemma example2ExplicitQStar_apply_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hp : p ≤ 1 / 10)
    (j : Fin 3) :
    example2ExplicitQStar p hp0 hp1 j = ENNReal.ofReal (![9 / 10, 1 / 10 - p, p] j) := by
  rw [example2ExplicitQStar_apply, ite_true hp]

/-- Pointwise evaluation of `example2ExplicitQStar p hp0 hp1` when `1 / 10 < p`. -/
lemma example2ExplicitQStar_apply_gt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hp : 1 / 10 < p)
    (j : Fin 3) :
    example2ExplicitQStar p hp0 hp1 j = ENNReal.ofReal (![1 - p, p - 1 / 10, 1 / 10] j) := by
  rw [example2ExplicitQStar_apply, ite_false (not_le.mpr hp)]

private lemma sortedMass_fin_three_of_top (q : PMF (Fin 3))
    (hb : (q 1).toReal ≤ (q 0).toReal) (hc : (q 2).toReal ≤ (q 0).toReal) (k : ℕ) :
    q.sortedMass k =
      match k with
      | 0 => (q 0).toReal | 1 => max (q 1).toReal (q 2).toReal
      | 2 => min (q 1).toReal (q 2).toReal | _ + 3 => 0 := by
  rcases le_total (q 2).toReal (q 1).toReal with hcb | hbc
  · rw [sortedMass_of_antitone_fin q
      (antitone_fin_of_succ_le fun i ↦ by fin_cases i <;> assumption) k]
    rcases k with _ | _ | _ | k'
    · simp
    · simp [max_eq_left hcb]
    · simp [min_eq_right hcb]
    · split_ifs with hlt <;> [omega; rfl]
  · let σ : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
    have h0 : σ 0 = 0 := by decide
    have h1 : σ 1 = 2 := by decide
    have h2 : σ 2 = 1 := by decide
    have hmap : ∀ i : Fin 3, q.map σ i = q (σ i) := fun i ↦ by
      rw [PMF.map_apply]
      have hself : σ (σ i) = i := Equiv.swap_apply_self 1 2 i
      refine (tsum_eq_single (σ i) fun j hj ↦ ?_).trans (by simp [hself])
      simp [show i ≠ σ j from fun h ↦ hj (by rw [h, Equiv.swap_apply_self])]
    rw [← PMF.sortedMass_map_equiv σ q k, sortedMass_of_antitone_fin (q.map σ)
      (antitone_fin_of_succ_le fun i ↦ by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero,
          Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two, hmap, h0, h1, h2] <;>
          assumption) k]
    rcases k with _ | _ | _ | k'
    · simp [hmap, h0]
    · simp [hmap, h1, max_eq_right hbc]
    · simp [hmap, h2, min_eq_left hbc]
    · split_ifs with hlt <;> [omega; rfl]

private lemma example2_infoSpectrumEnvelope (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (u : ℝ) :
    PMF.infoSpectrumEnvelope (example2Cond p hp0 hp1) u =
      min (if u ≤ 1 / 10 then 1 else if u ≤ 9 / 10 then 9 / 10 else 0)
        (if u ≤ p then 1 else if u ≤ 1 - p then 1 - p else 0) := by
  rw [PMF.infoSpectrumEnvelope_def, iInf_bool]
  congr 1
  · rw [upperTail_fintype_eq, Fintype.sum_bool]
    simp only [example2Cond_false_apply, ↓reduceIte, Bool.false_eq_true]
    norm_num [ENNReal.toReal_ofReal]; split_ifs <;> linarith
  · rw [upperTail_fintype_eq, Fintype.sum_bool]
    simp only [example2Cond_true_apply, ↓reduceIte, Bool.false_eq_true,
      ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith), ENNReal.toReal_ofReal hp0]
    split_ifs <;> linarith

/-- For `p ≤ 1/10`, `PMF.greedyInfoMaximal (example2Cond p hp0 hp1)` has sorted atoms
`9/10`, `max (1/10 - p) p`, `min (1/10 - p) p`, and `0` for `k ≥ 3`. -/
theorem example2_greedyInfoMaximal_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hp : p ≤ 1 / 10) :
    let Q_star := PMF.greedyInfoMaximal (example2Cond p hp0 hp1) (fun _ ↦ Set.toFinite _)
    (Q_star 0).toReal = 9 / 10 ∧ (Q_star 1).toReal = max (1 / 10 - p) p ∧
      (Q_star 2).toReal = min (1 / 10 - p) p ∧ ∀ k ≥ 3, (Q_star k).toReal = 0 := by
  dsimp only; let C := example2Cond p hp0 hp1
  have hs0 : PMF.greedyStep C 0 = 9 / 10 :=
    greedyStep_eq_of_bound C (Finset.sum_range_zero _) (by norm_num) (Or.inl rfl)
      (by rw [example2_infoSpectrumEnvelope]; refine le_min ?_ ?_ <;> split_ifs <;> linarith)
      (Or.inr fun u hu ↦ by
        rw [example2_infoSpectrumEnvelope]; refine (min_le_left _ _).trans ?_
        split_ifs <;> linarith)
  have hs12 : PMF.greedyStep C 1 = max (1 / 10 - p) p ∧
      PMF.greedyStep C 2 = min (1 / 10 - p) p ∧ ∀ k ≥ 3, PMF.greedyStep C k = 0 := by
    rcases le_or_gt p (1 / 20) with hp20 | hp20
    · have hs1 : PMF.greedyStep C 1 = 1 / 10 - p :=
        greedyStep_eq_of_bound C (by rw [Finset.sum_range_one, hs0]) (by linarith)
          (Or.inr (by rw [hs0]; linarith))
          (by rw [example2_infoSpectrumEnvelope]; refine le_min ?_ ?_ <;> split_ifs <;> linarith)
          (Or.inr fun u hu ↦ by
            rw [example2_infoSpectrumEnvelope]; refine (min_le_right _ _).trans ?_
            split_ifs <;> linarith)
      have hsum2 : ∑ j ∈ Finset.range 2, PMF.greedyStep C j = 1 - p := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1]; ring
      have hs2 : PMF.greedyStep C 2 = p := by
        rcases hp0.eq_or_lt with rfl | hp_pos
        · exact greedyStep_eq_zero_of_sum_eq_one C (by simpa using hsum2) le_rfl
        · exact greedyStep_eq_of_bound C hsum2 hp_pos (Or.inr (by rw [hs1]; linarith))
            (by rw [example2_infoSpectrumEnvelope]; refine le_min ?_ ?_ <;> split_ifs <;> linarith)
            (Or.inr fun u _ ↦ (PMF.infoSpectrumEnvelope_le_one C u).trans_eq (by ring))
      have hsum3 : ∑ j ∈ Finset.range 3, PMF.greedyStep C j = 1 := by
        rw [Finset.sum_range_succ, hsum2, hs2]; ring
      exact ⟨by rw [hs1, max_eq_left (by linarith)], by rw [hs2, min_eq_right (by linarith)],
        fun k hk ↦ greedyStep_eq_zero_of_sum_eq_one C hsum3 hk⟩
    · have hs1 : PMF.greedyStep C 1 = p :=
        greedyStep_eq_of_bound C (by rw [Finset.sum_range_one, hs0]) (by linarith)
          (Or.inr (by rw [hs0]; linarith))
          (by rw [example2_infoSpectrumEnvelope]; refine le_min ?_ ?_ <;> split_ifs <;> linarith)
          (Or.inr fun u hu ↦ by
            rw [example2_infoSpectrumEnvelope]; refine (min_le_right _ _).trans ?_
            split_ifs <;> linarith)
      have hsum2 : ∑ j ∈ Finset.range 2, PMF.greedyStep C j = 9 / 10 + p := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1]
      have hs2 : PMF.greedyStep C 2 = 1 / 10 - p := by
        rcases hp.eq_or_lt with rfl | hp_lt
        · simpa using greedyStep_eq_zero_of_sum_eq_one C (by linarith [hsum2]) le_rfl
        · exact greedyStep_eq_of_bound C hsum2 (by linarith) (Or.inr (by rw [hs1]; linarith))
            (by rw [example2_infoSpectrumEnvelope]; refine le_min ?_ ?_ <;> split_ifs <;> linarith)
            (Or.inr fun u _ ↦ (PMF.infoSpectrumEnvelope_le_one C u).trans_eq (by ring))
      have hsum3 : ∑ j ∈ Finset.range 3, PMF.greedyStep C j = 1 := by
        rw [Finset.sum_range_succ, hsum2, hs2]; ring
      exact ⟨by rw [hs1, max_eq_right (by linarith)], by rw [hs2, min_eq_left (by linarith)],
        fun k hk ↦ greedyStep_eq_zero_of_sum_eq_one C hsum3 hk⟩
  have hr : ∀ k : ℕ, (PMF.greedyInfoMaximal C (fun _ ↦ Set.toFinite _) k).toReal =
      PMF.greedyStep C k := fun k ↦ by
    rw [PMF.greedyInfoMaximal_apply]; exact ENNReal.toReal_ofReal (PMF.greedyStep_nonneg C k)
  exact ⟨by rw [hr, hs0], by rw [hr, hs12.1], by rw [hr, hs12.2.1],
    fun k hk ↦ by rw [hr, hs12.2.2 k hk]⟩

/-- For `1/10 < p`, `PMF.greedyInfoMaximal (example2Cond p hp0 hp1)` has sorted atoms
`1 - p`, `max (p - 1/10) (1/10)`, `min (p - 1/10) (1/10)`, and `0` for `k ≥ 3`. -/
theorem example2_greedyInfoMaximal_gt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hp : 1 / 10 < p) :
    let Q_star := PMF.greedyInfoMaximal (example2Cond p hp0 hp1) (fun _ ↦ Set.toFinite _)
    (Q_star 0).toReal = 1 - p ∧ (Q_star 1).toReal = max (p - 1 / 10) (1 / 10) ∧
      (Q_star 2).toReal = min (p - 1 / 10) (1 / 10) ∧ ∀ k ≥ 3, (Q_star k).toReal = 0 := by
  dsimp only; let C := example2Cond p hp0 hp1
  have hs0 : PMF.greedyStep C 0 = 1 - p :=
    greedyStep_eq_of_bound C (Finset.sum_range_zero _) (by linarith) (Or.inl rfl)
      (by rw [example2_infoSpectrumEnvelope]; refine le_min ?_ ?_ <;> split_ifs <;> linarith)
      (Or.inr fun u hu ↦ by
        rw [example2_infoSpectrumEnvelope]; refine (min_le_right _ _).trans ?_
        split_ifs <;> linarith)
  have hs12 : PMF.greedyStep C 1 = max (p - 1 / 10) (1 / 10) ∧
      PMF.greedyStep C 2 = min (p - 1 / 10) (1 / 10) ∧ ∀ k ≥ 3, PMF.greedyStep C k = 0 := by
    rcases le_or_gt p (1 / 5) with hp5 | hp5
    · have hs1 : PMF.greedyStep C 1 = 1 / 10 :=
        greedyStep_eq_of_bound C (by rw [Finset.sum_range_one, hs0]) (by norm_num)
          (Or.inr (by rw [hs0]; linarith))
          (by rw [example2_infoSpectrumEnvelope]; refine le_min ?_ ?_ <;> split_ifs <;> linarith)
          (Or.inr fun u hu ↦ by
            rw [example2_infoSpectrumEnvelope]; refine (min_le_left _ _).trans ?_
            split_ifs <;> linarith)
      have hsum2 : ∑ j ∈ Finset.range 2, PMF.greedyStep C j = 11 / 10 - p := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1]; ring
      have hs2 : PMF.greedyStep C 2 = p - 1 / 10 :=
        greedyStep_eq_of_bound C hsum2 (by linarith) (Or.inr (by rw [hs1]; linarith))
          (by rw [example2_infoSpectrumEnvelope]; refine le_min ?_ ?_ <;> split_ifs <;> linarith)
          (Or.inr fun u _ ↦ (PMF.infoSpectrumEnvelope_le_one C u).trans_eq (by ring))
      have hsum3 : ∑ j ∈ Finset.range 3, PMF.greedyStep C j = 1 := by
        rw [Finset.sum_range_succ, hsum2, hs2]; ring
      exact ⟨by rw [hs1, max_eq_right (by linarith)], by rw [hs2, min_eq_left (by linarith)],
        fun k hk ↦ greedyStep_eq_zero_of_sum_eq_one C hsum3 hk⟩
    · have hs1 : PMF.greedyStep C 1 = p - 1 / 10 :=
        greedyStep_eq_of_bound C (by rw [Finset.sum_range_one, hs0]) (by linarith)
          (Or.inr (by rw [hs0]; linarith))
          (by rw [example2_infoSpectrumEnvelope]; refine le_min ?_ ?_ <;> split_ifs <;> linarith)
          (Or.inr fun u hu ↦ by
            rw [example2_infoSpectrumEnvelope]; refine (min_le_left _ _).trans ?_
            split_ifs <;> linarith)
      have hsum2 : ∑ j ∈ Finset.range 2, PMF.greedyStep C j = 9 / 10 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1]; ring
      have hs2 : PMF.greedyStep C 2 = 1 / 10 :=
        greedyStep_eq_of_bound C hsum2 (by norm_num) (Or.inr (by rw [hs1]; linarith))
          (by rw [example2_infoSpectrumEnvelope]; refine le_min ?_ ?_ <;> split_ifs <;> linarith)
          (Or.inr fun u _ ↦ (PMF.infoSpectrumEnvelope_le_one C u).trans_eq (by norm_num))
      have hsum3 : ∑ j ∈ Finset.range 3, PMF.greedyStep C j = 1 := by
        rw [Finset.sum_range_succ, hsum2, hs2]; norm_num
      exact ⟨by rw [hs1, max_eq_left (by linarith)], by rw [hs2, min_eq_right (by linarith)],
        fun k hk ↦ greedyStep_eq_zero_of_sum_eq_one C hsum3 hk⟩
  have hr : ∀ k : ℕ, (PMF.greedyInfoMaximal C (fun _ ↦ Set.toFinite _) k).toReal =
      PMF.greedyStep C k := fun k ↦ by
    rw [PMF.greedyInfoMaximal_apply]; exact ENNReal.toReal_ofReal (PMF.greedyStep_nonneg C k)
  exact ⟨by rw [hr, hs0], by rw [hr, hs12.1], by rw [hr, hs12.2.1],
    fun k hk ↦ by rw [hr, hs12.2.2 k hk]⟩

/-- For all `p ∈ [0, 1/2]`, `PMF.greedyInfoMaximal (example2Cond p hp0 hp1)` and the explicit
3-atom distribution `example2ExplicitQStar p hp0 hp1` have identical `sortedMass` sequences and
mutually majorize each other. -/
theorem example2_greedyInfoMaximal_sortedMass_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    let Q_star := PMF.greedyInfoMaximal (example2Cond p hp0 hp1) (fun _ ↦ Set.toFinite _)
    let Q_exp := example2ExplicitQStar p hp0 hp1
    Q_star.sortedMass = Q_exp.sortedMass ∧ Q_star.MajorizedBy Q_exp ∧ Q_exp.MajorizedBy Q_star := by
  dsimp only
  let hfin : ∀ y : Bool, (example2Cond p hp0 hp1 y).support.Finite := fun _ ↦ Set.toFinite _
  have hqs : ∀ k : ℕ, (PMF.greedyInfoMaximal (example2Cond p hp0 hp1) hfin).sortedMass k =
      (PMF.greedyInfoMaximal (example2Cond p hp0 hp1) hfin k).toReal := fun k ↦ by
    rw [PMF.greedyInfoMaximal_sortedMass, PMF.greedyInfoMaximal_apply,
      ENNReal.toReal_ofReal (PMF.greedyStep_nonneg _ k)]
  have hsorted : (PMF.greedyInfoMaximal (example2Cond p hp0 hp1) hfin).sortedMass =
      (example2ExplicitQStar p hp0 hp1).sortedMass := by
    ext k; rw [hqs k]
    by_cases hp : p ≤ 1 / 10
    · obtain ⟨h0, h1, h2, h3⟩ := example2_greedyInfoMaximal_le p hp0 hp1 hp
      have q0 : (example2ExplicitQStar p hp0 hp1 0).toReal = 9 / 10 := by
        rw [example2ExplicitQStar_apply_le p hp0 hp1 hp]; norm_num
      have q1 : (example2ExplicitQStar p hp0 hp1 1).toReal = 1 / 10 - p := by
        rw [example2ExplicitQStar_apply_le p hp0 hp1 hp]
        exact ENNReal.toReal_ofReal (by dsimp; linarith)
      have q2 : (example2ExplicitQStar p hp0 hp1 2).toReal = p := by
        rw [example2ExplicitQStar_apply_le p hp0 hp1 hp]; exact ENNReal.toReal_ofReal hp0
      rw [sortedMass_fin_three_of_top _ (by linarith) (by linarith) k]
      rcases k with _ | _ | _ | k' <;>
        [exact h0.trans q0.symm; (dsimp only; rw [h1, q1, q2]); (dsimp only; rw [h2, q1, q2]);
         exact h3 (k' + 3) (by omega)]
    · have hp' : 1 / 10 < p := not_le.mp hp
      obtain ⟨h0, h1, h2, h3⟩ := example2_greedyInfoMaximal_gt p hp0 hp1 hp'
      have q0 : (example2ExplicitQStar p hp0 hp1 0).toReal = 1 - p := by
        rw [example2ExplicitQStar_apply_gt p hp0 hp1 hp']
        exact ENNReal.toReal_ofReal (by dsimp; linarith)
      have q1 : (example2ExplicitQStar p hp0 hp1 1).toReal = p - 1 / 10 := by
        rw [example2ExplicitQStar_apply_gt p hp0 hp1 hp']
        exact ENNReal.toReal_ofReal (by dsimp; linarith)
      have q2 : (example2ExplicitQStar p hp0 hp1 2).toReal = 1 / 10 := by
        rw [example2ExplicitQStar_apply_gt p hp0 hp1 hp']; norm_num
      rw [sortedMass_fin_three_of_top _ (by linarith) (by linarith) k]
      rcases k with _ | _ | _ | k' <;>
        [exact h0.trans q0.symm; (dsimp only; rw [h1, q1, q2]); (dsimp only; rw [h2, q1, q2]);
         exact h3 (k' + 3) (by omega)]
  have hm := majorizedBy_and_renyi_eq_of_sortedMass_eq _ _ hsorted
  exact ⟨hsorted, hm.1, hm.2.1⟩

/-- For all `p ∈ [0, 1/2]` and all Rényi orders `α ∈ [0, ∞]`, `PMF.greedyInfoMaximal` and
`example2ExplicitQStar` have identical base-2 Rényi entropy. -/
theorem example2_pmfRenyiEntropyBits_greedyInfoMaximal_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (α : ℝ≥0∞) :
    pmfRenyiEntropyBits α
        (PMF.greedyInfoMaximal (example2Cond p hp0 hp1) (fun _ ↦ Set.toFinite _)) =
      pmfRenyiEntropyBits α (example2ExplicitQStar p hp0 hp1) :=
  (majorizedBy_and_renyi_eq_of_sortedMass_eq _ _
    (example2_greedyInfoMaximal_sortedMass_eq p hp0 hp1).1).2.2 α

/-- Explicit deterministic decoder realizing `example2Joint p hp0 hp1` from the independent
3-atom representation `example2ExplicitQStar p hp0 hp1`. -/
def example2Decoder (p : ℝ) (y : Bool) (z : Fin 3) : Bool :=
  if p ≤ 1 / 10 then
    match y, z with | false, 0 => true | false, _ => false | true, 2 => false | true, _ => true
  else
    match y, z with | false, 2 => false | false, _ => true | true, 0 => true | true, _ => false

/-- Definitional unfolding of `example2Decoder`. -/
lemma example2Decoder_def (p : ℝ) (y : Bool) (z : Fin 3) :
    example2Decoder p y z =
      if p ≤ 1 / 10 then
        match y, z with | false, 0 => true | false, _ => false | true, 2 => false | true, _ => true
      else
        match y, z with
        | false, 2 => false | false, _ => true | true, 0 => true | true, _ => false := by rfl

/-- For every `p ∈ [0, 1/2]`, `(example2ExplicitQStar p hp0 hp1, example2Decoder p)` is an exact
functional representation of `example2Joint p hp0 hp1`. -/
theorem example2_isFunctionalRep_explicitQStar (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    IsFunctionalRep (example2Joint p hp0 hp1) (example2ExplicitQStar p hp0 hp1)
      (example2Decoder p) := by
  rw [isFunctionalRep_iff_pointwise]; intro x y
  rw [← mul_condPMF_apply (example2Joint p hp0 hp1) y (example2Joint_snd_ne_zero p hp0 hp1 y) x,
    condPMF_example2Joint]; congr 1
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  by_cases hp : p ≤ 1 / 10
  · simp only [example2ExplicitQStar_apply_le p hp0 hp1 hp, example2Decoder_def, ite_true hp,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    cases y <;> cases x <;> simp only [example2Cond_false_apply, example2Cond_true_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add]
    · rw [← ENNReal.ofReal_add (by linarith) hp0]; norm_num
    · rw [← ENNReal.ofReal_add (by norm_num) (by linarith)]; congr 1; ring
  · simp only [example2ExplicitQStar_apply_gt p hp0 hp1 (not_le.mp hp), example2Decoder_def,
      ite_false hp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    cases y <;> cases x <;> simp only [example2Cond_false_apply, example2Cond_true_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add]
    · rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    · rw [← ENNReal.ofReal_add (by linarith) (by norm_num)]; congr 1; ring

/-- Exact optimality across all Rényi orders `α ≥ 0` and all `p ∈ [0, 1/2]`: the minimum
functional-representation Rényi entropy `minEntropyFunctionalRep α (example2Joint p hp0 hp1)`
equals the base-2 Rényi entropy of `PMF.greedyInfoMaximal (example2Cond p hp0 hp1)`. -/
theorem example2_minEntropyFunctionalRep_eq_greedyInfoMaximal (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) {α : ℝ} (hα : 0 ≤ α) :
    minEntropyFunctionalRep α (example2Joint p hp0 hp1) =
      pmfRenyiEntropyBits (ENNReal.ofReal α)
        (PMF.greedyInfoMaximal (example2Cond p hp0 hp1) (fun _ ↦ Set.toFinite _)) := by
  let _ := hα
  refine le_antisymm ((minEntropyFunctionalRep_le_of_isFunctionalRep α
    (example2_isFunctionalRep_explicitQStar p hp0 hp1)).trans_eq
    (example2_pmfRenyiEntropyBits_greedyInfoMaximal_eq p hp0 hp1 (ENNReal.ofReal α)).symm) ?_
  rw [le_minEntropyFunctionalRep_iff]; intro Z pZ g hrep
  refine pmfRenyiEntropyBits_greedyInfoMaximal_le (example2Cond p hp0 hp1) (fun _ ↦ Set.toFinite _)
    pZ (fun y ↦ ?_) (ENNReal.ofReal α)
  rw [PMF.infoSpectrumLe_iff]; intro t ht
  simpa [condPMF_example2Joint] using
    spectrumConverse_strict_at hrep (example2Joint_snd_ne_zero p hp0 hp1 y) ht

/-- Exact minimum-entropy coupling optimality across all Rényi orders `α ≥ 0` and `p ∈ [0, 1/2]`. -/
theorem example2_minEntropyCoupling_eq_greedyInfoMaximal (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) {α : ℝ} (hα : 0 ≤ α) :
    minEntropyCoupling α (example2Cond p hp0 hp1) =
      pmfRenyiEntropyBits (ENNReal.ofReal α)
        (PMF.greedyInfoMaximal (example2Cond p hp0 hp1) (fun _ ↦ Set.toFinite _)) := by
  have heq : minEntropyFunctionalRep α (example2Joint p hp0 hp1) =
      minEntropyCoupling α (example2Cond p hp0 hp1) := by
    simpa [funext (condPMF_example2Joint p hp0 hp1)] using
      minEntropyFunctionalRep_eq_minEntropyCoupling_of_support α hα (example2Joint p hp0 hp1)
        (example2Joint_snd_ne_zero p hp0 hp1)
  exact heq.symm.trans (example2_minEntropyFunctionalRep_eq_greedyInfoMaximal p hp0 hp1 hα)

/-- Exact closed-form optimality of `example2ExplicitQStar p hp0 hp1` for
`minEntropyFunctionalRep α (example2Joint p hp0 hp1)` across all `α ≥ 0` and `p ∈ [0, 1/2]`. -/
theorem example2_minEntropyFunctionalRep_eq_explicitQStar (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) {α : ℝ} (hα : 0 ≤ α) :
    minEntropyFunctionalRep α (example2Joint p hp0 hp1) =
      pmfRenyiEntropyBits (ENNReal.ofReal α) (example2ExplicitQStar p hp0 hp1) :=
  (example2_minEntropyFunctionalRep_eq_greedyInfoMaximal p hp0 hp1 hα).trans
    (example2_pmfRenyiEntropyBits_greedyInfoMaximal_eq p hp0 hp1 (ENNReal.ofReal α))

/-- Necessary and sufficient condition for strict Shannon-entropy improvement over the
Cicalese–Vaccaro majorization GLB on `[0, 1/2]`: the minimum functional-representation Shannon
entropy strictly exceeds `pmfRenyiEntropyBits 1 (PMF.majorizationGLB (example2Cond p hp0 hp1))`
if and only if `0 < p` and `p ≠ 1 / 10`. -/
theorem example2_majorizationGLB_shannon_lt_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    pmfRenyiEntropyBits 1 (PMF.majorizationGLB (example2Cond p hp0 hp1)) <
      minEntropyFunctionalRep 1 (example2Joint p hp0 hp1) ↔ 0 < p ∧ p ≠ 1 / 10 := by
  let R := PMF.majorizationGLB (example2Cond p hp0 hp1)
  let Q := example2ExplicitQStar p hp0 hp1
  let Qs := PMF.greedyInfoMaximal (example2Cond p hp0 hp1) (fun _ ↦ Set.toFinite _)
  have hqs : ∀ k : ℕ, Qs.sortedMass k = (Qs k).toReal := fun k ↦ by
    rw [PMF.greedyInfoMaximal_sortedMass, PMF.greedyInfoMaximal_apply,
      ENNReal.toReal_ofReal (PMF.greedyStep_nonneg _ k)]
  have hsm_eq : ∀ (h : p ≤ 1 / 10), p = 0 ∨ p = 1 / 10 → R.sortedMass = Qs.sortedMass := by
    intro h hp_end
    obtain ⟨h0, h1, h2, h3⟩ := example2_greedyInfoMaximal_le p hp0 hp1 h
    have hr := majorizationGLB_toReal (example2Cond p hp0 hp1)
    obtain ⟨r0, r1, r2, _⟩ := example2_majorizationGLB_le p hp0 hp1 h
    ext k; rw [← hr, hqs]
    rcases k with _ | _ | _ | k'
    · exact r0.trans h0.symm
    · rw [r1, h1]; rcases hp_end with rfl | rfl <;> norm_num
    · rw [r2 2 (by omega), h2]; rcases hp_end with rfl | rfl <;> norm_num
    · exact (r2 (k' + 3) (by omega)).trans (h3 (k' + 3) (by omega)).symm
  constructor
  · intro hlt
    rw [example2_minEntropyFunctionalRep_eq_greedyInfoMaximal p hp0 hp1 zero_le_one,
      ENNReal.ofReal_one] at hlt
    refine ⟨hp0.lt_of_ne' fun h0 ↦ hlt.ne
      ((majorizedBy_and_renyi_eq_of_sortedMass_eq _ _
        (hsm_eq (by linarith) (Or.inl h0))).2.2 1), fun h10 ↦ hlt.ne
      ((majorizedBy_and_renyi_eq_of_sortedMass_eq _ _
        (hsm_eq (by linarith) (Or.inr h10))).2.2 1)⟩
  · rintro ⟨hp_pos, hp_ne⟩
    rw [example2_minEntropyFunctionalRep_eq_explicitQStar p hp0 hp1 zero_le_one, ENNReal.ofReal_one]
    have hrep := example2_isFunctionalRep_explicitQStar p hp0 hp1
    have hstrict : ∀ (y : Bool), R.sortedMass = (example2Cond p hp0 hp1 y).sortedMass →
        (1 : Fin 3) ∈ Q.support → (2 : Fin 3) ∈ Q.support →
        example2Decoder p y 1 = example2Decoder p y 2 →
        pmfRenyiEntropyBits 1 R < pmfRenyiEntropyBits 1 Q := fun y hR h1 h2 hdec ↦ by
      have hmap : Q.map (example2Decoder p y) = example2Cond p hp0 hp1 y :=
        (isFunctionalRep_condPMF_eq hrep (example2Joint_snd_ne_zero p hp0 hp1 y)).trans
          (condPMF_example2Joint p hp0 hp1 y)
      have hR_eq : pmfRenyiEntropyBits 1 R = pmfRenyiEntropyBits 1 (Q.map (example2Decoder p y)) :=
        ((majorizedBy_and_renyi_eq_of_sortedMass_eq _ _ hR).2.2 1).trans (by rw [hmap])
      have hlt_real : pmfShannonEntropyReal (Q.map (example2Decoder p y)) <
          pmfShannonEntropyReal Q :=
        lt_of_le_of_ne (pmfShannonEntropyReal_map_le Q _)
          ((pmfShannonEntropyReal_map_eq_iff Q _).not.mpr fun hinj ↦
            absurd (hinj h1 h2 hdec) (by decide))
      rw [hR_eq, pmfRenyiEntropyBits_one_fintype, pmfRenyiEntropyBits_one_fintype,
        ENNReal.ofReal_lt_ofReal_iff
          (div_pos ((pmfShannonEntropyReal_nonneg _).trans_lt hlt_real) log_two_pos)]
      exact div_lt_div_of_pos_right hlt_real log_two_pos
    rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
    · refine hstrict false (example2_majorizationGLB_le p hp0 hp1 hp_lt.le).2.2.2
        (by rw [Q.mem_support_iff, example2ExplicitQStar_apply_le p hp0 hp1 hp_lt.le]
            exact (ENNReal.ofReal_pos.mpr (show 0 < 1 / 10 - p by linarith)).ne')
        (by rw [Q.mem_support_iff, example2ExplicitQStar_apply_le p hp0 hp1 hp_lt.le]
            exact (ENNReal.ofReal_pos.mpr hp_pos).ne')
        (by rw [example2Decoder_def, example2Decoder_def, ite_true hp_lt.le, ite_true hp_lt.le]
            rfl)
    · refine hstrict true (example2_majorizationGLB_gt p hp0 hp1 hp_gt).2.2.2
        (by rw [Q.mem_support_iff, example2ExplicitQStar_apply_gt p hp0 hp1 hp_gt]
            exact (ENNReal.ofReal_pos.mpr (show 0 < p - 1 / 10 by linarith)).ne')
        (by rw [Q.mem_support_iff, example2ExplicitQStar_apply_gt p hp0 hp1 hp_gt]
            exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
        (by rw [example2Decoder_def, example2Decoder_def, ite_false (not_le.mpr hp_gt),
              ite_false (not_le.mpr hp_gt)]; rfl)

end Example2

end Papers.arxiv_2305_05745

end
