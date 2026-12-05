module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Christian Weiß, "Weak
   Poissonian box correlations of higher order", arXiv:2312.11105 (v1),
   https://arxiv.org/abs/2312.11105. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11105.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Inclusion-Exclusion and Integrated Box-Correlation Characterization

Inclusion-exclusion decomposition for anchored axis-aligned box indicators, measurability and
exact integral identities for the $(k, \beta)$-box correlation statistic $R_{k,\beta}$, and the
equivalence between $(k, \beta)$-Poissonian box correlations and convergence of the box-volume
integral of $R_{k,\beta}$ from Fiedler and Weiß, *"Weak Poissonian box correlations of higher
order"* (`arXiv:2312.11105v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.11105».in_and_out_formula`: inclusion-exclusion representation of a closed
  box indicator $\mathbf{1}_{\prod [a_i, b_i]}$ in terms of anchored boxes $[0, a_i]$ and
  $[0, b_i]$.
* `Papers.«arxiv-2312.11105».boxCorr_eq_sum_indicator`,
  `Papers.«arxiv-2312.11105».boxCorr_le_card_div`,
  `Papers.«arxiv-2312.11105».measurable_boxCorr`,
  `Papers.«arxiv-2312.11105».integrableOn_boxCorr_pi_Icc`,
  `Papers.«arxiv-2312.11105».integrableOn_boxCorr_pi_Ioo`: measurability and integrability of
  `boxCorr` on axis-aligned boxes.
* `Papers.«arxiv-2312.11105».setIntegral_boxCorr_pi_Ioo_eq_sum`,
  `Papers.«arxiv-2312.11105».setIntegral_boxCorr_pi_Icc_zero_eq_sum`,
  `Papers.«arxiv-2312.11105».setIntegral_boxCorr_pi_Icc`: exact integral identities for `boxCorr`
  over open and closed axis-aligned boxes.
* `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_iff_integral`,
  `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_iff_integral_Icc`: equivalence between
  $(k, \beta)$-Poissonian box correlations and convergence of the box integral of `boxCorr`.

## Source correspondence

* `main.tex` (`arXiv:2312.11105v1`, Section 2):
  - `\label{lem:in_and_out_formula}` (lines 281–301): `in_and_out_formula`.
  - Lines 393–403: `boxCorr_eq_sum_indicator`, `setIntegral_boxCorr_pi_Ioo_eq_sum`,
    `setIntegral_boxCorr_pi_Icc_zero_eq_sum`.
  - `\label{prop:poiss_corr_eq_def_fun_G_H}` (lines 264–278, proof lines 303–369):
    `hasPoissonianBoxCorr_iff_integral`, `hasPoissonianBoxCorr_iff_integral_Icc`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2312_11105

private lemma mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p (fun _ ↦ Classical.propDecidable _) s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p (fun _ ↦ Classical.propDecidable _) s a

private lemma cfilter_subset {α : Type*} {p : α → Prop} {s : Finset α} :
    @Finset.filter α p (fun _ ↦ Classical.propDecidable _) s ⊆ s :=
  @Finset.filter_subset α p (fun _ ↦ Classical.propDecidable _) s

/-! ### 1. Inclusion-Exclusion Formula for Box Indicators -/

private lemma indicator_pi_univ_one {ι : Type*} [Fintype ι] (s : ι → Set ℝ) (t : ι → ℝ) :
    (Set.pi Set.univ s).indicator (1 : (ι → ℝ) → ℝ) t =
      ∏ i : ι, (s i).indicator (1 : ℝ → ℝ) (t i) := by
  by_cases ht : t ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem ht]
    exact (Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (ht i (Set.mem_univ i)) _).symm
  · rw [Set.indicator_of_notMem ht]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at ht
    obtain ⟨i₀, hi₀⟩ := ht
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm

private lemma prod_sub_eq_sum_powerset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ℝ) :
    ∏ i : ι, (g i - f i) =
      ∑ P : Finset ι, (-1 : ℝ) ^ P.card * ∏ i : ι, (if i ∈ P then f i else g i) := by
  have hgen : ∀ s : Finset ι, ∏ i ∈ s, (g i - f i) =
      ∑ P ∈ s.powerset, (-1 : ℝ) ^ P.card * ∏ i ∈ s, (if i ∈ P then f i else g i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
        Finset.disjoint_left.mpr fun P hP1 hP2 ↦ by
          obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hP2
          exact has (Finset.mem_powerset.mp hP1 (Finset.mem_insert_self a Q))
      rw [Finset.prod_insert has, ih, Finset.powerset_insert, Finset.sum_union hdisj]
      have h1 : ∑ P ∈ s.powerset, (-1 : ℝ) ^ P.card *
          ∏ i ∈ insert a s, (if i ∈ P then f i else g i) =
          g a * ∑ P ∈ s.powerset, (-1 : ℝ) ^ P.card *
            ∏ i ∈ s, (if i ∈ P then f i else g i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P hP ↦ ?_
        have haP : a ∉ P := fun h ↦ has (Finset.mem_powerset.mp hP h)
        rw [Finset.prod_insert has, ite_eq_right_iff.mpr (fun h ↦ absurd h haP)]; ring
      have h2 : ∑ P ∈ s.powerset.image (insert a), (-1 : ℝ) ^ P.card *
          ∏ i ∈ insert a s, (if i ∈ P then f i else g i) =
          (-f a) * ∑ P ∈ s.powerset, (-1 : ℝ) ^ P.card *
            ∏ i ∈ s, (if i ∈ P then f i else g i) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun P hP ↦ ?_
          have haP : a ∉ P := fun h ↦ has (Finset.mem_powerset.mp hP h)
          rw [Finset.card_insert_of_notMem haP, pow_succ, Finset.prod_insert has,
            ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_insert_self a P) h)]
          have hp : ∏ i ∈ s, (if i ∈ insert a P then f i else g i) =
              ∏ i ∈ s, (if i ∈ P then f i else g i) :=
            Finset.prod_congr rfl fun i hi ↦ by
              have hia : i ≠ a := fun h ↦ has (h ▸ hi); simp [Finset.mem_insert, hia]
          rw [hp]; ring
        · intro P₁ hP₁ P₂ hP₂ heq
          have h1' : a ∉ P₁ := fun h ↦ has (Finset.mem_powerset.mp hP₁ h)
          have h2' : a ∉ P₂ := fun h ↦ has (Finset.mem_powerset.mp hP₂ h)
          simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using
            congrArg (fun t ↦ Finset.erase t a) heq
      rw [h1, h2]; ring
  simpa using hgen Finset.univ

private lemma indicator_Ioc_eq_sub_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : ℝ) :
    (Set.Ioc a b).indicator (1 : ℝ → ℝ) u =
      (Set.Icc 0 b).indicator (1 : ℝ → ℝ) u - (Set.Icc 0 a).indicator (1 : ℝ → ℝ) u := by
  by_cases h0 : 0 ≤ u
  · by_cases h1 : u ≤ a
    · simp [h0, h1, h1.trans hab, not_lt.mpr h1]
    · have h1' : a < u := lt_of_not_ge h1
      by_cases h2 : u ≤ b <;> simp [h0, h1, h1', h2]
  · have h1 : ¬ a < u := fun h ↦ h0 (ha.trans h.le)
    simp [h0, h1]

/-- Inclusion-exclusion formula for the indicator of a closed box $\prod_{i=1}^m [a_i, b_i]$
with $0 \le a_i < b_i$ as an alternating sum of indicators of anchored boxes $[0, a_i]$ and
$[0, b_i]$, holding Lebesgue-almost everywhere on $\mathbb{R}^m$. -/
theorem in_and_out_formula (m : ℕ) {a b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i < b i) :
    (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)).indicator (1 : (Fin m → ℝ) → ℝ)
      =ᵐ[MeasureTheory.volume]
      fun t ↦ ∑ P : Finset (Fin m), (-1 : ℝ) ^ P.card *
        (Set.pi Set.univ fun i ↦
          if i ∈ P then Set.Icc 0 (a i) else Set.Icc 0 (b i)).indicator
            (1 : (Fin m → ℝ) → ℝ) t := by
  classical
  have hpt : ∀ t : Fin m → ℝ,
      (Set.pi Set.univ fun i ↦ Set.Ioc (a i) (b i)).indicator (1 : (Fin m → ℝ) → ℝ) t =
        ∑ P : Finset (Fin m), (-1 : ℝ) ^ P.card *
          (Set.pi Set.univ fun i ↦
            if i ∈ P then Set.Icc 0 (a i) else Set.Icc 0 (b i)).indicator
              (1 : (Fin m → ℝ) → ℝ) t := by
    intro t; rw [indicator_pi_univ_one]
    simp_rw [indicator_Ioc_eq_sub_Icc (ha _) (hab _).le]
    rw [prod_sub_eq_sum_powerset]; refine Finset.sum_congr rfl fun P _ ↦ ?_
    congr 1; rw [indicator_pi_univ_one]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
  have hae : (Set.pi Set.univ fun i ↦ Set.Ioc (a i) (b i)) =ᵐ[MeasureTheory.volume]
      (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) := by
    rw [MeasureTheory.volume_pi]; exact MeasureTheory.Measure.pi_Ioc_ae_eq_pi_Icc
  filter_upwards [hae] with t ht
  rw [← hpt t, Set.indicator_apply, Set.indicator_apply, ht]

/-! ### 2. Integral Identities and Integrability for `boxCorr` -/

/-- For `1 ≤ k` and `1 ≤ N`, `boxCorr` is a normalized finite sum of coordinatewise `Ici`
indicators. -/
theorem boxCorr_eq_sum_indicator (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ)
    (σ : Fin (k - 1) → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    boxCorr x k β σ N =
      (∑ i ∈ distinctTupleFinset k N,
        ∏ l : Fin (k - 1),
          (Set.Ici ((N : ℝ) ^ β *
            Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)))).indicator
              (1 : ℝ → ℝ) (σ l)) /
        (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
  have hNpos : (0 : ℝ) < (N : ℝ) ^ β := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) β
  rw [boxCorr_of_pos x hk]; congr 1
  let F := @Finset.filter (Fin k → ℕ)
    (fun i ↦ ∀ l : Fin (k - 1),
      Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)) ≤ σ l / (N : ℝ) ^ β)
    (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset k N)
  change (F.card : ℝ) = _
  calc (F.card : ℝ) = ∑ _ ∈ F, (1 : ℝ) := by simp
    _ = ∑ i ∈ F, ∏ l : Fin (k - 1),
          (Set.Ici ((N : ℝ) ^ β *
            Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)))).indicator
              (1 : ℝ → ℝ) (σ l) := Finset.sum_congr rfl fun i hiF ↦ by
        rw [← indicator_pi_univ_one]
        exact (Set.indicator_of_mem (fun l _ ↦ by
          rw [Set.mem_Ici, mul_comm]; exact (le_div_iff₀ hNpos).mp ((mem_cfilter.mp hiF).2 l))
            (1 : (Fin (k - 1) → ℝ) → ℝ)).symm
    _ = ∑ i ∈ distinctTupleFinset k N, _ :=
        Finset.sum_subset cfilter_subset fun i hi hnot ↦ by
          let S : Set (Fin (k - 1) → ℝ) := Set.pi Set.univ fun l : Fin (k - 1) ↦
            Set.Ici ((N : ℝ) ^ β *
              Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)))
          rw [← indicator_pi_univ_one _ σ]
          have hnm : σ ∉ S := fun hm ↦ hnot (mem_cfilter.mpr ⟨hi, fun l ↦
            (le_div_iff₀ hNpos).mpr (by simpa [mul_comm] using hm l (Set.mem_univ l))⟩)
          exact Set.indicator_of_notMem hnm (1 : (Fin (k - 1) → ℝ) → ℝ)

/-- Pointwise upper bound on `boxCorr x k β σ N`. -/
theorem boxCorr_le_card_div (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ)
    (σ : Fin (k - 1) → ℝ) (N : ℕ) :
    boxCorr x k β σ N ≤
      ((distinctTupleFinset k N).card : ℝ) /
        (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
  rw [boxCorr_of_pos x hk]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card cfilter_subset))
    (by positivity)

/-- `σ ↦ boxCorr x k β σ N` is measurable for every `x`, `k`, `β`, `N`. -/
@[fun_prop]
theorem measurable_boxCorr (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (N : ℕ) :
    Measurable (fun σ : Fin (k - 1) → ℝ ↦ boxCorr x k β σ N) := by
  by_cases hk : k = 0
  · subst hk; simp only [boxCorr_zero_order]; exact measurable_const
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [boxCorr_zero x hk1]; exact measurable_const
    · have hfun : (fun σ : Fin (k - 1) → ℝ ↦ boxCorr x k β σ N) =
          fun σ ↦ (∑ i ∈ distinctTupleFinset k N,
            (Set.pi Set.univ fun l : Fin (k - 1) ↦
              Set.Ici ((N : ℝ) ^ β *
                Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)))).indicator
              (1 : (Fin (k - 1) → ℝ) → ℝ) σ) /
            (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
        ext σ; rw [boxCorr_eq_sum_indicator x hk1 β σ hN]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ (indicator_pi_univ_one _ σ).symm
      rw [hfun]
      exact (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).div_const _

private lemma volume_pi_Icc_lt_top {m : ℕ} (a b : Fin m → ℝ) :
    volume (Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)) < ⊤ := by
  rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- `σ ↦ boxCorr x k β σ N` is integrable on any closed axis-aligned box. -/
theorem integrableOn_boxCorr_pi_Icc (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (a b : Fin (k - 1) → ℝ) (N : ℕ) :
    IntegrableOn (fun σ ↦ boxCorr x k β σ N)
      (Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)) := by
  have hfin := volume_pi_Icc_lt_top a b
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [boxCorr_zero_order]
    exact IntegrableOn.of_bound hfin aestronglyMeasurable_const 0
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    refine IntegrableOn.of_bound hfin (measurable_boxCorr x k β N).aestronglyMeasurable
      (((distinctTupleFinset k N).card : ℝ) / (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β))
      (Filter.Eventually.of_forall fun σ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (boxCorr_nonneg x k β σ N)]
        exact boxCorr_le_card_div x hk1 β σ N)

/-- `σ ↦ boxCorr x k β σ N` is integrable on any open axis-aligned box. -/
theorem integrableOn_boxCorr_pi_Ioo (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (a b : Fin (k - 1) → ℝ) (N : ℕ) :
    IntegrableOn (fun σ ↦ boxCorr x k β σ N)
      (Set.pi Set.univ fun l ↦ Set.Ioo (a l) (b l)) :=
  (integrableOn_boxCorr_pi_Icc x k β a b N).mono_set
    (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self)

private lemma setIntegral_Ioo_indicator_Ici {s c : ℝ} (hc : 0 ≤ c) :
    ∫ σ in Set.Ioo 0 s, (Set.Ici c).indicator (1 : ℝ → ℝ) σ = max 0 (s - c) := by
  rw [setIntegral_indicator measurableSet_Ici]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  by_cases hcs : c ≤ s
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · rw [Set.inter_eq_left.mpr (fun _ hx ↦ (Set.mem_Ioo.mp hx).1.le), Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), sub_zero, max_eq_right hcs]
    · have hinter : Set.Ioo 0 s ∩ Set.Ici c = Set.Ico c s := by
        ext σ; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ico]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hcpos.trans_le h1, h2⟩, h1⟩⟩
      rw [hinter, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hcs),
        max_eq_right (sub_nonneg.mpr hcs)]
  · push Not at hcs
    have hinter : Set.Ioo 0 s ∩ Set.Ici c = ∅ := by
      ext σ; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 _; linarith [h1.2]
    rw [hinter, measure_empty, ENNReal.toReal_zero, max_eq_left (by linarith)]

/-- Exact integral of `boxCorr` over the open anchored box `∏ l, (0, s l)` for `1 ≤ k` and
`1 ≤ N`. -/
theorem setIntegral_boxCorr_pi_Ioo_eq_sum (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ)
    (s : Fin (k - 1) → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ σ in Set.pi Set.univ (fun l ↦ Set.Ioo 0 (s l)), boxCorr x k β σ N =
      (∑ i ∈ distinctTupleFinset k N,
        ∏ l : Fin (k - 1), max 0 (s l - (N : ℝ) ^ β *
          Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)))) /
        (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
  have hfun : (fun σ : Fin (k - 1) → ℝ ↦ boxCorr x k β σ N) =
      fun σ ↦ ((N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β))⁻¹ •
        ∑ i ∈ distinctTupleFinset k N, ∏ l : Fin (k - 1),
          (Set.Ici ((N : ℝ) ^ β *
            Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)))).indicator
              (1 : ℝ → ℝ) (σ l) := by
    ext σ; rw [boxCorr_eq_sum_indicator x hk β σ hN, smul_eq_mul, div_eq_inv_mul]
  rw [hfun, integral_smul, integral_finsetSum]
  · rw [smul_eq_mul, ← div_eq_inv_mul]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ setIntegral_Ioo_indicator_Ici
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) β) (Real.distInt_nonneg _))
  · intro i _
    have hfin : volume (Set.pi Set.univ fun l : Fin (k - 1) ↦ Set.Ioo (0 : ℝ) (s l)) < ⊤ := by
      rw [Real.volume_pi_Ioo]; exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
    refine IntegrableOn.of_bound hfin (Finset.measurable_prod _ fun l _ ↦
        (measurable_const.indicator measurableSet_Ici).comp
          (measurable_pi_apply l)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun σ ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ by
      simp only [Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num

/-- Equality of open and closed anchored box integrals of `boxCorr`. -/
theorem setIntegral_boxCorr_pi_Icc_zero_eq_Ioo (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (s : Fin (k - 1) → ℝ) (N : ℕ) :
    ∫ σ in Set.pi Set.univ (fun l ↦ Set.Icc (0 : ℝ) (s l)), boxCorr x k β σ N =
      ∫ σ in Set.pi Set.univ (fun l ↦ Set.Ioo (0 : ℝ) (s l)), boxCorr x k β σ N := by
  refine setIntegral_congr_set ?_
  rw [MeasureTheory.volume_pi]
  exact MeasureTheory.Measure.pi_Ioo_ae_eq_pi_Icc.symm

/-- Exact integral of `boxCorr` over the closed anchored box `∏ l, [0, s l]` for `1 ≤ k` and
`1 ≤ N`. -/
theorem setIntegral_boxCorr_pi_Icc_zero_eq_sum (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ)
    (s : Fin (k - 1) → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ σ in Set.pi Set.univ (fun l ↦ Set.Icc 0 (s l)), boxCorr x k β σ N =
      (∑ i ∈ distinctTupleFinset k N,
        ∏ l : Fin (k - 1), max 0 (s l - (N : ℝ) ^ β *
          Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)))) /
        (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
  rw [setIntegral_boxCorr_pi_Icc_zero_eq_Ioo, setIntegral_boxCorr_pi_Ioo_eq_sum x hk β s hN]

/-- Inclusion-exclusion decomposition for the integral of `boxCorr` over `[a, b]` with
`0 ≤ a_l < b_l`. -/
theorem setIntegral_boxCorr_pi_Icc (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    {a b : Fin (k - 1) → ℝ} (ha : ∀ l, 0 ≤ a l) (hab : ∀ l, a l < b l) (N : ℕ) :
    ∫ σ in Set.pi Set.univ (fun l ↦ Set.Icc (a l) (b l)), boxCorr x k β σ N =
      ∑ P : Finset (Fin (k - 1)), (-1 : ℝ) ^ P.card *
        ∫ σ in Set.pi Set.univ (fun l ↦ Set.Ioo 0 (if l ∈ P then a l else b l)),
          boxCorr x k β σ N := by
  let B := Set.pi Set.univ fun l : Fin (k - 1) ↦ Set.Icc (a l) (b l)
  let B0 := Set.pi Set.univ fun l : Fin (k - 1) ↦ Set.Icc (0 : ℝ) (b l)
  let C : Finset (Fin (k - 1)) → Set (Fin (k - 1) → ℝ) := fun P ↦
    Set.pi Set.univ fun l ↦ if l ∈ P then Set.Icc (0 : ℝ) (a l) else Set.Icc (0 : ℝ) (b l)
  have hB_sub : B ⊆ B0 := Set.pi_mono fun l _ ↦ Set.Icc_subset_Icc_left (ha l)
  have hC_sub (P : Finset (Fin (k - 1))) : C P ⊆ B0 := Set.pi_mono fun l _ ↦ by
    split_ifs <;> [exact Set.Icc_subset_Icc_right (hab l).le; exact Subset.rfl]
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB0_meas : MeasurableSet B0 := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hC_meas (P : Finset (Fin (k - 1))) : MeasurableSet (C P) :=
    MeasurableSet.univ_pi fun l ↦ by split_ifs <;> exact measurableSet_Icc
  have hint0 := integrableOn_boxCorr_pi_Icc x k β 0 b N
  have hset_ind (S : Set (Fin (k - 1) → ℝ)) (hS_sub : S ⊆ B0) (hS_meas : MeasurableSet S) :
      ∫ σ in S, boxCorr x k β σ N =
        ∫ σ in B0, S.indicator (fun _ ↦ (1 : ℝ)) σ * boxCorr x k β σ N := by
    have hEq : Set.indicator S (fun σ ↦ boxCorr x k β σ N) =
        Set.indicator B0 (fun σ ↦ S.indicator (fun _ ↦ (1 : ℝ)) σ * boxCorr x k β σ N) := by
      ext σ
      by_cases hS : σ ∈ S
      · simp [hS, hS_sub hS]
      · by_cases hB0 : σ ∈ B0 <;> simp [hS, hB0]
    rw [← integral_indicator hS_meas, hEq, integral_indicator hB0_meas]
  have hae : (fun σ ↦ B.indicator (fun _ ↦ (1 : ℝ)) σ * boxCorr x k β σ N)
      =ᵐ[volume.restrict B0]
      fun σ ↦ ∑ P : Finset (Fin (k - 1)), (-1 : ℝ) ^ P.card *
        ((C P).indicator (fun _ ↦ (1 : ℝ)) σ * boxCorr x k β σ N) := by
    filter_upwards [(in_and_out_formula (k - 1) ha hab).filter_mono
      (ae_mono Measure.restrict_le_self)] with σ hσ
    have hσ' : B.indicator (1 : (Fin (k - 1) → ℝ) → ℝ) σ =
        ∑ P : Finset (Fin (k - 1)), (-1 : ℝ) ^ P.card *
          (C P).indicator (1 : (Fin (k - 1) → ℝ) → ℝ) σ := hσ
    rw [show (fun _ ↦ (1 : ℝ)) = (1 : (Fin (k - 1) → ℝ) → ℝ) from rfl, hσ', Finset.sum_mul]
    exact Finset.sum_congr rfl fun P _ ↦ mul_assoc _ _ _
  rw [hset_ind B hB_sub hB_meas, integral_congr_ae hae, integral_finsetSum]
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [integral_const_mul, ← hset_ind (C P) (hC_sub P) (hC_meas P)]
    congr 1
    have haeP : (Set.pi Set.univ fun l ↦ Set.Ioo (0 : ℝ) (if l ∈ P then a l else b l))
        =ᵐ[volume] C P := by
      rw [MeasureTheory.volume_pi]
      convert MeasureTheory.Measure.pi_Ioo_ae_eq_pi_Icc (ι := Fin (k - 1))
        (μ := fun _ ↦ volume) (f := 0) (g := fun l ↦ if l ∈ P then a l else b l) using 2
      ext l u; split_ifs <;> rfl
    exact (setIntegral_congr_set haeP).symm
  · intro P _
    have hEqP : (fun σ ↦ (C P).indicator (fun _ ↦ (1 : ℝ)) σ * boxCorr x k β σ N) =
        (C P).indicator (fun σ ↦ boxCorr x k β σ N) := by
      ext σ; by_cases hC : σ ∈ C P <;> simp [hC]
    exact ((hEqP ▸ hint0.indicator (hC_meas P))).const_mul _

/-! ### 3. Integral Characterization of Box Correlations -/

private lemma two_mul_sum_range_succ (M : ℕ) :
    2 * ∑ r ∈ Finset.range M, (r + 1) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma two_mul_sum_range (M : ℕ) :
    2 * ∑ r ∈ Finset.range M, r = M * (M - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases M with _ | M
    · simp
    · simp; ring

private lemma tendsto_add_div_pow (m : ℕ) (c : ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ (((M : ℝ) + c) / (M : ℝ)) ^ m) Filter.atTop (nhds 1) := by
  have hdiv : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) + c / (M : ℝ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have heq : ∀ᶠ M : ℕ in Filter.atTop, (1 : ℝ) + c / (M : ℝ) = ((M : ℝ) + c) / (M : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hMR]
  simpa using (hdiv.congr' heq).pow m

private lemma boxCorr_iff_integral_fwd (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (hbox : HasPoissonianBoxCorr x k β)
    (s : Fin (k - 1) → ℝ) (hs : ∀ l, 0 < s l) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∫ σ in Set.pi Set.univ (fun l ↦ Set.Ioo 0 (s l)), boxCorr x k β σ N)
      Filter.atTop (nhds (∏ l : Fin (k - 1), s l ^ 2)) := by
  let m := k - 1
  let P_target : ℝ := ∏ l : Fin m, s l ^ 2
  rw [Metric.tendsto_atTop]; intro ε hε
  have h1m : ∀ᶠ M : ℕ in Filter.atTop,
      P_target - ε / 2 < P_target * (((M : ℝ) + (-1 : ℝ)) / (M : ℝ)) ^ m :=
    (by simpa using (tendsto_add_div_pow m (-1)).const_mul P_target :
      Filter.Tendsto _ Filter.atTop (nhds P_target)).eventually (Ioi_mem_nhds (by linarith))
  have h2m : ∀ᶠ M : ℕ in Filter.atTop,
      P_target * (((M : ℝ) + (1 : ℝ)) / (M : ℝ)) ^ m < P_target + ε / 2 :=
    (by simpa using (tendsto_add_div_pow m 1).const_mul P_target :
      Filter.Tendsto _ Filter.atTop (nhds P_target)).eventually (Iio_mem_nhds (by linarith))
  have hMge : ∀ᶠ M : ℕ in Filter.atTop, 1 ≤ M := Filter.eventually_ge_atTop 1
  obtain ⟨M, hM1, hM_lo, hM_hi⟩ := (hMge.and (h1m.and h2m)).exists
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let C : (Fin m → Fin M) → Set (Fin m → ℝ) := fun j ↦
    Set.pi Set.univ fun l ↦ Set.Ico ((j l : ℝ) * s l / M) (((j l : ℝ) + 1) * s l / M)
  have hC_meas (j : Fin m → Fin M) : MeasurableSet (C j) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hC_disj : Set.Pairwise (Finset.univ : Finset (Fin m → Fin M))
      (fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂)) := by
    intro j₁ _ j₂ _ hne; rw [Set.disjoint_left]; intro σ h1 h2; apply hne; ext l
    have h1l := h1 l (Set.mem_univ l); have h2l := h2 l (Set.mem_univ l)
    rw [Set.mem_Ico] at h1l h2l
    have hlt1 : (j₁ l : ℝ) < (j₂ l : ℝ) + 1 := by
      by_contra hnot; push Not at hnot
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnot (hs l).le) hMR.le
      linarith [h1l.1, h2l.2]
    have hlt2 : (j₂ l : ℝ) < (j₁ l : ℝ) + 1 := by
      by_contra hnot; push Not at hnot
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnot (hs l).le) hMR.le
      linarith [h2l.1, h1l.2]
    have hv1 : (j₁ l).val < (j₂ l).val + 1 := by
      rw [← @Nat.cast_lt ℝ]; push_cast; exact hlt1
    have hv2 : (j₂ l).val < (j₁ l).val + 1 := by
      rw [← @Nat.cast_lt ℝ]; push_cast; exact hlt2
    omega
  have hC_union : (⋃ j ∈ (Finset.univ : Finset (Fin m → Fin M)), C j) =
      Set.pi Set.univ (fun l ↦ Set.Ico (0 : ℝ) (s l)) := by
    ext σ
    dsimp only [C]
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_pi, Set.mem_univ,
      Set.mem_Ico, forall_true_left]
    refine ⟨fun ⟨j, hj⟩ l ↦ ⟨?_, (hj l).2.trans_le ?_⟩, fun hσ ↦ ?_⟩
    · exact le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hs l).le) hMR.le) (hj l).1
    · have hMle : (j l : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (j l).isLt
      have hmul : ((j l : ℝ) + 1) * s l ≤ (M : ℝ) * s l :=
        mul_le_mul_of_nonneg_right hMle (hs l).le
      calc ((j l : ℝ) + 1) * s l / M ≤ (M : ℝ) * s l / M :=
            div_le_div_of_nonneg_right hmul hMR.le
        _ = s l := by field_simp [hMR.ne']
    · have hex (l : Fin m) : ∃ r : Fin M,
          (r : ℝ) * s l / M ≤ σ l ∧ σ l < ((r : ℝ) + 1) * s l / M := by
        have hdiv0 : 0 ≤ M * σ l / s l := div_nonneg (mul_nonneg hMR.le (hσ l).1) (hs l).le
        have hdivM : M * σ l / s l < M := by
          rw [div_lt_iff₀ (hs l)]; exact mul_lt_mul_of_pos_left (hσ l).2 hMR
        refine ⟨⟨Nat.floor (M * σ l / s l), by
          rw [← @Nat.cast_lt ℝ]; exact (Nat.floor_le hdiv0).trans_lt hdivM⟩, ?_, ?_⟩
        · have hfl := Nat.floor_le hdiv0
          rw [le_div_iff₀ (hs l)] at hfl; rw [div_le_iff₀ hMR]; linarith
        · have hfl := Nat.lt_floor_add_one (M * σ l / s l)
          rw [div_lt_iff₀ (hs l)] at hfl; rw [lt_div_iff₀ hMR]; linarith
      choose j hj using hex; exact ⟨j, hj⟩
  have hC_vol (j : Fin m → Fin M) : volume.real (C j) = ∏ l : Fin m, (s l / M) := by
    rw [measureReal_def, MeasureTheory.volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr ?_)]
    · ring
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (hs l).le) hMR.le
  have hC_fin (j : Fin m → Fin M) : volume (C j) < ⊤ :=
    (measure_mono (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)).trans_lt
      (volume_pi_Icc_lt_top _ _)
  let lowSet : Finset (Fin m → Fin M) := Finset.univ.filter fun j ↦ ∀ l : Fin m, 0 < (j l).val
  let lowBound (N : ℕ) : ℝ :=
    ∑ j ∈ lowSet, (∏ l : Fin m, (s l / M)) * boxCorr x k β (fun l ↦ (j l : ℝ) * s l / M) N
  let upBound (N : ℕ) : ℝ :=
    ∑ j : Fin m → Fin M,
      (∏ l : Fin m, (s l / M)) * boxCorr x k β (fun l ↦ ((j l : ℝ) + 1) * s l / M) N
  have hIoo_eq (N : ℕ) :
      ∫ σ in Set.pi Set.univ (fun l ↦ Set.Ioo (0 : ℝ) (s l)), boxCorr x k β σ N =
        ∑ j : Fin m → Fin M, ∫ σ in C j, boxCorr x k β σ N := by
    have hae : (Set.pi Set.univ fun l ↦ Set.Ioo (0 : ℝ) (s l)) =ᵐ[volume]
        (Set.pi Set.univ fun l ↦ Set.Ico (0 : ℝ) (s l)) := by
      rw [MeasureTheory.volume_pi]
      exact (MeasureTheory.Measure.pi_Ioo_ae_eq_pi_Icc).trans
        (MeasureTheory.Measure.pi_Ico_ae_eq_pi_Icc).symm
    rw [setIntegral_congr_set hae, ← hC_union]
    exact integral_biUnion_finset Finset.univ (fun j _ ↦ hC_meas j) hC_disj fun j _ ↦
      (integrableOn_boxCorr_pi_Icc x k β _ _ N).mono_set
        (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
  have hbox_le_hi (N : ℕ) :
      ∫ σ in Set.pi Set.univ (fun l ↦ Set.Ioo (0 : ℝ) (s l)), boxCorr x k β σ N ≤ upBound N := by
    rw [hIoo_eq]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hint_j := (integrableOn_boxCorr_pi_Icc x k β (fun l ↦ (j l : ℝ) * s l / M)
      (fun l ↦ ((j l : ℝ) + 1) * s l / M) N).mono_set
        (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
    calc ∫ σ in C j, boxCorr x k β σ N
        ≤ ∫ _ in C j, boxCorr x k β (fun l ↦ ((j l : ℝ) + 1) * s l / M) N :=
          setIntegral_mono_on hint_j (integrableOn_const (hC_fin j).ne) (hC_meas j)
            fun σ hσ ↦ boxCorr_mono x k β (fun l ↦ (hσ l (Set.mem_univ l)).2.le) N
      _ = (∏ l : Fin m, (s l / M)) * boxCorr x k β (fun l ↦ ((j l : ℝ) + 1) * s l / M) N := by
          rw [setIntegral_const, smul_eq_mul, hC_vol j]
  have hlo_le_box (N : ℕ) :
      lowBound N ≤ ∫ σ in Set.pi Set.univ (fun l ↦ Set.Ioo (0 : ℝ) (s l)), boxCorr x k β σ N := by
    rw [hIoo_eq]
    calc lowBound N ≤ ∑ j ∈ lowSet, ∫ σ in C j, boxCorr x k β σ N := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hint_j := (integrableOn_boxCorr_pi_Icc x k β (fun l ↦ (j l : ℝ) * s l / M)
            (fun l ↦ ((j l : ℝ) + 1) * s l / M) N).mono_set
              (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
          calc (∏ l : Fin m, (s l / M)) * boxCorr x k β (fun l ↦ (j l : ℝ) * s l / M) N
              = ∫ _ in C j, boxCorr x k β (fun l ↦ (j l : ℝ) * s l / M) N := by
                rw [setIntegral_const, smul_eq_mul, hC_vol j]
            _ ≤ ∫ σ in C j, boxCorr x k β σ N :=
                setIntegral_mono_on (integrableOn_const (hC_fin j).ne) hint_j (hC_meas j)
                  fun σ hσ ↦ boxCorr_mono x k β (fun l ↦ (hσ l (Set.mem_univ l)).1) N
      _ ≤ ∑ j : Fin m → Fin M, ∫ σ in C j, boxCorr x k β σ N :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
            setIntegral_nonneg (hC_meas j) fun _ _ ↦ boxCorr_nonneg _ _ _ _ _
  have hlo_lim_val :
      (∑ j ∈ lowSet, (∏ l : Fin m, (s l / M)) * ∏ l : Fin m, (2 * ((j l : ℝ) * s l / M))) =
        P_target * (((M : ℝ) + (-1 : ℝ)) / (M : ℝ)) ^ m := by
    have hfull :
        (∑ j ∈ lowSet, (∏ l : Fin m, (s l / M)) * ∏ l : Fin m, (2 * ((j l : ℝ) * s l / M))) =
          ∑ j : Fin m → Fin M,
            (∏ l : Fin m, (s l / M)) * ∏ l : Fin m, (2 * ((j l : ℝ) * s l / M)) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      dsimp only [lowSet] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hj
      obtain ⟨l₀, hl₀⟩ := hj
      have hj0 : (j l₀ : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos hl₀
      have hp0 : (∏ l : Fin m, (2 * ((j l : ℝ) * s l / M))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l₀) (by rw [hj0]; ring)
      rw [hp0, mul_zero]
    have hprod_lo (j : Fin m → Fin M) :
        (∏ l : Fin m, (s l / M)) * ∏ l : Fin m, (2 * ((j l : ℝ) * s l / M)) =
          ∏ l : Fin m, (s l ^ 2 * (2 * (j l : ℝ) / (M : ℝ) ^ 2)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    simp_rw [hfull, hprod_lo]
    rw [← Fintype.prod_sum fun (l : Fin m) (r : Fin M) ↦ s l ^ 2 * (2 * (r : ℝ) / (M : ℝ) ^ 2)]
    have hsum1 : (∑ r : Fin M, (2 * (r : ℝ) / (M : ℝ) ^ 2)) = ((M : ℝ) + (-1 : ℝ)) / (M : ℝ) := by
      have h1 : (∑ r : Fin M, (2 * (r : ℝ) / (M : ℝ) ^ 2)) =
          (2 * ∑ i ∈ Finset.range M, (i : ℝ)) / (M : ℝ) ^ 2 := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      have hcast : 2 * ∑ i ∈ Finset.range M, (i : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
        have h := congrArg (Nat.cast (R := ℝ)) (two_mul_sum_range M)
        simpa [Nat.cast_sub hM1] using h
      rw [h1, hcast]; field_simp [hMR.ne']; ring
    rw [Finset.prod_congr rfl fun l _ ↦ by rw [← Finset.mul_sum, hsum1],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hup_lim_val :
      (∑ j : Fin m → Fin M,
          (∏ l : Fin m, (s l / M)) * ∏ l : Fin m, (2 * (((j l : ℝ) + 1) * s l / M))) =
        P_target * (((M : ℝ) + (1 : ℝ)) / (M : ℝ)) ^ m := by
    have hprod_up (j : Fin m → Fin M) :
        (∏ l : Fin m, (s l / M)) * ∏ l : Fin m, (2 * (((j l : ℝ) + 1) * s l / M)) =
          ∏ l : Fin m, (s l ^ 2 * (2 * ((j l : ℝ) + 1) / (M : ℝ) ^ 2)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    simp_rw [hprod_up]
    rw [← Fintype.prod_sum fun (l : Fin m) (r : Fin M) ↦
      s l ^ 2 * (2 * ((r : ℝ) + 1) / (M : ℝ) ^ 2)]
    have hsum1 : (∑ r : Fin M, (2 * ((r : ℝ) + 1) / (M : ℝ) ^ 2)) = ((M : ℝ) + 1) / (M : ℝ) := by
      have h1 : (∑ r : Fin M, (2 * ((r : ℝ) + 1) / (M : ℝ) ^ 2)) =
          (2 * ∑ i ∈ Finset.range M, ((i : ℝ) + 1)) / (M : ℝ) ^ 2 := by
        rw [← Finset.sum_div, ← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun n ↦ (n : ℝ) + 1) M]
      have hcast : 2 * ∑ i ∈ Finset.range M, ((i : ℝ) + 1) = (M : ℝ) * ((M : ℝ) + 1) := by
        have h := congrArg (Nat.cast (R := ℝ)) (two_mul_sum_range_succ M)
        simpa using h
      rw [h1, hcast]; field_simp [hMR.ne']
    rw [Finset.prod_congr rfl fun l _ ↦ by rw [← Finset.mul_sum, hsum1],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlo_tend : Filter.Tendsto lowBound Filter.atTop
      (nhds (P_target * (((M : ℝ) + (-1 : ℝ)) / (M : ℝ)) ^ m)) :=
    hlo_lim_val ▸ tendsto_finsetSum _ fun j hj ↦ (hbox _ fun l ↦ div_pos (mul_pos
      (by exact_mod_cast (Finset.mem_filter.mp hj).2 l) (hs l)) hMR).const_mul _
  have hup_tend : Filter.Tendsto upBound Filter.atTop
      (nhds (P_target * (((M : ℝ) + (1 : ℝ)) / (M : ℝ)) ^ m)) :=
    hup_lim_val ▸ tendsto_finsetSum _ fun j _ ↦ (hbox _ fun l ↦ div_pos (mul_pos
      (by positivity : (0 : ℝ) < (j l : ℝ) + 1) (hs l)) hMR).const_mul _
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlo_tend) (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hup_tend) (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := abs_lt.mp (hN₁ N ((le_max_left N₁ N₂).trans hN))
  have h2 := abs_lt.mp (hN₂ N ((le_max_right N₁ N₂).trans hN))
  have hloN := hlo_le_box N; have hhiN := hbox_le_hi N
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_setIntegral_boxCorr_pi_Icc (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (hint : ∀ s : Fin (k - 1) → ℝ, (∀ l, 0 < s l) →
      Filter.Tendsto
        (fun N : ℕ ↦ ∫ σ in Set.pi Set.univ (fun l ↦ Set.Ioo 0 (s l)), boxCorr x k β σ N)
        Filter.atTop (nhds (∏ l : Fin (k - 1), s l ^ 2)))
    {a b : Fin (k - 1) → ℝ} (ha : ∀ l, 0 < a l) (hab : ∀ l, a l < b l) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∫ σ in Set.pi Set.univ (fun l ↦ Set.Icc (a l) (b l)), boxCorr x k β σ N)
      Filter.atTop (nhds (∏ l : Fin (k - 1), (b l ^ 2 - a l ^ 2))) := by
  simp_rw [setIntegral_boxCorr_pi_Icc x k β (fun l ↦ (ha l).le) hab]
  have hsum : (∏ l : Fin (k - 1), (b l ^ 2 - a l ^ 2)) =
      ∑ P : Finset (Fin (k - 1)), (-1 : ℝ) ^ P.card *
        ∏ l : Fin (k - 1), (if l ∈ P then a l else b l) ^ 2 := by
    rw [prod_sub_eq_sum_powerset]; refine Finset.sum_congr rfl fun P _ ↦ ?_
    congr 1; exact Finset.prod_congr rfl fun l _ ↦ by split_ifs <;> rfl
  rw [hsum]
  exact tendsto_finsetSum _ fun P _ ↦ (hint _ fun l ↦ by
    split_ifs <;> [exact ha l; exact (ha l).trans (hab l)]).const_mul _

private lemma boxCorr_iff_integral_bwd (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β : ℝ)
    (hint : ∀ s : Fin (k - 1) → ℝ, (∀ l, 0 < s l) →
      Filter.Tendsto
        (fun N : ℕ ↦ ∫ σ in Set.pi Set.univ (fun l ↦ Set.Ioo 0 (s l)), boxCorr x k β σ N)
        Filter.atTop (nhds (∏ l : Fin (k - 1), s l ^ 2)))
    (s : Fin (k - 1) → ℝ) (hs : ∀ l, 0 < s l) :
    Filter.Tendsto (fun N : ℕ ↦ boxCorr x k β s N) Filter.atTop
      (nhds (∏ l : Fin (k - 1), 2 * s l)) := by
  have hm_nonempty : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let smin : ℝ := Finset.univ.inf' hm_nonempty s
  have hsmin : 0 < smin := (Finset.lt_inf'_iff hm_nonempty).mpr fun l _ ↦ hs l
  let T : ℝ := ∏ l : Fin (k - 1), 2 * s l
  have hlo_cont : Filter.Tendsto (fun ε : ℝ ↦ ∏ l : Fin (k - 1), (2 * s l - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have h0 : (∏ l : Fin (k - 1), (2 * s l - 0)) = T := by simp [T]
    exact h0 ▸ (Continuous.continuousWithinAt (by fun_prop))
  have hhi_cont : Filter.Tendsto (fun ε : ℝ ↦ ∏ l : Fin (k - 1), (2 * s l + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have h0 : (∏ l : Fin (k - 1), (2 * s l + 0)) = T := by simp [T]
    exact h0 ▸ (Continuous.continuousWithinAt (by fun_prop))
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hmem0 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have hev_lt : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < smin :=
    nhdsWithin_le_nhds (Iio_mem_nhds hsmin)
  have hev_lo : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      T - δ / 2 < ∏ l : Fin (k - 1), (2 * s l - ε) :=
    hlo_cont.eventually (Ioi_mem_nhds (by linarith))
  have hev_hi : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∏ l : Fin (k - 1), (2 * s l + ε) < T + δ / 2 :=
    hhi_cont.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨ε, hε, hε_lt, hlo_gt, hhi_lt⟩ :=
    (hmem0.and (hev_lt.and (hev_lo.and hev_hi))).exists
  have hεm : 0 < ε ^ (k - 1) := pow_pos hε (k - 1)
  let B_lo : Set (Fin (k - 1) → ℝ) := Set.pi Set.univ fun l ↦ Set.Icc (s l - ε) (s l)
  let B_hi : Set (Fin (k - 1) → ℝ) := Set.pi Set.univ fun l ↦ Set.Icc (s l) (s l + ε)
  have hvol (a b : Fin (k - 1) → ℝ) (hab : ∀ l, b l - a l = ε) :
      volume.real (Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)) = ε ^ (k - 1) ∧
      volume (Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)) < ⊤ := by
    refine ⟨?_, volume_pi_Icc_lt_top a b⟩
    rw [measureReal_def, Set.pi_univ_Icc,
      Real.volume_Icc_pi_toReal (fun l ↦ by linarith [hab l])]
    simp [hab]
  obtain ⟨hB_lo_vol, hB_lo_fin⟩ := hvol (fun l ↦ s l - ε) s (fun _ ↦ by ring)
  obtain ⟨hB_hi_vol, hB_hi_fin⟩ := hvol s (fun l ↦ s l + ε) (fun _ ↦ by ring)
  have hlo_ineq (N : ℕ) :
      (ε ^ (k - 1))⁻¹ * ∫ σ in B_lo, boxCorr x k β σ N ≤ boxCorr x k β s N := by
    have hmono := setIntegral_mono_on (integrableOn_boxCorr_pi_Icc x k β _ _ N)
      (integrableOn_const hB_lo_fin.ne) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun σ hσ ↦ boxCorr_mono x k β (fun l ↦ (hσ l (Set.mem_univ l)).2) N
    rw [setIntegral_const, smul_eq_mul, hB_lo_vol] at hmono; exact (inv_mul_le_iff₀ hεm).mpr hmono
  have hhi_ineq (N : ℕ) :
      boxCorr x k β s N ≤ (ε ^ (k - 1))⁻¹ * ∫ σ in B_hi, boxCorr x k β σ N := by
    have hmono := setIntegral_mono_on (integrableOn_const hB_hi_fin.ne)
      (integrableOn_boxCorr_pi_Icc x k β _ _ N) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun σ hσ ↦ boxCorr_mono x k β (fun l ↦ (hσ l (Set.mem_univ l)).1) N
    rw [setIntegral_const, smul_eq_mul, hB_hi_vol] at hmono; exact (le_inv_mul_iff₀ hεm).mpr hmono
  have hlo_lim :
      Filter.Tendsto (fun N : ℕ ↦ (ε ^ (k - 1))⁻¹ * ∫ σ in B_lo, boxCorr x k β σ N)
        Filter.atTop (nhds (∏ l : Fin (k - 1), (2 * s l - ε))) := by
    have ha : ∀ l : Fin (k - 1), 0 < s l - ε := fun l ↦
      sub_pos.mpr (hε_lt.trans_le (Finset.inf'_le s (Finset.mem_univ l)))
    have ht := (tendsto_setIntegral_boxCorr_pi_Icc x k β hint ha
      (fun l ↦ sub_lt_self (s l) hε)).const_mul (ε ^ (k - 1))⁻¹
    have hfac : (∏ l : Fin (k - 1), (s l ^ 2 - (s l - ε) ^ 2)) =
        ε ^ (k - 1) * ∏ l : Fin (k - 1), (2 * s l - ε) := by
      rw [Finset.prod_congr rfl fun _ _ ↦ show s _ ^ 2 - (s _ - ε) ^ 2 = ε * (2 * s _ - ε) by
        ring, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rwa [hfac, inv_mul_cancel_left₀ hεm.ne'] at ht
  have hhi_lim :
      Filter.Tendsto (fun N : ℕ ↦ (ε ^ (k - 1))⁻¹ * ∫ σ in B_hi, boxCorr x k β σ N)
        Filter.atTop (nhds (∏ l : Fin (k - 1), (2 * s l + ε))) := by
    have ht := (tendsto_setIntegral_boxCorr_pi_Icc x k β hint hs
      (fun l ↦ lt_add_of_pos_right (s l) hε)).const_mul (ε ^ (k - 1))⁻¹
    have hfac : (∏ l : Fin (k - 1), ((s l + ε) ^ 2 - s l ^ 2)) =
        ε ^ (k - 1) * ∏ l : Fin (k - 1), (2 * s l + ε) := by
      rw [Finset.prod_congr rfl fun _ _ ↦ show (s _ + ε) ^ 2 - s _ ^ 2 = ε * (2 * s _ + ε) by
        ring, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rwa [hfac, inv_mul_cancel_left₀ hεm.ne'] at ht
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlo_lim) (δ / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhi_lim) (δ / 2) (by linarith)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := abs_lt.mp (hN₁ N ((le_max_left N₁ N₂).trans hN))
  have h2 := abs_lt.mp (hN₂ N ((le_max_right N₁ N₂).trans hN))
  have hloN := hlo_ineq N; have hhiN := hhi_ineq N
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Equivalence between $(k, \beta)$-Poissonian box correlations and convergence of the box-volume
integral of `boxCorr` over `∏ l, (0, s l)` for $k \ge 2$. -/
theorem hasPoissonianBoxCorr_iff_integral (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β : ℝ) :
    HasPoissonianBoxCorr x k β ↔
      ∀ s : Fin (k - 1) → ℝ, (∀ l, 0 < s l) →
        Filter.Tendsto
          (fun N : ℕ ↦
            ∫ σ in Set.pi Set.univ (fun l ↦ Set.Ioo 0 (s l)), boxCorr x k β σ N)
          Filter.atTop (nhds (∏ l : Fin (k - 1), s l ^ 2)) :=
  ⟨fun h s hs ↦ boxCorr_iff_integral_fwd x k β h s hs,
   fun h s hs ↦ boxCorr_iff_integral_bwd x hk β h s hs⟩

/-- Closed-box variant of `hasPoissonianBoxCorr_iff_integral`: equivalence between
$(k, \beta)$-Poissonian box correlations and convergence of the integral of `boxCorr` over
`∏ l, [0, s l]` for $k \ge 2$. -/
theorem hasPoissonianBoxCorr_iff_integral_Icc (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β : ℝ) :
    HasPoissonianBoxCorr x k β ↔
      ∀ s : Fin (k - 1) → ℝ, (∀ l, 0 < s l) →
        Filter.Tendsto
          (fun N : ℕ ↦
            ∫ σ in Set.pi Set.univ (fun l ↦ Set.Icc 0 (s l)), boxCorr x k β σ N)
          Filter.atTop (nhds (∏ l : Fin (k - 1), s l ^ 2)) := by
  rw [hasPoissonianBoxCorr_iff_integral x hk β]
  refine forall₂_congr fun s _ ↦ ?_
  simp_rw [setIntegral_boxCorr_pi_Icc_zero_eq_Ioo]

end Papers.arxiv_2312_11105
