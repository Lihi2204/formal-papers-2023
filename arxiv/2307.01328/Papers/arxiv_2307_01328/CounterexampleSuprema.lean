module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Alvarez, Cristine Pinto, "A maximal
   inequality for local empirical processes under weak dependence", arXiv:2307.01328 (v1),
   https://arxiv.org/abs/2307.01328. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01328.Defs
public import Papers.arxiv_2307_01328.LazyGraphWalk
public import PaperLib.Probability.Moments.OrliczPsiNorm

import Mathlib.Probability.Moments.Variance

/-!
# Suprema Measurability and Orlicz Lower Bounds (`arXiv:2307.01328v1`)

Defines the supremum variables appearing in `Lemma 1` (`\label{lemma_maximal}`, lines 189–205)
and `Theorem 1` (`\label{theorem_main}`, lines 95–114) of Luis Alvarez and Cristine Pinto, *"A
maximal inequality for local empirical processes under weak dependence"* (`arXiv:2307.01328v1`),
reduces them on the expander-walk counterexample space (`LazyGraphWalk.lean`) to countable suprema
over rationals and vertices to establish measurability and `MemOrliczPsi 1`, and proves
$\Omega(\sqrt{n})$ $\psi_1$-Orlicz lower bounds under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) only.

## Main declarations

- `Papers.arxiv_2307_01328.lemmaSupVar`, `Papers.arxiv_2307_01328.thmSupVar`: supremum
  variables appearing in `Lemma 1` and `Theorem 1`, with `_def` expansion lemmas.
- `Papers.arxiv_2307_01328.chebyshev_unifCoord_indicator_sum_ge`: Chebyshev tail lower bound for
  i.i.d. $\mathrm{Unif}[0, 1]$ indicator sums under `walkSpaceMeasure`.
- `Papers.arxiv_2307_01328.lemma_lhs_ge`, `Papers.arxiv_2307_01328.thm_lhs_ge`:
  $\Omega(\sqrt{n})$ $\psi_1$-Orlicz lower bounds on the expander-walk counterexample space.

## Source correspondence

- `document.tex` (`\label{lemma_maximal}`, lines 189–205):
  `lemmaSupVar`, `lemma_lhs_ge`.
- `document.tex` (`\label{theorem_main}`, lines 95–114):
  `thmSupVar`, `thm_lhs_ge`.

## Formalization Notes

See `README.md#formalization-notes`. This module provides the $\psi_1$-Orlicz lower bounds
used in `Counterexample.lean` to refute `\label{lemma_maximal}` and `\label{theorem_main}`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2307_01328

section SupremaDefinitions

variable {Ω 𝒵 : Type*} [MeasurableSpace Ω]

/-- Supremum variable $\sup_{u \in [0, 1],\, f \in \mathcal{F}} |Z_n(u, f) - Z_n(\Pi_K(u), f)|$
appearing on the left-hand side of `Lemma 1` (`lemma_maximal`). -/
noncomputable def lemmaSupVar (P : Measure Ω) (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (ℱ : Set (𝒵 → ℝ)) (n K : ℕ) (ω : Ω) : ℝ :=
  ⨆ u ∈ Set.Icc (0 : ℝ) 1, ⨆ f ∈ ℱ,
    |uniformLocalizedProcess P U Z n u f ω -
      uniformLocalizedProcess P U Z n (dyadicProj K u) f ω|

/-- Definitional expansion of `lemmaSupVar`. -/
lemma lemmaSupVar_def (P : Measure Ω) (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (ℱ : Set (𝒵 → ℝ)) (n K : ℕ) (ω : Ω) :
    lemmaSupVar P U Z ℱ n K ω =
      ⨆ u ∈ Set.Icc (0 : ℝ) 1, ⨆ f ∈ ℱ,
        |uniformLocalizedProcess P U Z n u f ω -
          uniformLocalizedProcess P U Z n (dyadicProj K u) f ω| := by
  rw [lemmaSupVar]

/-- Supremum variable $\sup_{x \in \mathbb{R},\, h \in [a_n, b_n),\, f \in \mathcal{F}}
|S_n(x, f; h) - \mathbb{E}_P[S_n(x, f; h)]|$ appearing on the left-hand side of `Theorem 1`
(`theorem_main`). -/
noncomputable def thmSupVar (P : Measure Ω) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (ℱ : Set (𝒵 → ℝ)) (n : ℕ) (an bn : ℝ) (ω : Ω) : ℝ :=
  ⨆ x : ℝ, ⨆ h ∈ Set.Ico an bn, ⨆ f ∈ ℱ,
    |centeredLocalEmpiricalProcess P X Z n x f h ω|

/-- Definitional expansion of `thmSupVar`. -/
lemma thmSupVar_def (P : Measure Ω) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (ℱ : Set (𝒵 → ℝ)) (n : ℕ) (an bn : ℝ) (ω : Ω) :
    thmSupVar P X Z ℱ n an bn ω =
      ⨆ x : ℝ, ⨆ h ∈ Set.Ico an bn, ⨆ f ∈ ℱ,
        |centeredLocalEmpiricalProcess P X Z n x f h ω| := by
  rw [thmSupVar]

end SupremaDefinitions

section ChebyshevIndicatorLower

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} :
    (∀ i ∈ s, Integrable (f i) μ) → Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert i s hi ih =>
      intro hf
      have hsum : (fun ω ↦ ∑ j ∈ insert i s, f j ω) =
          fun ω ↦ f i ω + ∑ j ∈ s, f j ω := funext fun ω ↦ Finset.sum_insert hi
      rw [hsum]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} :
    (∀ i ∈ s, Integrable (f i) μ) →
      ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert i s hi ih =>
      intro hf
      have hf_i : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
      have hf_s : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hsum_int : Integrable (fun ω ↦ ∑ j ∈ s, f j ω) μ :=
        integrable_finset_sum_real s hf_s
      simp_rw [Finset.sum_insert hi]
      rw [integral_add hf_i hsum_int, ih hf_s]

private lemma memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hsum : (fun ω ↦ ∑ j ∈ insert i s, f j ω) =
          (fun ω ↦ f i ω + ∑ j ∈ s, f j ω) := funext fun ω ↦ Finset.sum_insert hi
      rw [hsum]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma abs_indicator_one_le (S : Set ℝ) (x : ℝ) :
    |S.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]; norm_num
  · rw [Set.indicator_of_notMem hx]; norm_num

private lemma inv_sqrt_mul_self {a : ℝ} (ha : 0 < a) : (Real.sqrt a)⁻¹ * a = Real.sqrt a := by
  rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr ha).ne', Real.mul_self_sqrt ha.le]

private lemma two_div_sqrt_mul_self {a : ℝ} (ha : 0 < a) :
    (2 / Real.sqrt a) * a = 2 * Real.sqrt a := by
  rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr ha).ne', mul_assoc,
    Real.mul_self_sqrt ha.le]

private lemma mul_div_sqrt_self {c a : ℝ} (ha : 0 < a) :
    c * a / Real.sqrt a = c * Real.sqrt a := by
  rw [div_eq_iff (Real.sqrt_pos.mpr ha).ne', mul_assoc, Real.mul_self_sqrt ha.le]

private lemma mul_sqrt_div_self {c a : ℝ} (ha : 0 < a) :
    c * Real.sqrt a / a = c / Real.sqrt a := by
  rw [div_eq_div_iff ha.ne' (Real.sqrt_pos.mpr ha).ne', mul_assoc, Real.mul_self_sqrt ha.le]

private lemma inv_sqrt_nh_le {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 1 / 4 ≤ h) :
    (Real.sqrt ((n : ℝ) * h))⁻¹ ≤ 2 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnh : (n : ℝ) / 4 ≤ (n : ℝ) * h := by nlinarith
  have hs1 : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) * h) := by
    rw [show Real.sqrt (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 4) by
      rw [Real.sqrt_div hn_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt hnh
  rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr hn_pos)]
  linarith

private lemma measureReal_inter_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Set Ω} (hB : ∀ᵐ ω ∂P, ω ∈ B) : P.real (A ∩ B) = P.real A := by
  have hnull : P (A \ B) = 0 := measure_mono_null (fun _ h ↦ h.2) (ae_iff.mp hB)
  rw [Measure.real_def, Measure.real_def]
  congr 1
  exact le_antisymm (measure_mono Set.inter_subset_left) <|
    (measure_mono (show A ⊆ (A ∩ B) ∪ (A \ B) from fun ω h ↦ by
      by_cases hb : ω ∈ B <;> [exact Or.inl ⟨h, hb⟩; exact Or.inr ⟨h, hb⟩])).trans
      ((measure_union_le _ _).trans (by rw [hnull, add_zero]))

/-- Chebyshev lower bound for i.i.d. `Unif[0, 1]` indicator sums under `walkSpaceMeasure`:
for `8 ≤ n` and measurable `S : Set ℝ`, at least half of all sample paths satisfy
`∑ i < n, 1_S(U_i) ≥ n * P(U_0 ∈ S) - n / 4`. -/
theorem chebyshev_unifCoord_indicator_sum_ge {m n : ℕ} [Nonempty (Fin m)] (hn : 8 ≤ n)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (1 / 2 : ℝ) ≤
      (walkSpaceMeasure G hdeg).real
        {ω | (n : ℝ) * (TauCeti.Probability.uniformMeasure 0 1).real S - (n : ℝ) / 4 ≤
          ∑ i ∈ Finset.range n, S.indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω)} := by
  let P := walkSpaceMeasure G hdeg
  let p := (TauCeti.Probability.uniformMeasure 0 1).real S
  let Y : ℕ → ((ℕ → Fin m) × (ℕ → ℝ)) → ℝ := fun i ω ↦
    S.indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω)
  let W : ((ℕ → Fin m) × (ℕ → ℝ)) → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, Y i ω
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    (measurable_const.indicator hS).comp (measurable_unifCoord i)
  have hY_memLp : ∀ i, MemLp (Y i) 2 P := fun i ↦
    MemLp.of_bound (hY_meas i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_indicator_one_le S (unifCoord i ω))
  have hY_mean : ∀ i, P[Y i] = p := fun i ↦ by
    change ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω) ∂P = p
    rw [← MeasureTheory.integral_map (measurable_unifCoord i).aemeasurable
        (measurable_const.indicator hS).aestronglyMeasurable,
      (hasLaw_unifCoord G hdeg i).map_eq]
    exact MeasureTheory.integral_indicator_one hS
  have hY_sq : ∀ i ω, (Y i ω) ^ 2 = Y i ω := fun i ω ↦ by
    dsimp only [Y]
    by_cases hω : unifCoord i ω ∈ S
    · rw [Set.indicator_of_mem hω, one_pow]
    · rw [Set.indicator_of_notMem hω]; norm_num
  have hY_var : ∀ i, Var[Y i; P] ≤ 1 / 4 := fun i ↦ by
    rw [ProbabilityTheory.variance_eq_sub (hY_memLp i),
      show (Y i) ^ 2 = Y i from funext (hY_sq i), hY_mean i]
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hY_cov_zero : ∀ {i j : ℕ}, i ≠ j → cov[Y i, Y j; P] = 0 := fun {i j} hij ↦
    (((iIndepFun_unifCoord G hdeg).indepFun hij).comp
      (measurable_const.indicator hS) (measurable_const.indicator hS)).covariance_eq_zero
      (hY_memLp i) (hY_memLp j)
  have hW_memLp : MemLp W 2 P := memLp_finset_sum_fun (Finset.range n) fun i _ ↦ hY_memLp i
  have hW_mean : P[W] = (n : ℝ) * p := by
    change ∫ ω, ∑ i ∈ Finset.range n, Y i ω ∂P = (n : ℝ) * p
    rw [integral_finset_sum_real _ fun i _ ↦ (hY_memLp i).integrable one_le_two]
    simp_rw [hY_mean]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hW_var : Var[W; P] ≤ (n : ℝ) / 4 := by
    change Var[fun ω ↦ ∑ i ∈ Finset.range n, Y i ω; P] ≤ (n : ℝ) / 4
    rw [ProbabilityTheory.variance_fun_sum' fun i _ ↦ hY_memLp i]
    calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cov[Y i, Y j; P]
        = ∑ i ∈ Finset.range n, cov[Y i, Y i; P] :=
          Finset.sum_congr rfl fun i hi ↦
            Finset.sum_eq_single i (fun _ _ hji ↦ hY_cov_zero hji.symm) fun hni ↦ absurd hi hni
      _ = ∑ i ∈ Finset.range n, Var[Y i; P] :=
          Finset.sum_congr rfl fun i _ ↦
            ProbabilityTheory.covariance_self (hY_meas i).aemeasurable
      _ ≤ ∑ _ ∈ Finset.range n, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hY_var i
      _ = (n : ℝ) / 4 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcheb : P {ω | (n : ℝ) / 4 ≤ |W ω - P[W]|} ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    refine (ProbabilityTheory.meas_ge_le_variance_div_sq hW_memLp (by positivity)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    calc Var[W; P] / ((n : ℝ) / 4) ^ 2
        ≤ ((n : ℝ) / 4) / ((n : ℝ) / 4) ^ 2 := div_le_div_of_nonneg_right hW_var (sq_nonneg _)
      _ = 4 / (n : ℝ) := by field_simp
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hn_pos zero_lt_two]
          have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
  let A : Set ((ℕ → Fin m) × (ℕ → ℝ)) := {ω | (n : ℝ) * p - (n : ℝ) / 4 ≤ W ω}
  have hW_meas : Measurable W := Finset.measurable_sum _ fun i _ ↦ hY_meas i
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hW_meas
  have hsub : Aᶜ ⊆ {ω | (n : ℝ) / 4 ≤ |W ω - P[W]|} := fun ω (hω : ω ∈ Aᶜ) ↦ by
    have hlt : W ω < (n : ℝ) * p - (n : ℝ) / 4 := not_le.mp hω
    change (n : ℝ) / 4 ≤ |W ω - P[W]|
    rw [hW_mean, abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  have hAc_le : P.real Aᶜ ≤ 1 / 2 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hcheb)).trans
      (by simp)
  have hA_eq : P.real A = 1 - P.real Aᶜ := by
    have := MeasureTheory.probReal_compl_eq_one_sub (μ := P) hA_meas
    linarith
  linarith

private lemma uniformMeasure_real_Iic_three_quarters :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic (3 / 4 : ℝ)) = 3 / 4 := by
  have hinter : Set.Iic (3 / 4 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 (3 / 4) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans (by norm_num)⟩⟩
  rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
  norm_num

private lemma uniformMeasure_real_Icc_quarter_three_quarters :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Icc (1 / 4 : ℝ) (3 / 4)) = 1 / 2 := by
  have hinter : Set.Icc (1 / 4 : ℝ) (3 / 4) ∩ Set.Ioc 0 1 = Set.Icc (1 / 4) (3 / 4) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith [h.1], by linarith [h.2]⟩⟩
  rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Icc]
  norm_num

end ChebyshevIndicatorLower

section SupremaMeasurabilityAndOrlicz

private lemma iSup_mem_nonneg {ι : Type*} (s : Set ι) {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) :
    0 ≤ ⨆ i ∈ s, g i := by
  by_cases hne : Nonempty ι
  · by_cases hs : s.Nonempty
    · by_cases hbdd : BddAbove (Set.range fun i ↦ ⨆ (_ : i ∈ s), g i)
      · obtain ⟨i₀, hi₀⟩ := hs
        exact (show 0 ≤ ⨆ (_ : i₀ ∈ s), g i₀ by simp [hi₀, hg i₀]).trans (le_ciSup hbdd i₀)
      · rw [iSup, Real.sSup_of_not_bddAbove hbdd]
    · simp [Set.not_nonempty_iff_eq_empty.mp hs]
  · rw [not_nonempty_iff] at hne
    simp

private lemma iSup_mem_le {ι : Type*} [Nonempty ι] (s : Set ι) {g : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i ∈ s, g i ≤ B) : ⨆ i ∈ s, g i ≤ B := by
  refine ciSup_le fun i ↦ ?_
  by_cases hi : i ∈ s
  · simpa [hi] using hg i hi
  · simpa [hi] using hB

private lemma bddAbove_iSup_mem {ι : Type*} (s : Set ι) {g : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i ∈ s, g i ≤ B) : BddAbove (Set.range fun i ↦ ⨆ (_ : i ∈ s), g i) :=
  ⟨B, Set.forall_mem_range.mpr fun i ↦ by by_cases hi : i ∈ s <;> simp [hi, hg, hB]⟩

private lemma le_iSup_mem {ι : Type*} {s : Set ι} {g : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i ∈ s, g i ≤ B) {i₀ : ι} (hi₀ : i₀ ∈ s) : g i₀ ≤ ⨆ i ∈ s, g i := by
  have : Nonempty ι := ⟨i₀⟩
  have h1 : g i₀ = ⨆ (_ : i₀ ∈ s), g i₀ := by simp [hi₀]
  rw [h1]
  exact le_ciSup (bddAbove_iSup_mem s hB hg) i₀

private noncomputable def ballInd {m : ℕ} (G : SimpleGraph (Fin m)) (r : ℕ) (v : Fin m) :
    Fin m → ℝ :=
  ({w : Fin m | G.edist v w ≤ (r : ℕ∞)}).indicator 1

private lemma abs_integral_le_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hm : Measurable g) {B : ℝ} (hg : ∀ x, |g x| ≤ B) :
    |∫ x, g x ∂μ| ≤ B :=
  abs_integral_le_integral_abs.trans <|
    (integral_mono
      (Integrable.of_bound hm.aestronglyMeasurable B
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg x)).abs
      (integrable_const B) hg).trans (by rw [integral_const, probReal_univ, one_smul])

private lemma uniformLocalizedProcess_abs_le {m : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (n : ℕ) (u : ℝ)
    {f : Fin m → ℝ} (hf : ∀ z, |f z| ≤ 1) (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    |uniformLocalizedProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
      (walkCoord (m := m)) n u f ω| ≤ 2 * Real.sqrt (n : ℝ) := by
  let P := walkSpaceMeasure G hdeg
  rw [uniformLocalizedProcess_def, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : ∀ ω',
        |(Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (unifCoord 0 ω') * f (walkCoord 0 ω')| ≤ 1 :=
      fun _ ↦ by
        rw [abs_mul]
        exact (mul_le_mul (abs_indicator_one_le _ _) (hf _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
    have h1' : ∀ i ω',
        |(Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω') * f (walkCoord i ω')| ≤ 1 :=
      fun i ω' ↦ by
        rw [abs_mul]
        exact (mul_le_mul (abs_indicator_one_le _ _) (hf _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
    have hterm : ∀ i,
        |(Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω) * f (walkCoord i ω) -
          ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω') *
            f (walkCoord i ω') ∂P| ≤ 2 := fun i ↦ by
      have hm : Measurable fun ω' ↦
          (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω') * f (walkCoord i ω') :=
        ((measurable_const.indicator measurableSet_Iic).comp (measurable_unifCoord i)).mul
          (Measurable.of_discrete.comp (measurable_walkCoord i))
      exact (abs_sub _ _).trans
        (add_le_add (h1' i ω) (abs_integral_le_of_bound hm (h1' i))) |>.trans_eq (by norm_num)
    have hsum : |∑ i ∈ Finset.range n,
        ((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω) * f (walkCoord i ω) -
          ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω') *
            f (walkCoord i ω') ∂P)| ≤ 2 * (n : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq <| by
      rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, inv_sqrt_mul_self hn_pos]

private lemma uniformLocalizedProcess_diff_abs_le {m r : ℕ} [Nonempty (Fin m)]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20)
    (n : ℕ) (u v : ℝ) {f : Fin m → ℝ} (hf : f ∈ ballIndicatorClass G r)
    (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    |uniformLocalizedProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
      (walkCoord (m := m)) n u f ω -
      uniformLocalizedProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
        (walkCoord (m := m)) n v f ω| ≤ 4 * Real.sqrt (n : ℝ) :=
  (abs_sub _ _).trans (add_le_add
    (uniformLocalizedProcess_abs_le G hdeg n u (ballIndicatorClass_abs_le_one hf) ω)
    (uniformLocalizedProcess_abs_le G hdeg n v (ballIndicatorClass_abs_le_one hf) ω))
    |>.trans_eq (by ring)

private lemma lemmaSupVar_le {m r : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (n K : ℕ)
    (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    lemmaSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (ballIndicatorClass G r) n K ω ≤ 4 * Real.sqrt (n : ℝ) := by
  rw [lemmaSupVar_def]
  exact iSup_mem_le (Set.Icc (0 : ℝ) 1) (by positivity) fun u _ ↦
    iSup_mem_le (ballIndicatorClass G r) (by positivity) fun f hf ↦
      uniformLocalizedProcess_diff_abs_le G hdeg n u (dyadicProj K u) hf ω

private lemma lemmaSupVar_nonneg {m r : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (n K : ℕ) (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    0 ≤ lemmaSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (ballIndicatorClass G r) n K ω := by
  rw [lemmaSupVar_def]
  exact iSup_mem_nonneg _ fun _ ↦ iSup_mem_nonneg _ fun _ ↦ abs_nonneg _

private lemma measurable_localEmpiricalProcess {m : ℕ} (n : ℕ) (x : ℝ) (f : Fin m → ℝ) (h : ℝ) :
    Measurable (localEmpiricalProcess (unifCoord (m := m)) (walkCoord (m := m)) n x f h) := by
  change Measurable fun ω ↦ (Real.sqrt ((n : ℝ) * h))⁻¹ * ∑ i ∈ Finset.range n,
    (Set.Icc (x - h) (x + h)).indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω) * f (walkCoord i ω)
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    ((measurable_const.indicator measurableSet_Icc).comp (measurable_unifCoord i)).mul
      (Measurable.of_discrete.comp (measurable_walkCoord i)))

private lemma localEmpiricalProcess_abs_le {m : ℕ} (n : ℕ) (x : ℝ) {h : ℝ} (hh : 1 / 4 ≤ h)
    {f : Fin m → ℝ} (hf : ∀ z, |f z| ≤ 1) (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    |localEmpiricalProcess (unifCoord (m := m)) (walkCoord (m := m)) n x f h ω| ≤
      2 * Real.sqrt (n : ℝ) := by
  rw [localEmpiricalProcess_def, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsum : |∑ i ∈ Finset.range n, (Set.Icc (x - h) (x + h)).indicator (fun _ ↦ (1 : ℝ))
        (unifCoord i ω) * f (walkCoord i ω)| ≤ (n : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i, |(Set.Icc (x - h) (x + h)).indicator (fun _ ↦ (1 : ℝ))
          (unifCoord i ω) * f (walkCoord i ω)| ≤ 1 := fun i ↦ by
        rw [abs_mul]
        exact (mul_le_mul (abs_indicator_one_le _ _) (hf _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one])
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (mul_le_mul (inv_sqrt_nh_le hn hh) hsum (abs_nonneg _) (by positivity)).trans_eq
      (two_div_sqrt_mul_self hn_pos)

private lemma centeredLocalEmpiricalProcess_abs_le {m r : ℕ} [Nonempty (Fin m)]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20)
    (n : ℕ) (x : ℝ) {h : ℝ} (hh : 1 / 4 ≤ h) {f : Fin m → ℝ} (hf : f ∈ ballIndicatorClass G r)
    (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    |centeredLocalEmpiricalProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
      (walkCoord (m := m)) n x f h ω| ≤ 4 * Real.sqrt (n : ℝ) := by
  rw [centeredLocalEmpiricalProcess_def]
  have h1 := localEmpiricalProcess_abs_le n x hh (ballIndicatorClass_abs_le_one hf) ω
  have h2 := abs_integral_le_of_bound (μ := walkSpaceMeasure G hdeg)
    (measurable_localEmpiricalProcess n x f h)
    (localEmpiricalProcess_abs_le n x hh (ballIndicatorClass_abs_le_one hf))
  exact (abs_sub _ _).trans (by linarith)

private lemma thmSupVar_le {m r : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (n : ℕ)
    (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    thmSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (ballIndicatorClass G r) n (1 / 4) (1 / 2) ω ≤ 4 * Real.sqrt (n : ℝ) := by
  rw [thmSupVar_def]
  exact ciSup_le fun x ↦ iSup_mem_le (Set.Ico (1 / 4 : ℝ) (1 / 2)) (by positivity) fun h hh ↦
    iSup_mem_le (ballIndicatorClass G r) (by positivity) fun f hf ↦
      centeredLocalEmpiricalProcess_abs_le G hdeg n x hh.1 hf ω

private lemma thmSupVar_nonneg {m r : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (n : ℕ) (an bn : ℝ)
    (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    0 ≤ thmSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (ballIndicatorClass G r) n an bn ω := by
  rw [thmSupVar_def]
  by_cases hbdd : BddAbove (Set.range fun x : ℝ ↦
      ⨆ h ∈ Set.Ico an bn, ⨆ f ∈ ballIndicatorClass G r,
        |centeredLocalEmpiricalProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
          (walkCoord (m := m)) n x f h ω|)
  · exact (iSup_mem_nonneg _ fun _ ↦ iSup_mem_nonneg _ fun _ ↦ abs_nonneg _).trans
      (le_ciSup hbdd 0)
  · rw [iSup, Real.sSup_of_not_bddAbove hbdd]

private lemma uniformMeasure_real_Iic_of_mem_Ico {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic u) = u := by
  have hinter : Set.Iic u ∩ Set.Ioc 0 1 = Set.Ioc 0 u := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2.le⟩⟩
  rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
  simp [hu.1]

private lemma dyadicProj_zero_of_mem_Ico {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    dyadicProj 0 u = 0 := by
  rw [dyadicProj_def, pow_zero, one_mul, div_one, Int.floor_eq_zero_iff.mpr hu, Int.cast_zero]

private lemma lemmaSupVar_zero_eq_iSup_rat {m r : ℕ} [Nonempty (Fin m)]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20)
    (n : ℕ) (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    lemmaSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (ballIndicatorClass G r) n 0 ω =
      ⨆ (q : {q : ℚ // (q : ℝ) ∈ Set.Ico (0 : ℝ) 1}) (v : Fin m),
        |uniformLocalizedProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
          (walkCoord (m := m)) n q.1 (ballInd G r v) ω -
          uniformLocalizedProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
            (walkCoord (m := m)) n (dyadicProj 0 q.1) (ballInd G r v) ω| := by
  classical
  let P := walkSpaceMeasure G hdeg
  let U := unifCoord (m := m)
  let Z := walkCoord (m := m)
  let ℱ := ballIndicatorClass G r
  let Φ : ℝ → (Fin m → ℝ) → ℝ := fun u f ↦
    |uniformLocalizedProcess P U Z n u f ω -
      uniformLocalizedProcess P U Z n (dyadicProj 0 u) f ω|
  have : Nonempty {q : ℚ // (q : ℝ) ∈ Set.Ico (0 : ℝ) 1} :=
    ⟨⟨(0 : ℚ), ⟨by norm_num, by norm_num⟩⟩⟩
  have hRHS_bdd : BddAbove (Set.range fun q : {q : ℚ // (q : ℝ) ∈ Set.Ico (0 : ℝ) 1} ↦
      ⨆ v : Fin m, Φ q.1 (ballInd G r v)) :=
    ⟨4 * Real.sqrt (n : ℝ), Set.forall_mem_range.mpr fun q ↦ ciSup_le fun v ↦
      uniformLocalizedProcess_diff_abs_le G hdeg n q.1 (dyadicProj 0 q.1)
        (mem_ballIndicatorClass_iff.mpr ⟨v, rfl⟩) ω⟩
  have hRHS_nn : 0 ≤ ⨆ (q : {q : ℚ // (q : ℝ) ∈ Set.Ico (0 : ℝ) 1}) (v : Fin m),
      Φ q.1 (ballInd G r v) :=
    (abs_nonneg _).trans <|
      (le_ciSup (Set.finite_range _).bddAbove (Classical.arbitrary (Fin m))).trans
        (le_ciSup hRHS_bdd ⟨(0 : ℚ), ⟨by norm_num, by norm_num⟩⟩)
  refine le_antisymm ?_ ?_
  · rw [lemmaSupVar_def]
    refine iSup_mem_le (Set.Icc (0 : ℝ) 1) hRHS_nn fun u hu ↦
      iSup_mem_le ℱ hRHS_nn fun f hf ↦ ?_
    obtain ⟨v, rfl⟩ := mem_ballIndicatorClass_iff.mp hf
    have hv : ballInd G r v ∈ ℱ := mem_ballIndicatorClass_iff.mpr ⟨v, rfl⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · have hpi1 : dyadicProj 0 1 = 1 := by
        rw [dyadicProj_def, pow_zero, one_mul, div_one, Int.floor_one, Int.cast_one]
      rw [hpi1, sub_self, abs_zero]
      exact hRHS_nn
    · have hu_Ico : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1, hu1⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let S_gt : Finset ℕ := (Finset.range n).filter (fun i ↦ u < U i ω)
      let δ_min : ℝ := if hS : S_gt.Nonempty then S_gt.inf' hS (fun i ↦ U i ω - u) else 1
      have hδ_min_pos : 0 < δ_min := by
        dsimp only [δ_min]
        split_ifs with hS
        · exact (Finset.lt_inf'_iff hS).mpr fun i hi ↦
            sub_pos.mpr (Finset.mem_filter.mp hi).2
        · exact zero_lt_one
      let δ : ℝ := min (1 - u) (min δ_min (ε / (2 * ((n : ℝ) + 1))))
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hu1) (lt_min hδ_min_pos (by positivity))
      obtain ⟨q, hqu, hqδ⟩ := exists_rat_btwn (show u < u + δ by linarith)
      have hq1 : (q : ℝ) < 1 := by
        linarith [min_le_left (1 - u) (min δ_min (ε / (2 * ((n : ℝ) + 1))))]
      have hq_Ico : (q : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1.trans hqu.le, hq1⟩
      let q' : {q : ℚ // (q : ℝ) ∈ Set.Ico (0 : ℝ) 1} := ⟨q, hq_Ico⟩
      have hind_eq : ∀ i ∈ Finset.range n,
          (Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) =
            (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω) := fun i hi ↦ by
        by_cases hUi : U i ω ≤ u
        · have hUq : U i ω ≤ (q : ℝ) := hUi.trans hqu.le
          rw [Set.indicator_of_mem hUq, Set.indicator_of_mem hUi]
        · have hiS : i ∈ S_gt := Finset.mem_filter.mpr ⟨hi, not_le.mp hUi⟩
          have hle : δ_min ≤ U i ω - u := by
            dsimp only [δ_min]
            split_ifs with hS
            · exact Finset.inf'_le _ hiS
            · exact False.elim (hS ⟨i, hiS⟩)
          have hδ2 : δ ≤ δ_min := (min_le_right _ _).trans (min_le_left _ _)
          have hnotq : ¬ (U i ω ≤ (q : ℝ)) := by linarith
          rw [Set.indicator_of_notMem hnotq, Set.indicator_of_notMem hUi]
      have hexp_diff : ∀ i : ℕ,
          |∫ ω', (Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
              ballInd G r v (Z i ω') ∂P -
            ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
              ballInd G r v (Z i ω') ∂P| ≤ (q : ℝ) - u := fun i ↦ by
        rw [integral_indicator_mul_ball_eq G hdeg (ballInd G r v) measurableSet_Iic i,
          integral_indicator_mul_ball_eq G hdeg (ballInd G r v) measurableSet_Iic i,
          uniformMeasure_real_Iic_of_mem_Ico hq_Ico,
          uniformMeasure_real_Iic_of_mem_Ico hu_Ico, ← sub_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr hqu.le)]
        have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m))) :=
          ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
        have hint1 : |∫ z : Fin m, ballInd G r v z ∂(uniformOn (Set.univ : Set (Fin m)))| ≤ 1 :=
          abs_integral_le_of_bound Measurable.of_discrete (ballIndicatorClass_abs_le_one hv)
        exact (mul_le_mul_of_nonneg_left hint1 (sub_nonneg.mpr hqu.le)).trans_eq (mul_one _)
      have hdiff_Z : |uniformLocalizedProcess P U Z n u (ballInd G r v) ω -
          uniformLocalizedProcess P U Z n (q : ℝ) (ballInd G r v) ω| ≤ ε := by
        rw [uniformLocalizedProcess_def, uniformLocalizedProcess_def, ← mul_sub, abs_mul,
          abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), ← Finset.sum_sub_distrib]
        have hsum_le : |∑ i ∈ Finset.range n,
            (((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * ballInd G r v (Z i ω) -
                ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
                  ballInd G r v (Z i ω') ∂P) -
              ((Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * ballInd G r v (Z i ω) -
                ∫ ω', (Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
                  ballInd G r v (Z i ω') ∂P))| ≤ (n : ℝ) * ((q : ℝ) - u) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm_le : ∀ i ∈ Finset.range n,
              |(((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * ballInd G r v (Z i ω) -
                  ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
                    ballInd G r v (Z i ω') ∂P) -
                ((Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * ballInd G r v (Z i ω) -
                  ∫ ω', (Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
                    ballInd G r v (Z i ω') ∂P))| ≤ (q : ℝ) - u := fun i hi ↦ by
            rw [hind_eq i hi]
            ring_nf
            rw [neg_add_eq_sub]
            exact hexp_diff i
          exact (Finset.sum_le_sum hterm_le).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hε.le]
        · have hn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
          have hq_bound : (q : ℝ) - u ≤ ε / (2 * ((n : ℝ) + 1)) := by
            have hδ_le : δ ≤ ε / (2 * ((n : ℝ) + 1)) :=
              (min_le_right _ _).trans (min_le_right _ _)
            linarith
          calc (Real.sqrt (n : ℝ))⁻¹ * _
              ≤ 1 * ((n : ℝ) * ((q : ℝ) - u)) :=
                mul_le_mul (inv_le_one_of_one_le₀ hn1) hsum_le (abs_nonneg _) zero_le_one
            _ ≤ (n : ℝ) * (ε / (2 * ((n : ℝ) + 1))) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left hq_bound (Nat.cast_nonneg n)
            _ ≤ ε := by
                have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                rw [mul_div_assoc', div_le_iff₀ (by linarith)]
                nlinarith
      have hdpi_eq : dyadicProj 0 u = dyadicProj 0 (q : ℝ) := by
        rw [dyadicProj_zero_of_mem_Ico hu_Ico, dyadicProj_zero_of_mem_Ico hq_Ico]
      have htri : Φ u (ballInd G r v) ≤ Φ (q : ℝ) (ballInd G r v) + ε := by
        dsimp only [Φ]; rw [← hdpi_eq]
        have hstep := abs_sub_le (uniformLocalizedProcess P U Z n u (ballInd G r v) ω)
          (uniformLocalizedProcess P U Z n (q : ℝ) (ballInd G r v) ω)
          (uniformLocalizedProcess P U Z n (dyadicProj 0 u) (ballInd G r v) ω)
        linarith
      exact htri.trans (add_le_add
        ((le_ciSup (Set.finite_range _).bddAbove v).trans (le_ciSup hRHS_bdd q')) le_rfl)
  · refine ciSup_le fun q ↦ ciSup_le fun v ↦ ?_
    have hq_Icc : (q.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨q.2.1, q.2.2.le⟩
    have hv : ballInd G r v ∈ ℱ := mem_ballIndicatorClass_iff.mpr ⟨v, rfl⟩
    rw [lemmaSupVar_def]
    have hbdd_u : BddAbove (Set.range fun u ↦ ⨆ (_ : u ∈ Set.Icc (0 : ℝ) 1),
        ⨆ f ∈ ℱ, Φ u f) :=
      bddAbove_iSup_mem (Set.Icc (0 : ℝ) 1) (by positivity) fun u _ ↦
        iSup_mem_le ℱ (by positivity) fun f hf ↦
          uniformLocalizedProcess_diff_abs_le G hdeg n u (dyadicProj 0 u) hf ω
    refine (le_iSup_mem (by positivity) (fun f hf ↦
      uniformLocalizedProcess_diff_abs_le G hdeg n (q.1 : ℝ) (dyadicProj 0 (q.1 : ℝ)) hf ω)
      hv).trans ?_
    have h1 : (⨆ f ∈ ℱ, Φ (q.1 : ℝ) f) =
        ⨆ (_ : (q.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1), ⨆ f ∈ ℱ, Φ (q.1 : ℝ) f := by simp [hq_Icc]
    rw [h1]
    exact le_ciSup hbdd_u (q.1 : ℝ)

private lemma measurable_lemmaSupVar_zero {m r : ℕ} [Nonempty (Fin m)]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20)
    (n : ℕ) :
    Measurable (lemmaSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (ballIndicatorClass G r) n 0) := by
  have heq : lemmaSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (ballIndicatorClass G r) n 0 = fun ω ↦
      ⨆ (q : {q : ℚ // (q : ℝ) ∈ Set.Ico (0 : ℝ) 1}) (v : Fin m),
        |uniformLocalizedProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
          (walkCoord (m := m)) n q.1 (ballInd G r v) ω -
          uniformLocalizedProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
            (walkCoord (m := m)) n (dyadicProj 0 q.1) (ballInd G r v) ω| :=
    funext (lemmaSupVar_zero_eq_iSup_rat G hdeg n)
  rw [heq]
  refine Measurable.iSup fun q ↦ Measurable.iSup fun v ↦ ?_
  have hmeas_proc : ∀ u : ℝ, Measurable (uniformLocalizedProcess (walkSpaceMeasure G hdeg)
      (unifCoord (m := m)) (walkCoord (m := m)) n u (ballInd G r v)) := fun u ↦ by
    change Measurable fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
      ((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω) * ballInd G r v (walkCoord i ω) -
        ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω') *
          ballInd G r v (walkCoord i ω') ∂(walkSpaceMeasure G hdeg))
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (((measurable_const.indicator measurableSet_Iic).comp (measurable_unifCoord i)).mul
        (Measurable.of_discrete.comp (measurable_walkCoord i))).sub measurable_const)
  exact continuous_abs.measurable.comp ((hmeas_proc q.1).sub (hmeas_proc (dyadicProj 0 q.1)))

private lemma thmSupVar_eq_iSup_rat {m r : ℕ} [Nonempty (Fin m)]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20)
    (n : ℕ) (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    thmSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (ballIndicatorClass G r) n (1 / 4) (1 / 2) ω =
      ⨆ (x : ℚ) (qh : {qh : ℚ // (qh : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)}) (v : Fin m),
        |centeredLocalEmpiricalProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
          (walkCoord (m := m)) n x (ballInd G r v) qh.1 ω| := by
  classical
  let P := walkSpaceMeasure G hdeg
  let U := unifCoord (m := m)
  let Z := walkCoord (m := m)
  let ℱ := ballIndicatorClass G r
  let Ψ : ℝ → ℝ → (Fin m → ℝ) → ℝ := fun x h f ↦
    |centeredLocalEmpiricalProcess P U Z n x f h ω|
  have : Nonempty {qh : ℚ // (qh : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)} :=
    ⟨⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩⟩
  have hΨ_bdd : ∀ x, ∀ h ∈ Set.Ico (1 / 4 : ℝ) (1 / 2), ∀ f ∈ ℱ,
      Ψ x h f ≤ 4 * Real.sqrt (n : ℝ) := fun x h hh f hf ↦
    centeredLocalEmpiricalProcess_abs_le G hdeg n x hh.1 hf ω
  have hRHS_v : ∀ x : ℚ, ∀ qh : {qh : ℚ // (qh : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)},
      (⨆ v : Fin m, Ψ x qh.1 (ballInd G r v)) ≤ 4 * Real.sqrt (n : ℝ) := fun x qh ↦
    ciSup_le fun v ↦ hΨ_bdd x qh.1 qh.2 (ballInd G r v) (mem_ballIndicatorClass_iff.mpr ⟨v, rfl⟩)
  have hRHS_qh : ∀ x : ℚ,
      BddAbove (Set.range fun qh : {qh : ℚ // (qh : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)} ↦
        ⨆ v : Fin m, Ψ x qh.1 (ballInd G r v)) := fun x ↦
    ⟨4 * Real.sqrt (n : ℝ), Set.forall_mem_range.mpr (hRHS_v x)⟩
  have hRHS_x : BddAbove (Set.range fun x : ℚ ↦
      ⨆ (qh : {qh : ℚ // (qh : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)}) (v : Fin m),
        Ψ x qh.1 (ballInd G r v)) :=
    ⟨4 * Real.sqrt (n : ℝ), Set.forall_mem_range.mpr fun x ↦ ciSup_le (hRHS_v x)⟩
  have hRHS_nn : 0 ≤ ⨆ (x : ℚ)
      (qh : {qh : ℚ // (qh : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)}) (v : Fin m),
        Ψ x qh.1 (ballInd G r v) :=
    (abs_nonneg _).trans <|
      (le_ciSup (Set.finite_range _).bddAbove (Classical.arbitrary (Fin m))).trans <|
        (le_ciSup (hRHS_qh 0) ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩).trans (le_ciSup hRHS_x 0)
  refine le_antisymm ?_ ?_
  · rw [thmSupVar_def]
    refine ciSup_le fun x ↦ iSup_mem_le (Set.Ico (1 / 4 : ℝ) (1 / 2)) hRHS_nn fun h hh ↦
      iSup_mem_le ℱ hRHS_nn fun f hf ↦ ?_
    obtain ⟨v, rfl⟩ := mem_ballIndicatorClass_iff.mp hf
    have hv : ballInd G r v ∈ ℱ := mem_ballIndicatorClass_iff.mpr ⟨v, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let S_out : Finset ℕ := (Finset.range n).filter (fun i ↦ U i ω ∉ Set.Icc (x - h) (x + h))
    let distOut : ℕ → ℝ := fun i ↦ if U i ω < x - h then (x - h) - U i ω else U i ω - (x + h)
    have hdistOut_pos : ∀ i ∈ S_out, 0 < distOut i := fun i hi ↦ by
      have hnot : ¬ (x - h ≤ U i ω ∧ U i ω ≤ x + h) := (Finset.mem_filter.mp hi).2
      dsimp only [distOut]
      split_ifs with hlt
      · linarith
      · have hgt : x + h < U i ω := by
          by_contra hle; exact hnot ⟨not_lt.mp hlt, not_lt.mp hle⟩
        linarith
    let δ_out : ℝ := if hS : S_out.Nonempty then S_out.inf' hS distOut else 1
    have hδ_out_pos : 0 < δ_out := by
      dsimp only [δ_out]
      split_ifs with hS
      · exact (Finset.lt_inf'_iff hS).mpr hdistOut_pos
      · exact zero_lt_one
    let δ₁ : ℝ := min ((1 / 2 - h) / 2) (min (δ_out / 3) (ε / (48 * ((n : ℝ) + 1))))
    have hδ₁_pos : 0 < δ₁ :=
      lt_min (by linarith [hh.2]) (lt_min (by positivity) (by positivity))
    obtain ⟨x', hx'_lo, hx'_hi⟩ := exists_rat_btwn (show x - δ₁ / 2 < x + δ₁ / 2 by linarith)
    obtain ⟨h', hh'_lo, hh'_hi⟩ := exists_rat_btwn (show h + δ₁ < h + 3 / 2 * δ₁ by linarith)
    have hh'_Ico : (h' : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2) := by
      have h1 : δ₁ ≤ (1 / 2 - h) / 2 := min_le_left _ _
      exact ⟨by linarith [hh.1], by linarith⟩
    let qh' : {qh : ℚ // (qh : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)} := ⟨h', hh'_Ico⟩
    have hIcc_sub : Set.Icc (x - h) (x + h) ⊆
        Set.Icc ((x' : ℝ) - (h' : ℝ)) ((x' : ℝ) + (h' : ℝ)) :=
      fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hIcc_sup : Set.Icc ((x' : ℝ) - (h' : ℝ)) ((x' : ℝ) + (h' : ℝ)) ⊆
        Set.Icc (x - h - 2 * δ₁) (x + h + 2 * δ₁) := fun _ ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hind_eq : ∀ i ∈ Finset.range n,
        (Set.Icc ((x' : ℝ) - (h' : ℝ)) ((x' : ℝ) + (h' : ℝ))).indicator
            (fun _ ↦ (1 : ℝ)) (U i ω) =
          (Set.Icc (x - h) (x + h)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) := fun i hi ↦ by
      by_cases hmem : U i ω ∈ Set.Icc (x - h) (x + h)
      · rw [Set.indicator_of_mem (hIcc_sub hmem), Set.indicator_of_mem hmem]
      · have hiS : i ∈ S_out := Finset.mem_filter.mpr ⟨hi, hmem⟩
        have hle : δ_out ≤ distOut i := by
          dsimp only [δ_out]
          split_ifs with hS
          · exact Finset.inf'_le _ hiS
          · exact False.elim (hS ⟨i, hiS⟩)
        have hδ₁_out : δ₁ ≤ δ_out / 3 := (min_le_right _ _).trans (min_le_left _ _)
        have hnot' : U i ω ∉ Set.Icc ((x' : ℝ) - (h' : ℝ)) ((x' : ℝ) + (h' : ℝ)) := fun h'mem ↦ by
          have hsup := hIcc_sup h'mem
          dsimp only [distOut] at hle
          split_ifs at hle with hlt
          · linarith [hsup.1]
          · have hgt : x + h < U i ω := by
              by_contra hle2; exact hmem ⟨not_lt.mp hlt, not_lt.mp hle2⟩
            linarith [hsup.2]
        rw [Set.indicator_of_notMem hnot', Set.indicator_of_notMem hmem]
    have h_inv_diff : |(Real.sqrt ((n : ℝ) * (h' : ℝ)))⁻¹ - (Real.sqrt ((n : ℝ) * h))⁻¹| ≤
        12 * δ₁ / Real.sqrt (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hnh : 0 < (n : ℝ) * h := mul_pos hn_pos (by linarith [hh.1])
        have hnh' : 0 < (n : ℝ) * (h' : ℝ) := mul_pos hn_pos (by linarith [hh'_Ico.1])
        have hs1 : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) * h) := by
          rw [show Real.sqrt (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 4) by
            rw [Real.sqrt_div hn_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two]]
          exact Real.sqrt_le_sqrt (by nlinarith [hh.1])
        have hs2 : Real.sqrt ((n : ℝ) * h) ≤ Real.sqrt ((n : ℝ) * (h' : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
        have hs_prod : (n : ℝ) / 4 ≤
            Real.sqrt ((n : ℝ) * (h' : ℝ)) * Real.sqrt ((n : ℝ) * h) := by
          calc (n : ℝ) / 4 = (Real.sqrt (n : ℝ) / 2) * (Real.sqrt (n : ℝ) / 2) := by
                rw [div_mul_div_comm, Real.mul_self_sqrt hn_pos.le]; norm_num
            _ ≤ Real.sqrt ((n : ℝ) * (h' : ℝ)) * Real.sqrt ((n : ℝ) * h) :=
                mul_le_mul (hs1.trans hs2) hs1 (by positivity) (by positivity)
        have hsqrt_diff :
            Real.sqrt ((n : ℝ) * (h' : ℝ)) - Real.sqrt ((n : ℝ) * h) ≤
              (3 / 2 : ℝ) * δ₁ * Real.sqrt (n : ℝ) := by
          have hsum_pos : 0 < Real.sqrt ((n : ℝ) * (h' : ℝ)) + Real.sqrt ((n : ℝ) * h) := by
            positivity
          have hsq : (Real.sqrt ((n : ℝ) * (h' : ℝ)) - Real.sqrt ((n : ℝ) * h)) *
              (Real.sqrt ((n : ℝ) * (h' : ℝ)) + Real.sqrt ((n : ℝ) * h)) =
              (n : ℝ) * ((h' : ℝ) - h) := by
            ring_nf; rw [Real.sq_sqrt hnh'.le, Real.sq_sqrt hnh.le]
          calc Real.sqrt ((n : ℝ) * (h' : ℝ)) - Real.sqrt ((n : ℝ) * h)
              = (n : ℝ) * ((h' : ℝ) - h) /
                  (Real.sqrt ((n : ℝ) * (h' : ℝ)) + Real.sqrt ((n : ℝ) * h)) := by
                rw [eq_div_iff hsum_pos.ne']; exact hsq
            _ ≤ (n : ℝ) * (3 / 2 * δ₁) / Real.sqrt (n : ℝ) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
                  (Real.sqrt_pos.mpr hn_pos) (by linarith)
            _ = (3 / 2 : ℝ) * δ₁ * Real.sqrt (n : ℝ) := by
                rw [mul_comm (n : ℝ)]; exact mul_div_sqrt_self hn_pos
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (Real.sqrt_pos.mpr hnh) hs2)),
          inv_sub_inv (Real.sqrt_pos.mpr hnh).ne' (Real.sqrt_pos.mpr hnh').ne']
        calc (Real.sqrt ((n : ℝ) * (h' : ℝ)) - Real.sqrt ((n : ℝ) * h)) /
              (Real.sqrt ((n : ℝ) * h) * Real.sqrt ((n : ℝ) * (h' : ℝ)))
            ≤ ((3 / 2 : ℝ) * δ₁ * Real.sqrt (n : ℝ)) / ((n : ℝ) / 4) := by
              rw [mul_comm (Real.sqrt ((n : ℝ) * h))]
              exact div_le_div₀ (by positivity) hsqrt_diff (by positivity) hs_prod
          _ = 6 * δ₁ * Real.sqrt (n : ℝ) / (n : ℝ) := by ring
          _ = 6 * δ₁ / Real.sqrt (n : ℝ) := mul_sqrt_div_self hn_pos
          _ ≤ 12 * δ₁ / Real.sqrt (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hp_diff : |(TauCeti.Probability.uniformMeasure 0 1).real
          (Set.Icc ((x' : ℝ) - (h' : ℝ)) ((x' : ℝ) + (h' : ℝ))) -
        (TauCeti.Probability.uniformMeasure 0 1).real (Set.Icc (x - h) (x + h))| ≤ 4 * δ₁ := by
      let I := Set.Icc (x - h) (x + h)
      let I' := Set.Icc ((x' : ℝ) - (h' : ℝ)) ((x' : ℝ) + (h' : ℝ))
      let μ := TauCeti.Probability.uniformMeasure 0 1
      have hI_fin : μ I ≠ ⊤ := measure_ne_top μ I
      have hI'_fin : μ I' ≠ ⊤ := measure_ne_top μ I'
      rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hIcc_sub hI'_fin)),
        ← MeasureTheory.measureReal_sdiff hIcc_sub measurableSet_Icc hI'_fin]
      have hsub_union : I' \ I ⊆
          Set.Icc (x - h - 2 * δ₁) (x - h) ∪ Set.Icc (x + h) (x + h + 2 * δ₁) :=
        fun t ⟨ht1, ht2⟩ ↦ by
          have hsup := hIcc_sup ht1
          by_cases hlt : t ≤ x - h
          · exact Or.inl ⟨hsup.1, hlt⟩
          · have hgt : x + h ≤ t := by
              by_contra hlt2; exact ht2 ⟨(not_le.mp hlt).le, (not_le.mp hlt2).le⟩
            exact Or.inr ⟨hgt, hsup.2⟩
      have hμ_le_vol : ∀ s : Set ℝ, volume s ≠ ⊤ → μ.real s ≤ (volume s).toReal :=
          fun s hs_ne ↦ by
        rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply]
        simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
        exact ENNReal.toReal_mono hs_ne (measure_mono Set.inter_subset_left)
      have hvol_lt : volume (Set.Icc (x - h - 2 * δ₁) (x - h) ∪
          Set.Icc (x + h) (x + h + 2 * δ₁)) < ⊤ :=
        (measure_union_le _ _).trans_lt <| by
          rw [Real.volume_Icc, Real.volume_Icc]
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
      have hvol_union : (volume (Set.Icc (x - h - 2 * δ₁) (x - h) ∪
          Set.Icc (x + h) (x + h + 2 * δ₁))).toReal ≤ 4 * δ₁ := by
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_union_le _ _).trans ?_)
        rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (measureReal_mono hsub_union (measure_ne_top μ _)).trans
        ((hμ_le_vol _ hvol_lt.ne).trans hvol_union)
    have hS_diff : |localEmpiricalProcess U Z n (x' : ℝ) (ballInd G r v) (h' : ℝ) ω -
        localEmpiricalProcess U Z n x (ballInd G r v) h ω| ≤ 12 * δ₁ * Real.sqrt (n : ℝ) := by
      rw [localEmpiricalProcess_def, localEmpiricalProcess_def]
      have hsum_eq : ∑ i ∈ Finset.range n,
          (Set.Icc ((x' : ℝ) - (h' : ℝ)) ((x' : ℝ) + (h' : ℝ))).indicator (fun _ ↦ (1 : ℝ))
            (U i ω) * ballInd G r v (Z i ω) =
          ∑ i ∈ Finset.range n,
            (Set.Icc (x - h) (x + h)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) *
              ballInd G r v (Z i ω) := Finset.sum_congr rfl fun i hi ↦ by rw [hind_eq i hi]
      rw [hsum_eq, ← sub_mul, abs_mul]
      have hsum_le : |∑ i ∈ Finset.range n,
          (Set.Icc (x - h) (x + h)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) *
            ballInd G r v (Z i ω)| ≤ (n : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ i, |(Set.Icc (x - h) (x + h)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) *
            ballInd G r v (Z i ω)| ≤ 1 := fun i ↦ by
          rw [abs_mul]
          exact (mul_le_mul (abs_indicator_one_le _ _) (ballIndicatorClass_abs_le_one hv _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one])
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        calc _ ≤ (12 * δ₁ / Real.sqrt (n : ℝ)) * (n : ℝ) :=
              mul_le_mul h_inv_diff hsum_le (abs_nonneg _) (by positivity)
          _ = 12 * δ₁ * Real.sqrt (n : ℝ) := by
              rw [div_mul_eq_mul_div]; exact mul_div_sqrt_self hn_pos
    have hE_eq : ∀ a b : ℝ,
        ∫ ω', localEmpiricalProcess U Z n a (ballInd G r v) b ω' ∂P =
          (Real.sqrt ((n : ℝ) * b))⁻¹ * (n : ℝ) *
            (TauCeti.Probability.uniformMeasure 0 1).real (Set.Icc (a - b) (a + b)) *
            ∫ z : Fin m, ballInd G r v z ∂(uniformOn (Set.univ : Set (Fin m))) := fun a b ↦ by
      have hint_term : ∀ i ∈ Finset.range n, Integrable (fun ω' ↦
          (Set.Icc (a - b) (a + b)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
            ballInd G r v (Z i ω')) P := fun i _ ↦
        Integrable.of_bound
          (((measurable_const.indicator measurableSet_Icc).comp (measurable_unifCoord i)).mul
            (Measurable.of_discrete.comp (measurable_walkCoord i))).aestronglyMeasurable
          1 (ae_of_all _ fun ω' ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (abs_indicator_one_le _ _) (ballIndicatorClass_abs_le_one hv _)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      change ∫ ω', (Real.sqrt ((n : ℝ) * b))⁻¹ * ∑ i ∈ Finset.range n,
        (Set.Icc (a - b) (a + b)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
          ballInd G r v (Z i ω') ∂P = _
      rw [integral_const_mul, integral_finset_sum_real _ hint_term]
      dsimp only [P, U, Z]
      simp_rw [integral_indicator_mul_ball_eq G hdeg (ballInd G r v) measurableSet_Icc]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hE_diff : |∫ ω', localEmpiricalProcess U Z n (x' : ℝ) (ballInd G r v) (h' : ℝ) ω' ∂P -
        ∫ ω', localEmpiricalProcess U Z n x (ballInd G r v) h ω' ∂P| ≤
        20 * δ₁ * Real.sqrt (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [localEmpiricalProcess_def]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [hE_eq, hE_eq]
        let Ez := ∫ z : Fin m, ballInd G r v z ∂(uniformOn (Set.univ : Set (Fin m)))
        have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m))) :=
          ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
        have hEz : |Ez| ≤ 1 :=
          abs_integral_le_of_bound Measurable.of_discrete (ballIndicatorClass_abs_le_one hv)
        let p := (TauCeti.Probability.uniformMeasure 0 1).real (Set.Icc (x - h) (x + h))
        let p' := (TauCeti.Probability.uniformMeasure 0 1).real
          (Set.Icc ((x' : ℝ) - (h' : ℝ)) ((x' : ℝ) + (h' : ℝ)))
        have hp'_le : p' ≤ 1 := by
          have hle := measure_mono (μ := TauCeti.Probability.uniformMeasure 0 1)
            (Set.subset_univ (Set.Icc ((x' : ℝ) - (h' : ℝ)) ((x' : ℝ) + (h' : ℝ))))
          rw [measure_univ] at hle
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
        have hfactor : |(Real.sqrt ((n : ℝ) * (h' : ℝ)))⁻¹ * (n : ℝ) * p' -
            (Real.sqrt ((n : ℝ) * h))⁻¹ * (n : ℝ) * p| ≤ 20 * δ₁ * Real.sqrt (n : ℝ) := by
          have heq : (Real.sqrt ((n : ℝ) * (h' : ℝ)))⁻¹ * (n : ℝ) * p' -
              (Real.sqrt ((n : ℝ) * h))⁻¹ * (n : ℝ) * p =
              ((Real.sqrt ((n : ℝ) * (h' : ℝ)))⁻¹ - (Real.sqrt ((n : ℝ) * h))⁻¹) *
                ((n : ℝ) * p') +
              (Real.sqrt ((n : ℝ) * h))⁻¹ * (n : ℝ) * (p' - p) := by ring
          rw [heq]
          have ht1 : |((Real.sqrt ((n : ℝ) * (h' : ℝ)))⁻¹ - (Real.sqrt ((n : ℝ) * h))⁻¹) *
              ((n : ℝ) * p')| ≤ 12 * δ₁ * Real.sqrt (n : ℝ) := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hn_pos.le measureReal_nonneg)]
            calc _ ≤ (12 * δ₁ / Real.sqrt (n : ℝ)) * ((n : ℝ) * 1) :=
                  mul_le_mul h_inv_diff (mul_le_mul_of_nonneg_left hp'_le hn_pos.le)
                    (mul_nonneg hn_pos.le measureReal_nonneg) (by positivity)
              _ = 12 * δ₁ * Real.sqrt (n : ℝ) := by
                  rw [mul_one, div_mul_eq_mul_div]; exact mul_div_sqrt_self hn_pos
          have ht2 : |(Real.sqrt ((n : ℝ) * h))⁻¹ * (n : ℝ) * (p' - p)| ≤
              8 * δ₁ * Real.sqrt (n : ℝ) := by
            rw [abs_mul, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg hn_pos.le]
            calc _ ≤ (2 / Real.sqrt (n : ℝ)) * (n : ℝ) * (4 * δ₁) :=
                  mul_le_mul (mul_le_mul (inv_sqrt_nh_le hn hh.1) le_rfl hn_pos.le
                    (by positivity)) hp_diff (abs_nonneg _) (by positivity)
              _ = 8 * δ₁ * Real.sqrt (n : ℝ) := by
                  rw [two_div_sqrt_mul_self hn_pos]; ring
          exact (abs_add_le _ _).trans (by linarith)
        rw [← sub_mul, abs_mul]
        exact (mul_le_mul hfactor hEz (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have htotal : Ψ x h (ballInd G r v) ≤ Ψ (x' : ℝ) (h' : ℝ) (ballInd G r v) + ε := by
      dsimp only [Ψ]
      have hcd : |centeredLocalEmpiricalProcess P U Z n x (ballInd G r v) h ω -
          centeredLocalEmpiricalProcess P U Z n (x' : ℝ) (ballInd G r v) (h' : ℝ) ω| ≤
          32 * δ₁ * Real.sqrt (n : ℝ) := by
        rw [centeredLocalEmpiricalProcess_def, centeredLocalEmpiricalProcess_def]
        have heq : (localEmpiricalProcess U Z n x (ballInd G r v) h ω -
              ∫ ω', localEmpiricalProcess U Z n x (ballInd G r v) h ω' ∂P) -
            (localEmpiricalProcess U Z n (x' : ℝ) (ballInd G r v) (h' : ℝ) ω -
              ∫ ω', localEmpiricalProcess U Z n (x' : ℝ) (ballInd G r v) (h' : ℝ) ω' ∂P) =
            -(localEmpiricalProcess U Z n (x' : ℝ) (ballInd G r v) (h' : ℝ) ω -
              localEmpiricalProcess U Z n x (ballInd G r v) h ω) +
            (∫ ω', localEmpiricalProcess U Z n (x' : ℝ) (ballInd G r v) (h' : ℝ) ω' ∂P -
              ∫ ω', localEmpiricalProcess U Z n x (ballInd G r v) h ω' ∂P) := by ring
        rw [heq]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
      have hδ₁_eps : 32 * δ₁ * Real.sqrt (n : ℝ) ≤ ε := by
        have h1 : δ₁ ≤ ε / (48 * ((n : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
          have : Real.sqrt (n : ℝ) ≤ max (n : ℝ) 1 := Real.sqrt_le_iff.mpr
            ⟨by positivity, by nlinarith [le_max_left (n : ℝ) 1, le_max_right (n : ℝ) 1]⟩
          exact this.trans (max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        calc 32 * δ₁ * Real.sqrt (n : ℝ)
            ≤ 32 * (ε / (48 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hsqrt_le
                (Real.sqrt_nonneg _) (by positivity)
          _ = (2 / 3 : ℝ) * ε := by
              have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]; ring
          _ ≤ ε := by linarith
      have htri := abs_sub_le (centeredLocalEmpiricalProcess P U Z n x (ballInd G r v) h ω)
        (centeredLocalEmpiricalProcess P U Z n (x' : ℝ) (ballInd G r v) (h' : ℝ) ω) 0
      simp only [sub_zero] at htri
      linarith
    exact htotal.trans (add_le_add
      ((le_ciSup (Set.finite_range _).bddAbove v).trans
        ((le_ciSup (hRHS_qh x') qh').trans (le_ciSup hRHS_x x'))) le_rfl)
  · refine ciSup_le fun x ↦ ciSup_le fun qh ↦ ciSup_le fun v ↦ ?_
    have hv : ballInd G r v ∈ ℱ := mem_ballIndicatorClass_iff.mpr ⟨v, rfl⟩
    rw [thmSupVar_def]
    have hbdd_x : BddAbove (Set.range fun a : ℝ ↦
        ⨆ b ∈ Set.Ico (1 / 4 : ℝ) (1 / 2), ⨆ f ∈ ℱ, Ψ a b f) :=
      ⟨4 * Real.sqrt (n : ℝ), Set.forall_mem_range.mpr fun a ↦
        iSup_mem_le (Set.Ico (1 / 4 : ℝ) (1 / 2)) (by positivity) fun b hb ↦
          iSup_mem_le ℱ (by positivity) fun f hf ↦ hΨ_bdd a b hb f hf⟩
    refine (le_iSup_mem (by positivity) (fun f hf ↦ hΨ_bdd x qh.1 qh.2 f hf) hv).trans ?_
    refine (le_iSup_mem (by positivity) (fun b hb ↦ iSup_mem_le ℱ (by positivity) fun f hf ↦
      hΨ_bdd x b hb f hf) qh.2).trans ?_
    exact le_ciSup hbdd_x (x : ℝ)

private lemma measurable_thmSupVar {m r : ℕ} [Nonempty (Fin m)]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20)
    (n : ℕ) :
    Measurable (thmSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (ballIndicatorClass G r) n (1 / 4) (1 / 2)) := by
  have heq : thmSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (ballIndicatorClass G r) n (1 / 4) (1 / 2) = fun ω ↦
      ⨆ (x : ℚ) (qh : {qh : ℚ // (qh : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)}) (v : Fin m),
        |centeredLocalEmpiricalProcess (walkSpaceMeasure G hdeg) (unifCoord (m := m))
          (walkCoord (m := m)) n x (ballInd G r v) qh.1 ω| :=
    funext (thmSupVar_eq_iSup_rat G hdeg n)
  rw [heq]
  refine Measurable.iSup fun x ↦ Measurable.iSup fun qh ↦ Measurable.iSup fun v ↦ ?_
  have hmeas_c : Measurable (centeredLocalEmpiricalProcess (walkSpaceMeasure G hdeg)
      (unifCoord (m := m)) (walkCoord (m := m)) n x (ballInd G r v) qh.1) := by
    change Measurable fun ω ↦
      localEmpiricalProcess (unifCoord (m := m)) (walkCoord (m := m)) n x (ballInd G r v) qh.1 ω -
        ∫ ω', localEmpiricalProcess (unifCoord (m := m)) (walkCoord (m := m))
          n x (ballInd G r v) qh.1 ω' ∂(walkSpaceMeasure G hdeg)
    exact (measurable_localEmpiricalProcess n x (ballInd G r v) qh.1).sub measurable_const
  exact continuous_abs.measurable.comp hmeas_c

private lemma memOrliczPsi_of_bounded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) :
    MemOrliczPsi 1 X P := by
  rw [memOrliczPsi_iff_lt_top]
  refine lt_of_le_of_lt (eOrliczPsiNorm_mono_ae zero_lt_one
    (ae_of_all _ fun ω ↦ (hB ω).trans (le_abs_self B))) ?_
  rw [eOrliczPsiNorm_const zero_lt_one B P]
  exact ENNReal.ofReal_lt_top

end SupremaMeasurabilityAndOrlicz

section OrliczLowerBounds

private lemma half_threshold_le_psiOrliczNorm_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω)
    (hX_mem : MemOrliczPsi 1 X P) {c : ℝ} (hc : 0 ≤ c)
    (hprob : (1 / 2 : ℝ) ≤ P.real {ω | c ≤ X ω}) :
    (1 / 2 : ℝ) * c ≤ ProbabilityTheory.psiOrliczNorm 1 X P := by
  have hint : Integrable X P := hX_mem.integrable zero_lt_one hX_meas.aestronglyMeasurable
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hX_nn) hint c
  have hnorm : ∫ ω, X ω ∂P ≤ ProbabilityTheory.psiOrliczNorm 1 X P := by
    calc ∫ ω, X ω ∂P = ∫ ω, |X ω| ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ (abs_of_nonneg (hX_nn ω)).symm)
      _ ≤ ProbabilityTheory.psiOrliczNorm 1 X P :=
          ProbabilityTheory.integral_abs_le_psiOrliczNorm_one hX_meas.aestronglyMeasurable hX_mem
  have hmul : (1 / 2 : ℝ) * c ≤ c * P.real {ω | c ≤ X ω} := by
    nlinarith [mul_le_mul_of_nonneg_left hprob hc]
  exact (hmul.trans hmarkov).trans hnorm

/-- $\Omega(\sqrt{n})$ lower bound on the $\psi_1$-Orlicz norm of `lemmaSupVar` at $K = 0$
when $r \ge 4$, $n = 2r$, and $m \ge 10 \cdot 21^r$. -/
theorem lemma_lhs_ge {m r : ℕ} (hr : 4 ≤ r) (hm : 10 * 21 ^ r ≤ m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) :
    (17 / 80 : ℝ) * Real.sqrt ((2 * r : ℕ) : ℝ) ≤
      ProbabilityTheory.psiOrliczNorm 1
        (lemmaSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
          (ballIndicatorClass G r) (2 * r) 0)
        (walkSpaceMeasure G hdeg) := by
  have : Nonempty (Fin m) := ⟨⟨0, lt_of_lt_of_le (by positivity) hm⟩⟩
  let P := walkSpaceMeasure G hdeg
  let U := unifCoord (m := m)
  let Z := walkCoord (m := m)
  let ℱ := ballIndicatorClass G r
  let n : ℕ := 2 * r
  let X := lemmaSupVar P U Z ℱ n 0
  have hn8 : 8 ≤ n := by omega
  have hX_meas : Measurable X := measurable_lemmaSupVar_zero G hdeg n
  have hX_nonneg : ∀ ω, 0 ≤ X ω := lemmaSupVar_nonneg G hdeg n 0
  have hX_mem : MemOrliczPsi 1 X P := memOrliczPsi_of_bounded P fun ω ↦ by
    rw [abs_of_nonneg (hX_nonneg ω)]; exact lemmaSupVar_le G hdeg n 0 ω
  have hE₁_ge : (1 / 2 : ℝ) ≤ P.real {ω | (n : ℝ) / 2 ≤
      ∑ i ∈ Finset.range n, (Set.Iic (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω)} := by
    have h1 := chebyshev_unifCoord_indicator_sum_ge hn8 G hdeg (S := Set.Iic (3 / 4 : ℝ))
      measurableSet_Iic
    rw [uniformMeasure_real_Iic_three_quarters] at h1
    have h_eq : {ω | (n : ℝ) / 2 ≤ ∑ i ∈ Finset.range n,
        (Set.Iic (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω)} =
        {ω | (n : ℝ) * (3 / 4) - (n : ℝ) / 4 ≤ ∑ i ∈ Finset.range n,
          (Set.Iic (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω)} := by
      ext ω; dsimp only [U, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    exact h1.trans_eq (congrArg P.real h_eq.symm)
  let A_pos := {ω | ∀ i < n, 0 < U i ω}
  let A_ball := {ω | ∃ v : Fin m, ∀ i < n, G.edist v (Z i ω) ≤ (r : ℕ∞)}
  have hP_good : (1 / 2 : ℝ) ≤ P.real {ω | (17 / 40 : ℝ) * Real.sqrt (n : ℝ) ≤ X ω} := by
    have hsub : {ω | (n : ℝ) / 2 ≤ ∑ i ∈ Finset.range n,
        (Set.Iic (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω)} ∩ (A_pos ∩ A_ball) ⊆
        {ω | (17 / 40 : ℝ) * Real.sqrt (n : ℝ) ≤ X ω} := fun ω ⟨hsum, hpos, v, hball⟩ ↦ by
      let f := ballInd G r v
      have hf : f ∈ ℱ := mem_ballIndicatorClass_iff.mpr ⟨v, rfl⟩
      have hZ0 : uniformLocalizedProcess P U Z n 0 f ω = 0 := by
        rw [uniformLocalizedProcess_def]
        have hIic0 : (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic (0 : ℝ)) = 0 := by
          have hinter : Set.Iic (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ := by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro h1 h2; linarith
          rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply, hinter]; simp
        have hzero : ∀ i ∈ Finset.range n,
            (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) -
              ∫ ω', (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
                f (Z i ω') ∂P = 0 := fun i hi ↦ by
          have hU0 : U i ω ∉ Set.Iic (0 : ℝ) := not_le.mpr (hpos i (Finset.mem_range.mp hi))
          dsimp only [P, U, Z]
          rw [integral_indicator_mul_ball_eq G hdeg f measurableSet_Iic i, hIic0, zero_mul,
            Set.indicator_of_notMem hU0, zero_mul, sub_zero]
        rw [Finset.sum_eq_zero hzero, mul_zero]
      have hf_one : ∀ i ∈ Finset.range n, f (Z i ω) = 1 := fun i hi ↦ by
        simp [f, ballInd, hball i (Finset.mem_range.mp hi)]
      have hexp_le : ∀ i ∈ Finset.range n,
          ∫ ω', (Set.Iic (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
            f (Z i ω') ∂P ≤ 3 / 40 := fun i _ ↦ by
        dsimp only [P, U, Z]
        have hle := integral_indicator_mul_ball_le hm G hdeg hf
          (S := Set.Iic (3 / 4 : ℝ)) measurableSet_Iic i
        rw [uniformMeasure_real_Iic_three_quarters] at hle
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hZ_ge : (17 / 40 : ℝ) * Real.sqrt (n : ℝ) ≤
          uniformLocalizedProcess P U Z n (3 / 4 : ℝ) f ω := by
        rw [uniformLocalizedProcess_def]
        have hsum_terms : (17 / 40 : ℝ) * (n : ℝ) ≤ ∑ i ∈ Finset.range n,
            ((Set.Iic (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) -
              ∫ ω', (Set.Iic (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
                f (Z i ω') ∂P) := by
          rw [Finset.sum_sub_distrib]
          have h1 : (n : ℝ) / 2 ≤ ∑ i ∈ Finset.range n,
              (Set.Iic (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) :=
            hsum.trans_eq (Finset.sum_congr rfl fun i hi ↦ by rw [hf_one i hi, mul_one])
          have h2 : ∑ i ∈ Finset.range n,
              ∫ ω', (Set.Iic (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
                f (Z i ω') ∂P ≤ (n : ℝ) * (3 / 40) :=
            (Finset.sum_le_sum hexp_le).trans_eq
              (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
          linarith
        calc (17 / 40 : ℝ) * Real.sqrt (n : ℝ)
            = (Real.sqrt (n : ℝ))⁻¹ * ((17 / 40 : ℝ) * (n : ℝ)) := by
              rw [mul_left_comm, inv_sqrt_mul_self hn_pos]
          _ ≤ (Real.sqrt (n : ℝ))⁻¹ * _ :=
              mul_le_mul_of_nonneg_left hsum_terms (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hpi34 : dyadicProj 0 (3 / 4 : ℝ) = 0 :=
        dyadicProj_zero_of_mem_Ico ⟨by norm_num, by norm_num⟩
      have hstep : (17 / 40 : ℝ) * Real.sqrt (n : ℝ) ≤
          |uniformLocalizedProcess P U Z n (3 / 4 : ℝ) f ω -
            uniformLocalizedProcess P U Z n (dyadicProj 0 (3 / 4 : ℝ)) f ω| := by
        rw [hpi34, hZ0, sub_zero, abs_of_nonneg (le_trans (by positivity) hZ_ge)]
        exact hZ_ge
      refine hstep.trans ?_
      dsimp only [X]; rw [lemmaSupVar_def]
      refine (le_iSup_mem (by positivity) (fun g hg ↦
        uniformLocalizedProcess_diff_abs_le G hdeg n (3 / 4)
          (dyadicProj 0 (3 / 4)) hg ω) hf).trans ?_
      exact le_iSup_mem (by positivity) (fun u _ ↦ iSup_mem_le ℱ (by positivity) fun g hg ↦
        uniformLocalizedProcess_diff_abs_le G hdeg n u (dyadicProj 0 u) hg ω)
        (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Set.Icc 0 1)
    have hae_inter : ∀ᵐ ω ∂P, ω ∈ A_pos ∩ A_ball :=
      (ae_forall_lt_pos_unifCoord G hdeg n).and (ae_exists_closedBall_all_one G hdeg (by omega))
    exact (hE₁_ge.trans_eq (measureReal_inter_ae_eq hae_inter).symm).trans
      (measureReal_mono hsub (measure_ne_top P _))
  exact (half_threshold_le_psiOrliczNorm_one P hX_meas hX_nonneg hX_mem (by positivity)
    hP_good).trans_eq' (by ring)

/-- $\Omega(\sqrt{n})$ lower bound on the $\psi_1$-Orlicz norm of `thmSupVar` at
$(a_n, b_n) = (1/4, 1/2)$ when $r \ge 4$, $n = 2r$, and $m \ge 10 \cdot 21^r$. -/
theorem thm_lhs_ge {m r : ℕ} (hr : 4 ≤ r) (hm : 10 * 21 ^ r ≤ m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) :
    (1 / 5 : ℝ) * Real.sqrt ((2 * r : ℕ) : ℝ) ≤
      ProbabilityTheory.psiOrliczNorm 1
        (thmSupVar (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
          (ballIndicatorClass G r) (2 * r) (1 / 4) (1 / 2))
        (walkSpaceMeasure G hdeg) := by
  have : Nonempty (Fin m) := ⟨⟨0, lt_of_lt_of_le (by positivity) hm⟩⟩
  let P := walkSpaceMeasure G hdeg
  let U := unifCoord (m := m)
  let Z := walkCoord (m := m)
  let ℱ := ballIndicatorClass G r
  let n : ℕ := 2 * r
  let Y := thmSupVar P U Z ℱ n (1 / 4) (1 / 2)
  have hn8 : 8 ≤ n := by omega
  have hY_meas : Measurable Y := measurable_thmSupVar G hdeg n
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := thmSupVar_nonneg G hdeg n (1 / 4) (1 / 2)
  have hY_mem : MemOrliczPsi 1 Y P := memOrliczPsi_of_bounded P fun ω ↦ by
    rw [abs_of_nonneg (hY_nonneg ω)]; exact thmSupVar_le G hdeg n ω
  let S : Set ℝ := Set.Icc (1 / 4 : ℝ) (3 / 4)
  have hE₂_ge : (1 / 2 : ℝ) ≤
      P.real {ω | (n : ℝ) / 4 ≤ ∑ i ∈ Finset.range n, S.indicator (fun _ ↦ (1 : ℝ)) (U i ω)} := by
    have h1 := chebyshev_unifCoord_indicator_sum_ge hn8 G hdeg (S := S) measurableSet_Icc
    rw [uniformMeasure_real_Icc_quarter_three_quarters] at h1
    have h_eq : {ω | (n : ℝ) / 4 ≤ ∑ i ∈ Finset.range n,
        S.indicator (fun _ ↦ (1 : ℝ)) (U i ω)} =
        {ω | (n : ℝ) * (1 / 2) - (n : ℝ) / 4 ≤
          ∑ i ∈ Finset.range n, S.indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω)} := by
      ext ω; dsimp only [U, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    exact h1.trans_eq (congrArg P.real h_eq.symm)
  let A_ball := {ω | ∃ v : Fin m, ∀ i < n, G.edist v (Z i ω) ≤ (r : ℕ∞)}
  have hP_good : (1 / 2 : ℝ) ≤ P.real {ω | (2 / 5 : ℝ) * Real.sqrt (n : ℝ) ≤ Y ω} := by
    have hsub : {ω | (n : ℝ) / 4 ≤ ∑ i ∈ Finset.range n,
        S.indicator (fun _ ↦ (1 : ℝ)) (U i ω)} ∩ A_ball ⊆
        {ω | (2 / 5 : ℝ) * Real.sqrt (n : ℝ) ≤ Y ω} := fun ω ⟨hsum, v, hball⟩ ↦ by
      let f := ballInd G r v
      have hf : f ∈ ℱ := mem_ballIndicatorClass_iff.mpr ⟨v, rfl⟩
      have hf_one : ∀ i ∈ Finset.range n, f (Z i ω) = 1 := fun i hi ↦ by
        simp [f, ballInd, hball i (Finset.mem_range.mp hi)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsqrt_quarter : (Real.sqrt ((n : ℝ) * (1 / 4 : ℝ)))⁻¹ = 2 / Real.sqrt (n : ℝ) := by
        rw [show (n : ℝ) * (1 / 4 : ℝ) = (n : ℝ) / 4 by ring, Real.sqrt_div hn_pos.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, inv_div]
      have hIcc_eq : Set.Icc ((1 / 2 : ℝ) - 1 / 4) ((1 / 2 : ℝ) + 1 / 4) = S := by norm_num [S]
      have hS_ge : (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤
          localEmpiricalProcess U Z n (1 / 2) f (1 / 4) ω := by
        rw [localEmpiricalProcess_def, hsqrt_quarter, hIcc_eq]
        have hsum_eq : ∑ i ∈ Finset.range n, S.indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) =
            ∑ i ∈ Finset.range n, S.indicator (fun _ ↦ (1 : ℝ)) (U i ω) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hf_one i hi, mul_one]
        rw [hsum_eq]
        calc (1 / 2 : ℝ) * Real.sqrt (n : ℝ)
            = (2 / Real.sqrt (n : ℝ)) * ((n : ℝ) / 4) := by
              rw [mul_div_assoc', two_div_sqrt_mul_self hn_pos]; ring
          _ ≤ (2 / Real.sqrt (n : ℝ)) * _ := mul_le_mul_of_nonneg_left hsum (by positivity)
      have hE_le : ∫ ω', localEmpiricalProcess U Z n (1 / 2) f (1 / 4) ω' ∂P ≤
          (1 / 10 : ℝ) * Real.sqrt (n : ℝ) := by
        have hint_term : ∀ i ∈ Finset.range n, Integrable (fun ω' ↦
            S.indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω')) P := fun i _ ↦
          Integrable.of_bound
            (((measurable_const.indicator measurableSet_Icc).comp (measurable_unifCoord i)).mul
              (Measurable.of_discrete.comp (measurable_walkCoord i))).aestronglyMeasurable
            1 (ae_of_all _ fun ω' ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul (abs_indicator_one_le _ _) (ballIndicatorClass_abs_le_one hf _)
                (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
        change ∫ ω', (Real.sqrt ((n : ℝ) * (1 / 4 : ℝ)))⁻¹ * ∑ i ∈ Finset.range n,
          (Set.Icc ((1 / 2 : ℝ) - 1 / 4) ((1 / 2 : ℝ) + 1 / 4)).indicator
            (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P ≤ _
        rw [hIcc_eq, integral_const_mul, integral_finset_sum_real _ hint_term, hsqrt_quarter]
        have hterm_le : ∀ i ∈ Finset.range n,
            ∫ ω', S.indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P ≤ 1 / 20 := fun i _ ↦ by
          dsimp only [P, U, Z]
          have h1 := integral_indicator_mul_ball_le hm G hdeg hf (S := S) measurableSet_Icc i
          rw [uniformMeasure_real_Icc_quarter_three_quarters] at h1
          linarith
        have hsum_le : ∑ i ∈ Finset.range n,
            ∫ ω', S.indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P ≤ (n : ℝ) / 20 :=
          (Finset.sum_le_sum hterm_le).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
        calc (2 / Real.sqrt (n : ℝ)) * _
            ≤ (2 / Real.sqrt (n : ℝ)) * ((n : ℝ) / 20) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (1 / 10 : ℝ) * Real.sqrt (n : ℝ) := by
              rw [mul_div_assoc', two_div_sqrt_mul_self hn_pos]; ring
      have h_abs_ge : (2 / 5 : ℝ) * Real.sqrt (n : ℝ) ≤
          |centeredLocalEmpiricalProcess P U Z n (1 / 2) f (1 / 4) ω| := by
        have hC_ge : (2 / 5 : ℝ) * Real.sqrt (n : ℝ) ≤
            centeredLocalEmpiricalProcess P U Z n (1 / 2) f (1 / 4) ω := by
          rw [centeredLocalEmpiricalProcess_def]; linarith
        exact hC_ge.trans (le_abs_self _)
      refine h_abs_ge.trans ?_
      dsimp only [Y]; rw [thmSupVar_def]
      have hbdd_x : BddAbove (Set.range fun a : ℝ ↦
          ⨆ b ∈ Set.Ico (1 / 4 : ℝ) (1 / 2), ⨆ g ∈ ℱ,
            |centeredLocalEmpiricalProcess P U Z n a g b ω|) :=
        ⟨4 * Real.sqrt (n : ℝ), Set.forall_mem_range.mpr fun a ↦
          iSup_mem_le (Set.Ico (1 / 4 : ℝ) (1 / 2)) (by positivity) fun b hb ↦
            iSup_mem_le ℱ (by positivity) fun g hg ↦
              centeredLocalEmpiricalProcess_abs_le G hdeg n a hb.1 hg ω⟩
      refine (le_iSup_mem (by positivity) (fun g hg ↦
        centeredLocalEmpiricalProcess_abs_le G hdeg n (1 / 2) (by norm_num) hg ω) hf).trans ?_
      refine (le_iSup_mem (by positivity) (fun b (hb : b ∈ Set.Ico (1 / 4 : ℝ) (1 / 2)) ↦
        iSup_mem_le ℱ (by positivity) fun g hg ↦
          centeredLocalEmpiricalProcess_abs_le G hdeg n (1 / 2) hb.1 hg ω)
        (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Set.Ico (1 / 4) (1 / 2))).trans ?_
      exact le_ciSup hbdd_x (1 / 2 : ℝ)
    exact (hE₂_ge.trans_eq (measureReal_inter_ae_eq
      (ae_exists_closedBall_all_one G hdeg (by omega))).symm).trans
      (measureReal_mono hsub (measure_ne_top P _))
  exact (half_threshold_le_psiOrliczNorm_one P hY_meas hY_nonneg hY_mem (by positivity)
    hP_good).trans_eq' (by ring)

end OrliczLowerBounds

end Papers.arxiv_2307_01328
