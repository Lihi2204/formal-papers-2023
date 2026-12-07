module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, Moitrish Majumdar, Stefano Ruffo,
   Yuzuru Sato, Christian Beck, Rainer Klages, "Transition to anomalous dynamics in a simple
   random map", arXiv:2308.09269 (v2), https://arxiv.org/abs/2308.09269, DOI:
   https://doi.org/10.1063/5.0176310. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2308_09269.Basic
public import Papers.arxiv_2308_09269.InvariantDensity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stationary Moments and Exact Autocorrelations of the Pelikan Map

Stationary expectation with respect to the invariant density $\rho_p$, dyadic integral
decomposition, exact closed-form $m$-th moments, mean and variance, and exact analytical position
autocorrelation functions $\langle x_k x_0 \rangle$ and normalized correlation functions
$\mathrm{nCF}(p, k)$ for small times $k = 1, 2, 3$ and the deterministic doubling-map limit
$p = 1$ (`arXiv:2308.09269v2`, Sections 3.1–3.2 and Appendices C–D), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09269.pelikanExpect`,
  `Papers.arxiv_2308_09269.pelikanExpect_eq_tsum`: stationary expectation
  $\int_0^1 \rho_p(x) g(x)\,dx$ and dyadic series decomposition
  $\sum_{n=0}^\infty a_n \int_{I_n} g(x)\,dx$.
- `Papers.arxiv_2308_09269.pelikanMoment`, `Papers.arxiv_2308_09269.pelikanMoment_eq`,
  `Papers.arxiv_2308_09269.pelikanMean`, `Papers.arxiv_2308_09269.pelikanMean_eq`,
  `Papers.arxiv_2308_09269.pelikanSecondMoment`,
  `Papers.arxiv_2308_09269.pelikanSecondMoment_eq`,
  `Papers.arxiv_2308_09269.pelikanVariance`, `Papers.arxiv_2308_09269.pelikanVariance_eq`,
  `Papers.arxiv_2308_09269.pelikanVariance_pos`: closed-form moments
  $\langle x^m \rangle = \frac{2^m}{m+1} \frac{2p-1}{(2^m+1)p-1}$, mean, second moment, and
  positive variance across $p \in (1/2, 1]$.
- `Papers.arxiv_2308_09269.pelikanACF`, `Papers.arxiv_2308_09269.pelikanNCF`,
  `Papers.arxiv_2308_09269.pelikanACF_one`, `Papers.arxiv_2308_09269.pelikanACF_two`,
  `Papers.arxiv_2308_09269.pelikanACF_three`: exact position autocorrelation and normalized
  correlation functions for $k = 1, 2, 3$ and deterministic doubling-map specializations at $p = 1$.

## Source correspondence

- `rds_arxiv.tex:729-758`: definitions of
  $\langle x_k x_0 \rangle$ and $\mathrm{nCF}(p, k)$.
- `rds_arxiv.tex:824-869`: exact analytical autocorrelations for $k = 1, 2, 3$ and $p = 1$ checks.
- `rds_arxiv.tex:1209-1235`: closed-form $m$-th moments, mean
  $\langle x \rangle$, and second moment $\langle x^2 \rangle$.
- `rds_arxiv.tex:1236-1325`: exact derivation of
  $\langle x_2 x_0 \rangle$ and $\langle x_3 x_0 \rangle$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09269

open scoped BigOperators
open MeasureTheory Set

noncomputable section

/-! ### Stationary expectation and dyadic integral decomposition -/

/-- Stationary expectation $\langle g \rangle = \int_0^1 \rho_p(x) g(x)\,dx$ with respect to the
invariant density $\rho_p$ of the Pelikan map. -/
def pelikanExpect (p : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, pelikanDensity p x * g x

lemma pelikanExpect_def (p : ℝ) (g : ℝ → ℝ) :
    pelikanExpect p g = ∫ x in Ioo (0 : ℝ) 1, pelikanDensity p x * g x := by
  unfold pelikanExpect; rfl

@[simp]
lemma pelikanExpect_apply (p : ℝ) (g : ℝ → ℝ) :
    pelikanExpect p g = ∫ x in Ioo (0 : ℝ) 1, pelikanDensity p x * g x := by
  unfold pelikanExpect; rfl

lemma pelikanExpect_congr {p : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, g₁ x = g₂ x) :
    pelikanExpect p g₁ = pelikanExpect p g₂ := by
  rw [pelikanExpect_apply, pelikanExpect_apply]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [h x hx]

lemma pelikanExpect_const_mul (p c : ℝ) (g : ℝ → ℝ) :
    pelikanExpect p (fun x ↦ c * g x) = c * pelikanExpect p g := by
  rw [pelikanExpect_apply, pelikanExpect_apply, ← integral_const_mul]
  congr 1 with x
  ring

private lemma integrableOn_pelikanDensity_mul_dyadicInterval {p : ℝ} (hp0 : 1 / 2 < p)
    (hp1 : p ≤ 1) {g : ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ}
    (hM : ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ M) (n : ℕ) :
    IntegrableOn (fun x ↦ pelikanDensity p x * g x) (dyadicInterval n) ∧
      ∫ x in dyadicInterval n, ‖pelikanDensity p x * g x‖ ≤ M * pelikanMass p n := by
  have h_fin : volume (dyadicInterval n) ≠ ⊤ := by
    rw [volume_dyadicInterval]
    exact ENNReal.ofReal_ne_top
  have hamp : 0 ≤ pelikanAmplitude p n := pelikanAmplitude_nonneg (le_of_lt hp0) hp1 n
  have h_eq : EqOn (fun x ↦ pelikanDensity p x * g x)
      (fun x ↦ pelikanAmplitude p n * g x) (dyadicInterval n) := fun x hx ↦ by
    dsimp only
    rw [pelikanDensity_eq_of_mem hx]
  have h_aesm : AEStronglyMeasurable (fun x ↦ pelikanAmplitude p n * g x)
      (volume.restrict (dyadicInterval n)) :=
    (measurable_const.mul hg_meas).aestronglyMeasurable
  have h_int_const : IntegrableOn (fun _ ↦ pelikanAmplitude p n * M) (dyadicInterval n) :=
    integrableOn_const h_fin
  have h_int_amp : IntegrableOn (fun x ↦ pelikanAmplitude p n * g x) (dyadicInterval n) := by
    refine h_int_const.mono' h_aesm ?_
    refine (ae_restrict_iff' (measurableSet_dyadicInterval n)).mpr
      (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hamp]
    exact mul_le_mul_of_nonneg_left (hM x (dyadicInterval_subset_Ioo n hx)) hamp
  have h_int : IntegrableOn (fun x ↦ pelikanDensity p x * g x) (dyadicInterval n) :=
    h_int_amp.congr_fun h_eq.symm (measurableSet_dyadicInterval n)
  refine ⟨h_int, ?_⟩
  have h_le : ∫ x in dyadicInterval n, ‖pelikanDensity p x * g x‖ ≤
      ∫ _ in dyadicInterval n, pelikanAmplitude p n * M := by
    refine setIntegral_mono_on h_int.norm h_int_const (measurableSet_dyadicInterval n)
      fun x hx ↦ ?_
    rw [pelikanDensity_eq_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg hamp]
    exact mul_le_mul_of_nonneg_left (hM x (dyadicInterval_subset_Ioo n hx)) hamp
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_dyadicInterval,
    ENNReal.toReal_ofReal (by positivity)] at h_le
  rwa [show (2 : ℝ)⁻¹ ^ (n + 1) * (pelikanAmplitude p n * M) = M * pelikanMass p n by
    rw [pelikanMass_apply]; ring] at h_le

/-- Integrability of $\rho_p(x) g(x)$ on $(0, 1)$ for $1/2 < p \le 1$ and any measurable
observable $g$ bounded on $(0, 1)$. -/
theorem integrableOn_pelikanDensity_mul {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ M) :
    IntegrableOn (fun x ↦ pelikanDensity p x * g x) (Ioo (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hpieces : ∀ n : ℕ,
      IntegrableOn (fun x ↦ pelikanDensity p x * g x) (dyadicInterval n) ∧
        ∫ x in dyadicInterval n, ‖pelikanDensity p x * g x‖ ≤ M * pelikanMass p n :=
    integrableOn_pelikanDensity_mul_dyadicInterval hp0 hp1 hg_meas hM
  have hsum_bound : Summable fun n : ℕ ↦ M * pelikanMass p n :=
    (hasSum_pelikanMass hp0 hp1).summable.mul_left M
  have hsum_norm : Summable fun n : ℕ ↦ ∫ x in dyadicInterval n, ‖pelikanDensity p x * g x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (hpieces n).2) hsum_bound
  rw [← iUnion_dyadicInterval]
  exact integrableOn_iUnion_of_summable_integral_norm (fun n ↦ (hpieces n).1) hsum_norm

lemma pelikanExpect_add {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {g₁ g₂ : ℝ → ℝ} (hg₁_meas : Measurable g₁)
    (hg₁_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g₁ x| ≤ M)
    (hg₂_meas : Measurable g₂)
    (hg₂_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g₂ x| ≤ M) :
    pelikanExpect p (fun x ↦ g₁ x + g₂ x) = pelikanExpect p g₁ + pelikanExpect p g₂ := by
  have hi₁ := integrableOn_pelikanDensity_mul hp0 hp1 hg₁_meas hg₁_bdd
  have hi₂ := integrableOn_pelikanDensity_mul hp0 hp1 hg₂_meas hg₂_bdd
  simp only [pelikanExpect_apply, mul_add]
  exact integral_add hi₁ hi₂

lemma pelikanExpect_sub {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {g₁ g₂ : ℝ → ℝ} (hg₁_meas : Measurable g₁)
    (hg₁_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g₁ x| ≤ M)
    (hg₂_meas : Measurable g₂)
    (hg₂_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g₂ x| ≤ M) :
    pelikanExpect p (fun x ↦ g₁ x - g₂ x) = pelikanExpect p g₁ - pelikanExpect p g₂ := by
  have hi₁ := integrableOn_pelikanDensity_mul hp0 hp1 hg₁_meas hg₁_bdd
  have hi₂ := integrableOn_pelikanDensity_mul hp0 hp1 hg₂_meas hg₂_bdd
  simp only [pelikanExpect_apply, mul_sub]
  exact integral_sub hi₁ hi₂

lemma pelikanExpect_finsetSum {ι : Type*} {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    (s : Finset ι) {f : ι → ℝ → ℝ} (hf_meas : ∀ i ∈ s, Measurable (f i))
    (hf_bdd : ∀ i ∈ s, ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |f i x| ≤ M) :
    pelikanExpect p (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, pelikanExpect p (f i) := by
  simp only [pelikanExpect_apply, Finset.mul_sum]
  exact integral_finsetSum s fun i hi ↦
    integrableOn_pelikanDensity_mul hp0 hp1 (hf_meas i hi) (hf_bdd i hi)

/-- Dyadic integral decomposition of the stationary expectation for $1/2 < p \le 1$ and any
measurable observable $g$ bounded on $(0, 1)$:
$\int_0^1 \rho_p(x) g(x)\,dx = \sum_{n=0}^\infty a_n \int_{I_n} g(x)\,dx$. -/
theorem pelikanExpect_eq_tsum {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ M) :
    pelikanExpect p g = ∑' n : ℕ, pelikanAmplitude p n * ∫ x in dyadicInterval n, g x := by
  have hfi : IntegrableOn (fun x ↦ pelikanDensity p x * g x) (⋃ n : ℕ, dyadicInterval n) := by
    rw [iUnion_dyadicInterval]
    exact integrableOn_pelikanDensity_mul hp0 hp1 hg_meas hg_bdd
  rw [pelikanExpect_apply, ← iUnion_dyadicInterval,
    integral_iUnion measurableSet_dyadicInterval pairwise_disjoint_dyadicInterval hfi]
  refine tsum_congr fun n ↦ ?_
  rw [setIntegral_congr_fun (measurableSet_dyadicInterval n) fun x hx ↦ by
    rw [pelikanDensity_eq_of_mem hx]]
  exact integral_const_mul (pelikanAmplitude p n) g

theorem pelikanExpect_const {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (c : ℝ) :
    pelikanExpect p (fun _ ↦ c) = c := by
  rw [pelikanExpect_eq_tsum hp0 hp1 measurable_const ⟨|c|, fun _ _ ↦ le_rfl⟩]
  have hterm : (fun n : ℕ ↦ pelikanAmplitude p n * ∫ _ in dyadicInterval n, c) =
      fun n : ℕ ↦ c * pelikanMass p n := by
    ext n
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_dyadicInterval,
      ENNReal.toReal_ofReal (by positivity), pelikanMass_apply]
    ring
  rw [hterm, tsum_mul_left, tsum_pelikanMass_eq_one hp0 hp1, mul_one]

private lemma integrableOn_pelikanDensity_mul_comp_expand {p : ℝ} (hp0 : 1 / 2 < p)
    (hp1 : p ≤ 1) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ M) :
    IntegrableOn (fun x ↦ pelikanDensity p x * g (pelikanExpand x)) (Ioo (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := hg_bdd
  refine integrableOn_pelikanDensity_mul hp0 hp1 (hg_meas.comp measurable_pelikanExpand)
    ⟨max M |g 0|, fun x _ ↦ ?_⟩
  have hex : pelikanExpand x ∈ Ico (0 : ℝ) 1 := pelikanExpand_mem_Ico x
  rcases eq_or_lt_of_le hex.1 with h0 | hpos
  · rw [← h0]
    exact le_max_right _ _
  · exact (hM _ ⟨hpos, hex.2⟩).trans (le_max_left _ _)

private lemma integrableOn_pelikanDensity_mul_comp_contract {p : ℝ} (hp0 : 1 / 2 < p)
    (hp1 : p ≤ 1) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ M) :
    IntegrableOn (fun x ↦ pelikanDensity p x * g (pelikanContract x)) (Ioo (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := hg_bdd
  refine integrableOn_pelikanDensity_mul hp0 hp1 (hg_meas.comp measurable_pelikanContract)
    ⟨M, fun x hx ↦ hM (pelikanContract x) ?_⟩
  rw [pelikanContract_apply]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma measurable_pelikanExpectOp {p : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (pelikanExpectOp p g) := by
  rw [pelikanExpectOp_def]
  exact (measurable_const.mul (hg.comp measurable_pelikanExpand)).add
    (measurable_const.mul (hg.comp measurable_pelikanContract))

private lemma measurable_iterate_pelikanExpectOp {p : ℝ} {g : ℝ → ℝ} (hg : Measurable g) (t : ℕ) :
    Measurable ((pelikanExpectOp p)^[t] g) := by
  induction t with
  | zero => simpa using hg
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact measurable_pelikanExpectOp ih

private lemma bdd_pelikanExpectOp (p : ℝ) {g : ℝ → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ M) :
    ∃ M' : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |pelikanExpectOp p g x| ≤ M' := by
  obtain ⟨M, hM⟩ := hg_bdd
  refine ⟨(|p| + |1 - p|) * max M |g 0|, fun x hx ↦ ?_⟩
  have hex : |g (pelikanExpand x)| ≤ max M |g 0| := by
    have hmem : pelikanExpand x ∈ Ico (0 : ℝ) 1 := pelikanExpand_mem_Ico x
    rcases eq_or_lt_of_le hmem.1 with h0 | hpos
    · rw [← h0]; exact le_max_right _ _
    · exact (hM _ ⟨hpos, hmem.2⟩).trans (le_max_left _ _)
  have hco : |g (pelikanContract x)| ≤ max M |g 0| := by
    have hmem : pelikanContract x ∈ Ioo (0 : ℝ) 1 := by
      rw [pelikanContract_apply]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hM _ hmem).trans (le_max_left _ _)
  rw [pelikanExpectOp_apply]
  calc
    |p * g (pelikanExpand x) + (1 - p) * g (pelikanContract x)|
      ≤ |p * g (pelikanExpand x)| + |(1 - p) * g (pelikanContract x)| := abs_add_le _ _
    _ = |p| * |g (pelikanExpand x)| + |1 - p| * |g (pelikanContract x)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |p| * max M |g 0| + |1 - p| * max M |g 0| :=
        add_le_add (mul_le_mul_of_nonneg_left hex (abs_nonneg p))
          (mul_le_mul_of_nonneg_left hco (abs_nonneg (1 - p)))
    _ = (|p| + |1 - p|) * max M |g 0| := by ring

private lemma bdd_iterate_pelikanExpectOp (p : ℝ) {g : ℝ → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ M) (t : ℕ) :
    ∃ M' : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |(pelikanExpectOp p)^[t] g x| ≤ M' := by
  induction t with
  | zero => simpa using hg_bdd
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact bdd_pelikanExpectOp p ih

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ}
    (hf : IntervalIntegrable f₁ volume a b) (h : ∀ x ∈ Ioo a b, f₁ x = f₂ x) :
    IntervalIntegrable f₂ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hf ⊢
  exact hf.congr_fun h measurableSet_Ioo

/-- Stationarity duality $\int_0^1 \rho_p(x)(U_p g)(x)\,dx = \int_0^1 \rho_p(x) g(x)\,dx$
between the expectation evolution operator $U_p$ and the Perron–Frobenius fixed point
$P_p \rho_p = \rho_p$ for $1/2 < p \le 1$. -/
theorem pelikanExpect_pelikanExpectOp {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ M) :
    pelikanExpect p (pelikanExpectOp p g) = pelikanExpect p g := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hint_ex : IntegrableOn (fun x ↦ pelikanDensity p x * g (pelikanExpand x)) (Ioo (0 : ℝ) 1) :=
    integrableOn_pelikanDensity_mul_comp_expand hp0 hp1 hg_meas ⟨M, hM⟩
  have hint_co : IntegrableOn (fun x ↦ pelikanDensity p x * g (pelikanContract x))
      (Ioo (0 : ℝ) 1) :=
    integrableOn_pelikanDensity_mul_comp_contract hp0 hp1 hg_meas ⟨M, hM⟩
  have hint_g : IntegrableOn (fun x ↦ pelikanDensity p x * g x) (Ioo (0 : ℝ) 1) :=
    integrableOn_pelikanDensity_mul hp0 hp1 hg_meas ⟨M, hM⟩
  have hsplit : pelikanExpect p (pelikanExpectOp p g) =
      p * (∫ x in (0 : ℝ)..1, pelikanDensity p x * g (pelikanExpand x)) +
        (1 - p) * (∫ x in (0 : ℝ)..1, pelikanDensity p x * g (pelikanContract x)) := by
    rw [pelikanExpect_apply]
    have hfun : (fun x ↦ pelikanDensity p x * pelikanExpectOp p g x) =
        fun x ↦ p * (pelikanDensity p x * g (pelikanExpand x)) +
          (1 - p) * (pelikanDensity p x * g (pelikanContract x)) := by
      ext x
      rw [pelikanExpectOp_apply]
      ring
    rw [hfun, integral_add (hint_ex.const_mul p) (hint_co.const_mul (1 - p)),
      integral_const_mul, integral_const_mul,
      ← intervalIntegral_eq_setIntegral_Ioo zero_le_one,
      ← intervalIntegral_eq_setIntegral_Ioo zero_le_one]
  have hII_ex : IntervalIntegrable (fun x ↦ pelikanDensity p x * g (pelikanExpand x)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_ex
  have hII_ex1 :
      IntervalIntegrable (fun x ↦ pelikanDensity p x * g (pelikanExpand x)) volume 0 (1 / 2) := by
    refine hII_ex.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hII_ex2 :
      IntervalIntegrable (fun x ↦ pelikanDensity p x * g (pelikanExpand x)) volume (1 / 2) 1 := by
    refine hII_ex.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have h_ex1_eq :
      ∫ x in (0 : ℝ)..(1 / 2), pelikanDensity p x * g (pelikanExpand x) =
        (2 : ℝ)⁻¹ * ∫ y in (0 : ℝ)..1, pelikanDensity p (y / 2) * g y := by
    rw [intervalIntegral_eq_setIntegral_Ioo (by norm_num)]
    have hcongr :
        ∫ x in Ioo (0 : ℝ) (1 / 2), pelikanDensity p x * g (pelikanExpand x) =
          ∫ x in Ioo (0 : ℝ) (1 / 2), pelikanDensity p ((2 * x) / 2) * g (2 * x) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [pelikanExpand_eq_two_mul hx.1.le hx.2, mul_div_cancel_left₀ x (by norm_num)]
    rw [hcongr, ← intervalIntegral_eq_setIntegral_Ioo (by norm_num)]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun y ↦ pelikanDensity p (y / 2) * g y) (a := (0 : ℝ)) (b := 1 / 2) (c := 2) (by norm_num)
    simpa [mul_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hcomp
  have h_ex2_eq :
      ∫ x in (1 / 2 : ℝ)..1, pelikanDensity p x * g (pelikanExpand x) =
        (2 : ℝ)⁻¹ * ∫ y in (0 : ℝ)..1, pelikanDensity p ((y + 1) / 2) * g y := by
    rw [intervalIntegral_eq_setIntegral_Ioo (by norm_num)]
    have hcongr :
        ∫ x in Ioo (1 / 2 : ℝ) 1, pelikanDensity p x * g (pelikanExpand x) =
          ∫ x in Ioo (1 / 2 : ℝ) 1, pelikanDensity p (((2 * x - 1) + 1) / 2) * g (2 * x - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [pelikanExpand_eq_two_mul_sub_one hx.1.le hx.2,
        show (2 * x - 1 + 1) / 2 = x by ring]
    rw [hcongr, ← intervalIntegral_eq_setIntegral_Ioo (by norm_num)]
    have hcomp := intervalIntegral.integral_comp_mul_sub
      (fun y ↦ pelikanDensity p ((y + 1) / 2) * g y) (a := (1 / 2 : ℝ)) (b := 1)
      (c := 2) (by norm_num) 1
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hcomp
    exact hcomp
  have hII_co :
      IntervalIntegrable (fun x ↦ pelikanDensity p x * g (pelikanContract x)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_co
  have h_co_eq :
      ∫ x in (0 : ℝ)..1, pelikanDensity p x * g (pelikanContract x) =
        2 * ∫ y in (0 : ℝ)..(1 / 2), pelikanDensity p (2 * y) * g y := by
    have hfun : (fun x ↦ pelikanDensity p x * g (pelikanContract x)) =
        fun x ↦ (fun y ↦ pelikanDensity p (2 * y) * g y) (x / 2) := by
      ext x
      dsimp only
      rw [pelikanContract_apply, show 2 * (x / 2) = x by ring]
    rw [hfun]
    have hcomp := intervalIntegral.integral_comp_div
      (fun y ↦ pelikanDensity p (2 * y) * g y) (a := (0 : ℝ)) (b := 1) (c := 2) (by norm_num)
    simpa [zero_div, smul_eq_mul] using hcomp
  let f1 : ℝ → ℝ := fun y ↦ (p / 2) * (pelikanDensity p (y / 2) * g y)
  let f2 : ℝ → ℝ := fun y ↦ (p / 2) * (pelikanDensity p ((y + 1) / 2) * g y)
  let f3 : ℝ → ℝ := fun y ↦ (if y < 1 / 2 then 2 * (1 - p) * pelikanDensity p (2 * y) else 0) * g y
  have hII_left : IntervalIntegrable (fun y ↦ pelikanDensity p (y / 2) * g y) volume 0 1 := by
    have h1 : IntervalIntegrable (fun x ↦ (fun y ↦ pelikanDensity p (y / 2) * g y) (2 * x))
        volume (0 / 2) (1 / 2) := by
      rw [zero_div]
      refine intervalIntegrable_congr_Ioo (by norm_num) hII_ex1 fun x hx ↦ ?_
      dsimp only
      rw [pelikanExpand_eq_two_mul hx.1.le hx.2, mul_div_cancel_left₀ x (by norm_num)]
    exact (IntervalIntegrable.comp_mul_left_iff (f := fun y ↦ pelikanDensity p (y / 2) * g y)
      (a := 0) (b := 1) (c := 2) (by norm_num)).mp h1
  have hII_f1 : IntervalIntegrable f1 volume 0 1 := hII_left.const_mul (p / 2)
  have hII_f2 : IntervalIntegrable f2 volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h_const_bd : IntegrableOn (fun _ : ℝ ↦ |p / 2| * |pelikanAmplitude p 0| * M)
        (Ioo (0 : ℝ) 1) :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hmeas2 : Measurable fun y : ℝ ↦ (p / 2) * (pelikanAmplitude p 0 * g y) :=
      measurable_const.mul (measurable_const.mul hg_meas)
    have hf2_eq : EqOn f2 (fun y ↦ (p / 2) * (pelikanAmplitude p 0 * g y)) (Ioo (0 : ℝ) 1) := by
      intro y hy
      dsimp only [f2]
      rw [pelikanDensity_eq_of_mem (add_one_div_two_mem_dyadicInterval_zero hy)]
    refine IntegrableOn.congr_fun ?_ hf2_eq.symm measurableSet_Ioo
    refine h_const_bd.mono' hmeas2.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM y hy) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hII_f3_half : IntervalIntegrable f3 volume 0 (1 / 2) := by
    have hcomp : IntervalIntegrable (fun y ↦ pelikanDensity p (2 * y) * g y) volume 0 (1 / 2) := by
      have h0 : IntervalIntegrable (fun y ↦ (fun x ↦ pelikanDensity p x * g (pelikanContract x))
          (2 * y)) volume (0 / 2) (1 / 2) :=
        hII_co.comp_mul_left (c := 2)
      rw [zero_div] at h0
      refine h0.congr_ae ?_
      filter_upwards with y
      rw [pelikanContract_apply, show (2 * y) / 2 = y by ring]
    refine intervalIntegrable_congr_Ioo (by norm_num) (hcomp.const_mul (2 * (1 - p))) ?_
    intro y hy
    dsimp only [f3]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hy.2 hnot]
    ring
  have hII_f3_upper : IntervalIntegrable f3 volume (1 / 2) 1 := by
    have h0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume (1 / 2) 1 :=
      intervalIntegrable_const
    exact intervalIntegrable_congr_Ioo (by norm_num) h0 fun y hy ↦ by
      dsimp only [f3]
      rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hy.1.le), zero_mul]
  have hII_f3 : IntervalIntegrable f3 volume 0 1 := hII_f3_half.trans hII_f3_upper
  have hf3_int :
      ∫ y in (0 : ℝ)..1, f3 y =
        (1 - p) * (2 * ∫ y in (0 : ℝ)..(1 / 2), pelikanDensity p (2 * y) * g y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hII_f3_half hII_f3_upper]
    have hleft :
        ∫ y in (0 : ℝ)..(1 / 2), f3 y =
          (1 - p) * (2 * ∫ y in (0 : ℝ)..(1 / 2), pelikanDensity p (2 * y) * g y) := by
      rw [intervalIntegral_eq_setIntegral_Ioo (by norm_num)]
      have hcongr :
          ∫ y in Ioo (0 : ℝ) (1 / 2), f3 y =
            ∫ y in Ioo (0 : ℝ) (1 / 2), (2 * (1 - p)) * (pelikanDensity p (2 * y) * g y) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        dsimp only [f3]
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hy.2 hnot]
        ring
      rw [hcongr, integral_const_mul, ← intervalIntegral_eq_setIntegral_Ioo (by norm_num)]
      ring
    have hright : ∫ y in (1 / 2 : ℝ)..1, f3 y = 0 := by
      rw [intervalIntegral_eq_setIntegral_Ioo (by norm_num)]
      have hcongr : ∫ y in Ioo (1 / 2 : ℝ) 1, f3 y = ∫ _ in Ioo (1 / 2 : ℝ) 1, (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        dsimp only [f3]
        rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hy.1.le), zero_mul]
      rw [hcongr, integral_zero]
    rw [hleft, hright, add_zero]
  have h_sum_eq :
      pelikanExpect p (pelikanExpectOp p g) =
        ∫ y in (0 : ℝ)..1, (f1 y + f2 y + f3 y) := by
    rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals hII_ex1 hII_ex2,
      h_ex1_eq, h_ex2_eq, h_co_eq, ← hf3_int,
      intervalIntegral.integral_add (hII_f1.add hII_f2) hII_f3,
      intervalIntegral.integral_add hII_f1 hII_f2]
    have hf1_eq : ∫ y in (0 : ℝ)..1, f1 y =
        (p / 2) * ∫ y in (0 : ℝ)..1, pelikanDensity p (y / 2) * g y := by
      simpa only [f1] using intervalIntegral.integral_const_mul (p / 2)
        (fun y ↦ pelikanDensity p (y / 2) * g y)
    have hf2_eq : ∫ y in (0 : ℝ)..1, f2 y =
        (p / 2) * ∫ y in (0 : ℝ)..1, pelikanDensity p ((y + 1) / 2) * g y := by
      simpa only [f2] using intervalIntegral.integral_const_mul (p / 2)
        (fun y ↦ pelikanDensity p ((y + 1) / 2) * g y)
    rw [hf1_eq, hf2_eq]
    ring
  rw [h_sum_eq, intervalIntegral_eq_setIntegral_Ioo zero_le_one, pelikanExpect_apply]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  dsimp only [f1, f2, f3]
  have htr :
      (p / 2) * (pelikanDensity p (y / 2) * g y) +
          (p / 2) * (pelikanDensity p ((y + 1) / 2) * g y) +
          (if y < 1 / 2 then 2 * (1 - p) * pelikanDensity p (2 * y) else 0) * g y =
        pelikanTransferOp p (pelikanDensity p) y * g y := by
    rw [pelikanTransferOp_apply]
    ring
  rw [htr, pelikanTransferOp_pelikanDensity (by linarith) hy]

/-- Stationarity under arbitrary iterates $U_p^t$:
$\int_0^1 \rho_p(x)(U_p^t g)(x)\,dx = \int_0^1 \rho_p(x) g(x)\,dx$ for $1/2 < p \le 1$. -/
theorem pelikanExpect_iterate_pelikanExpectOp {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ M)
    (t : ℕ) : pelikanExpect p ((pelikanExpectOp p)^[t] g) = pelikanExpect p g := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',
      pelikanExpect_pelikanExpectOp hp0 hp1 (measurable_iterate_pelikanExpectOp hg_meas t)
        (bdd_iterate_pelikanExpectOp p hg_bdd t),
      ih]

/-! ### Moments, mean, and variance of the invariant density -/

/-- The $m$-th stationary moment $\langle x^m \rangle = \int_0^1 \rho_p(x) x^m\,dx$
(`Appendix C`). -/
def pelikanMoment (p : ℝ) (m : ℕ) : ℝ :=
  pelikanExpect p (fun x ↦ x ^ m)

lemma pelikanMoment_def (p : ℝ) (m : ℕ) :
    pelikanMoment p m = pelikanExpect p (fun x ↦ x ^ m) := by
  unfold pelikanMoment; rfl

@[simp]
lemma pelikanMoment_apply (p : ℝ) (m : ℕ) :
    pelikanMoment p m = pelikanExpect p (fun x ↦ x ^ m) := by
  unfold pelikanMoment; rfl

private lemma setIntegral_dyadicInterval_pow (n m : ℕ) :
    ∫ x in dyadicInterval n, x ^ m =
      ((1 - (2 : ℝ)⁻¹ ^ (m + 1)) / ((m : ℝ) + 1)) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ n := by
  have hle : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  rw [dyadicInterval_def, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    integral_pow]
  have h1 : ((2 : ℝ)⁻¹ ^ n) ^ (m + 1) = ((2 : ℝ)⁻¹ ^ (m + 1)) ^ n := pow_right_comm _ _ _
  have h2 : ((2 : ℝ)⁻¹ ^ (n + 1)) ^ (m + 1) =
      (2 : ℝ)⁻¹ ^ (m + 1) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ n := by
    rw [pow_right_comm, pow_succ']
  rw [h1, h2]
  ring

/-- Closed-form $m$-th moment of the Pelikan invariant density for $1/2 < p \le 1$ and $m \ge 0$:
$\langle x^m \rangle = \frac{2^m}{m+1} \cdot \frac{2p - 1}{(2^m + 1)p - 1}$. -/
theorem pelikanMoment_eq {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (m : ℕ) :
    pelikanMoment p m =
      ((2 : ℝ) ^ m / ((m : ℝ) + 1)) * ((2 * p - 1) / (((2 : ℝ) ^ m + 1) * p - 1)) := by
  have hbnd : ∀ x ∈ Ioo (0 : ℝ) 1, |x ^ m| ≤ (1 : ℝ) := fun x hx ↦ by
    rw [abs_of_nonneg (pow_nonneg (le_of_lt hx.1) m)]
    exact pow_le_one₀ (le_of_lt hx.1) (le_of_lt hx.2)
  have hmeas : Measurable fun x : ℝ ↦ x ^ m := measurable_id.pow_const m
  rw [pelikanMoment_apply, pelikanExpect_eq_tsum hp0 hp1 hmeas ⟨1, hbnd⟩]
  simp_rw [setIntegral_dyadicInterval_pow _ m]
  set s : ℝ := (2 : ℝ)⁻¹ ^ (m + 1)
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < 1 := by
    change (2 : ℝ)⁻¹ ^ (m + 1) < 1
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2m_ne : (2 : ℝ) ^ m ≠ (0 : ℝ) := by positivity
  have hs_inv : s = ((2 : ℝ) * (2 : ℝ) ^ m)⁻¹ := by
    dsimp [s]
    rw [inv_pow, pow_succ']
  have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hden_ne : ((2 : ℝ) ^ m + 1) * p - 1 ≠ 0 := by nlinarith
  have h1s_ne : 1 - s ≠ 0 := by linarith
  by_cases hp23 : p = 2 / 3
  · subst hp23
    have hrew : (fun n : ℕ ↦ pelikanAmplitude (2 / 3) n * (((1 - s) / ((m : ℝ) + 1)) * s ^ n)) =
        fun n : ℕ ↦ ((1 - s) / (2 * ((m : ℝ) + 1))) * (((n : ℝ) + 1) * s ^ n) := by
      ext n
      rw [pelikanAmplitude_two_thirds]
      field [hm1_ne]
    rw [hrew]
    have hgeom : HasSum (fun n : ℕ ↦ s ^ n) ((1 - s)⁻¹) :=
      hasSum_geometric_of_lt_one (le_of_lt hs_pos) hs_lt
    have hnorm : ‖s‖ < 1 := by
      rw [Real.norm_of_nonneg (le_of_lt hs_pos)]
      exact hs_lt
    have hlin : HasSum (fun n : ℕ ↦ (n : ℝ) * s ^ n) (s / (1 - s) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one hnorm
    have hcomb : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * s ^ n)
        (s / (1 - s) ^ 2 + (1 - s)⁻¹) := by
      simpa [add_mul, one_mul] using hlin.add hgeom
    have hsum := hcomb.mul_left ((1 - s) / (2 * ((m : ℝ) + 1)))
    rw [hsum.tsum_eq]
    have h_step : ((1 - s) / (2 * ((m : ℝ) + 1))) * (s / (1 - s) ^ 2 + (1 - s)⁻¹) =
        1 / (2 * ((m : ℝ) + 1) * (1 - s)) := by
      field [hm1_ne, h1s_ne]
    rw [h_step, hs_inv]
    field (disch := nlinarith)
  · have hp_pos : 0 < p := by linarith
    have h3p2 : 3 * p - 2 ≠ 0 := by
      intro h; apply hp23; linarith
    set r : ℝ := 2 * (1 - p) / p
    set C : ℝ := ((1 - s) / ((m : ℝ) + 1)) * ((2 * p - 1) / (3 * p - 2))
    have hrew : (fun n : ℕ ↦ pelikanAmplitude p n * (((1 - s) / ((m : ℝ) + 1)) * s ^ n)) =
        fun n : ℕ ↦ C * (s ^ n - r * (r * s) ^ n) := by
      ext n
      rw [pelikanAmplitude_eq (ne_of_gt hp_pos) hp23 n]
      dsimp [r, C]
      rw [pow_succ', mul_pow]
      ring
    rw [hrew]
    have hrs_nonneg : 0 ≤ r * s := mul_nonneg (div_nonneg (by linarith) (le_of_lt hp_pos))
      (le_of_lt hs_pos)
    have hrs_eq : r * s = (1 - p) / (p * (2 : ℝ) ^ m) := by
      dsimp [r]
      rw [hs_inv]
      field [hp_pos.ne', h2m_ne]
    have hrs_lt : r * s < 1 := by
      rw [hrs_eq, div_lt_one (by positivity)]
      nlinarith
    have hs_sum : HasSum (fun n : ℕ ↦ s ^ n) ((1 - s)⁻¹) :=
      hasSum_geometric_of_lt_one (le_of_lt hs_pos) hs_lt
    have hrs_sum : HasSum (fun n : ℕ ↦ (r * s) ^ n) ((1 - r * s)⁻¹) :=
      hasSum_geometric_of_lt_one hrs_nonneg hrs_lt
    have hsum := (hs_sum.sub (hrs_sum.mul_left r)).mul_left C
    rw [hsum.tsum_eq]
    have h1rs_ne : 1 - r * s ≠ 0 := by linarith
    have h_sub : (1 - s)⁻¹ - r * (1 - r * s)⁻¹ = (1 - r) / ((1 - s) * (1 - r * s)) := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_sub_div _ _ h1s_ne h1rs_ne]
      congr 1
      ring
    have h_1r : ((2 * p - 1) / (3 * p - 2)) * (1 - r) = (2 * p - 1) / p := by
      have hr_sub : 1 - r = (3 * p - 2) / p := by
        dsimp [r]
        rw [one_sub_div hp_pos.ne']
        ring
      rw [hr_sub, div_mul_div_cancel₀ h3p2]
    have h_step : C * ((1 - s)⁻¹ - r * (1 - r * s)⁻¹) =
        (2 * p - 1) / (((m : ℝ) + 1) * (p * (1 - r * s))) := by
      rw [h_sub]
      dsimp [C]
      calc
        ((1 - s) / ((m : ℝ) + 1) * ((2 * p - 1) / (3 * p - 2))) *
            ((1 - r) / ((1 - s) * (1 - r * s)))
          = (((2 * p - 1) / (3 * p - 2)) * (1 - r)) *
              ((1 - s) / (((m : ℝ) + 1) * ((1 - s) * (1 - r * s)))) := by
            rw [div_mul_div_comm, div_mul_div_comm]
            conv_rhs => rw [div_mul_eq_mul_div, div_mul_div_comm]
            congr 1 <;> ring
        _ = ((2 * p - 1) / p) * ((1 - s) / (((m : ℝ) + 1) * ((1 - s) * (1 - r * s)))) := by
            rw [h_1r]
        _ = ((2 * p - 1) / p) * (1 / (((m : ℝ) + 1) * (1 - r * s))) := by
            congr 1
            rw [show ((m : ℝ) + 1) * ((1 - s) * (1 - r * s)) =
                (1 - s) * (((m : ℝ) + 1) * (1 - r * s)) by ring,
              show (1 - s) / ((1 - s) * (((m : ℝ) + 1) * (1 - r * s))) =
                ((1 - s) * 1) / ((1 - s) * (((m : ℝ) + 1) * (1 - r * s))) by rw [mul_one],
              mul_div_mul_left _ _ h1s_ne]
        _ = (2 * p - 1) / (((m : ℝ) + 1) * (p * (1 - r * s))) := by
            rw [div_mul_div_comm, mul_one]
            ring
    have hp2m : p * (2 : ℝ) ^ m ≠ 0 := mul_ne_zero hp_pos.ne' h2m_ne
    have h_inner : p * (1 - (1 - p) / (p * (2 : ℝ) ^ m)) =
        (((2 : ℝ) ^ m + 1) * p - 1) / (2 : ℝ) ^ m := by
      rw [one_sub_div hp2m, mul_div_assoc',
        show p * (p * (2 : ℝ) ^ m - (1 - p)) = p * (((2 : ℝ) ^ m + 1) * p - 1) by ring,
        mul_div_mul_left _ _ hp_pos.ne']
    rw [h_step, hrs_eq, h_inner, mul_div_assoc', div_div_eq_mul_div, div_mul_div_comm]
    ring

theorem pelikanMoment_zero {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanMoment p 0 = 1 := by
  rw [pelikanMoment_eq hp0 hp1 0]
  norm_num
  linarith

/-- Stationary mean $\langle x \rangle = \int_0^1 \rho_p(x) x\,dx$ (`Appendix C`). -/
def pelikanMean (p : ℝ) : ℝ :=
  pelikanExpect p id

lemma pelikanMean_def (p : ℝ) : pelikanMean p = pelikanExpect p id := by
  unfold pelikanMean; rfl

@[simp]
lemma pelikanMean_apply (p : ℝ) : pelikanMean p = pelikanExpect p id := by
  unfold pelikanMean; rfl

lemma pelikanMean_eq_pelikanMoment_one (p : ℝ) : pelikanMean p = pelikanMoment p 1 := by
  simp only [pelikanMean_apply, pelikanMoment_apply, pow_one]
  rfl

/-- Closed-form stationary mean $\langle x \rangle = \frac{2p - 1}{3p - 1}$ for $1/2 < p \le 1$
(`Appendix C`). -/
theorem pelikanMean_eq {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanMean p = (2 * p - 1) / (3 * p - 1) := by
  rw [pelikanMean_eq_pelikanMoment_one, pelikanMoment_eq hp0 hp1 1]
  norm_num

theorem pelikanMean_at_one : pelikanMean 1 = 1 / 2 := by
  rw [pelikanMean_eq (by norm_num) le_rfl]
  norm_num

/-- Stationary second moment $\langle x^2 \rangle = \int_0^1 \rho_p(x) x^2\,dx$
(`Appendix C`). -/
def pelikanSecondMoment (p : ℝ) : ℝ :=
  pelikanMoment p 2

lemma pelikanSecondMoment_def (p : ℝ) : pelikanSecondMoment p = pelikanMoment p 2 := by
  unfold pelikanSecondMoment; rfl

@[simp]
lemma pelikanSecondMoment_apply (p : ℝ) : pelikanSecondMoment p = pelikanMoment p 2 := by
  unfold pelikanSecondMoment; rfl

/-- Closed-form stationary second moment $\langle x^2 \rangle = \frac{4(2p - 1)}{3(5p - 1)}$
for $1/2 < p \le 1$ (`Appendix C`). -/
theorem pelikanSecondMoment_eq {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanSecondMoment p = 4 * (2 * p - 1) / (3 * (5 * p - 1)) := by
  rw [pelikanSecondMoment_apply, pelikanMoment_eq hp0 hp1 2]
  norm_num
  field (disch := linarith)

theorem pelikanSecondMoment_at_one : pelikanSecondMoment 1 = 1 / 3 := by
  rw [pelikanSecondMoment_eq (by norm_num) le_rfl]
  norm_num

/-- Stationary variance $\langle x^2 \rangle - \langle x \rangle^2$ appearing in the denominator
of the normalized correlation function. -/
def pelikanVariance (p : ℝ) : ℝ :=
  pelikanSecondMoment p - (pelikanMean p) ^ 2

lemma pelikanVariance_def (p : ℝ) :
    pelikanVariance p = pelikanSecondMoment p - (pelikanMean p) ^ 2 := by
  unfold pelikanVariance; rfl

@[simp]
lemma pelikanVariance_apply (p : ℝ) :
    pelikanVariance p = pelikanSecondMoment p - (pelikanMean p) ^ 2 := by
  unfold pelikanVariance; rfl

/-- Closed-form stationary variance
$\langle x^2 \rangle - \langle x \rangle^2 =
\frac{(2p - 1)(6p^2 - 3p + 1)}{3(3p - 1)^2(5p - 1)}$ for $1/2 < p \le 1$. -/
theorem pelikanVariance_eq {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanVariance p =
      (2 * p - 1) * (6 * p ^ 2 - 3 * p + 1) / (3 * (3 * p - 1) ^ 2 * (5 * p - 1)) := by
  rw [pelikanVariance_apply, pelikanSecondMoment_eq hp0 hp1, pelikanMean_eq hp0 hp1]
  field (disch := linarith)

theorem pelikanVariance_pos {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    0 < pelikanVariance p := by
  rw [pelikanVariance_eq hp0 hp1]
  have h2p1 : 0 < 2 * p - 1 := by linarith
  have h3p1 : 0 < 3 * p - 1 := by linarith
  have h5p1 : 0 < 5 * p - 1 := by linarith
  have hquad : 0 < 6 * p ^ 2 - 3 * p + 1 := by
    have hsq : 0 ≤ (p - 1 / 4) ^ 2 := sq_nonneg _
    linarith
  positivity

theorem pelikanVariance_at_one : pelikanVariance 1 = 1 / 12 := by
  rw [pelikanVariance_eq (by norm_num) le_rfl]
  norm_num

/-! ### Exact autocorrelation function and normalized correlation function (`k = 1, 2, 3`) -/

private lemma pelikanAmplitude_one_eq {p : ℝ} (hp : p ≠ 0) :
    pelikanAmplitude p 1 = (2 * p - 1) * (2 - p) / p ^ 2 := by
  rw [pelikanAmplitude_apply, Finset.sum_range_succ, Finset.sum_range_one]
  field [hp]

private lemma pelikanAmplitude_two_eq {p : ℝ} (hp : p ≠ 0) :
    pelikanAmplitude p 2 = (2 * p - 1) * (3 * p ^ 2 - 6 * p + 4) / p ^ 3 := by
  rw [pelikanAmplitude_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  field [hp]

private lemma fract_nat_mul_eq {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Int.fract ((N : ℝ) * x) =
      (N : ℝ) * x - ∑ j ∈ Finset.Ico 1 N,
        (j : ℝ) * (Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set k : ℤ := ⌊(N : ℝ) * x⌋
  have hk_nonneg : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hN_pos) (le_of_lt hx.1))
  set j : ℕ := k.toNat
  have hj_cast : (j : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have hj_real : (j : ℝ) = (k : ℝ) := by exact_mod_cast hj_cast
  have hk_lt : k < (N : ℤ) := by
    rw [Int.floor_lt]
    exact_mod_cast (mul_lt_iff_lt_one_right hN_pos).mpr hx.2
  have hj_lt : j < N := by omega
  have hj_mem : x ∈ Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N) := by
    rw [mem_Ico, div_le_iff₀ hN_pos, lt_div_iff₀ hN_pos, hj_real, mul_comm x]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hdisj : ∀ i : ℕ, i ≠ j → x ∉ Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N) := by
    intro i hij hmem
    rw [mem_Ico] at hmem hj_mem
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hi1 : ((i : ℝ) + 1) / N ≤ (j : ℝ) / N := by
        gcongr
        exact_mod_cast hlt
      linarith [hmem.2, hj_mem.1]
    · have hj1 : ((j : ℝ) + 1) / N ≤ (i : ℝ) / N := by
        gcongr
        exact_mod_cast hgt
      linarith [hj_mem.2, hmem.1]
  by_cases hj0 : j = 0
  · have hsum0 : ∑ i ∈ Finset.Ico 1 N,
        (i : ℝ) * (Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hine : i ≠ j := by
        rw [Finset.mem_Ico] at hi
        omega
      rw [indicator_of_notMem (hdisj i hine), mul_zero]
    have hk0 : ⌊(N : ℝ) * x⌋ = 0 :=
      show k = 0 from by rw [← hj_cast, hj0]; rfl
    rw [hsum0, sub_zero, Int.fract, hk0]
    norm_num
  · have hj_ico : j ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, hj_lt⟩
    have hsum_eq : ∑ i ∈ Finset.Ico 1 N,
        (i : ℝ) * (Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x =
        (j : ℝ) := by
      rw [Finset.sum_eq_single j]
      · simp [hj_mem]
      · intro i _ hij
        rw [indicator_of_notMem (hdisj i hij), mul_zero]
      · intro hnot
        exact absurd hj_ico hnot
    rw [hsum_eq, hj_real, Int.fract]

private lemma setIntegral_pelikanDensity_mul_id_Ico {p : ℝ} {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hsub : Ico a b ⊆ dyadicInterval n) :
    pelikanExpect p (fun x ↦ (Ico a b).indicator (fun _ ↦ (1 : ℝ)) x * x) =
      pelikanAmplitude p n * ((b ^ 2 - a ^ 2) / 2) := by
  have hsub_Ioo : Ico a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_lt_of_le ha hx.1, lt_of_lt_of_le hx.2 hb⟩
  have hcongr : EqOn
      (fun x ↦ pelikanDensity p x * ((Ico a b).indicator (fun _ ↦ (1 : ℝ)) x * x))
      ((Ico a b).indicator fun x ↦ pelikanAmplitude p n * x) (Ioo (0 : ℝ) 1) := by
    intro x _
    by_cases hx : x ∈ Ico a b
    · simp [hx, pelikanDensity_eq_of_mem (hsub hx)]
    · simp [hx]
  rw [pelikanExpect_apply, setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub_Ioo,
    integral_const_mul, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_id]

private lemma pelikanExpect_fract_nat_mul_self {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    pelikanExpect p (fun x ↦ Int.fract ((N : ℝ) * x) * x) =
      (N : ℝ) * pelikanSecondMoment p -
        ∑ j ∈ Finset.Ico 1 N, (j : ℝ) *
          pelikanExpect p (fun x ↦
            (Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x * x) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcongr : pelikanExpect p (fun x ↦ Int.fract ((N : ℝ) * x) * x) =
      pelikanExpect p (fun x ↦
        (N : ℝ) * x ^ 2 - ∑ j ∈ Finset.Ico 1 N,
          (j : ℝ) *
            ((Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x * x)) := by
    refine pelikanExpect_congr fun x hx ↦ ?_
    rw [fract_nat_mul_eq hN hx, sub_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  rw [hcongr]
  have hf_meas : ∀ j ∈ Finset.Ico 1 N, Measurable fun x : ℝ ↦
      (j : ℝ) *
        ((Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x * x) :=
    fun j _ ↦ measurable_const.mul
      ((measurable_const.indicator measurableSet_Ico).mul measurable_id)
  have hf_bdd_pt : ∀ (j : ℕ) {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 →
      |(j : ℝ) *
        ((Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x * x)| ≤ (j : ℝ) := by
    intro j x hx
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_mul, abs_of_nonneg hx.1.le]
    have h1 : |(Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases hmem : x ∈ Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N) <;> simp [hmem]
    have hx1 :
        |(Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x| * x ≤ 1 := by
      nlinarith [hx.1, hx.2]
    exact mul_le_of_le_one_right (Nat.cast_nonneg j) hx1
  have hf_bdd : ∀ j ∈ Finset.Ico 1 N, ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      |(j : ℝ) *
        ((Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x * x)| ≤ M :=
    fun j _ ↦ ⟨(j : ℝ), fun _ hx ↦ hf_bdd_pt j hx⟩
  have hsum_meas : Measurable fun x : ℝ ↦ ∑ j ∈ Finset.Ico 1 N,
      (j : ℝ) *
        ((Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x * x) :=
    Finset.measurable_sum _ hf_meas
  have hsum_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      |∑ j ∈ Finset.Ico 1 N, (j : ℝ) *
        ((Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)).indicator (fun _ ↦ (1 : ℝ)) x * x)| ≤ M :=
    ⟨∑ j ∈ Finset.Ico 1 N, (j : ℝ), fun x hx ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hf_bdd_pt j hx)⟩
  have hquad_meas : Measurable fun x : ℝ ↦ (N : ℝ) * x ^ 2 :=
    measurable_const.mul (measurable_id.pow_const 2)
  have hquad_bdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |(N : ℝ) * x ^ 2| ≤ M := by
    refine ⟨(N : ℝ), fun x hx ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg (le_of_lt hN_pos), abs_of_nonneg (sq_nonneg x)]
    have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith
  rw [pelikanExpect_sub hp0 hp1 hquad_meas hquad_bdd hsum_meas hsum_bdd,
    pelikanExpect_const_mul, pelikanExpect_finsetSum hp0 hp1 _ hf_meas hf_bdd]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ pelikanExpect_const_mul p (j : ℝ) _

private lemma pelikanExpect_fract_two_mul_self {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanExpect p (fun x ↦ Int.fract (2 * x) * x) =
      2 * pelikanSecondMoment p - 3 * (2 * p - 1) / (8 * p) := by
  have hp_ne : p ≠ 0 := by linarith
  rw [show pelikanExpect p (fun x ↦ Int.fract (2 * x) * x) =
      pelikanExpect p (fun x ↦ Int.fract (((2 : ℕ) : ℝ) * x) * x) by simp]
  rw [pelikanExpect_fract_nat_mul_self hp0 hp1 (N := 2) (by norm_num),
    show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul]
  have hsub0 : Ico ((1 : ℝ) / 2) ((1 + 1) / 2) ⊆ dyadicInterval 0 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢; exact hx
  rw [setIntegral_pelikanDensity_mul_id_Ico
      (n := 0) (by norm_num) (by norm_num) (by norm_num) hsub0,
    pelikanAmplitude_zero]
  field [hp_ne]

private lemma pelikanExpect_fract_four_mul_self {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanExpect p (fun x ↦ Int.fract (4 * x) * x) =
      4 * pelikanSecondMoment p - (2 * p - 1) * (14 * p + 3) / (16 * p ^ 2) := by
  have hp_ne : p ≠ 0 := by linarith
  rw [show pelikanExpect p (fun x ↦ Int.fract (4 * x) * x) =
      pelikanExpect p (fun x ↦ Int.fract (((4 : ℕ) : ℝ) * x) * x) by simp]
  rw [pelikanExpect_fract_nat_mul_self hp0 hp1 (N := 4) (by norm_num),
    show Finset.Ico 1 4 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat, one_mul]
  have hsub1 : Ico ((1 : ℝ) / 4) ((1 + 1) / 4) ⊆ dyadicInterval 1 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢; exact hx
  have hsub2 : Ico ((2 : ℝ) / 4) ((2 + 1) / 4) ⊆ dyadicInterval 0 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hsub3 : Ico ((3 : ℝ) / 4) ((3 + 1) / 4) ⊆ dyadicInterval 0 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢
    exact ⟨by linarith [hx.1], hx.2⟩
  rw [setIntegral_pelikanDensity_mul_id_Ico
      (n := 1) (by norm_num) (by norm_num) (by norm_num) hsub1,
    setIntegral_pelikanDensity_mul_id_Ico
      (n := 0) (by norm_num) (by norm_num) (by norm_num) hsub2,
    setIntegral_pelikanDensity_mul_id_Ico
      (n := 0) (by norm_num) (by norm_num) (by norm_num) hsub3,
    pelikanAmplitude_zero, pelikanAmplitude_one_eq hp_ne]
  field [hp_ne]

private lemma pelikanExpect_fract_eight_mul_self {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanExpect p (fun x ↦ Int.fract (8 * x) * x) =
      8 * pelikanSecondMoment p - (2 * p - 1) * (63 * p ^ 2 + 11 * p + 3) / (32 * p ^ 3) := by
  have hp_ne : p ≠ 0 := by linarith
  rw [show pelikanExpect p (fun x ↦ Int.fract (8 * x) * x) =
      pelikanExpect p (fun x ↦ Int.fract (((8 : ℕ) : ℝ) * x) * x) by simp]
  rw [pelikanExpect_fract_nat_mul_self hp0 hp1 (N := 8) (by norm_num),
    show Finset.Ico 1 8 = {1, 2, 3, 4, 5, 6, 7} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat, one_mul]
  have hsub1 : Ico ((1 : ℝ) / 8) ((1 + 1) / 8) ⊆ dyadicInterval 2 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢; exact hx
  have hsub2 : Ico ((2 : ℝ) / 8) ((2 + 1) / 8) ⊆ dyadicInterval 1 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hsub3 : Ico ((3 : ℝ) / 8) ((3 + 1) / 8) ⊆ dyadicInterval 1 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢
    exact ⟨by linarith [hx.1], hx.2⟩
  have hsub4 : Ico ((4 : ℝ) / 8) ((4 + 1) / 8) ⊆ dyadicInterval 0 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hsub5 : Ico ((5 : ℝ) / 8) ((5 + 1) / 8) ⊆ dyadicInterval 0 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub6 : Ico ((6 : ℝ) / 8) ((6 + 1) / 8) ⊆ dyadicInterval 0 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub7 : Ico ((7 : ℝ) / 8) ((7 + 1) / 8) ⊆ dyadicInterval 0 := by
    intro x hx; rw [mem_Ico] at hx; rw [mem_dyadicInterval_iff]; norm_num at hx ⊢
    exact ⟨by linarith [hx.1], hx.2⟩
  rw [setIntegral_pelikanDensity_mul_id_Ico
      (n := 2) (by norm_num) (by norm_num) (by norm_num) hsub1,
    setIntegral_pelikanDensity_mul_id_Ico
      (n := 1) (by norm_num) (by norm_num) (by norm_num) hsub2,
    setIntegral_pelikanDensity_mul_id_Ico
      (n := 1) (by norm_num) (by norm_num) (by norm_num) hsub3,
    setIntegral_pelikanDensity_mul_id_Ico
      (n := 0) (by norm_num) (by norm_num) (by norm_num) hsub4,
    setIntegral_pelikanDensity_mul_id_Ico
      (n := 0) (by norm_num) (by norm_num) (by norm_num) hsub5,
    setIntegral_pelikanDensity_mul_id_Ico
      (n := 0) (by norm_num) (by norm_num) (by norm_num) hsub6,
    setIntegral_pelikanDensity_mul_id_Ico
      (n := 0) (by norm_num) (by norm_num) (by norm_num) hsub7,
    pelikanAmplitude_zero, pelikanAmplitude_one_eq hp_ne, pelikanAmplitude_two_eq hp_ne]
  field [hp_ne]

private lemma fract_mul_fract (k : ℤ) (y : ℝ) :
    Int.fract ((k : ℝ) * Int.fract y) = Int.fract ((k : ℝ) * y) := by
  have h : (k : ℝ) * Int.fract y = (k : ℝ) * y + ((-k * ⌊y⌋ : ℤ) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [h, Int.fract_add_intCast]

private lemma fract_two_mul_fract (y : ℝ) :
    Int.fract (2 * Int.fract y) = Int.fract (2 * y) := by
  simpa using fract_mul_fract 2 y

private lemma fract_four_mul_fract (y : ℝ) :
    Int.fract (4 * Int.fract y) = Int.fract (4 * y) := by
  simpa using fract_mul_fract 4 y

private lemma iterate_pelikanExpectOp_one_eq (p x : ℝ) :
    (pelikanExpectOp p)^[1] id x = p * Int.fract (2 * x) + ((1 - p) / 2) * x := by
  simp only [Function.iterate_one, pelikanExpectOp_apply, id_eq, pelikanExpand_apply,
    Dynamics.betaMap_apply, pelikanContract_apply]
  ring

private lemma iterate_pelikanExpectOp_two_eq (p : ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (pelikanExpectOp p)^[2] id x =
      p ^ 2 * Int.fract (4 * x) +
        (p * (1 - p) / 2) * Int.fract (2 * x) +
        (p * (1 - p) + (1 - p) ^ 2 / 4) * x := by
  rw [Function.iterate_succ_apply', pelikanExpectOp_apply, iterate_pelikanExpectOp_one_eq,
    iterate_pelikanExpectOp_one_eq]
  have h1 : pelikanExpand x = Int.fract (2 * x) := by
    rw [pelikanExpand_apply, Dynamics.betaMap_apply]
  have h2 : Int.fract (2 * Int.fract (2 * x)) = Int.fract (4 * x) := by
    rw [fract_two_mul_fract]
    ring_nf
  have h3 : Int.fract (2 * pelikanContract x) = x := by
    rw [pelikanContract_apply, show 2 * (x / 2) = x by ring, Int.fract_eq_self.mpr hx]
  rw [h1, h2, h3, pelikanContract_apply]
  ring

private lemma iterate_pelikanExpectOp_three_eq (p : ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (pelikanExpectOp p)^[3] id x =
      p ^ 3 * Int.fract (8 * x) +
        (p ^ 2 * (1 - p) / 2) * Int.fract (4 * x) +
        (2 * p ^ 2 * (1 - p) + p * (1 - p) ^ 2 / 4) * Int.fract (2 * x) +
        (p * (1 - p) ^ 2 + (1 - p) ^ 3 / 8) * x := by
  rw [Function.iterate_succ_apply', pelikanExpectOp_apply,
    iterate_pelikanExpectOp_two_eq p (pelikanExpand_mem_Ico x),
    iterate_pelikanExpectOp_two_eq p (pelikanContract_mem_Ico hx)]
  have hex : pelikanExpand x = Int.fract (2 * x) := by
    rw [pelikanExpand_apply, Dynamics.betaMap_apply]
  have h2x : Int.fract (2 * Int.fract (2 * x)) = Int.fract (4 * x) := by
    rw [fract_two_mul_fract]
    ring_nf
  have h4x : Int.fract (4 * Int.fract (2 * x)) = Int.fract (8 * x) := by
    rw [fract_four_mul_fract]
    ring_nf
  have h2c : Int.fract (2 * pelikanContract x) = x := by
    rw [pelikanContract_apply, show 2 * (x / 2) = x by ring, Int.fract_eq_self.mpr hx]
  have h4c : Int.fract (4 * pelikanContract x) = Int.fract (2 * x) := by
    rw [pelikanContract_apply, show 4 * (x / 2) = 2 * x by ring]
  rw [hex, h2x, h4x, h2c, h4c, pelikanContract_apply]
  ring

private lemma measurable_const_mul_fract_mul_self (a c : ℝ) :
    Measurable fun x : ℝ ↦ a * (Int.fract (c * x) * x) :=
  measurable_const.mul (((measurable_const.mul measurable_id).fract).mul measurable_id)

private lemma bdd_const_mul_fract_mul_self (a c : ℝ) :
    ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |a * (Int.fract (c * x) * x)| ≤ M := by
  refine ⟨|a|, fun x hx ↦ ?_⟩
  rw [abs_mul, abs_mul, abs_of_nonneg (Int.fract_nonneg (c * x)), abs_of_nonneg hx.1.le]
  have h1 : Int.fract (c * x) * x ≤ 1 := by nlinarith [Int.fract_lt_one (c * x), hx.1, hx.2]
  exact mul_le_of_le_one_right (abs_nonneg a) h1

private lemma measurable_const_mul_sq (a : ℝ) : Measurable fun x : ℝ ↦ a * x ^ 2 :=
  measurable_const.mul (measurable_id.pow_const 2)

private lemma bdd_const_mul_sq (a : ℝ) : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |a * x ^ 2| ≤ M := by
  refine ⟨|a|, fun x hx ↦ ?_⟩
  rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  exact mul_le_of_le_one_right (abs_nonneg a) h1

/-- Position autocorrelation function
$\langle x_k x_0 \rangle = \int_0^1 \rho_p(x_0) (U_p^k \mathrm{id})(x_0) x_0\,dx_0$
of the Pelikan map. -/
def pelikanACF (p : ℝ) (k : ℕ) : ℝ :=
  pelikanExpect p (fun x₀ ↦ (pelikanExpectOp p)^[k] id x₀ * x₀)

lemma pelikanACF_def (p : ℝ) (k : ℕ) :
    pelikanACF p k = pelikanExpect p (fun x₀ ↦ (pelikanExpectOp p)^[k] id x₀ * x₀) := by
  unfold pelikanACF; rfl

@[simp]
lemma pelikanACF_apply (p : ℝ) (k : ℕ) :
    pelikanACF p k = pelikanExpect p (fun x₀ ↦ (pelikanExpectOp p)^[k] id x₀ * x₀) := by
  unfold pelikanACF; rfl

/-- Normalized position correlation function
$\mathrm{nCF}(p, k) = \frac{\langle x_k x_0 \rangle - \langle x \rangle^2}
{\langle x^2 \rangle - \langle x \rangle^2}$. -/
def pelikanNCF (p : ℝ) (k : ℕ) : ℝ :=
  (pelikanACF p k - (pelikanMean p) ^ 2) / pelikanVariance p

lemma pelikanNCF_def (p : ℝ) (k : ℕ) :
    pelikanNCF p k = (pelikanACF p k - (pelikanMean p) ^ 2) / pelikanVariance p := by
  unfold pelikanNCF; rfl

@[simp]
lemma pelikanNCF_apply (p : ℝ) (k : ℕ) :
    pelikanNCF p k = (pelikanACF p k - (pelikanMean p) ^ 2) / pelikanVariance p := by
  unfold pelikanNCF; rfl

theorem pelikanACF_zero (p : ℝ) : pelikanACF p 0 = pelikanSecondMoment p := by
  simp only [pelikanACF_apply, Function.iterate_zero, id_eq, pelikanSecondMoment_apply,
    pelikanMoment_apply, sq]

theorem pelikanNCF_zero {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanNCF p 0 = 1 := by
  rw [pelikanNCF_apply, pelikanACF_zero, ← pelikanVariance_apply,
    div_self (ne_of_gt (pelikanVariance_pos hp0 hp1))]

private def wordAppendEquiv (t k : ℕ) : (Fin t → Bool) × (Fin k → Bool) ≃ (Fin (t + k) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i ↦ w (Fin.castAdd k i), fun j ↦ w (Fin.natAdd t j))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv _ := Fin.append_castAdd_natAdd

private lemma pelikanWordOrbit_append {t k : ℕ} (u : Fin t → Bool) (v : Fin k → Bool) (x : ℝ) :
    pelikanWordOrbit (Fin.append u v) x = pelikanWordOrbit v (pelikanWordOrbit u x) := by
  induction k with
  | zero =>
    have happ : Fin.append u v = u := by
      ext i
      exact Fin.append_left u v i
    rw [happ, pelikanWordOrbit_zero]
  | succ k ih =>
    let w : Fin (t + k + 1) → Bool := Fin.append (m := t) (n := k + 1) u v
    have hinit : Fin.init w = Fin.append u (Fin.init v) := by
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · dsimp only [w]
        rw [show Fin.init (Fin.append (m := t) (n := k + 1) u v) (Fin.castAdd k a) =
            Fin.append (m := t) (n := k + 1) u v (Fin.castAdd (k + 1) a) from rfl,
          Fin.append_left, Fin.append_left]
      · dsimp only [w]
        rw [show Fin.init (Fin.append (m := t) (n := k + 1) u v) (Fin.natAdd t b) =
            Fin.append (m := t) (n := k + 1) u v (Fin.natAdd t b.castSucc) from rfl,
          Fin.append_right, Fin.append_right]
        rfl
    have hlast : w (Fin.last (t + k)) = v (Fin.last k) := by
      dsimp [w]
      rw [show Fin.last (t + k) = Fin.natAdd t (Fin.last k) by ext; simp, Fin.append_right]
    have hstep :
        pelikanWordOrbit w x =
          pelikanStep (w (Fin.last (t + k))) (pelikanWordOrbit (Fin.init w) x) :=
      pelikanWordOrbit_succ w x
    change pelikanWordOrbit w x = _
    rw [hstep, pelikanWordOrbit_succ, hinit, hlast, ih]

private lemma wordProb_append (p : ℝ) {t k : ℕ} (u : Fin t → Bool) (v : Fin k → Bool) :
    wordProb p (Fin.append u v) = wordProb p u * wordProb p v := by
  rw [wordProb_def, wordProb_def, wordProb_def,
    ← Fintype.prod_equiv finSumFinEquiv
      (fun s : Fin t ⊕ Fin k ↦ if Fin.append u v (finSumFinEquiv s) then p else 1 - p)
      (fun i : Fin (t + k) ↦ if Fin.append u v i then p else 1 - p) (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [finSumFinEquiv_apply_left, Fin.append_left]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [finSumFinEquiv_apply_right, Fin.append_right]

private lemma take_append {t k : ℕ} (u : Fin t → Bool) (v : Fin k → Bool) :
    Fin.take t (Nat.le_add_right t k) (Fin.append u v) = u := by
  ext i
  simp [Fin.take_apply]

private lemma abs_iterate_pelikanExpectOp_id_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    |(pelikanExpectOp p)^[k] id x| ≤ 1 := by
  induction k generalizing x with
  | zero =>
    simpa [abs_of_nonneg hx.1] using hx.2.le
  | succ k ih =>
    rw [Function.iterate_succ_apply', pelikanExpectOp_apply]
    have hex := ih (pelikanExpand_mem_Ico x)
    have hco := ih (pelikanContract_mem_Ico hx)
    have h1p : 0 ≤ 1 - p := by linarith
    calc
      |p * (pelikanExpectOp p)^[k] id (pelikanExpand x) +
          (1 - p) * (pelikanExpectOp p)^[k] id (pelikanContract x)|
        ≤ |p * (pelikanExpectOp p)^[k] id (pelikanExpand x)| +
            |(1 - p) * (pelikanExpectOp p)^[k] id (pelikanContract x)| := abs_add_le _ _
      _ = p * |(pelikanExpectOp p)^[k] id (pelikanExpand x)| +
            (1 - p) * |(pelikanExpectOp p)^[k] id (pelikanContract x)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg h1p]
      _ ≤ p * 1 + (1 - p) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hex hp0) (mul_le_mul_of_nonneg_left hco h1p)
      _ = 1 := by ring

/-- Time-translation invariance $\langle x_{t + k} x_t \rangle = \langle x_k x_0 \rangle$ of the
stationary Pelikan autocorrelation function for $1 / 2 < p \le 1$ (`\label{eq:acf}`,
`rds_arxiv.tex:731-739`). -/
theorem pelikanACF_time_translation {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) (t k : ℕ) :
    pelikanExpect p (fun x₀ ↦
      ∑ w : Fin (t + k) → Bool, wordProb p w *
        (pelikanWordOrbit w x₀ *
          pelikanWordOrbit (Fin.take t (Nat.le_add_right t k) w) x₀)) =
      pelikanACF p k := by
  have hinner : ∀ x₀ : ℝ,
      (∑ w : Fin (t + k) → Bool, wordProb p w *
        (pelikanWordOrbit w x₀ *
          pelikanWordOrbit (Fin.take t (Nat.le_add_right t k) w) x₀)) =
        (pelikanExpectOp p)^[t] (fun y ↦ (pelikanExpectOp p)^[k] id y * y) x₀ := by
    intro x₀
    rw [← (wordAppendEquiv t k).sum_comp]
    simp only [Fintype.sum_prod_type, wordAppendEquiv, Equiv.coe_fn_mk,
      wordProb_append, pelikanWordOrbit_append, take_append]
    have hterm : ∀ u : Fin t → Bool,
        (∑ v : Fin k → Bool,
          wordProb p u * wordProb p v *
            (pelikanWordOrbit v (pelikanWordOrbit u x₀) * pelikanWordOrbit u x₀)) =
          wordProb p u *
            ((pelikanExpectOp p)^[k] id (pelikanWordOrbit u x₀) * pelikanWordOrbit u x₀) := by
      intro u
      have hfactor : ∀ v : Fin k → Bool,
          wordProb p u * wordProb p v *
            (pelikanWordOrbit v (pelikanWordOrbit u x₀) * pelikanWordOrbit u x₀) =
          wordProb p u *
            (wordProb p v * id (pelikanWordOrbit v (pelikanWordOrbit u x₀)) *
              pelikanWordOrbit u x₀) := fun _ ↦ by
        simp only [id_eq]
        ring
      simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul, ← iterate_pelikanExpectOp_eq_sum]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u]
    exact (iterate_pelikanExpectOp_eq_sum p (fun y ↦ (pelikanExpectOp p)^[k] id y * y) t x₀).symm
  simp_rw [hinner]
  have hg_meas : Measurable fun y : ℝ ↦ (pelikanExpectOp p)^[k] id y * y :=
    (measurable_iterate_pelikanExpectOp measurable_id k).mul measurable_id
  have hg_bdd : ∃ M : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, |(pelikanExpectOp p)^[k] id y * y| ≤ M := by
    refine ⟨1, fun y hy ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg hy.1.le]
    have h1 := abs_iterate_pelikanExpectOp_id_le_one (by linarith) hp1 k (Ioo_subset_Ico_self hy)
    nlinarith [hy.1, hy.2]
  exact pelikanExpect_iterate_pelikanExpectOp hp0 hp1 hg_meas hg_bdd t

/-- Exact position autocorrelation at $k = 1$ for $1/2 < p \le 1$:
$\langle x_1 x_0 \rangle = \frac{(2p - 1)(3p + 25)}{24(5p - 1)}$. -/
theorem pelikanACF_one {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanACF p 1 = (2 * p - 1) * (3 * p + 25) / (24 * (5 * p - 1)) := by
  have hcongr : pelikanACF p 1 =
      pelikanExpect p (fun x ↦ p * (Int.fract (2 * x) * x) + ((1 - p) / 2) * x ^ 2) := by
    rw [pelikanACF_apply]
    refine pelikanExpect_congr fun x _ ↦ ?_
    rw [iterate_pelikanExpectOp_one_eq]
    ring
  rw [hcongr,
    pelikanExpect_add hp0 hp1 (measurable_const_mul_fract_mul_self p 2)
      (bdd_const_mul_fract_mul_self p 2) (measurable_const_mul_sq ((1 - p) / 2))
      (bdd_const_mul_sq ((1 - p) / 2)),
    pelikanExpect_const_mul, pelikanExpect_const_mul, pelikanExpect_fract_two_mul_self hp0 hp1]
  have hsm : pelikanExpect p (fun x ↦ x ^ 2) = pelikanSecondMoment p := by
    rw [pelikanSecondMoment_apply, pelikanMoment_apply]
  rw [hsm, pelikanSecondMoment_eq hp0 hp1]
  field (disch := linarith)

/-- Exact position autocorrelation at $k = 2$ for $1/2 < p \le 1$:
$\langle x_2 x_0 \rangle =
(2p - 1)\left[\frac{(3p + 1)^2}{3(5p - 1)} - \frac{11p + 6}{16}\right]$. -/
theorem pelikanACF_two {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanACF p 2 =
      (2 * p - 1) * ((3 * p + 1) ^ 2 / (3 * (5 * p - 1)) - (11 * p + 6) / 16) := by
  set c4 : ℝ := p ^ 2
  set c2 : ℝ := p * (1 - p) / 2
  set cs : ℝ := p * (1 - p) + (1 - p) ^ 2 / 4
  have hcongr : pelikanACF p 2 =
      pelikanExpect p (fun x ↦
        c4 * (Int.fract (4 * x) * x) + c2 * (Int.fract (2 * x) * x) + cs * x ^ 2) := by
    rw [pelikanACF_apply]
    refine pelikanExpect_congr fun x hx ↦ ?_
    rw [iterate_pelikanExpectOp_two_eq p (Ioo_subset_Ico_self hx)]
    dsimp [c4, c2, cs]
    ring
  have hm4 : Measurable fun x : ℝ ↦ c4 * (Int.fract (4 * x) * x) :=
    measurable_const_mul_fract_mul_self c4 4
  have hb4 := bdd_const_mul_fract_mul_self c4 4
  have hm2 : Measurable fun x : ℝ ↦ c2 * (Int.fract (2 * x) * x) :=
    measurable_const_mul_fract_mul_self c2 2
  have hb2 := bdd_const_mul_fract_mul_self c2 2
  have hms : Measurable fun x : ℝ ↦ cs * x ^ 2 := measurable_const_mul_sq cs
  have hbs := bdd_const_mul_sq cs
  have hm42 : Measurable fun x : ℝ ↦
      c4 * (Int.fract (4 * x) * x) + c2 * (Int.fract (2 * x) * x) := hm4.add hm2
  have hb42 : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      |c4 * (Int.fract (4 * x) * x) + c2 * (Int.fract (2 * x) * x)| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hb4
    obtain ⟨M₂, hM₂⟩ := hb2
    exact ⟨M₁ + M₂, fun x hx ↦ (abs_add_le _ _).trans (add_le_add (hM₁ x hx) (hM₂ x hx))⟩
  rw [hcongr, pelikanExpect_add hp0 hp1 hm42 hb42 hms hbs,
    pelikanExpect_add hp0 hp1 hm4 hb4 hm2 hb2,
    pelikanExpect_const_mul, pelikanExpect_const_mul, pelikanExpect_const_mul,
    pelikanExpect_fract_four_mul_self hp0 hp1, pelikanExpect_fract_two_mul_self hp0 hp1]
  have hsm : pelikanExpect p (fun x ↦ x ^ 2) = pelikanSecondMoment p := by
    rw [pelikanSecondMoment_apply, pelikanMoment_apply]
  rw [hsm, pelikanSecondMoment_eq hp0 hp1]
  dsimp [c4, c2, cs]
  field (disch := linarith)

/-- Exact position autocorrelation at $k = 3$ for $1/2 < p \le 1$:
$\langle x_3 x_0 \rangle =
(2p - 1)\left[\frac{(3p + 1)^3}{6(5p - 1)} - \frac{28p^2 + 40p + 9}{32}\right]$. -/
theorem pelikanACF_three {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    pelikanACF p 3 =
      (2 * p - 1) * ((3 * p + 1) ^ 3 / (6 * (5 * p - 1)) - (28 * p ^ 2 + 40 * p + 9) / 32) := by
  set c8 : ℝ := p ^ 3
  set c4 : ℝ := p ^ 2 * (1 - p) / 2
  set c2 : ℝ := 2 * p ^ 2 * (1 - p) + p * (1 - p) ^ 2 / 4
  set cs : ℝ := p * (1 - p) ^ 2 + (1 - p) ^ 3 / 8
  have hcongr : pelikanACF p 3 =
      pelikanExpect p (fun x ↦
        c8 * (Int.fract (8 * x) * x) + c4 * (Int.fract (4 * x) * x) +
          c2 * (Int.fract (2 * x) * x) + cs * x ^ 2) := by
    rw [pelikanACF_apply]
    refine pelikanExpect_congr fun x hx ↦ ?_
    rw [iterate_pelikanExpectOp_three_eq p (Ioo_subset_Ico_self hx)]
    dsimp [c8, c4, c2, cs]
    ring
  have hm8 : Measurable fun x : ℝ ↦ c8 * (Int.fract (8 * x) * x) :=
    measurable_const_mul_fract_mul_self c8 8
  have hb8 := bdd_const_mul_fract_mul_self c8 8
  have hm4 : Measurable fun x : ℝ ↦ c4 * (Int.fract (4 * x) * x) :=
    measurable_const_mul_fract_mul_self c4 4
  have hb4 := bdd_const_mul_fract_mul_self c4 4
  have hm2 : Measurable fun x : ℝ ↦ c2 * (Int.fract (2 * x) * x) :=
    measurable_const_mul_fract_mul_self c2 2
  have hb2 := bdd_const_mul_fract_mul_self c2 2
  have hms : Measurable fun x : ℝ ↦ cs * x ^ 2 := measurable_const_mul_sq cs
  have hbs := bdd_const_mul_sq cs
  have hm84 : Measurable fun x : ℝ ↦
      c8 * (Int.fract (8 * x) * x) + c4 * (Int.fract (4 * x) * x) := hm8.add hm4
  have hb84 : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      |c8 * (Int.fract (8 * x) * x) + c4 * (Int.fract (4 * x) * x)| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hb8
    obtain ⟨M₂, hM₂⟩ := hb4
    exact ⟨M₁ + M₂, fun x hx ↦ (abs_add_le _ _).trans (add_le_add (hM₁ x hx) (hM₂ x hx))⟩
  have hm842 : Measurable fun x : ℝ ↦
      c8 * (Int.fract (8 * x) * x) + c4 * (Int.fract (4 * x) * x) +
        c2 * (Int.fract (2 * x) * x) := hm84.add hm2
  have hb842 : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      |c8 * (Int.fract (8 * x) * x) + c4 * (Int.fract (4 * x) * x) +
        c2 * (Int.fract (2 * x) * x)| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hb84
    obtain ⟨M₂, hM₂⟩ := hb2
    exact ⟨M₁ + M₂, fun x hx ↦ (abs_add_le _ _).trans (add_le_add (hM₁ x hx) (hM₂ x hx))⟩
  rw [hcongr, pelikanExpect_add hp0 hp1 hm842 hb842 hms hbs,
    pelikanExpect_add hp0 hp1 hm84 hb84 hm2 hb2, pelikanExpect_add hp0 hp1 hm8 hb8 hm4 hb4,
    pelikanExpect_const_mul, pelikanExpect_const_mul, pelikanExpect_const_mul,
    pelikanExpect_const_mul, pelikanExpect_fract_eight_mul_self hp0 hp1,
    pelikanExpect_fract_four_mul_self hp0 hp1, pelikanExpect_fract_two_mul_self hp0 hp1]
  have hsm : pelikanExpect p (fun x ↦ x ^ 2) = pelikanSecondMoment p := by
    rw [pelikanSecondMoment_apply, pelikanMoment_apply]
  rw [hsm, pelikanSecondMoment_eq hp0 hp1]
  dsimp [c8, c4, c2, cs]
  field (disch := linarith)

/-! ### Deterministic doubling-map specializations at `p = 1` -/

theorem pelikanACF_one_at_one : pelikanACF 1 1 = 7 / 24 := by
  rw [pelikanACF_one (by norm_num) le_rfl]
  norm_num

theorem pelikanACF_two_at_one : pelikanACF 1 2 = 13 / 48 := by
  rw [pelikanACF_two (by norm_num) le_rfl]
  norm_num

theorem pelikanACF_three_at_one : pelikanACF 1 3 = 25 / 96 := by
  rw [pelikanACF_three (by norm_num) le_rfl]
  norm_num

theorem pelikanNCF_one_at_one : pelikanNCF 1 1 = 1 / 2 := by
  rw [pelikanNCF_apply, pelikanACF_one_at_one, pelikanMean_at_one, pelikanVariance_at_one]
  norm_num

theorem pelikanNCF_two_at_one : pelikanNCF 1 2 = 1 / 4 := by
  rw [pelikanNCF_apply, pelikanACF_two_at_one, pelikanMean_at_one, pelikanVariance_at_one]
  norm_num

theorem pelikanNCF_three_at_one : pelikanNCF 1 3 = 1 / 8 := by
  rw [pelikanNCF_apply, pelikanACF_three_at_one, pelikanMean_at_one, pelikanVariance_at_one]
  norm_num

end

end Papers.arxiv_2308_09269
