module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Berger, Diana Conache, Anders
   Johannson, Anders Öberg, "Doeblin measures: uniqueness and mixing properties",
   arXiv:2303.13891, https://arxiv.org/abs/2303.13891. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.DoeblinMeasure
public import PaperLib.Probability.Coupling.Hellinger

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Block Extension, Maximal Block Coupling, and Total Variation Overlap Bound

Construction of the length-`b` block extension `ξ_x^b`, the Dobrushin maximal block coupling
`ζ_{x, x'}^b`, agreement-length propagation under block prefixes, and the Hellinger–total-variation
lower bound (Lemma 1) for `arXiv:2303.13891`.

## Main declarations

* `blockWeight`, `sum_blockWeight_eq_one`, `blockExtensionMeasure`,
  `map_prependWord_blockExtensionMeasure`: length-`b` block extension law `ξ_x^b` and its
  pushforward identity `(L_g^*)^b δ_x`.
* `maxBlockCoupling`, `isCoupling_maxBlockCoupling`,
  `hellingerAffinitySum_sq_div_two_le_maxBlockCoupling_diagonal`: maximal block coupling
  `ζ_{x, x'}^b` and quadratic Hellinger diagonal lower bound.
* `agreementLength_shift_iterate_prependWord`: agreement-length propagation under shared
  prefixes.
* `hellingerAffinitySum_blockWeight_ge`, `lem_dtv_exists_lower_bound`, `lem_dtv`: quantitative
  Hellinger affinity lower bound and Lemma 1.

## Source correspondence

* `main.tex`:
  * Block extension `ξ_x^b` (`\eqref{def:xi}`): `blockWeight`, `blockExtensionMeasure`,
    `map_prependWord_blockExtensionMeasure`.
  * Maximal block coupling `ζ_{x, x'}^b` (`\eqref{dtv-prefix}`): `maxBlockCoupling`,
    `isCoupling_maxBlockCoupling`, `hellingerAffinitySum_sq_div_two_le_maxBlockCoupling_diagonal`.
  * Agreement length propagation (`\eqref{agreemore}`):
    `agreementLength_shift_iterate_prependWord`.
  * Lemma 1 (`\label{lem:dtv}`, `\eqref{eq:dtv}`): `hellingerAffinitySum_blockWeight_ge`,
    `lem_dtv_exists_lower_bound`, `lem_dtv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

/-! ### Block Extension Weights and Probability Measures -/

section BlockExtension

/-- Block extension weight `ξ_x^b(p) = ∏ k ∈ Finset.range b, g (T^k (p x))` for `p : Fin b → A`. -/
def blockWeight {A : Type*} (g : (ℕ → A) → ℝ) (b : ℕ) (x : ℕ → A) (p : Fin b → A) : ℝ :=
  ∏ k ∈ Finset.range b, g ((TauCeti.Probability.shift A)^[k] (prependWord p x))

theorem blockWeight_def {A : Type*} (g : (ℕ → A) → ℝ) (b : ℕ) (x : ℕ → A) (p : Fin b → A) :
    blockWeight g b x p =
      ∏ k ∈ Finset.range b, g ((TauCeti.Probability.shift A)^[k] (prependWord p x)) := rfl

@[simp]
theorem blockWeight_zero {A : Type*} (g : (ℕ → A) → ℝ) (x : ℕ → A) (p : Fin 0 → A) :
    blockWeight g 0 x p = 1 := by
  simp [blockWeight_def]

theorem blockWeight_succ {A : Type*} (g : (ℕ → A) → ℝ) (b : ℕ) (x : ℕ → A)
    (p : Fin (b + 1) → A) :
    blockWeight g (b + 1) x p =
      g (prependSymbol (p 0) (prependWord (Fin.tail p) x)) *
        blockWeight g b x (Fin.tail p) := by
  rw [blockWeight_def, Finset.prod_range_succ', mul_comm, Function.iterate_zero, id_eq,
    prependWord_succ, blockWeight_def]
  simp only [Function.iterate_succ_apply, shift_prependSymbol]

theorem blockWeight_nonneg {A : Type*} [Fintype A] [TopologicalSpace A] {g : (ℕ → A) → ℝ}
    (hg : IsDoeblinFunction g) (b : ℕ) (x : ℕ → A) (p : Fin b → A) :
    0 ≤ blockWeight g b x p := by
  rw [blockWeight_def]
  exact Finset.prod_nonneg fun k _ ↦ hg.nonneg _

theorem blockWeight_pos {A : Type*} [Fintype A] [TopologicalSpace A] {g : (ℕ → A) → ℝ}
    (hg : IsRegularDoeblinFunction g) (b : ℕ) (x : ℕ → A) (p : Fin b → A) :
    0 < blockWeight g b x p := by
  rw [blockWeight_def]
  exact Finset.prod_pos fun k _ ↦ hg.pos _

theorem sum_blockWeight_eq_one {A : Type*} [Fintype A] [TopologicalSpace A] {g : (ℕ → A) → ℝ}
    (hg : IsDoeblinFunction g) (b : ℕ) (x : ℕ → A) :
    ∑ p : Fin b → A, blockWeight g b x p = 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (b + 1) ↦ A)
      (fun aq : A × (Fin b → A) ↦ blockWeight g (b + 1) x (Fin.cons aq.1 aq.2))
      (fun p : Fin (b + 1) → A ↦ blockWeight g (b + 1) x p)
      (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
    simp only [blockWeight_succ, Fin.cons_zero, Fin.tail_cons, ← Finset.sum_mul,
      hg.sum_prependSymbol, one_mul, ih]

/-- Block extension distribution `ξ_x^b` on `Fin b → A`. -/
def blockExtensionMeasure {A : Type*} [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    (g : (ℕ → A) → ℝ) (_hg : IsDoeblinFunction g) (b : ℕ) (x : ℕ → A) :
    Measure (Fin b → A) :=
  Measure.sum fun p : Fin b → A ↦ ENNReal.ofReal (blockWeight g b x p) • Measure.dirac p

theorem blockExtensionMeasure_def {A : Type*} [Fintype A] [TopologicalSpace A]
    [MeasurableSpace A] (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (b : ℕ) (x : ℕ → A) :
    blockExtensionMeasure g hg b x =
      Measure.sum fun p : Fin b → A ↦ ENNReal.ofReal (blockWeight g b x p) • Measure.dirac p :=
  rfl

instance isProbabilityMeasure_blockExtensionMeasure {A : Type*} [Fintype A]
    [TopologicalSpace A] [MeasurableSpace A] (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (b : ℕ) (x : ℕ → A) :
    IsProbabilityMeasure (blockExtensionMeasure g hg b x) :=
  ProbabilityTheory.isProbabilityMeasure_sum_ofReal_dirac
    (blockWeight_nonneg hg b x) (sum_blockWeight_eq_one hg b x)

theorem map_prependWord_blockExtensionMeasure {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (b : ℕ) (x : ℕ → A) :
    (blockExtensionMeasure g hg b x).map (fun p ↦ prependWord p x) =
      (dualTransferOp g hg)^[b] (Measure.dirac x) := by
  have hmeas_pw : ∀ m : ℕ, Measurable (fun p : Fin m → A ↦ prependWord p x) := fun m ↦
    measurable_of_finite _
  induction b with
  | zero =>
    ext s hs
    rw [Function.iterate_zero, id_eq, Measure.map_apply (hmeas_pw 0) hs,
      blockExtensionMeasure_def, Measure.sum_apply _ ((hmeas_pw 0) hs), tsum_fintype,
      Fintype.sum_unique]
    simp only [blockWeight_zero, ENNReal.ofReal_one, one_smul,
      Measure.dirac_apply' _ hs, prependWord_zero]
    by_cases hx : x ∈ s <;> simp [hx]
  | succ b ih =>
    rw [Function.iterate_succ_apply', ← ih]
    ext s hs
    rw [Measure.map_apply (hmeas_pw (b + 1)) hs, blockExtensionMeasure_def,
      Measure.sum_apply _ ((hmeas_pw (b + 1)) hs), tsum_fintype, dualTransferOp_def,
      Measure.bind_apply hs (transferKernel g hg).aemeasurable,
      lintegral_map ((transferKernel g hg).measurable_coe hs) (hmeas_pw b),
      blockExtensionMeasure_def, lintegral_sum_measure, tsum_fintype]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (b + 1) ↦ A)
      (fun aq : A × (Fin b → A) ↦
        (ENNReal.ofReal (blockWeight g (b + 1) x (Fin.cons aq.1 aq.2)) •
          Measure.dirac (Fin.cons aq.1 aq.2))
          ((fun p : Fin (b + 1) → A ↦ prependWord p x) ⁻¹' s))
      (fun p : Fin (b + 1) → A ↦
        (ENNReal.ofReal (blockWeight g (b + 1) x p) • Measure.dirac p)
          ((fun p' : Fin (b + 1) → A ↦ prependWord p' x) ⁻¹' s))
      (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hdir : ∫⁻ (a : Fin b → A), ((transferKernel g hg) (prependWord a x)) s ∂Measure.dirac q =
        ((transferKernel g hg) (prependWord q x)) s :=
      lintegral_dirac' q (((transferKernel g hg).measurable_coe hs).comp (hmeas_pw b))
    rw [lintegral_smul_measure, hdir,
      transferKernel_apply, Measure.sum_apply _ hs, tsum_fintype, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ ((hmeas_pw (b + 1)) hs)]
    simp only [blockWeight_succ, Fin.cons_zero, Fin.tail_cons, prependWord_succ,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, ENNReal.ofReal_mul (hg.nonneg _)]
    by_cases hx : prependSymbol a (prependWord q x) ∈ s <;> simp [hx, mul_comm]

end BlockExtension

/-! ### Maximal Block Coupling and Agreement-Length Propagation -/

section MaximalBlockCoupling

/-- Dobrushin maximal block coupling `ζ_{x, x'}^b` of length `b`. -/
def maxBlockCoupling {A : Type*} [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (b : ℕ) (x x' : ℕ → A) :
    Measure ((Fin b → A) × (Fin b → A)) :=
  ProbabilityTheory.dobrushinCoupling
    (blockExtensionMeasure g hg b x) (blockExtensionMeasure g hg b x')

theorem maxBlockCoupling_def {A : Type*} [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (b : ℕ) (x x' : ℕ → A) :
    maxBlockCoupling g hg b x x' =
      ProbabilityTheory.dobrushinCoupling
        (blockExtensionMeasure g hg b x) (blockExtensionMeasure g hg b x') := rfl

theorem isCoupling_maxBlockCoupling {A : Type*} [Fintype A] [TopologicalSpace A]
    [MeasurableSpace A] (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (b : ℕ) (x x' : ℕ → A) :
    TauCeti.IsCoupling (maxBlockCoupling g hg b x x')
      (blockExtensionMeasure g hg b x) (blockExtensionMeasure g hg b x') :=
  ProbabilityTheory.isCoupling_dobrushinCoupling (by simp)

instance isProbabilityMeasure_maxBlockCoupling {A : Type*} [Fintype A] [TopologicalSpace A]
    [MeasurableSpace A] (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (b : ℕ) (x x' : ℕ → A) :
    IsProbabilityMeasure (maxBlockCoupling g hg b x x') :=
  (isCoupling_maxBlockCoupling g hg b x x').isProbabilityMeasure

theorem hellingerAffinitySum_sq_div_two_le_maxBlockCoupling_diagonal {A : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (b : ℕ) (x x' : ℕ → A) :
    (ProbabilityTheory.hellingerAffinitySum Finset.univ
      (blockWeight g b x) (blockWeight g b x')) ^ 2 / 2 ≤
      (maxBlockCoupling g hg b x x').real (Set.diagonal (Fin b → A)) := by
  have h1 := ProbabilityTheory.hellingerAffinity_sq_div_two_le_dobrushinCoupling_diagonal
    (blockExtensionMeasure g hg b x) (blockExtensionMeasure g hg b x')
  have h2 := ProbabilityTheory.hellingerAffinity_sum_ofReal_dirac
    (blockWeight_nonneg hg b x) (blockWeight_nonneg hg b x')
  rw [maxBlockCoupling_def, ← h2]
  exact h1

theorem shift_iterate_prependWord {A : Type*} {b : ℕ} (p : Fin b → A) (x : ℕ → A)
    {i : ℕ} (hi : i ≤ b) :
    (TauCeti.Probability.shift A)^[i] (prependWord p x) =
      prependWord (fun j : Fin (b - i) ↦ p ⟨i + j.1, by omega⟩) x := by
  ext n
  rw [shift_iterate_apply]
  by_cases hn : n < b - i
  · rw [prependWord_of_lt _ _ (by omega : n + i < b), prependWord_of_lt _ _ hn]
    congr 1
    ext
    simp only [Nat.add_comm]
  · rw [prependWord_of_ge _ _ (by omega : b ≤ n + i),
      prependWord_of_ge _ _ (not_lt.mp hn)]
    congr 1
    omega

theorem agreementLength_shift_iterate_prependWord {A : Type*} {b : ℕ} (p : Fin b → A)
    (x x' : ℕ → A) {i : ℕ} (hi : i ≤ b) :
    agreementLength ((TauCeti.Probability.shift A)^[i] (prependWord p x))
        ((TauCeti.Probability.shift A)^[i] (prependWord p x')) =
      agreementLength x x' + (b - i : ℕ) := by
  rw [shift_iterate_prependWord p x hi, shift_iterate_prependWord p x' hi,
    agreementLength_prependWord]

end MaximalBlockCoupling

/-! ### Elementary Hellinger–Hyperbolic Bounds and Lemma 1 -/

section LemmaDtv

theorem sqrt_mul_eq_half_add_div_cosh_half_abs_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.sqrt (u * v) = ((u + v) / 2) / Real.cosh (|Real.log u - Real.log v| / 2) := by
  have hdiv2 : |Real.log u - Real.log v| / 2 = |(Real.log u - Real.log v) / 2| := by
    rw [abs_div]
    norm_num
  rw [hdiv2, Real.cosh_abs, Real.cosh_eq]
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have he1 : Real.exp ((Real.log u - Real.log v) / 2) = Real.sqrt u / Real.sqrt v := by
    rw [sub_div, Real.exp_sub, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv, div_eq_mul_inv]
    congr 1 <;> congr 1 <;> ring_nf
  have he2 : Real.exp (-((Real.log u - Real.log v) / 2)) = Real.sqrt v / Real.sqrt u := by
    rw [Real.exp_neg, he1, inv_div]
  rw [he1, he2, Real.sqrt_mul hu.le]
  have hsum : Real.sqrt u / Real.sqrt v + Real.sqrt v / Real.sqrt u =
      (u + v) / (Real.sqrt u * Real.sqrt v) := by
    field_simp
    rw [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  rw [hsum]
  field_simp

theorem log_cosh_half_le (u : ℝ) : Real.log (Real.cosh (u / 2)) ≤ u ^ 2 / 8 := by
  calc Real.log (Real.cosh (u / 2))
      ≤ Real.log (Real.exp ((u / 2) ^ 2 / 2)) :=
        Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_exp_half_sq _)
    _ = (u / 2) ^ 2 / 2 := Real.log_exp _
    _ = u ^ 2 / 8 := by ring

private lemma sum_Ico_log_sub {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico (a + 1) (b + 1), (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
      Real.log (b : ℝ) - Real.log (a : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

theorem sum_inv_Ioc_le_log {B K : ℕ} (hB : 1 ≤ B) (hK : 2 ≤ K) :
    ∑ k ∈ Finset.Ioc B (K * B), (k : ℝ)⁻¹ ≤ Real.log K := by
  have hterm : ∀ k ∈ Finset.Ioc B (K * B),
      (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := by positivity
    have hkm1_pos : (0 : ℝ) < (k - 1 : ℕ) := by
      have : 1 ≤ k - 1 := by omega
      positivity
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]
      norm_num
    have hlog := Real.log_le_sub_one_of_pos (div_pos hkm1_pos hk_pos)
    rw [Real.log_div hkm1_pos.ne' hk_pos.ne', hcast] at hlog
    rw [hcast]
    have hsub : ((k : ℝ) - 1) / (k : ℝ) - 1 = -(k : ℝ)⁻¹ := by
      field_simp
      ring
    linarith
  have hsum_le : ∑ k ∈ Finset.Ioc B (K * B), (k : ℝ)⁻¹ ≤
      ∑ k ∈ Finset.Ioc B (K * B), (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum hterm
  have hIoc : Finset.Ioc B (K * B) = Finset.Ico (B + 1) (K * B + 1) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hIoc, sum_Ico_log_sub (Nat.le_mul_of_pos_left B (by omega)), Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)] at hsum_le
  rw [← hIoc] at hsum_le
  linarith

private lemma sum_prod_half_add_eq_one {A : Type*} [Fintype A] [TopologicalSpace A]
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g) (b : ℕ) (x x' : ℕ → A) :
    ∑ p : Fin b → A,
      ∏ j ∈ Finset.range b,
        ((g ((TauCeti.Probability.shift A)^[j] (prependWord p x)) +
          g ((TauCeti.Probability.shift A)^[j] (prependWord p x'))) / 2) = 1 := by
  induction b generalizing x x' with
  | zero => simp
  | succ b ih =>
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (b + 1) ↦ A)
      (fun aq : A × (Fin b → A) ↦
        ∏ j ∈ Finset.range (b + 1),
          ((g ((TauCeti.Probability.shift A)^[j] (prependWord (Fin.cons aq.1 aq.2) x)) +
            g ((TauCeti.Probability.shift A)^[j] (prependWord (Fin.cons aq.1 aq.2) x'))) / 2))
      (fun p : Fin (b + 1) → A ↦
        ∏ j ∈ Finset.range (b + 1),
          ((g ((TauCeti.Probability.shift A)^[j] (prependWord p x)) +
            g ((TauCeti.Probability.shift A)^[j] (prependWord p x'))) / 2))
      (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
    have hsplit : ∀ (a : A) (q : Fin b → A),
        (∏ j ∈ Finset.range (b + 1),
          ((g ((TauCeti.Probability.shift A)^[j] (prependWord (Fin.cons a q) x)) +
            g ((TauCeti.Probability.shift A)^[j] (prependWord (Fin.cons a q) x'))) / 2)) =
        ((g (prependSymbol a (prependWord q x)) +
          g (prependSymbol a (prependWord q x'))) / 2) *
        ∏ j ∈ Finset.range b,
          ((g ((TauCeti.Probability.shift A)^[j] (prependWord q x)) +
            g ((TauCeti.Probability.shift A)^[j] (prependWord q x'))) / 2) := by
      intro a q
      rw [Finset.prod_range_succ', mul_comm, Function.iterate_zero, id_eq,
        prependWord_succ, prependWord_succ, Fin.cons_zero, Fin.tail_cons]
      simp only [Function.iterate_succ_apply, shift_prependSymbol, id_eq]
    simp_rw [hsplit, ← Finset.sum_mul]
    have havg : ∀ q : Fin b → A,
        ∑ a : A, ((g (prependSymbol a (prependWord q x)) +
          g (prependSymbol a (prependWord q x'))) / 2) = 1 := by
      intro q
      rw [← Finset.sum_div, Finset.sum_add_distrib, hg.sum_prependSymbol, hg.sum_prependSymbol]
      norm_num
    simp_rw [havg, one_mul]
    exact ih x x'

private lemma prod_sqrt_blockWeight {A : Type*} [Fintype A] [TopologicalSpace A]
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g) (b : ℕ) (x x' : ℕ → A) (p : Fin b → A) :
    ∏ j ∈ Finset.range b,
      Real.sqrt (g ((TauCeti.Probability.shift A)^[j] (prependWord p x)) *
        g ((TauCeti.Probability.shift A)^[j] (prependWord p x'))) =
      Real.sqrt (blockWeight g b x p * blockWeight g b x' p) := by
  rw [blockWeight_def, blockWeight_def, ← Finset.prod_mul_distrib]
  induction Finset.range b using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      Real.sqrt_mul (mul_nonneg (hg.nonneg _) (hg.nonneg _)), ih]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      ((hf i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

private lemma cosh_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  have h2 : Real.exp (-x - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod : Real.exp y * Real.exp (-x - y) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod2 : Real.exp x * Real.exp (-x - y) = Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnonneg : 0 ≤ (Real.exp y - Real.exp x) * (1 - Real.exp (-x - y)) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  linarith

private lemma hellingerAffinitySum_blockWeight_ge_exp_neg_sum_log_cosh {A : Type*} [Fintype A]
    [Nonempty A] [TopologicalSpace A] {g : (ℕ → A) → ℝ}
    (hg : IsRegularDoeblinFunction g) {B K : ℕ} (hB : 1 ≤ B) (hK : 2 ≤ K) {x x' : ℕ → A}
    (hxx' : (B : ℕ∞) ≤ agreementLength x x') :
    Real.exp (-∑ k ∈ Finset.Ioc B (K * B),
        Real.log (Real.cosh (variation k (Real.log ∘ g) / 2))) ≤
      ProbabilityTheory.hellingerAffinitySum Finset.univ
        (blockWeight g ((K - 1) * B) x) (blockWeight g ((K - 1) * B) x') := by
  let b := (K - 1) * B
  have hBb : B + b = K * B := by
    dsimp [b]
    cases K with
    | zero => omega
    | succ K' => simp [Nat.succ_mul]; omega
  have hlog_cont : Continuous (Real.log ∘ g) :=
    hg.isDoeblinFunction.continuous.log fun y ↦ (hg.pos y).ne'
  let C : ℝ := ∏ j ∈ Finset.range b, Real.cosh (variation (B + b - j) (Real.log ∘ g) / 2)
  have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ Real.cosh_pos _
  have hp_bound : ∀ p : Fin b → A,
      C⁻¹ * ∏ j ∈ Finset.range b,
        ((g ((TauCeti.Probability.shift A)^[j] (prependWord p x)) +
          g ((TauCeti.Probability.shift A)^[j] (prependWord p x'))) / 2) ≤
        Real.sqrt (blockWeight g b x p * blockWeight g b x' p) := by
    intro p
    rw [mul_comm, ← div_eq_mul_inv, ← Finset.prod_div_distrib, ← prod_sqrt_blockWeight hg.1]
    refine prod_le_prod_nonneg (Finset.range b) (fun j _ ↦ ?_) (fun j hj ↦ ?_)
    · exact div_nonneg
        (by linarith [hg.1.nonneg ((TauCeti.Probability.shift A)^[j] (prependWord p x)),
          hg.1.nonneg ((TauCeti.Probability.shift A)^[j] (prependWord p x'))])
        (Real.cosh_pos _).le
    · rw [Finset.mem_range] at hj
      have hu : 0 < g ((TauCeti.Probability.shift A)^[j] (prependWord p x)) := hg.pos _
      have hv : 0 < g ((TauCeti.Probability.shift A)^[j] (prependWord p x')) := hg.pos _
      rw [sqrt_mul_eq_half_add_div_cosh_half_abs_log hu hv,
        div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hagree : ((B + b - j : ℕ) : ℕ∞) ≤
          agreementLength ((TauCeti.Probability.shift A)^[j] (prependWord p x))
            ((TauCeti.Probability.shift A)^[j] (prependWord p x')) := by
        rw [agreementLength_shift_iterate_prependWord p x x' (le_of_lt hj),
          Nat.add_sub_assoc (le_of_lt hj), Nat.cast_add]
        exact add_le_add_left hxx' _
      have hvar : |Real.log (g ((TauCeti.Probability.shift A)^[j] (prependWord p x))) -
          Real.log (g ((TauCeti.Probability.shift A)^[j] (prependWord p x')))| ≤
          variation (B + b - j) (Real.log ∘ g) :=
        abs_sub_le_variation hlog_cont hagree
      have hvar_nn : 0 ≤ variation (B + b - j) (Real.log ∘ g) :=
        variation_nonneg hlog_cont _
      exact cosh_mono_nonneg (by positivity) (by linarith)
  have hsum_bound : C⁻¹ ≤ ProbabilityTheory.hellingerAffinitySum Finset.univ
      (blockWeight g b x) (blockWeight g b x') := by
    calc C⁻¹
        = C⁻¹ * ∑ p : Fin b → A,
            ∏ j ∈ Finset.range b,
              ((g ((TauCeti.Probability.shift A)^[j] (prependWord p x)) +
                g ((TauCeti.Probability.shift A)^[j] (prependWord p x'))) / 2) := by
          rw [sum_prod_half_add_eq_one hg.1 b x x', mul_one]
      _ = ∑ p : Fin b → A, C⁻¹ *
            ∏ j ∈ Finset.range b,
              ((g ((TauCeti.Probability.shift A)^[j] (prependWord p x)) +
                g ((TauCeti.Probability.shift A)^[j] (prependWord p x'))) / 2) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ p : Fin b → A, Real.sqrt (blockWeight g b x p * blockWeight g b x' p) :=
          Finset.sum_le_sum fun p _ ↦ hp_bound p
      _ = ProbabilityTheory.hellingerAffinitySum Finset.univ
            (blockWeight g b x) (blockWeight g b x') := rfl
  have hlogC : Real.log C =
      ∑ k ∈ Finset.Ioc B (K * B), Real.log (Real.cosh (variation k (Real.log ∘ g) / 2)) := by
    dsimp [C]
    rw [Real.log_prod fun j _ ↦ (Real.cosh_pos _).ne']
    refine Finset.sum_bij (fun j _ ↦ B + b - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ioc]
      omega
    · intro j₁ hj₁ j₂ hj₂ h_eq
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      refine ⟨B + b - k, Finset.mem_range.mpr (by omega), by omega⟩
  have hexp_eq : Real.exp (-∑ k ∈ Finset.Ioc B (K * B),
      Real.log (Real.cosh (variation k (Real.log ∘ g) / 2))) = C⁻¹ := by
    rw [← hlogC, Real.exp_neg, Real.exp_log hC_pos]
  rw [hexp_eq]
  exact hsum_bound

theorem hellingerAffinitySum_blockWeight_ge {A : Type*} [Fintype A] [Nonempty A]
    [TopologicalSpace A] {g : (ℕ → A) → ℝ} (hg : IsRegularDoeblinFunction g)
    {B K : ℕ} (hB : 1 ≤ B) (hK : 2 ≤ K) {x x' : ℕ → A}
    (hxx' : (B : ℕ∞) ≤ agreementLength x x') {c : ℝ}
    (hc : ∀ k ∈ Finset.Ioc B (K * B), variation k (Real.log ∘ g) * Real.sqrt k ≤ c) :
    Real.exp (-(c ^ 2 / 8) * Real.log K) ≤
      ProbabilityTheory.hellingerAffinitySum Finset.univ
        (blockWeight g ((K - 1) * B) x) (blockWeight g ((K - 1) * B) x') := by
  have hlog_cont : Continuous (Real.log ∘ g) :=
    hg.isDoeblinFunction.continuous.log fun y ↦ (hg.pos y).ne'
  have hsum_le : ∑ k ∈ Finset.Ioc B (K * B),
      Real.log (Real.cosh (variation k (Real.log ∘ g) / 2)) ≤ (c ^ 2 / 8) * Real.log K := by
    have hc_nn : 0 ≤ c := by
      have hmem : K * B ∈ Finset.Ioc B (K * B) := Finset.mem_Ioc.mpr ⟨by nlinarith, le_rfl⟩
      exact (mul_nonneg (variation_nonneg hlog_cont _) (Real.sqrt_nonneg _)).trans (hc _ hmem)
    calc ∑ k ∈ Finset.Ioc B (K * B), Real.log (Real.cosh (variation k (Real.log ∘ g) / 2))
        ≤ ∑ k ∈ Finset.Ioc B (K * B), variation k (Real.log ∘ g) ^ 2 / 8 :=
          Finset.sum_le_sum fun k _ ↦ log_cosh_half_le _
      _ ≤ ∑ k ∈ Finset.Ioc B (K * B), (c ^ 2 / 8) * (k : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ioc] at hk
          have hk1 : 1 ≤ k := by omega
          have hk_pos : (0 : ℝ) < k := by positivity
          have hr_nn : 0 ≤ variation k (Real.log ∘ g) := variation_nonneg hlog_cont _
          have hsq : variation k (Real.log ∘ g) ^ 2 * k ≤ c ^ 2 := by
            calc variation k (Real.log ∘ g) ^ 2 * k
                = (variation k (Real.log ∘ g) * Real.sqrt k) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hk_pos.le]
              _ ≤ c ^ 2 := sq_le_sq.mpr (by
                  rw [abs_of_nonneg (mul_nonneg hr_nn (Real.sqrt_nonneg _)), abs_of_nonneg hc_nn]
                  exact hc k (Finset.mem_Ioc.mpr hk))
          have hdiv : variation k (Real.log ∘ g) ^ 2 ≤ c ^ 2 * (k : ℝ)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hk_pos]
            exact hsq
          linarith
      _ = (c ^ 2 / 8) * ∑ k ∈ Finset.Ioc B (K * B), (k : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (c ^ 2 / 8) * Real.log K :=
          mul_le_mul_of_nonneg_left (sum_inv_Ioc_le_log hB hK) (by positivity)
  exact (Real.exp_le_exp.mpr (by linarith)).trans
    (hellingerAffinitySum_blockWeight_ge_exp_neg_sum_log_cosh hg hB hK hxx')

theorem lem_dtv_exists_lower_bound {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {g : (ℕ → A) → ℝ} (hg : IsRegularDoeblinFunction g)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ((variation n (Real.log ∘ g) * Real.sqrt n : ℝ) : EReal)) Filter.atTop < 2)
    (N : ℕ) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ δ : ℝ, 1 / (K : ℝ) < δ ∧
      ∀ B : ℕ, N ≤ B → ∀ x x' : ℕ → A, (B : ℕ∞) ≤ agreementLength x x' →
        δ ≤ (maxBlockCoupling g hg.1 ((K - 1) * B) x x').real
          (Set.diagonal (Fin ((K - 1) * B) → A)) := by
  have hlog_cont : Continuous (Real.log ∘ g) :=
    hg.isDoeblinFunction.continuous.log fun y ↦ (hg.pos y).ne'
  let u : ℕ → ℝ := fun n ↦ variation n (Real.log ∘ g) * Real.sqrt n
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦
    mul_nonneg (variation_nonneg hlog_cont n) (Real.sqrt_nonneg n)
  let L := Filter.limsup (fun n : ℕ ↦ ((u n : ℝ) : EReal)) Filter.atTop
  have hL_nn : (0 : EReal) ≤ L := by
    refine le_limsup_of_frequently_le (Filter.Frequently.of_forall fun n ↦ ?_)
    exact EReal.coe_nonneg.mpr (hu_nn n)
  have hL_ne_top : L ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlim le_top)
  have hL_ne_bot : L ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (by simp) hL_nn)
  have hL_coe : ((L.toReal : ℝ) : EReal) = L := EReal.coe_toReal hL_ne_top hL_ne_bot
  have hL_real_lt : L.toReal < 2 := by
    have hlim' : L < 2 := hlim
    rw [← hL_coe] at hlim'
    exact EReal.coe_lt_coe_iff.mp hlim'
  have hL_real_nn : 0 ≤ L.toReal := EReal.toReal_nonneg hL_nn
  let c : ℝ := (L.toReal + 2) / 2
  have hc_nn : 0 ≤ c := by dsimp [c]; linarith
  have hc_lt : c < 2 := by dsimp [c]; linarith
  have hL_lt_c : L < (c : EReal) := by
    rw [← hL_coe]
    exact EReal.coe_lt_coe_iff.mpr (by dsimp [c]; linarith)
  have hev : ∀ᶠ n in Filter.atTop, ((u n : ℝ) : EReal) < (c : EReal) :=
    Filter.eventually_lt_of_limsup_lt hL_lt_c
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  have hM_le : ∀ n : ℕ, M ≤ n → u n ≤ c := fun n hn ↦
    (EReal.coe_lt_coe_iff.mp (hM n hn)).le
  let C₀ : ℝ := (M : ℝ) * (variation 1 (Real.log ∘ g) ^ 2 / 8)
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (Nat.cast_nonneg M) (by positivity)
  let ε : ℝ := 1 - c ^ 2 / 4
  have hε_pos : 0 < ε := by
    dsimp [ε]
    nlinarith
  let A₀ : ℝ := (1 / 2 : ℝ) * Real.exp (-2 * C₀)
  have hA₀_pos : 0 < A₀ := mul_pos (by positivity) (Real.exp_pos _)
  have htend : Filter.Tendsto (fun K : ℕ ↦ A₀ * (K : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hA₀_pos
      ((tendsto_rpow_atTop hε_pos).comp tendsto_natCast_atTop_atTop)
  rw [Filter.tendsto_atTop] at htend
  have htend2 := htend 2
  rw [Filter.eventually_atTop] at htend2
  obtain ⟨K₀, hK₀⟩ := htend2
  let K : ℕ := max 3 K₀
  have hK3 : 3 ≤ K := le_max_left 3 K₀
  have hK2 : 2 ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK_pow : 2 ≤ A₀ * (K : ℝ) ^ ε := hK₀ K (le_max_right 3 K₀)
  let δ : ℝ := (Real.exp (-C₀ - (c ^ 2 / 8) * Real.log K)) ^ 2 / 2
  refine ⟨K, hK3, δ, ?_, ?_⟩
  · have hδ_eq : δ = (1 / (K : ℝ)) * (A₀ * (K : ℝ) ^ ε) := by
      dsimp [δ, A₀, ε]
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, one_div, ← Real.rpow_neg_one,
        Real.rpow_def_of_pos hK_pos, Real.rpow_def_of_pos hK_pos,
        ← mul_assoc (Real.exp (Real.log ↑K * -1)),
        mul_comm (Real.exp (Real.log ↑K * -1)) (1 / 2 * Real.exp (-2 * C₀)),
        mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ), ← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [hδ_eq]
    nlinarith [one_div_pos.mpr hK_pos]
  · intro B _ x x' hxx'
    rcases Nat.eq_zero_or_pos B with rfl | hB_pos
    · have hsub : Subsingleton (Fin ((K - 1) * 0) → A) := by
        simp only [mul_zero]
        infer_instance
      have hdiag : Set.diagonal (Fin ((K - 1) * 0) → A) = Set.univ := by
        ext ⟨p, q⟩
        simp [Subsingleton.elim p q]
      rw [hdiag, probReal_univ]
      dsimp [δ]
      have hexp_le : Real.exp (-C₀ - (c ^ 2 / 8) * Real.log K) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
        nlinarith [sq_nonneg c]
      nlinarith [Real.exp_pos (-C₀ - (c ^ 2 / 8) * Real.log K)]
    · have hsum_le : ∑ k ∈ Finset.Ioc B (K * B),
          Real.log (Real.cosh (variation k (Real.log ∘ g) / 2)) ≤
          C₀ + (c ^ 2 / 8) * Real.log K := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc B (K * B)) (fun k ↦ k < M)]
        refine add_le_add ?_ ?_
        · calc ∑ k ∈ Finset.filter (fun k ↦ k < M) (Finset.Ioc B (K * B)),
                  Real.log (Real.cosh (variation k (Real.log ∘ g) / 2))
              ≤ ∑ k ∈ Finset.filter (fun k ↦ k < M) (Finset.Ioc B (K * B)),
                  variation 1 (Real.log ∘ g) ^ 2 / 8 := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                rw [Finset.mem_filter, Finset.mem_Ioc] at hk
                have hant : variation k (Real.log ∘ g) ≤ variation 1 (Real.log ∘ g) :=
                  variation_antitone hlog_cont (by omega : 1 ≤ k)
                have hnn : 0 ≤ variation k (Real.log ∘ g) := variation_nonneg hlog_cont k
                have hsq : variation k (Real.log ∘ g) ^ 2 ≤ variation 1 (Real.log ∘ g) ^ 2 :=
                  sq_le_sq.mpr (by
                    rw [abs_of_nonneg hnn, abs_of_nonneg (variation_nonneg hlog_cont 1)]
                    exact hant)
                linarith [log_cosh_half_le (variation k (Real.log ∘ g))]
            _ = ((Finset.filter (fun k ↦ k < M) (Finset.Ioc B (K * B))).card : ℝ) *
                  (variation 1 (Real.log ∘ g) ^ 2 / 8) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ C₀ := by
                dsimp [C₀]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hsub : Finset.filter (fun k ↦ k < M) (Finset.Ioc B (K * B)) ⊆
                    Finset.range M := by
                  intro k hk
                  rw [Finset.mem_filter] at hk
                  exact Finset.mem_range.mpr hk.2
                exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range M)
        · calc ∑ k ∈ Finset.filter (fun k ↦ ¬ k < M) (Finset.Ioc B (K * B)),
                  Real.log (Real.cosh (variation k (Real.log ∘ g) / 2))
              ≤ ∑ k ∈ Finset.filter (fun k ↦ ¬ k < M) (Finset.Ioc B (K * B)),
                  (c ^ 2 / 8) * (k : ℝ)⁻¹ := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                rw [Finset.mem_filter, Finset.mem_Ioc, not_lt] at hk
                have hk1 : 1 ≤ k := by omega
                have hk_pos : (0 : ℝ) < k := by positivity
                have hr_nn : 0 ≤ variation k (Real.log ∘ g) := variation_nonneg hlog_cont k
                have huk : variation k (Real.log ∘ g) * Real.sqrt k ≤ c := hM_le k hk.2
                have hsq : variation k (Real.log ∘ g) ^ 2 * k ≤ c ^ 2 := by
                  calc variation k (Real.log ∘ g) ^ 2 * k
                      = (variation k (Real.log ∘ g) * Real.sqrt k) ^ 2 := by
                        rw [mul_pow, Real.sq_sqrt hk_pos.le]
                    _ ≤ c ^ 2 := sq_le_sq.mpr (by
                        rw [abs_of_nonneg (mul_nonneg hr_nn (Real.sqrt_nonneg _)),
                          abs_of_nonneg hc_nn]
                        exact huk)
                have hdiv : variation k (Real.log ∘ g) ^ 2 ≤ c ^ 2 * (k : ℝ)⁻¹ := by
                  rw [← div_eq_mul_inv, le_div_iff₀ hk_pos]
                  exact hsq
                linarith [log_cosh_half_le (variation k (Real.log ∘ g))]
            _ ≤ ∑ k ∈ Finset.Ioc B (K * B), (c ^ 2 / 8) * (k : ℝ)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ by positivity)
            _ = (c ^ 2 / 8) * ∑ k ∈ Finset.Ioc B (K * B), (k : ℝ)⁻¹ :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (c ^ 2 / 8) * Real.log K :=
                mul_le_mul_of_nonneg_left (sum_inv_Ioc_le_log hB_pos hK2) (by positivity)
      have hH_ge : Real.exp (-C₀ - (c ^ 2 / 8) * Real.log K) ≤
          ProbabilityTheory.hellingerAffinitySum Finset.univ
            (blockWeight g ((K - 1) * B) x) (blockWeight g ((K - 1) * B) x') :=
        (Real.exp_le_exp.mpr (by linarith)).trans
          (hellingerAffinitySum_blockWeight_ge_exp_neg_sum_log_cosh hg hB_pos hK2 hxx')
      have hsq_le : δ ≤ (ProbabilityTheory.hellingerAffinitySum Finset.univ
          (blockWeight g ((K - 1) * B) x) (blockWeight g ((K - 1) * B) x')) ^ 2 / 2 := by
        dsimp [δ]
        have hexp_pos : 0 < Real.exp (-C₀ - (c ^ 2 / 8) * Real.log K) := Real.exp_pos _
        nlinarith
      exact hsq_le.trans
        (hellingerAffinitySum_sq_div_two_le_maxBlockCoupling_diagonal g hg.1 ((K - 1) * B) x x')

/-- **Lemma 1**: under `limsup_{n → ∞} var_n(log g) √n < 2`, for every
`N : ℕ` there exists an integer `K ≥ 2` such that the infimum of the diagonal success
probabilities of the maximal block couplings of length `b = (K - 1) B` over all `B ≥ N` and all
pairs `(x, x')` with `κ(x, x') ≥ B` strictly exceeds `1 / K`. -/
theorem lem_dtv {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {g : (ℕ → A) → ℝ} (hg : IsRegularDoeblinFunction g)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ((variation n (Real.log ∘ g) * Real.sqrt n : ℝ) : EReal)) Filter.atTop < 2)
    (N : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧
      1 / (K : ℝ) < sInf
        {(maxBlockCoupling g hg.1 ((K - 1) * B) x x').real
          (Set.diagonal (Fin ((K - 1) * B) → A)) |
          (B : ℕ) (x : ℕ → A) (x' : ℕ → A) (_ : N ≤ B) (_ : (B : ℕ∞) ≤ agreementLength x x')} := by
  obtain ⟨K, hK, δ, hδ_gt, hδ_le⟩ := lem_dtv_exists_lower_bound hg hlim N
  refine ⟨K, by omega, lt_of_lt_of_le hδ_gt ?_⟩
  refine le_csInf ?_ ?_
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    let x₀ : ℕ → A := fun _ ↦ a₀
    exact ⟨_, ⟨N, x₀, x₀, le_rfl, by simp, rfl⟩⟩
  · rintro r ⟨B, x, x', hNB, hxx', rfl⟩
    exact hδ_le B hNB x x' hxx'

end LemmaDtv

end Papers.arxiv_2303_13891
