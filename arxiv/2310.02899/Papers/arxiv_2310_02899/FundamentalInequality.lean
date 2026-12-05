module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v1),
   https://arxiv.org/abs/2310.02899v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.FreeEnergyBasic
public import Papers.arxiv_2310_02899.FreeEnergyLegendre
public import Papers.arxiv_2310_02899.LorentzianEntropy
public import Papers.arxiv_2310_02899.MicrocanonicalCut

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2310_02899.EntropyConvergence
import Papers.arxiv_2310_02899.KLAndWeakEquiv
import Papers.arxiv_2310_02899.MicrocanonicalKernel
import Papers.arxiv_2310_02899.SimplexBasic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Repaired Fundamental Inequality and Locally Uniform Convergence of Expectations

Normalized `c`-cut absolutely continuous marginal `microCutACProb`, relative entropy upper bound
`klDiv_microCutACProb_le`, exponential tail decay `microCutSingWeight_le`, the repaired
Fundamental Inequality (`fundamental_inequality_repaired`, `main.tex:296-300`, `859-908`),
continuity of limiting grand-canonical local expectations
(`continuousOn_grandCanonicalInf_local_integral`), and locally uniform convergence of local
microcanonical expectations (`thm:locally uniform convergence expectations`, `main.tex:402-406`)
for `arXiv:2310.02899v1`, proved under standard Lean axioms.

## Main declarations

- Normalized `c`-cut marginal & KL bound: `microCutACProb`,
  `isProbabilityMeasure_microCutACProb`, `microCutACProb_map_perm`, `klDiv_microCutACProb_le`,
  `klDiv_microCutACProb_ne_top`, `microCutSingWeight_le`.
- Repaired Fundamental Inequality: `fundamental_inequality_repaired`.
- Continuity & locally uniform convergence (`thm:locally uniform convergence expectations`):
  `continuousOn_grandCanonicalInf_local_integral`,
  `tendsto_locallyUniform_microProb_expectation`,
  `tendsto_sup_abs_microProb_sub_grandCanonicalInf`,
  `tendstoUniformlyOn_microProb_local_integral`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v1`):

- `thm:fundamental inequality` (`main.tex:296-300`, `859-908`):
  `microCutACProb`, `klDiv_microCutACProb_le`, `microCutSingWeight_le`,
  `fundamental_inequality_repaired`.
- `thm:locally uniform convergence expectations` (`main.tex:402-406`):
  `continuousOn_grandCanonicalInf_local_integral`,
  `tendsto_locallyUniform_microProb_expectation`,
  `tendsto_sup_abs_microProb_sub_grandCanonicalInf`,
  `tendstoUniformlyOn_microProb_local_integral`.
-/

public section

open Filter InformationTheory MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2310_02899

/-! ### Section 1: Normalized `c`-Cut Marginal and KL Upper Bound -/

section CutKLEstimate

private lemma ite_of_true {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_of_false {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma measurable_precomp {α β γ : Type*} [MeasurableSpace γ] (f : α → β) :
    Measurable (fun (x : β → γ) a ↦ x (f a)) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private lemma microPartitionFn_add_pos {r c : ℕ} (hc : 2 ≤ c) {m ρ : ℝ} (hA : (m, ρ) ∈ domainA) :
    0 < microPartitionFn (r + c) (m * (r + c)) (ρ * (r + c)) := by
  simpa [Nat.cast_add] using microPartitionFn_pos_of_mem_domainA (n := r + c) (by omega) hA

private lemma sqrt_add_sqrt_sq {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    (Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2 = ρ + Real.sqrt (ρ ^ 2 - m ^ 2) := by
  have h1 := pos_add_div_two_of_mem_domainA h; have h2 := pos_sub_div_two_of_mem_domainA h
  have hρm : 0 < ρ ^ 2 - m ^ 2 := by have := abs_lt.mp (mem_domainA_iff.mp h).2; nlinarith
  have hmul : Real.sqrt ((ρ + m) / 2) * Real.sqrt ((ρ - m) / 2) =
      Real.sqrt (ρ ^ 2 - m ^ 2) / 2 := by
    rw [← Real.sqrt_mul h1.le, show (ρ + m) / 2 * ((ρ - m) / 2) = (ρ ^ 2 - m ^ 2) / 4 by ring,
      Real.sqrt_div hρm.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  nlinarith [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, hmul]

private lemma optimal_freeEnergy_eq_limitEntropy {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    betaOpt m ρ * m + muOpt m ρ * ρ + grandCanonicalFreeEnergyPair (betaOpt m ρ) (muOpt m ρ) =
      limitEntropy m ρ := by
  have hρm : 0 < ρ ^ 2 - m ^ 2 := by have := abs_lt.mp (mem_domainA_iff.mp h).2; nlinarith
  have hs := Real.sqrt_pos.mpr hρm; have hsq := Real.sq_sqrt hρm.le
  have hsum : 0 < ρ + Real.sqrt (ρ ^ 2 - m ^ 2) := add_pos (pos_snd_of_mem_domainA h) hs
  rw [grandCanonicalFreeEnergyPair_apply, limitEntropy_apply,
    show betaOpt m ρ * m + muOpt m ρ * ρ = 1 by
      rw [betaOpt_apply, muOpt_apply]; field_simp [hs.ne', hsum.ne']; nlinarith [hsq],
    show grandCanonicalZ (betaOpt m ρ) (muOpt m ρ) =
        (Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2 by
      rw [grandCanonicalZ_eq_two_mul_div (mem_domainA_betaOpt_muOpt h), sqrt_add_sqrt_sq h,
        betaOpt_apply, muOpt_apply, show (Real.sqrt (ρ ^ 2 - m ^ 2))⁻¹ ^ 2 -
          (-m / (Real.sqrt (ρ ^ 2 - m ^ 2) * (ρ + Real.sqrt (ρ ^ 2 - m ^ 2)))) ^ 2 =
          2 / (Real.sqrt (ρ ^ 2 - m ^ 2) * (ρ + Real.sqrt (ρ ^ 2 - m ^ 2))) by
            field_simp [hs.ne', hsum.ne']; nlinarith [hsq]]
      field_simp [hs.ne', hsum.ne']]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, ih]

private lemma pow_pred_div_factorial_le {A x : ℝ} {k : ℕ} (hA : 0 < A) (hx : 0 < x)
    (hk : 1 ≤ k) :
    A ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ ((k : ℝ) / A) * (x⁻¹) ^ k * Real.exp (x * A) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (show k.factorial = k * (k - 1).factorial by
      conv_lhs => rw [hk_eq, Nat.factorial_succ, ← hk_eq])
  rw [show A ^ (k - 1) / ((k - 1).factorial : ℝ) =
      ((k : ℝ) / A) * (x⁻¹) ^ k * ((x * A) ^ k / (k.factorial : ℝ)) by
    rw [mul_pow, inv_pow, hfac, show A ^ k = A ^ (k - 1) * A by conv_lhs => rw [hk_eq, pow_succ]]
    field_simp [hx.ne', hA.ne', (by positivity : ((k - 1).factorial : ℝ) ≠ 0),
      (by positivity : (k : ℝ) ≠ 0)]]
  exact mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (x * A) (mul_nonneg hx.le hA.le) k) (by positivity)

private def splitBoolEquiv (r c : ℕ) : (Fin (r + c) → Bool) ≃ (Fin r → Bool) × (Fin c → Bool) where
  toFun σ := (fun i ↦ σ (Fin.castAdd c i), fun j ↦ σ (Fin.natAdd r j))
  invFun p k := if hk : k.1 < r then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - r, by omega⟩
  left_inv σ := by
    funext k; dsimp only; split_ifs with hk
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv p := by
    ext k
    · simp [Fin.val_castAdd, k.2]
    · simp [Fin.val_natAdd, show ¬ r + k.1 < r by omega]

/-- Normalized absolutely continuous component of the `r`-coordinate marginal of
`microProb (r + c) m ρ`. -/
noncomputable def microCutACProb (r c : ℕ) (m ρ : ℝ) : Measure (Fin r → ℝ) :=
  (microCutACRaw r c (m * (r + c)) (ρ * (r + c)) Set.univ)⁻¹ •
    microCutACRaw r c (m * (r + c)) (ρ * (r + c))

/-- Definitional expansion of `microCutACProb`. -/
theorem microCutACProb_def (r c : ℕ) (m ρ : ℝ) :
    microCutACProb r c m ρ =
      (microCutACRaw r c (m * (r + c)) (ρ * (r + c)) Set.univ)⁻¹ •
        microCutACRaw r c (m * (r + c)) (ρ * (r + c)) := by rfl

private lemma mem_domainA_scale_add {r c : ℕ} {m ρ : ℝ} (hc : 2 ≤ c)
    (hA : (m, ρ) ∈ domainA) : (m * (r + c), ρ * (r + c)) ∈ domainA := by
  have hrc : (0 : ℝ) < (r + c : ℝ) := by positivity
  rw [mem_domainA_iff] at hA ⊢
  exact ⟨mul_pos hA.1 hrc,
    by rw [abs_mul, abs_of_pos hrc]; exact mul_lt_mul_of_pos_right hA.2 hrc⟩

private lemma microCutACRaw_univ_eq {r c : ℕ} (hc : 2 ≤ c) {m ρ : ℝ} (hA : (m, ρ) ∈ domainA) :
    microCutACRaw r c (m * (r + c)) (ρ * (r + c)) Set.univ =
      ENNReal.ofReal ((1 - microCutSingWeight r c m ρ) *
        microPartitionFn (r + c) (m * (r + c)) (ρ * (r + c))) := by
  let M := m * (r + c : ℝ); let N := ρ * (r + c : ℝ)
  have hZpos : 0 < microPartitionFn (r + c) M N := microPartitionFn_add_pos hc hA
  have hadd := congrArg (fun μ : Measure (Fin r → ℝ) ↦ μ Set.univ)
    (microMeasureRaw_map_projFirst_eq_add (r := r) (c := c) (mem_domainA_scale_add (r := r) hc hA))
  rw [Measure.map_apply (measurable_projFirst r c) MeasurableSet.univ,
    preimage_univ, add_apply] at hadd
  have hfin_ac := (isFiniteMeasure_microCutACRaw r c M N).measure_univ_lt_top.ne
  have hfin_sg := (isFiniteMeasure_microCutSingRaw r c M N).measure_univ_lt_top.ne
  have htr : (microCutACRaw r c M N Set.univ).toReal +
      (microCutSingRaw r c M N Set.univ).toReal = microPartitionFn (r + c) M N := by
    rw [← ENNReal.toReal_add hfin_ac hfin_sg, ← hadd, microPartitionFn_def]
  rw [← ENNReal.ofReal_toReal hfin_ac]; congr 1
  rw [microCutSingWeight_def, sub_mul, one_mul, div_mul_cancel₀ _ hZpos.ne']; linarith

/-- `microCutACProb r c m ρ` is a probability measure whenever `2 ≤ c`, `(m, ρ) ∈ domainA`, and
`microCutSingWeight r c m ρ < 1`. -/
theorem isProbabilityMeasure_microCutACProb {r c : ℕ} (hc : 2 ≤ c) {m ρ : ℝ}
    (hA : (m, ρ) ∈ domainA) (hε : microCutSingWeight r c m ρ < 1) :
    IsProbabilityMeasure (microCutACProb r c m ρ) := ⟨by
  rw [microCutACProb_def, smul_apply, smul_eq_mul, microCutACRaw_univ_eq hc hA]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hε)
    (microPartitionFn_add_pos hc hA))).ne' ENNReal.ofReal_ne_top⟩

/-- Label permutation invariance of `microCutACProb r c m ρ` under `Equiv.Perm (Fin r)`. -/
theorem microCutACProb_map_perm {r c : ℕ} (e : Equiv.Perm (Fin r)) (m ρ : ℝ) :
    (microCutACProb r c m ρ).map (fun ϕ i ↦ ϕ (e i)) = microCutACProb r c m ρ := by
  rw [microCutACProb_def, Measure.map_smul (hf := (measurable_precomp e).aemeasurable),
    microCutACRaw_map_perm]

private lemma pi_grandCanonicalSingle_eq_withDensity {ι : Type*} [Fintype ι] {β μ : ℝ}
    (hβμ : (β, μ) ∈ domainA) :
    (Measure.pi fun _ : ι ↦ grandCanonicalSingle β μ) =
      volume.withDensity (fun y : ι → ℝ ↦
        ENNReal.ofReal (Real.exp (-β * (∑ i : ι, y i) - μ * (∑ i : ι, |y i|)) /
          grandCanonicalZ β μ ^ Fintype.card ι)) := by
  have _ : IsProbabilityMeasure (volume.withDensity (grandCanonicalDensity β μ)) := by
    rw [← grandCanonicalSingle_apply]; exact isProbabilityMeasure_grandCanonicalSingle hβμ
  rw [show (fun _ : ι ↦ grandCanonicalSingle β μ) =
        fun _ : ι ↦ volume.withDensity (grandCanonicalDensity β μ) by
      funext _; exact grandCanonicalSingle_apply β μ,
    TauCeti.pi_withDensity (fun _ : ι ↦ (volume : Measure ℝ))
      (f := fun _ ↦ grandCanonicalDensity β μ) (fun _ ↦ measurable_grandCanonicalDensity β μ),
    ← MeasureTheory.volume_pi]
  congr 1; funext y; have hZpos := grandCanonicalZ_pos hβμ
  simp_rw [grandCanonicalDensity_of_mem hβμ]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ div_nonneg (Real.exp_pos _).le hZpos.le]
  congr 1; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2; simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma microPartitionFn_eq_exp_microEntropy {r c : ℕ} (hc : 2 ≤ c) {m ρ : ℝ}
    (hA : (m, ρ) ∈ domainA) :
    microPartitionFn (r + c) (m * (r + c)) (ρ * (r + c)) =
      Real.exp ((r + c : ℝ) * microEntropy (r + c) m ρ) := by
  rw [microEntropy_apply, Nat.cast_add, mul_inv_cancel_left₀ (by positivity),
    Real.exp_log (microPartitionFn_add_pos hc hA)]

/-- Relative entropy bound on the normalized AC `c`-cut marginal `microCutACProb r c m ρ` with
respect to `grandCanonicalFin r β μ`. -/
theorem klDiv_microCutACProb_le {r c : ℕ} (hc : 2 ≤ c) {m ρ β μ : ℝ}
    (hA : (m, ρ) ∈ domainA) (hβμ : (β, μ) ∈ domainA) (hε : microCutSingWeight r c m ρ < 1) :
    klDiv (microCutACProb r c m ρ) (grandCanonicalFin r β μ) ≤
      ENNReal.ofReal (Real.log ((μ ^ 2 - β ^ 2) / 2) - Real.log (1 - microCutSingWeight r c m ρ) +
        (r + c : ℝ) * (β * m + μ * ρ + grandCanonicalFreeEnergyPair β μ -
          microEntropy (r + c) m ρ)) := by
  classical
  let M := m * (r + c : ℝ); let N := ρ * (r + c : ℝ)
  let ε := microCutSingWeight r c m ρ; let Z := microPartitionFn (r + c) M N
  have hMN := mem_domainA_scale_add (r := r) hc hA
  have hZpos : 0 < Z := microPartitionFn_add_pos hc hA
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε; have hgcZ := grandCanonicalZ_pos hβμ
  have hμ2β2 : 0 < μ ^ 2 - β ^ 2 := by have := abs_lt.mp (mem_domainA_iff.mp hβμ).2; nlinarith
  have _ := isProbabilityMeasure_microCutACProb hc hA hε
  have _ := isProbabilityMeasure_grandCanonicalFin r hβμ
  let d_gc : (Fin r → ℝ) → ℝ := fun ϕ ↦
    Real.exp (-β * magnetization r ϕ - μ * particleNumber r ϕ) / grandCanonicalZ β μ ^ r
  have hd_gc_pos : ∀ ϕ, 0 < d_gc ϕ := fun _ ↦ div_pos (Real.exp_pos _) (pow_pos hgcZ r)
  have hd_gc_m : Measurable d_gc := (((measurable_const.mul (measurable_magnetization r)).sub
    (measurable_const.mul (measurable_particleNumber r))).exp).div_const _
  let rawDens : (Fin r → ℝ) → ℝ := fun ϕ ↦
    if (M - magnetization r ϕ, N - particleNumber r ϕ) ∈ domainA then
      microPartitionFn c (M - magnetization r ϕ) (N - particleNumber r ϕ) else 0
  have hpair_m := (measurable_const (a := M)).sub (measurable_magnetization r) |>.prodMk
    ((measurable_const (a := N)).sub (measurable_particleNumber r))
  have hraw_m : Measurable rawDens := ((measurable_microPartitionFn c).comp hpair_m).ite
    (isOpen_domainA.measurableSet.preimage hpair_m) measurable_const
  let q : (Fin r → ℝ) → ℝ := fun ϕ ↦ rawDens ϕ / (((1 - ε) * Z) * d_gc ϕ)
  have hq_nn : ∀ ϕ, 0 ≤ q ϕ := fun ϕ ↦ div_nonneg (by
      dsimp only [rawDens]; split_ifs; exacts [microPartitionFn_nonneg _ _ _, le_rfl])
    (mul_nonneg (mul_pos h1ε hZpos).le (hd_gc_pos ϕ).le)
  have hq_real_m : Measurable q := hraw_m.div (measurable_const.mul hd_gc_m)
  have hq_m : Measurable (fun ϕ ↦ ENNReal.ofReal (q ϕ)) := ENNReal.measurable_ofReal.comp hq_real_m
  have hwd : microCutACProb r c m ρ =
      (grandCanonicalFin r β μ).withDensity (fun ϕ ↦ ENNReal.ofReal (q ϕ)) := by
    have hd_m : Measurable (fun ϕ ↦ ENNReal.ofReal (d_gc ϕ)) :=
      ENNReal.measurable_ofReal.comp hd_gc_m
    have hraw_enn_m : Measurable (fun ϕ ↦ ENNReal.ofReal (rawDens ϕ)) :=
      ENNReal.measurable_ofReal.comp hraw_m
    rw [show grandCanonicalFin r β μ = volume.withDensity (fun ϕ ↦ ENNReal.ofReal (d_gc ϕ)) by
        rw [grandCanonicalFin_apply, pi_grandCanonicalSingle_eq_withDensity hβμ]
        simp [d_gc, magnetization_def, particleNumber_def],
      ← withDensity_mul volume hd_m hq_m, microCutACProb_def, microCutACRaw_univ_eq hc hA,
      microCutACRaw_eq_withDensity hMN, ← withDensity_smul _ hraw_enn_m]
    congr 1; funext ϕ
    rw [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos (mul_pos h1ε hZpos),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos h1ε hZpos).le),
      ← ENNReal.ofReal_mul (hd_gc_pos ϕ).le]
    congr 1; dsimp only [q]; field_simp [(mul_pos h1ε hZpos).ne', (hd_gc_pos ϕ).ne']
  let L : ℝ := Real.log ((μ ^ 2 - β ^ 2) / 2) - Real.log (1 - ε) +
    (r + c : ℝ) * (β * m + μ * ρ + grandCanonicalFreeEnergyPair β μ - microEntropy (r + c) m ρ)
  let C : ℝ := Real.exp L
  have hC_eq : C = ((μ ^ 2 - β ^ 2) / (2 * (1 - ε))) *
      (Real.exp (β * M + μ * N) * grandCanonicalZ β μ ^ (r + c) / Z) := by
    dsimp only [C, L]
    rw [Real.exp_add, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log h1ε,
      show (r + c : ℝ) * (β * m + μ * ρ + grandCanonicalFreeEnergyPair β μ -
          microEntropy (r + c) m ρ) = (β * M + μ * N) + (r + c : ℝ) *
          grandCanonicalFreeEnergyPair β μ - (r + c : ℝ) * microEntropy (r + c) m ρ by
        dsimp only [M, N]; ring, Real.exp_sub, Real.exp_add, grandCanonicalFreeEnergyPair_apply,
      show (r + c : ℝ) * Real.log (grandCanonicalZ β μ) = Real.log (grandCanonicalZ β μ ^ (r + c))
        by rw [Real.log_pow, Nat.cast_add], Real.exp_log (pow_pos hgcZ (r + c)),
      ← microPartitionFn_eq_exp_microEntropy hc hA]
    change _ = ((μ ^ 2 - β ^ 2) / (2 * (1 - ε))) * (Real.exp (β * M + μ * N) *
      grandCanonicalZ β μ ^ (r + c) / microPartitionFn (r + c) (m * (r + c)) (ρ * (r + c)))
    field_simp [h1ε.ne', hZpos.ne']
  have hq_le : ∀ ϕ, q ϕ ≤ C := fun ϕ ↦ by
    dsimp only [q, rawDens]; split_ifs with hϕ
    · have hexp : Real.exp (-β * magnetization r ϕ - μ * particleNumber r ϕ) *
          Real.exp (β * M + μ * N) *
          Real.exp (-β * (M - magnetization r ϕ) - μ * (N - particleNumber r ϕ)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add,
          show (-β * magnetization r ϕ - μ * particleNumber r ϕ) + (β * M + μ * N) +
            (-β * (M - magnetization r ϕ) - μ * (N - particleNumber r ϕ)) = 0 by ring,
          Real.exp_zero]
      have hq_eq : microPartitionFn c (M - magnetization r ϕ) (N - particleNumber r ϕ) /
            (((1 - ε) * Z) * d_gc ϕ) =
          (microPartitionFn c (M - magnetization r ϕ) (N - particleNumber r ϕ) *
            Real.exp (-β * (M - magnetization r ϕ) - μ * (N - particleNumber r ϕ))) *
          (Real.exp (β * M + μ * N) * grandCanonicalZ β μ ^ r / ((1 - ε) * Z)) := by
        dsimp only [d_gc]
        have h_inv : Real.exp (β * M + μ * N) *
            Real.exp (-β * (M - magnetization r ϕ) - μ * (N - particleNumber r ϕ)) =
            (Real.exp (-β * magnetization r ϕ - μ * particleNumber r ϕ))⁻¹ :=
          eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact hexp)
        calc microPartitionFn c (M - magnetization r ϕ) (N - particleNumber r ϕ) /
              ((1 - ε) * Z *
                (Real.exp (-β * magnetization r ϕ - μ * particleNumber r ϕ) /
                  grandCanonicalZ β μ ^ r))
            = microPartitionFn c (M - magnetization r ϕ) (N - particleNumber r ϕ) *
                (grandCanonicalZ β μ ^ r / ((1 - ε) * Z)) *
                (Real.exp (-β * magnetization r ϕ - μ * particleNumber r ϕ))⁻¹ := by
              field_simp [h1ε.ne', hZpos.ne', (pow_pos hgcZ r).ne', (Real.exp_pos _).ne']
          _ = microPartitionFn c (M - magnetization r ϕ) (N - particleNumber r ϕ) *
                (grandCanonicalZ β μ ^ r / ((1 - ε) * Z)) *
                (Real.exp (β * M + μ * N) *
                  Real.exp (-β * (M - magnetization r ϕ) - μ * (N - particleNumber r ϕ))) := by
              rw [← h_inv]
          _ = _ := by ring
      rw [hq_eq, hC_eq]
      exact (mul_le_mul_of_nonneg_right (microPartitionFn_mul_exp_le hc hϕ hβμ) (by positivity))
        |>.trans_eq (by rw [pow_add]; field_simp [h1ε.ne', hZpos.ne'])
    · rw [zero_div]; exact (Real.exp_pos L).le
  have hkl_le_lin : ∀ t : ℝ, 0 ≤ t → t ≤ C → klFun t ≤ t * L + 1 - t := fun t ht htc ↦ by
    rw [klFun_apply]; by_cases ht0 : t = 0
    · simp [ht0]
    · linarith [mul_le_mul_of_nonneg_left (show Real.log t ≤ L by
        rw [← Real.log_exp L]; exact Real.log_le_log (lt_of_le_of_ne ht (Ne.symm ht0)) htc) ht]
  have hq_int : Integrable q (grandCanonicalFin r β μ) :=
    Integrable.of_bound hq_real_m.aestronglyMeasurable C (Eventually.of_forall fun ϕ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hq_nn ϕ)]; exact hq_le ϕ)
  have hq_int_eq : ∫ ϕ, q ϕ ∂(grandCanonicalFin r β μ) = 1 := ENNReal.ofReal_eq_one.mp <| by
    rw [ofReal_integral_eq_lintegral_ofReal hq_int (Eventually.of_forall hq_nn),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hwd, measure_univ]
  rw [klDiv_eq_lintegral_klFun, ite_of_true (hwd ▸ withDensity_absolutelyContinuous _ _)]
  calc _ ≤ ∫⁻ ϕ, ENNReal.ofReal (q ϕ * L + 1 - q ϕ) ∂(grandCanonicalFin r β μ) :=
        lintegral_mono_ae (by
          filter_upwards [hwd ▸ Measure.rnDeriv_withDensity _ hq_m] with ϕ hϕ
          rw [hϕ, ENNReal.toReal_ofReal (hq_nn ϕ)]
          exact ENNReal.ofReal_le_ofReal (hkl_le_lin _ (hq_nn ϕ) (hq_le ϕ)))
    _ = ENNReal.ofReal (∫ ϕ, (q ϕ * L + 1 - q ϕ) ∂(grandCanonicalFin r β μ)) :=
        (ofReal_integral_eq_lintegral_ofReal
          (((hq_int.mul_const L).add (integrable_const 1)).sub hq_int)
          (Eventually.of_forall fun ϕ ↦
            (klFun_nonneg (hq_nn ϕ)).trans (hkl_le_lin _ (hq_nn ϕ) (hq_le ϕ)))).symm
    _ = ENNReal.ofReal L := by
        congr 1; rw [show (fun ϕ ↦ q ϕ * L + 1 - q ϕ) = fun ϕ ↦ (L - 1) * q ϕ + 1 by funext _; ring,
          integral_add (hq_int.const_mul _) (integrable_const 1), integral_const_mul,
          integral_const, probReal_univ, one_smul, hq_int_eq]; ring

/-- Finiteness of `klDiv (microCutACProb r c m ρ) (grandCanonicalFin r β μ)`. -/
theorem klDiv_microCutACProb_ne_top {r c : ℕ} (hc : 2 ≤ c) {m ρ β μ : ℝ}
    (hA : (m, ρ) ∈ domainA) (hβμ : (β, μ) ∈ domainA) (hε : microCutSingWeight r c m ρ < 1) :
    klDiv (microCutACProb r c m ρ) (grandCanonicalFin r β μ) ≠ ⊤ :=
  (lt_of_le_of_lt (klDiv_microCutACProb_le hc hA hβμ hε) ENNReal.ofReal_lt_top).ne

/-- Exponentially decaying upper bound on the singular tail weight
`microCutSingWeight r c m ρ`. -/
theorem microCutSingWeight_le {r c : ℕ} (hc : 2 ≤ c) {m ρ : ℝ} (hA : (m, ρ) ∈ domainA) :
    microCutSingWeight r c m ρ ≤
      (4 / (ρ ^ 2 - m ^ 2)) *
        Real.exp ((r + c : ℝ) * (limitEntropy m ρ - microEntropy (r + c) m ρ)) *
        (max (Real.sqrt ((ρ + m) / 2)) (Real.sqrt ((ρ - m) / 2)) /
          (Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2))) ^ c := by
  classical
  let n := r + c; let M := m * (r + c : ℝ); let N := ρ * (r + c : ℝ)
  let a := (ρ + m) / 2; let b := (ρ - m) / 2; let u := Real.sqrt a; let v := Real.sqrt b
  have ha : 0 < a := pos_add_div_two_of_mem_domainA hA
  have hb : 0 < b := pos_sub_div_two_of_mem_domainA hA
  have hu : 0 < u := Real.sqrt_pos.mpr ha; have hv : 0 < v := Real.sqrt_pos.mpr hb
  have huv : 0 < u + v := add_pos hu hv; have hMN := mem_domainA_scale_add (r := r) hc hA
  let A := (N + M) / 2; let B := (N - M) / 2
  have hA_pos : 0 < A := pos_add_div_two_of_mem_domainA hMN
  have hB_pos : 0 < B := pos_sub_div_two_of_mem_domainA hMN
  let x := (u * (u + v))⁻¹; let y := (v * (u + v))⁻¹
  have hx : 0 < x := inv_pos.mpr (mul_pos hu huv); have hy : 0 < y := inv_pos.mpr (mul_pos hv huv)
  have hxy_sum : x * A + y * B = (r + c : ℝ) := by
    rw [show A = (r + c : ℝ) * u ^ 2 by rw [Real.sq_sqrt ha.le]; dsimp only [A, M, N, a]; ring,
      show B = (r + c : ℝ) * v ^ 2 by rw [Real.sq_sqrt hb.le]; dsimp only [B, M, N, b]; ring]
    dsimp only [x, y]; field_simp [hu.ne', hv.ne', huv.ne']
  let w : (Fin n → Bool) → ℝ := fun σ ↦ ∏ i : Fin n, if σ i = true then x⁻¹ else y⁻¹
  have hw_nn : ∀ σ, 0 ≤ w σ := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hterm : ∀ σ : Fin n → Bool, (microSignTerm n σ M N Set.univ).toReal ≤
      ((r + c : ℝ) ^ 2 / (A * B)) * Real.exp (r + c : ℝ) * w σ := fun σ ↦ by
    by_cases hmix : (∃ i, σ i = true) ∧ (∃ i, σ i = false)
    · have _ : Nonempty (posSignIdx σ) := let ⟨i, hi⟩ := hmix.1; ⟨⟨i, hi⟩⟩
      have _ : Nonempty (negSignIdx σ) := let ⟨i, hi⟩ := hmix.2; ⟨⟨i, hi⟩⟩
      let k := Fintype.card (posSignIdx σ); let l := Fintype.card (negSignIdx σ)
      have hprod_eq : (x⁻¹) ^ k * (y⁻¹) ^ l = w σ := by
        dsimp only [w]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ σ i = true)]
        congr 1
        · rw [Finset.prod_congr rfl (g := fun _ ↦ x⁻¹) fun _ h ↦ by
              simp [(Finset.mem_filter.mp h).2], Finset.prod_const]
          dsimp only [k]; rw [Fintype.card_subtype _]
        · rw [Finset.prod_congr rfl (g := fun _ ↦ y⁻¹) fun _ h ↦ by
              simp [(Finset.mem_filter.mp h).2], Finset.prod_const,
            show Finset.univ.filter (fun i : Fin n ↦ ¬ σ i = true) =
              Finset.univ.filter (fun i : Fin n ↦ σ i = false) by ext i; cases σ i <;> simp]
          dsimp only [l]; rw [Fintype.card_subtype _]
      have hkl_le : (k : ℝ) * (l : ℝ) ≤ (r + c : ℝ) ^ 2 := by
        have hkn : (k : ℝ) ≤ (r + c : ℝ) := by
          have := Fintype.card_subtype_le (fun i : Fin n ↦ σ i = true)
          rw [Fintype.card_fin] at this; exact_mod_cast this
        have hln : (l : ℝ) ≤ (r + c : ℝ) := by
          have := Fintype.card_subtype_le (fun i : Fin n ↦ σ i = false)
          rw [Fintype.card_fin] at this; exact_mod_cast this
        nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
      rw [microSignTerm_def, ite_of_true hmix, Measure.map_apply (measurable_combineSign σ)
        MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod,
        simplexMeasure_univ _ hA_pos, simplexMeasure_univ _ hB_pos,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
      calc _ ≤ (((k : ℝ) / A) * (x⁻¹) ^ k * Real.exp (x * A)) *
              (((l : ℝ) / B) * (y⁻¹) ^ l * Real.exp (y * B)) :=
            mul_le_mul (pow_pred_div_factorial_le hA_pos hx (Nat.succ_le_of_lt Fintype.card_pos))
              (pow_pred_div_factorial_le hB_pos hy (Nat.succ_le_of_lt Fintype.card_pos))
              (by positivity) (by positivity)
        _ = ((k : ℝ) * (l : ℝ) / (A * B)) * Real.exp (x * A + y * B) * ((x⁻¹) ^ k * (y⁻¹) ^ l) := by
            rw [Real.exp_add]; ring_nf
        _ ≤ _ := by
            rw [hxy_sum, hprod_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hkl_le (mul_pos hA_pos hB_pos).le) (Real.exp_pos _).le)
              (hw_nn σ)
    · rw [microSignTerm_def, ite_of_false hmix,
        show ((0 : Measure (Fin n → ℝ)) Set.univ).toReal = 0 by simp]
      exact mul_nonneg (by positivity) (hw_nn σ)
  let eSplit := splitBoolEquiv r c
  let S : Bool → Finset (Fin n → Bool) := fun b₀ ↦
    Finset.univ.image fun σR ↦ eSplit.symm (σR, fun _ ↦ b₀)
  have hsum_S : ∀ b₀, ∑ σ ∈ S b₀, w σ = (if b₀ = true then x⁻¹ else y⁻¹) ^ c * (x⁻¹ + y⁻¹) ^ r := by
    intro b₀
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by simpa using congrArg (fun σ ↦ (eSplit σ).1) h)]
    simp_rw [show ∀ σR : Fin r → Bool, w (eSplit.symm (σR, fun _ ↦ b₀)) =
        (if b₀ = true then x⁻¹ else y⁻¹) ^ c * ∏ i : Fin r, if σR i = true then x⁻¹ else y⁻¹ by
      intro σR; dsimp only [w]; rw [Fin.prod_univ_add (a := r) (b := c), mul_comm]; congr 1
      · rw [Finset.prod_congr rfl (g := fun _ ↦ if b₀ = true then x⁻¹ else y⁻¹) fun j _ ↦ by
          simp [eSplit, splitBoolEquiv, Fin.val_natAdd, show ¬ r + j.1 < r by omega],
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · exact Finset.prod_congr rfl fun i _ ↦ by simp [eSplit, splitBoolEquiv, i.2],
      ← Finset.mul_sum, show ∑ σR : Fin r → Bool, (∏ i : Fin r, if σR i = true then x⁻¹ else y⁻¹) =
        (x⁻¹ + y⁻¹) ^ r by
        rw [← Fintype.prod_sum (fun (_ : Fin r) (b : Bool) ↦ if b = true then x⁻¹ else y⁻¹)]; simp]
  have hsum_bound : ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ mixedOnTail r c σ), w σ ≤
      ((x⁻¹) ^ c + (y⁻¹) ^ c) * (x⁻¹ + y⁻¹) ^ r := by
    have hsub : Finset.univ.filter (fun σ : Fin n → Bool ↦ ¬ mixedOnTail r c σ) ⊆
        S true ∪ S false := by
      intro σ hσ; have hnot := (Finset.mem_filter.mp hσ).2
      rw [mixedOnTail_iff, not_and_or, not_exists, not_exists] at hnot; rw [Finset.mem_union]
      rcases hnot with h | h
      · exact Or.inr (Finset.mem_image.mpr ⟨(eSplit σ).1, Finset.mem_univ _, by
          rw [← show (eSplit σ).2 = fun _ ↦ false from funext fun j ↦ Bool.eq_false_iff.mpr (h j)]
          exact eSplit.symm_apply_apply σ⟩)
      · exact Or.inl (Finset.mem_image.mpr ⟨(eSplit σ).1, Finset.mem_univ _, by
          rw [← show (eSplit σ).2 = fun _ ↦ true from funext fun j ↦ by
            change σ (Fin.natAdd r j) = true; cases hσj : σ (Fin.natAdd r j)
            exacts [absurd hσj (h j), rfl]]
          exact eSplit.symm_apply_apply σ⟩)
    calc _ ≤ ∑ σ ∈ S true ∪ S false, w σ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun σ _ _ ↦ hw_nn σ
      _ ≤ (∑ σ ∈ S true, w σ) + (∑ σ ∈ S false, w σ) := by
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hw_nn _)
      _ = _ := by rw [hsum_S true, hsum_S false]; simp; ring
  have hρm_pos : 0 < ρ ^ 2 - m ^ 2 := by have := abs_lt.mp (mem_domainA_iff.mp hA).2; nlinarith
  have hraw_le : (microCutSingRaw r c M N Set.univ).toReal ≤
      (4 / (ρ ^ 2 - m ^ 2)) * Real.exp ((r + c : ℝ) * limitEntropy m ρ) *
        (max u v / (u + v)) ^ c := by
    rw [microCutSingRaw_def, Measure.map_apply (measurable_projFirst r c) MeasurableSet.univ,
      preimage_univ, smul_apply, smul_eq_mul, ENNReal.toReal_mul, finset_sum_measure_apply,
      show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by
        rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
        exact ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    calc _ ≤ (1 / 2 : ℝ) * ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ mixedOnTail r c σ),
            (((r + c : ℝ) ^ 2 / (A * B)) * Real.exp (r + c : ℝ) * w σ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ) (by norm_num)
      _ = ((r + c : ℝ) ^ 2 / (A * B)) * Real.exp (r + c : ℝ) *
            ((1 / 2 : ℝ) * ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ mixedOnTail r c σ), w σ) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (4 / (ρ ^ 2 - m ^ 2)) * Real.exp (r + c : ℝ) *
            ((((x⁻¹) ^ c + (y⁻¹) ^ c) / 2) * (x⁻¹ + y⁻¹) ^ r) := by
          rw [show (r + c : ℝ) ^ 2 / (A * B) = 4 / (ρ ^ 2 - m ^ 2) by
            rw [show A * B = (r + c : ℝ) ^ 2 * (ρ ^ 2 - m ^ 2) / 4 by dsimp only [A, B, M, N]; ring]
            field_simp [(by positivity : (r + c : ℝ) ≠ 0), hρm_pos.ne']]
          exact mul_le_mul_of_nonneg_left (by linarith [hsum_bound]) (by positivity)
      _ ≤ (4 / (ρ ^ 2 - m ^ 2)) * Real.exp (r + c : ℝ) *
            (((max u v * (u + v)) ^ c) * ((u + v) ^ 2) ^ r) := by
          rw [show x⁻¹ + y⁻¹ = (u + v) ^ 2 by rw [inv_inv, inv_inv]; ring]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          rw [inv_inv, inv_inv]
          linarith [pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (le_max_left u v) huv.le) c,
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (le_max_right u v) huv.le) c]
      _ = _ := by
          rw [show Real.exp ((r + c : ℝ) * limitEntropy m ρ) =
              Real.exp (r + c : ℝ) * ((u + v) ^ 2) ^ (r + c) by
            rw [limitEntropy_eq_add_sqrt_sub_sq (mem_domainAClosureNZ_iff.mpr
                ⟨(mem_domainA_iff.mp hA).1, (mem_domainA_iff.mp hA).2.le⟩),
              ← sqrt_add_sqrt_sq hA, mul_add, mul_one, Real.exp_add,
              show (r + c : ℝ) * Real.log ((u + v) ^ 2) = Real.log (((u + v) ^ 2) ^ (r + c)) by
                rw [← Nat.cast_add, ← Real.log_pow], Real.exp_log (pow_pos (pow_pos huv 2) _)],
            div_pow, mul_pow, pow_add,
            show ((u + v) ^ 2) ^ c = (u + v) ^ c * (u + v) ^ c by rw [sq, mul_pow]]
          field_simp [(pow_pos huv c).ne']
  rw [microCutSingWeight_def]
  exact (div_le_div_of_nonneg_right hraw_le (microPartitionFn_add_pos hc hA).le).trans_eq
    (by rw [microPartitionFn_eq_exp_microEntropy hc hA, mul_sub, Real.exp_sub]; ring)

end CutKLEstimate

/-! ### Section 2: Repaired Fundamental Inequality and Continuity of Limiting Expectations -/

section RepairedFundamentalInequality

/-- Repaired Fundamental Inequality (`main.tex:296-300`, `859-908`) via the sharp `c`-cut
decomposition. -/
theorem fundamental_inequality_repaired {n r c : ℕ} (hrc : r + c = n) (hc : 2 ≤ c)
    {I : Finset ℕ} (hI : ∀ i ∈ I, i < r) (hI_card : I.card < r)
    {m ρ β μ : ℝ} (hA : (m, ρ) ∈ domainA) (hβμ : (β, μ) ∈ domainA)
    (hε : microCutSingWeight r c m ρ < 1)
    {f : (I → ℝ) → ℝ} (hf_meas : Measurable f) (hf_bound : ∀ x, |f x| ≤ 1) :
    let hIn : ∀ i ∈ I, i < n := fun i hi ↦ lt_of_lt_of_le (hI i hi) (by omega)
    let ε := microCutSingWeight r c m ρ
    |∫ ϕ, f (projFin n I hIn ϕ) ∂(microProb n m ρ) -
        ∫ x, f x ∂((grandCanonicalInf β μ).map (projNat I))| ≤
      (1 - ε) * Real.sqrt (2 * (I.card : ℝ) / ((r - I.card : ℕ) : ℝ) *
        max 0 (Real.log ((μ ^ 2 - β ^ 2) / 2) - Real.log (1 - ε) +
          (n : ℝ) * (β * m + μ * ρ + grandCanonicalFreeEnergyPair β μ -
            microEntropy n m ρ))) + 2 * ε := by
  classical
  subst hrc; dsimp only
  let M := m * (r + c : ℝ); let N := ρ * (r + c : ℝ); let ε := microCutSingWeight r c m ρ
  have hMN := mem_domainA_scale_add (r := r) hc hA
  have hZpos : 0 < microPartitionFn (r + c) M N := microPartitionFn_add_pos hc hA
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε; have hε_nn : 0 ≤ ε := microCutSingWeight_nonneg r c m ρ
  have _ := isProbabilityMeasure_microProb (n := r + c) (mem_domainA_iff.mp hA).1
    (mem_domainA_iff.mp hA).2.le (Or.inl (by omega))
  have _ := isProbabilityMeasure_grandCanonicalSingle hβμ
  have _ := isProbabilityMeasure_grandCanonicalFin r hβμ
  have _ := isProbabilityMeasure_grandCanonicalInf hβμ
  have _ := isProbabilityMeasure_microCutACProb hc hA hε
  have hIn : ∀ i ∈ I, i < r + c := fun i hi ↦ lt_of_lt_of_le (hI i hi) (by omega)
  by_cases hI_empty : I = ∅
  · subst hI_empty
    simp_rw [show ∀ y : (∅ : Finset ℕ) → ℝ, f y = f (fun i ↦ False.elim (Finset.notMem_empty _ i.2))
      from fun _ ↦ congrArg f (funext fun i ↦ False.elim (Finset.notMem_empty _ i.2))]
    have _ : IsProbabilityMeasure ((grandCanonicalInf β μ).map (projNat ∅)) := ⟨by
      rw [Measure.map_apply (continuous_projNat ∅).measurable MeasurableSet.univ, preimage_univ,
        measure_univ]⟩
    rw [integral_const, integral_const, probReal_univ, probReal_univ, one_smul, sub_self, abs_zero]
    positivity
  · have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI_empty)
    let ν_sing : Measure (Fin r → ℝ) :=
      (ENNReal.ofReal (microPartitionFn (r + c) M N))⁻¹ • microCutSingRaw r c M N
    have hfin_sing : IsFiniteMeasure ν_sing := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZpos).ne').lt_top
        (isFiniteMeasure_microCutSingRaw r c M N).measure_univ_lt_top⟩
    have hmap_split : (microProb (r + c) m ρ).map (projFirst r c) =
        ENNReal.ofReal (1 - ε) • microCutACProb r c m ρ + ν_sing := by
      have hraw_univ : microMeasureRaw (r + c) M N Set.univ =
          ENNReal.ofReal (microPartitionFn (r + c) M N) := by
        have hadd := congrArg (· Set.univ) (microMeasureRaw_map_projFirst_eq_add (r := r) (c :=
          c) hMN)
        rw [Measure.map_apply (measurable_projFirst r c) MeasurableSet.univ,
          preimage_univ, add_apply] at hadd
        rw [microPartitionFn_def, ENNReal.ofReal_toReal (hadd ▸ ENNReal.add_ne_top.mpr
          ⟨(isFiniteMeasure_microCutACRaw r c M N).measure_univ_lt_top.ne,
            (isFiniteMeasure_microCutSingRaw r c M N).measure_univ_lt_top.ne⟩)]
      rw [microProb_def, ite_of_true ⟨(mem_domainA_iff.mp hA).1, (mem_domainA_iff.mp hA).2.le,
          Or.inl (by omega)⟩, Nat.cast_add, hraw_univ,
        Measure.map_smul (hf := (measurable_projFirst r c).aemeasurable),
        microMeasureRaw_map_projFirst_eq_add hMN, smul_add]; congr 1
      rw [microCutACProb_def, smul_smul, microCutACRaw_univ_eq hc hA, ENNReal.ofReal_mul h1ε.le,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr h1ε).ne') (Or.inl ENNReal.ofReal_ne_top),
        ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1ε).ne' ENNReal.ofReal_ne_top,
        one_mul]
    have hf_proj_m : Measurable (fun y : Fin r → ℝ ↦ f (projFin r I hI y)) :=
      hf_meas.comp (continuous_projFin hI).measurable
    have hf_int : ∀ (ν : Measure (Fin r → ℝ)), IsFiniteMeasure ν →
        Integrable (fun y ↦ f (projFin r I hI y)) ν := fun ν _ ↦
      Integrable.of_bound hf_proj_m.aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hf_bound _)
    have hint_micro : ∫ ϕ, f (projFin (r + c) I hIn ϕ) ∂(microProb (r + c) m ρ) =
        (1 - ε) * (∫ y, f (projFin r I hI y) ∂(microCutACProb r c m ρ)) +
          ∫ y, f (projFin r I hI y) ∂ν_sing := by
      rw [show (fun ϕ : Fin (r + c) → ℝ ↦ f (projFin (r + c) I hIn ϕ)) =
          fun ϕ ↦ f (projFin r I hI (projFirst r c ϕ)) from
          funext fun _ ↦ congrArg f (funext fun _ ↦ by simp [projFin_apply, projFirst_apply]),
        ← integral_map (measurable_projFirst r c).aemeasurable hf_proj_m.aestronglyMeasurable,
        hmap_split, integral_add_measure
          ((hf_int _ inferInstance).smul_measure ENNReal.ofReal_ne_top) (hf_int _ hfin_sing),
        integral_smul_measure, ENNReal.toReal_ofReal h1ε.le, smul_eq_mul]
    have hint_gc : ∫ x, f x ∂((grandCanonicalInf β μ).map (projNat I)) =
        ∫ y, f (projFin r I hI y) ∂(grandCanonicalFin r β μ) := by
      rw [map_projNat_grandCanonicalInf hβμ, ← map_projFin_grandCanonicalFin hβμ I hI,
        integral_map (continuous_projFin hI).measurable.aemeasurable hf_meas.aestronglyMeasurable]
    have hsing_bd : |∫ y, f (projFin r I hI y) ∂ν_sing -
        ε * ∫ x, f x ∂((grandCanonicalInf β μ).map (projNat I))| ≤ 2 * ε := by
      have h1 : |∫ y, f (projFin r I hI y) ∂ν_sing| ≤ ε := abs_integral_le_integral_abs.trans <|
        (integral_mono (hf_int _ hfin_sing).abs (integrable_const 1) fun _ ↦ hf_bound _).trans_eq
          (by rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, smul_apply, smul_eq_mul,
            ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le,
            inv_mul_eq_div]; exact (microCutSingWeight_def r c m ρ).symm)
      have h2 : |∫ x, f x ∂((grandCanonicalInf β μ).map (projNat I))| ≤ 1 := by
        rw [hint_gc]; exact abs_integral_le_integral_abs.trans <|
          (integral_mono (hf_int _ inferInstance).abs (integrable_const 1) fun _ ↦
            hf_bound _).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hε_nn]; linarith [mul_le_mul_of_nonneg_left h2 hε_nn]
    let S : Finset (Fin r) := I.attach.image fun i ↦ ⟨i.1, hI i.1 i.2⟩
    have hS_card : S.card = I.card := by
      rw [Finset.card_image_of_injective _ fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab),
        Finset.card_attach]
    let eSI : S ≃ I :=
      { toFun := fun s ↦ ⟨s.1.1, by rcases Finset.mem_image.mp s.2 with ⟨i, _, hi⟩
                                    exact (congrArg Fin.val hi) ▸ i.2⟩
        invFun := fun i ↦ ⟨⟨i.1, hI i.1 i.2⟩, Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
    let fS : (S → ℝ) → ℝ := fun z ↦ f (fun i : I ↦ z (eSI.symm i))
    have hfS_m : Measurable fS := hf_meas.comp (measurable_precomp eSI.symm)
    let eR : (Fin r → ℝ) ≃ᵐ (↥(Finset.univ : Finset (Fin r)) → ℝ) :=
      { toFun := Finset.univ.restrict, invFun := fun z i ↦ z ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        measurable_toFun := Finset.measurable_restrict _
        measurable_invFun := measurable_precomp _ }
    have hkl_univ : klDiv (projMarginal (Finset.univ : Finset (Fin r)) (microCutACProb r c m ρ))
        (projMarginal (Finset.univ : Finset (Fin r))
          (Measure.pi fun _ : Fin r ↦ grandCanonicalSingle β μ)) =
        klDiv (microCutACProb r c m ρ) (grandCanonicalFin r β μ) := by
      rw [projMarginal_def, projMarginal_def, ← grandCanonicalFin_apply]
      refine le_antisymm (klDiv_map_le _ _ eR.measurable) ?_
      have h := klDiv_map_le ((microCutACProb r c m ρ).map eR)
        ((grandCanonicalFin r β μ).map eR) eR.symm.measurable
      rwa [Measure.map_map eR.symm.measurable eR.measurable, Measure.map_map eR.symm.measurable
        eR.measurable, show (⇑eR.symm ∘ ⇑eR) = id from funext fun _ ↦ eR.left_inv _,
        Measure.map_id, Measure.map_id] at h
    have hkl_S := klDiv_marginal_le_of_disjoint_blocks (microCutACProb r c m ρ)
      (grandCanonicalSingle β μ) (fun σ ↦ microCutACProb_map_perm σ m ρ) (by rwa [hS_card])
      (R := (Finset.univ : Finset (Fin r)))
      (by rw [Finset.card_univ, Fintype.card_fin, hS_card]; exact hI_card)
      (by rw [hkl_univ]; exact klDiv_microCutACProb_ne_top hc hA hβμ hε)
    have hkl_S_ne : klDiv (projMarginal S (microCutACProb r c m ρ))
        (projMarginal S (Measure.pi fun _ : Fin r ↦ grandCanonicalSingle β μ)) ≠ ⊤ := by
      have hle : klDiv (projMarginal S (microCutACProb r c m ρ))
            (projMarginal S (Measure.pi fun _ : Fin r ↦ grandCanonicalSingle β μ)) ≤
          klDiv (microCutACProb r c m ρ) (grandCanonicalFin r β μ) := by
        rw [projMarginal_def, projMarginal_def, ← grandCanonicalFin_apply]
        exact klDiv_map_le _ _ (Finset.measurable_restrict S)
      exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr
        (klDiv_microCutACProb_ne_top hc hA hβμ hε))).ne
    have hpinsker := integral_sub_le_sqrt_two_mul_klDiv (projMarginal S (microCutACProb r c m ρ))
      (projMarginal S (Measure.pi fun _ : Fin r ↦ grandCanonicalSingle β μ))
      hkl_S_ne hfS_m (fun _ ↦ hf_bound _)
    rw [projMarginal_def, projMarginal_def, ← grandCanonicalFin_apply,
      integral_map (Finset.measurable_restrict S).aemeasurable hfS_m.aestronglyMeasurable,
      integral_map (Finset.measurable_restrict S).aemeasurable hfS_m.aestronglyMeasurable]
      at hpinsker
    have hac_diff : |∫ y, f (projFin r I hI y) ∂(microCutACProb r c m ρ) -
        ∫ x, f x ∂((grandCanonicalInf β μ).map (projNat I))| ≤
        Real.sqrt (2 * (I.card : ℝ) / ((r - I.card : ℕ) : ℝ) *
          max 0 (Real.log ((μ ^ 2 - β ^ 2) / 2) - Real.log (1 - ε) +
            ((r + c : ℕ) : ℝ) * (β * m + μ * ρ + grandCanonicalFreeEnergyPair β μ -
              microEntropy (r + c) m ρ))) := by
      rw [hint_gc, show (fun y : Fin r → ℝ ↦ f (projFin r I hI y)) = fS ∘ S.restrict from
        funext fun _ ↦ congrArg f (funext fun _ ↦ by simp [projFin_apply, eSI])]
      refine hpinsker.trans (Real.sqrt_le_sqrt ?_)
      rw [hkl_univ, projMarginal_def, projMarginal_def, ← grandCanonicalFin_apply,
        hS_card, Finset.card_univ, Fintype.card_fin] at hkl_S
      have htr_le : (klDiv (microCutACProb r c m ρ) (grandCanonicalFin r β μ)).toReal ≤
          max 0 (Real.log ((μ ^ 2 - β ^ 2) / 2) - Real.log (1 - ε) +
            ((r + c : ℕ) : ℝ) * (β * m + μ * ρ + grandCanonicalFreeEnergyPair β μ -
              microEntropy (r + c) m ρ)) := by
        rw [Nat.cast_add, ← ENNReal.toReal_ofReal (le_max_left 0 _)]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (klDiv_microCutACProb_le hc hA hβμ hε)).trans
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
      rw [Nat.cast_sub hI_card.le, mul_div_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hkl_S.trans (mul_le_mul_of_nonneg_left htr_le
        (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hI_card.le)))))
        (by norm_num)
    rw [show (∫ ϕ, f (projFin (r + c) I hIn ϕ) ∂(microProb (r + c) m ρ)) -
        (∫ x, f x ∂((grandCanonicalInf β μ).map (projNat I))) =
        (1 - ε) * ((∫ y, f (projFin r I hI y) ∂(microCutACProb r c m ρ)) -
          (∫ x, f x ∂((grandCanonicalInf β μ).map (projNat I)))) +
        ((∫ y, f (projFin r I hI y) ∂ν_sing) -
          ε * (∫ x, f x ∂((grandCanonicalInf β μ).map (projNat I)))) by rw [hint_micro]; ring]
    exact (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_of_pos h1ε]
      exact add_le_add (mul_le_mul_of_nonneg_left hac_diff h1ε.le) hsing_bd

/-- Continuity on `domainA` of the limiting grand-canonical local expectation
`p ↦ ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt p.1 p.2) (muOpt p.1 p.2))`
for any finite index set `I` and bounded continuous observable `f : (I → ℝ) →ᵇ ℝ`. -/
theorem continuousOn_grandCanonicalInf_local_integral (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt p.1 p.2) (muOpt p.1 p.2)))
      domainA := by
  have hopt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (betaOpt p.1 p.2, muOpt p.1 p.2)) domainA := by
    have hsq_pos : ∀ p ∈ domainA, 0 < p.2 ^ 2 - p.1 ^ 2 := fun _ hp ↦ by
      have := abs_lt.mp (mem_domainA_iff.mp hp).2; nlinarith
    have hsq : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 ^ 2 - p.1 ^ 2)) domainA :=
      ((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt.continuousOn
    refine ContinuousOn.prodMk (by
      simp_rw [betaOpt_apply]
      exact continuous_fst.neg.continuousOn.div (hsq.mul (continuous_snd.continuousOn.add hsq))
        fun p hp ↦ by
          have := Real.sqrt_pos.mpr (hsq_pos p hp); have := pos_snd_of_mem_domainA hp; positivity)
      (by simp_rw [muOpt_apply]; exact hsq.inv₀ fun p hp ↦ (Real.sqrt_pos.mpr (hsq_pos p hp)).ne')
  have hdens_m : ∀ (q : ℝ × ℝ) (k : ℕ), Measurable (fun y : I → ℝ ↦
      Real.exp (-q.1 * (∑ i : I, y i) - q.2 * (∑ i : I, |y i|)) /
        grandCanonicalZ q.1 q.2 ^ k) := fun q _ ↦
    ((((measurable_const (a := -q.1)).mul
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)).sub
      ((measurable_const (a := q.2)).mul (Finset.measurable_sum Finset.univ fun i _ ↦
        continuous_abs.measurable.comp (measurable_pi_apply i)))).exp).div_const _
  have hgc_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ x, f (projNat I x) ∂(grandCanonicalInf q.1 q.2)) domainA := by
    refine ContinuousOn.congr (f := fun q : ℝ × ℝ ↦
        ∫ y : I → ℝ, (Real.exp (-q.1 * (∑ i : I, y i) - q.2 * (∑ i : I, |y i|)) /
          grandCanonicalZ q.1 q.2 ^ I.card) * f y) ?_ fun q hq ↦ ?_
    · intro q₀ hq₀; refine ContinuousAt.continuousWithinAt ?_
      let δ := (q₀.2 - |q₀.1|) / 3
      have hδ : 0 < δ := div_pos (sub_pos.mpr (mem_domainA_iff.mp hq₀).2) (by norm_num)
      have hZ_cont : ContinuousAt (fun q : ℝ × ℝ ↦ grandCanonicalZ q.1 q.2) q₀ := by
        simp_rw [grandCanonicalZ_apply]
        exact ((continuous_snd.add continuous_fst).continuousAt.inv₀ (by
            change q₀.2 + q₀.1 ≠ 0; linarith [(abs_lt.mp (mem_domainA_iff.mp hq₀).2).1])).add
          ((continuous_snd.sub continuous_fst).continuousAt.inv₀ (by
            change q₀.2 - q₀.1 ≠ 0; linarith [(abs_lt.mp (mem_domainA_iff.mp hq₀).2).2]))
      have hZ0 := grandCanonicalZ_pos hq₀
      have hU_box : ∀ᶠ q in 𝓝 q₀, |q.1 - q₀.1| < δ ∧ |q.2 - q₀.2| < δ :=
        (((continuous_fst.sub continuous_const).abs.continuousAt).eventually
          (Iio_mem_nhds (by simpa using hδ))).and
        (((continuous_snd.sub continuous_const).abs.continuousAt).eventually
          (Iio_mem_nhds (by simpa using hδ)))
      let bound : (I → ℝ) → ℝ := fun y ↦
        (‖f‖ / (grandCanonicalZ q₀.1 q₀.2 / 2) ^ I.card) * ∏ i : I, Real.exp (-δ * |y i|)
      have hbound_int : Integrable bound volume := by
        have h1d : Integrable (fun t : ℝ ↦ Real.exp (-δ * |t|)) volume := by
          simpa using integrable_exp_neg_abs
            (show (0, δ) ∈ domainA by rw [mem_domainA_iff]; simp [hδ])
        have hprod_m : Measurable (fun y : I → ℝ ↦ ∏ i : I, Real.exp (-δ * |y i|)) :=
          Finset.measurable_prod Finset.univ fun i _ ↦
            ((measurable_const (a := -δ)).mul
              (continuous_abs.measurable.comp (measurable_pi_apply i))).exp
        have h1m : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-δ * |t|))) :=
          ENNReal.measurable_ofReal.comp
            (((measurable_const (a := -δ)).mul continuous_abs.measurable).exp)
        refine Integrable.const_mul ⟨hprod_m.aestronglyMeasurable, ?_⟩ _
        have : (fun y : I → ℝ ↦ ‖∏ i : I, Real.exp (-δ * |y i|)‖ₑ) =
              fun y ↦ ∏ i : I, ENNReal.ofReal (Real.exp (-δ * |y i|)) := funext fun y ↦ by
            rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
              ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
        rw [HasFiniteIntegral, this, MeasureTheory.volume_pi,
          TauCeti.lintegral_fintype_prod_eq_prod (fun _ : I ↦ (volume : Measure ℝ)) (fun _ ↦ h1m)]
        exact ENNReal.prod_lt_top fun _ _ ↦
          (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mp h1d.2
      refine continuousAt_of_dominated (bound := bound)
        (Eventually.of_forall fun q ↦
          ((hdens_m q I.card).mul f.continuous.measurable).aestronglyMeasurable)
        ?_ hbound_int (Eventually.of_forall fun _ ↦
          (((Real.continuous_exp.comp ((continuous_fst.neg.mul continuous_const).sub
            (continuous_snd.mul continuous_const))).continuousAt.div
            (hZ_cont.pow I.card) (pow_pos hZ0 I.card).ne').mul continuousAt_const))
      filter_upwards [hZ_cont.eventually (Ioi_mem_nhds (by linarith :
          grandCanonicalZ q₀.1 q₀.2 / 2 < grandCanonicalZ q₀.1 q₀.2)), hU_box] with q hqZ hqbox
      refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le
        (pow_nonneg (by linarith : 0 < grandCanonicalZ q.1 q.2).le _))]
      have hq_gap : δ ≤ q.2 - |q.1| := by
        have := abs_sub_abs_le_abs_sub q.1 q₀.1; have := (abs_lt.mp hqbox.2).1
        dsimp only [δ] at *; linarith [hqbox.1]
      have hexp_le : Real.exp (-q.1 * (∑ i : I, y i) - q.2 * (∑ i : I, |y i|)) ≤
          ∏ i : I, Real.exp (-δ * |y i|) := by
        rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have : -q.1 * y i ≤ |q.1| * |y i| := (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])
        nlinarith [abs_nonneg (y i)]
      exact (mul_le_mul (div_le_div₀ (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hexp_le
        (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hqZ.le _))
        (f.norm_coe_le_norm y) (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp only [bound]; ring)
    · have hZpos := grandCanonicalZ_pos hq
      have hdens_enn : Measurable (fun y : I → ℝ ↦ ENNReal.ofReal
          (Real.exp (-q.1 * (∑ i : I, y i) - q.2 * (∑ i : I, |y i|)) /
            grandCanonicalZ q.1 q.2 ^ Fintype.card I)) :=
        ENNReal.measurable_ofReal.comp (hdens_m q (Fintype.card I))
      rw [← integral_map (continuous_projNat I).measurable.aemeasurable
          f.continuous.aestronglyMeasurable,
        map_projNat_grandCanonicalInf hq, pi_grandCanonicalSingle_eq_withDensity hq,
        integral_withDensity_eq_integral_toReal_smul hdens_enn
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (pow_nonneg hZpos.le _)),
        smul_eq_mul, Fintype.card_coe]
  exact hgc_cont.comp hopt_cont fun _ hp ↦ mem_domainA_betaOpt_muOpt hp

end RepairedFundamentalInequality

/-! ### Section 3: Locally Uniform Convergence of Local Expectations
(`thm:locally uniform convergence expectations`) -/

section LocallyUniformExpectations

private lemma rho_sq_sub_m_sq_pos {m ρ : ℝ} (h : (m, ρ) ∈ domainA) : 0 < ρ ^ 2 - m ^ 2 := by
  have := abs_lt.mp (mem_domainA_iff.mp h).2; nlinarith

private lemma cutRatio_lt_one {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    max (Real.sqrt ((ρ + m) / 2)) (Real.sqrt ((ρ - m) / 2)) /
      (Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) < 1 := by
  have hu := Real.sqrt_pos.mpr (pos_add_div_two_of_mem_domainA h)
  have hv := Real.sqrt_pos.mpr (pos_sub_div_two_of_mem_domainA h)
  rw [div_lt_one (add_pos hu hv)]
  exact max_lt (lt_add_of_pos_right _ hv) (lt_add_of_pos_left _ hu)

private lemma cutRatio_pos {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    0 < max (Real.sqrt ((ρ + m) / 2)) (Real.sqrt ((ρ - m) / 2)) /
      (Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) := by
  have hu := Real.sqrt_pos.mpr (pos_add_div_two_of_mem_domainA h)
  have hv := Real.sqrt_pos.mpr (pos_sub_div_two_of_mem_domainA h)
  exact div_pos (lt_max_of_lt_left hu) (add_pos hu hv)

/-- Uniform convergence over compact `K ⊆ domainA` and all `f : (I → ℝ) →ᵇ ℝ` with `‖f‖ ≤ 1`
(`thm:locally uniform convergence expectations`, `main.tex:402-406`). -/
theorem tendsto_locallyUniform_microProb_expectation (I : Finset ℕ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKA : K ⊆ domainA) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, ∀ f : (I → ℝ) →ᵇ ℝ, ‖f‖ ≤ 1 →
      |∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n p.1 p.2) -
          ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt p.1 p.2) (muOpt p.1 p.2))| < ε := by
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ hp ↦ (Set.notMem_empty _ hp).elim
  let gap : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 - p.1 ^ 2
  have hgap_cont : ContinuousOn gap K :=
    ((continuous_snd.pow 2).sub (continuous_fst.pow 2)).continuousOn
  obtain ⟨p₁, hp₁, hgap_min⟩ := hK.exists_isMinOn hKne hgap_cont
  let δ₀ : ℝ := gap p₁
  have hδ₀_pos : 0 < δ₀ := rho_sq_sub_m_sq_pos (hKA hp₁)
  have hgap_ge : ∀ p ∈ K, δ₀ ≤ p.2 ^ 2 - p.1 ^ 2 := fun p hp ↦ hgap_min hp
  let ratio : ℝ × ℝ → ℝ := fun p ↦
    max (Real.sqrt ((p.2 + p.1) / 2)) (Real.sqrt ((p.2 - p.1) / 2)) /
      (Real.sqrt ((p.2 + p.1) / 2) + Real.sqrt ((p.2 - p.1) / 2))
  have hratio_cont : ContinuousOn ratio K := by
    have hs1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt ((p.2 + p.1) / 2)) K :=
      ((continuous_snd.add continuous_fst).div_const 2).sqrt.continuousOn
    have hs2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt ((p.2 - p.1) / 2)) K :=
      ((continuous_snd.sub continuous_fst).div_const 2).sqrt.continuousOn
    exact (hs1.sup hs2).div (hs1.add hs2) fun p hp ↦
      (add_pos (Real.sqrt_pos.mpr (pos_add_div_two_of_mem_domainA (hKA hp)))
        (Real.sqrt_pos.mpr (pos_sub_div_two_of_mem_domainA (hKA hp)))).ne'
  obtain ⟨p₂, hp₂, hratio_max⟩ := hK.exists_isMaxOn hKne hratio_cont
  let θ : ℝ := ratio p₂
  have hθ_pos : 0 < θ := cutRatio_pos (hKA hp₂)
  have hθ_lt : θ < 1 := cutRatio_lt_one (hKA hp₂)
  have hratio_le : ∀ p ∈ K, ratio p ≤ θ := fun p hp ↦ hratio_max hp
  let optGap : ℝ × ℝ → ℝ := fun p ↦ muOpt p.1 p.2 ^ 2 - betaOpt p.1 p.2 ^ 2
  have hopt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (betaOpt p.1 p.2, muOpt p.1 p.2)) K := by
    have hsq : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 ^ 2 - p.1 ^ 2)) K :=
      ((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt.continuousOn
    refine ContinuousOn.prodMk (by
      simp_rw [betaOpt_apply]
      exact continuous_fst.neg.continuousOn.div (hsq.mul (continuous_snd.continuousOn.add hsq))
        fun p hp ↦ by
          have := Real.sqrt_pos.mpr (rho_sq_sub_m_sq_pos (hKA hp))
          have := pos_snd_of_mem_domainA (hKA hp); positivity)
      (by simp_rw [muOpt_apply]; exact hsq.inv₀ fun p hp ↦
        (Real.sqrt_pos.mpr (rho_sq_sub_m_sq_pos (hKA hp))).ne')
  have hoptGap_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (optGap p / 2)) K := by
    refine ContinuousOn.log ?_ fun p hp ↦ ?_
    · exact (((hopt_cont.snd.pow 2).sub (hopt_cont.fst.pow 2)).div_const 2)
    · have hbm := mem_domainA_betaOpt_muOpt (hKA hp)
      exact div_ne_zero (rho_sq_sub_m_sq_pos hbm).ne' (by norm_num)
  obtain ⟨p₃, hp₃, hopt_max⟩ := hK.exists_isMaxOn hKne hoptGap_cont
  let C₀ : ℝ := max 0 (Real.log (optGap p₃ / 2))
  have hlog_le : ∀ p ∈ K, Real.log (optGap p / 2) ≤ C₀ := fun p hp ↦
    (hopt_max hp).trans (le_max_right _ _)
  let η : ℝ := -(Real.log θ) / 6
  have hη_pos : 0 < η := div_pos (neg_pos.mpr (Real.log_neg hθ_pos hθ_lt)) (by norm_num)
  let N_max : ℕ := I.sup (· + 1)
  have hI_lt_N : ∀ i ∈ I, i < N_max := fun i hi ↦ by
    have hle : i + 1 ≤ I.sup (· + 1) := Finset.le_sup hi
    omega
  have hI_card_le_N : I.card ≤ N_max := by
    have hsub : I ⊆ Finset.range N_max := fun i hi ↦ Finset.mem_range.mpr (hI_lt_N i hi)
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hunif_s := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_microEntropy hK hKA)
  have hs_small : ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, |microEntropy n p.1 p.2 -
    limitEntropy p.1 p.2| < η := by
    filter_upwards [hunif_s η hη_pos] with n hn p hp
    have := hn p hp; rwa [Real.dist_eq, abs_sub_comm] at this
  have hexp_tail : Tendsto (fun n : ℕ ↦ (4 / δ₀) * Real.exp (-((n : ℝ) * η))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ -((n : ℝ) * η)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hη_pos)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 / δ₀)
  have htail_small : ∀ᶠ n : ℕ in atTop,
      (4 / δ₀) * Real.exp (-((n : ℝ) * η)) < min (1 / 2) (ε / 4) :=
    hexp_tail.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
  have hC_zero : Tendsto (fun n : ℕ ↦
      2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
        (C₀ + Real.log 2)) atTop (𝓝 0) := by
    have hsub_atTop : Tendsto (fun n : ℕ ↦ (((n - n / 2) - I.card : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨2 * (b + I.card), fun n hn ↦ by omega⟩
    have hdiv : Tendsto (fun n : ℕ ↦
        (2 * (I.card : ℝ) * (C₀ + Real.log 2)) / (((n - n / 2) - I.card : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsub_atTop
    refine hdiv.congr (fun n ↦ by ring)
  have hC_small : ∀ᶠ n : ℕ in atTop,
      2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
        (C₀ + Real.log 2) < (ε / 2) ^ 2 / 2 :=
    hC_zero.eventually (gt_mem_nhds (by positivity))
  have hs_main : ∀ᶠ n : ℕ in atTop, ∀ p ∈ K,
      |microEntropy n p.1 p.2 - limitEntropy p.1 p.2| <
        (ε / 2) ^ 2 / (12 * ((I.card : ℝ) + 1)) := by
    have hδ1 : 0 < (ε / 2) ^ 2 / (12 * ((I.card : ℝ) + 1)) := by positivity
    filter_upwards [hunif_s _ hδ1] with n hn p hp
    have := hn p hp; rwa [Real.dist_eq, abs_sub_comm] at this
  filter_upwards [eventually_ge_atTop (max 6 (6 * N_max + 6)), hs_small, htail_small, hC_small,
    hs_main] with n hn hsn_η htail hC hsn_main p hp f hf_norm
  have hrc : (n - n / 2) + (n / 2) = n := by omega
  have hc : 2 ≤ n / 2 := by omega
  have hr_ge : n / 2 ≤ n - n / 2 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hI_r : ∀ i ∈ I, i < n - n / 2 := fun i hi ↦ lt_of_lt_of_le (hI_lt_N i hi) (by omega)
  have hI_card_r : I.card < n - n / 2 := by omega
  have hIn : ∀ i ∈ I, i < n := fun i hi ↦ lt_of_lt_of_le (hI_r i hi) (by omega)
  have hden_pos : (0 : ℝ) < (((n - n / 2) - I.card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (n - n / 2) - I.card)
  have hA := hKA hp
  have hβμ := mem_domainA_betaOpt_muOpt hA
  have hsing_le : microCutSingWeight (n - n / 2) (n / 2) p.1 p.2 ≤
      (4 / δ₀) * Real.exp (-((n : ℝ) * η)) := by
    have hraw := microCutSingWeight_le (r := n - n / 2) (c := n / 2) hc hA
    rw [show ((n - n / 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast hrc,
      hrc] at hraw
    have h1 : 4 / (p.2 ^ 2 - p.1 ^ 2) ≤ 4 / δ₀ :=
      div_le_div_of_nonneg_left (by norm_num) hδ₀_pos (hgap_ge p hp)
    have h2 : ratio p ^ (n / 2) ≤ θ ^ (n / 2) :=
      pow_le_pow_left₀ (cutRatio_pos hA).le (hratio_le p hp) _
    have hθ_pow : θ ^ (n / 2) = Real.exp (((n / 2 : ℕ) : ℝ) * Real.log θ) := by
      rw [← Real.rpow_natCast θ (n / 2), Real.rpow_def_of_pos hθ_pos, mul_comm]
    have hexp_le : Real.exp ((n : ℝ) * (limitEntropy p.1 p.2 - microEntropy n p.1 p.2)) *
        θ ^ (n / 2) ≤ Real.exp (-((n : ℝ) * η)) := by
      rw [hθ_pow, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hs1 : limitEntropy p.1 p.2 - microEntropy n p.1 p.2 ≤ η := by
        have hsn1 := hsn_η p hp
        rw [abs_sub_comm] at hsn1
        exact (le_abs_self _).trans hsn1.le
      have hc_ge : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
        have : n ≤ 3 * (n / 2) := by omega
        have : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hlog_neg : Real.log θ < 0 := Real.log_neg hθ_pos hθ_lt
      have hmul_le : ((n / 2 : ℕ) : ℝ) * Real.log θ ≤ ((n : ℝ) / 3) * Real.log θ :=
        mul_le_mul_of_nonpos_right hc_ge hlog_neg.le
      have hadd_le : (n : ℝ) * (limitEntropy p.1 p.2 - microEntropy n p.1 p.2) +
          ((n / 2 : ℕ) : ℝ) * Real.log θ ≤ (n : ℝ) * η + ((n : ℝ) / 3) * Real.log θ :=
        add_le_add (mul_le_mul_of_nonneg_left hs1 hn_pos.le) hmul_le
      have heq : (n : ℝ) * η + ((n : ℝ) / 3) * Real.log θ = -((n : ℝ) * η) := by
        dsimp only [η]; ring
      linarith
    calc microCutSingWeight (n - n / 2) (n / 2) p.1 p.2
        ≤ (4 / (p.2 ^ 2 - p.1 ^ 2)) *
            Real.exp ((n : ℝ) * (limitEntropy p.1 p.2 - microEntropy n p.1 p.2)) *
            ratio p ^ (n / 2) := hraw
      _ ≤ (4 / δ₀) *
            Real.exp ((n : ℝ) * (limitEntropy p.1 p.2 - microEntropy n p.1 p.2)) *
            θ ^ (n / 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) h2
            (pow_nonneg (cutRatio_pos hA).le _) (by positivity)
      _ = (4 / δ₀) *
            (Real.exp ((n : ℝ) * (limitEntropy p.1 p.2 - microEntropy n p.1 p.2)) *
              θ ^ (n / 2)) := by ring
      _ ≤ (4 / δ₀) * Real.exp (-((n : ℝ) * η)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hsing_lt : microCutSingWeight (n - n / 2) (n / 2) p.1 p.2 < min (1 / 2) (ε / 4) :=
    hsing_le.trans_lt htail
  have hsing_lt1 : microCutSingWeight (n - n / 2) (n / 2) p.1 p.2 < 1 :=
    hsing_lt.trans_le ((min_le_left _ _).trans (by norm_num))
  have h1ε_ge : (1 / 2 : ℝ) ≤ 1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2 := by
    linarith [hsing_lt.trans_le (min_le_left _ _)]
  have hfund := fundamental_inequality_repaired hrc hc hI_r hI_card_r hA hβμ hsing_lt1
    f.continuous.measurable (fun x ↦ by
      simpa [Real.norm_eq_abs] using (f.norm_coe_le_norm x).trans hf_norm)
  rw [integral_map (continuous_projNat I).measurable.aemeasurable
    f.continuous.aestronglyMeasurable] at hfund
  have heq_proj : (fun ϕ : Fin n → ℝ ↦ f (projNat I (spinZeroPad n ϕ))) =
      fun ϕ ↦ f (projFin n I hIn ϕ) := funext fun ϕ ↦ by
    rw [projNat_comp_spinZeroPad hIn ϕ]
  rw [heq_proj]
  refine hfund.trans_lt ?_
  have hlog1ε : -Real.log (1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2) ≤ Real.log 2 := by
    rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.mpr (by linarith)) ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hopt_eq : betaOpt p.1 p.2 * p.1 + muOpt p.1 p.2 * p.2 +
      grandCanonicalFreeEnergyPair (betaOpt p.1 p.2) (muOpt p.1 p.2) -
      microEntropy n p.1 p.2 = limitEntropy p.1 p.2 - microEntropy n p.1 p.2 := by
    rw [optimal_freeEnergy_eq_limitEntropy hA]
  have hterm1 : (1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2) *
      Real.sqrt (2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
        max 0 (Real.log ((muOpt p.1 p.2 ^ 2 - betaOpt p.1 p.2 ^ 2) / 2) -
          Real.log (1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2) +
          (n : ℝ) * (betaOpt p.1 p.2 * p.1 + muOpt p.1 p.2 * p.2 +
            grandCanonicalFreeEnergyPair (betaOpt p.1 p.2) (muOpt p.1 p.2) -
            microEntropy n p.1 p.2))) < ε / 2 := by
    have h1 : 1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2 ≤ 1 := by
      linarith [microCutSingWeight_nonneg (n - n / 2) (n / 2) p.1 p.2]
    have hmax_le : max 0 (Real.log ((muOpt p.1 p.2 ^ 2 - betaOpt p.1 p.2 ^ 2) / 2) -
          Real.log (1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2) +
          (n : ℝ) * (limitEntropy p.1 p.2 - microEntropy n p.1 p.2)) ≤
        (C₀ + Real.log 2) + (n : ℝ) * |microEntropy n p.1 p.2 - limitEntropy p.1 p.2| := by
      refine max_le (add_nonneg (add_nonneg (le_max_left _ _) (Real.log_nonneg (by norm_num)))
        (mul_nonneg hn_pos.le (abs_nonneg _))) ?_
      have hl1 := hlog_le p hp
      have hl2 : limitEntropy p.1 p.2 - microEntropy n p.1 p.2 ≤
          |microEntropy n p.1 p.2 - limitEntropy p.1 p.2| := by
        rw [abs_sub_comm]; exact le_abs_self _
      nlinarith
    have hden_ge : (n : ℝ) ≤ 3 * (((n - n / 2) - I.card : ℕ) : ℝ) := by
      have : n ≤ 3 * ((n - n / 2) - I.card) := by omega
      exact_mod_cast this
    have hmul_s : 2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
        ((n : ℝ) * |microEntropy n p.1 p.2 - limitEntropy p.1 p.2|) < (ε / 2) ^ 2 / 2 := by
      have hn_div : (n : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) ≤ 3 :=
        (div_le_iff₀ hden_pos).mpr hden_ge
      have hcalc : 2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
          ((n : ℝ) * |microEntropy n p.1 p.2 - limitEntropy p.1 p.2|) =
          (2 * (I.card : ℝ) * ((n : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ))) *
            |microEntropy n p.1 p.2 - limitEntropy p.1 p.2| := by ring
      rw [hcalc]
      have hleft : 2 * (I.card : ℝ) * ((n : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ)) ≤
          6 * ((I.card : ℝ) + 1) := by
        have hI_le : (I.card : ℝ) ≤ (I.card : ℝ) + 1 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) I.card]
      calc (2 * (I.card : ℝ) * ((n : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ))) *
            |microEntropy n p.1 p.2 - limitEntropy p.1 p.2|
          ≤ (6 * ((I.card : ℝ) + 1)) * |microEntropy n p.1 p.2 - limitEntropy p.1 p.2| :=
            mul_le_mul_of_nonneg_right hleft (abs_nonneg _)
        _ < (6 * ((I.card : ℝ) + 1)) * ((ε / 2) ^ 2 / (12 * ((I.card : ℝ) + 1))) :=
            mul_lt_mul_of_pos_left (hsn_main p hp) (by positivity)
        _ = (ε / 2) ^ 2 / 2 := by
            field_simp [(by positivity : (I.card : ℝ) + 1 ≠ 0)]; ring
    have hinside : 2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
        max 0 (Real.log ((muOpt p.1 p.2 ^ 2 - betaOpt p.1 p.2 ^ 2) / 2) -
          Real.log (1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2) +
          (n : ℝ) * (betaOpt p.1 p.2 * p.1 + muOpt p.1 p.2 * p.2 +
            grandCanonicalFreeEnergyPair (betaOpt p.1 p.2) (muOpt p.1 p.2) -
            microEntropy n p.1 p.2)) < (ε / 2) ^ 2 := by
      rw [hopt_eq]
      calc 2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
            max 0 (Real.log ((muOpt p.1 p.2 ^ 2 - betaOpt p.1 p.2 ^ 2) / 2) -
              Real.log (1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2) +
              (n : ℝ) * (limitEntropy p.1 p.2 - microEntropy n p.1 p.2))
          ≤ 2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
              ((C₀ + Real.log 2) + (n : ℝ) * |microEntropy n p.1 p.2 - limitEntropy p.1 p.2|) :=
            mul_le_mul_of_nonneg_left hmax_le (by positivity)
        _ = 2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) * (C₀ + Real.log 2) +
              2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
                ((n : ℝ) * |microEntropy n p.1 p.2 - limitEntropy p.1 p.2|) := by ring
        _ < (ε / 2) ^ 2 / 2 + (ε / 2) ^ 2 / 2 := add_lt_add hC hmul_s
        _ = (ε / 2) ^ 2 := add_halves _
    calc (1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2) *
          Real.sqrt (2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
            max 0 (Real.log ((muOpt p.1 p.2 ^ 2 - betaOpt p.1 p.2 ^ 2) / 2) -
              Real.log (1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2) +
              (n : ℝ) * (betaOpt p.1 p.2 * p.1 + muOpt p.1 p.2 * p.2 +
                grandCanonicalFreeEnergyPair (betaOpt p.1 p.2) (muOpt p.1 p.2) -
                microEntropy n p.1 p.2)))
        ≤ 1 * Real.sqrt (2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
            max 0 (Real.log ((muOpt p.1 p.2 ^ 2 - betaOpt p.1 p.2 ^ 2) / 2) -
              Real.log (1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2) +
              (n : ℝ) * (betaOpt p.1 p.2 * p.1 + muOpt p.1 p.2 * p.2 +
                grandCanonicalFreeEnergyPair (betaOpt p.1 p.2) (muOpt p.1 p.2) -
                microEntropy n p.1 p.2))) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * (I.card : ℝ) / (((n - n / 2) - I.card : ℕ) : ℝ) *
            max 0 (Real.log ((muOpt p.1 p.2 ^ 2 - betaOpt p.1 p.2 ^ 2) / 2) -
              Real.log (1 - microCutSingWeight (n - n / 2) (n / 2) p.1 p.2) +
              (n : ℝ) * (betaOpt p.1 p.2 * p.1 + muOpt p.1 p.2 * p.2 +
                grandCanonicalFreeEnergyPair (betaOpt p.1 p.2) (muOpt p.1 p.2) -
                microEntropy n p.1 p.2))) := one_mul _
      _ < Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hinside
      _ = ε / 2 := Real.sqrt_sq (by positivity)
  have hterm2 : 2 * microCutSingWeight (n - n / 2) (n / 2) p.1 p.2 < ε / 2 := by
    linarith [hsing_lt.trans_le (min_le_right _ _)]
  linarith

/-- Supremum-norm convergence over compact `K ⊆ domainA` and `‖f‖ ≤ 1`
(`thm:locally uniform convergence expectations`, `main.tex:402-406`). -/
theorem tendsto_sup_abs_microProb_sub_grandCanonicalInf (I : Finset ℕ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKA : K ⊆ domainA) :
    Tendsto (fun n : ℕ ↦
      sSup ((fun p : ℝ × ℝ ↦
        sSup ((fun f : (I → ℝ) →ᵇ ℝ ↦
          |∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n p.1 p.2) -
            ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt p.1 p.2) (muOpt p.1 p.2))|) ''
          {f : (I → ℝ) →ᵇ ℝ | ‖f‖ ≤ 1})) '' K))
      atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tendsto_locallyUniform_microProb_expectation I hK hKA (ε / 2) (half_pos hε)]
      with n hn
    have hbd_inner : ∀ p ∈ K, ∀ r ∈ (fun f : (I → ℝ) →ᵇ ℝ ↦
        |∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n p.1 p.2) -
          ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt p.1 p.2) (muOpt p.1 p.2))|) ''
        {f : (I → ℝ) →ᵇ ℝ | ‖f‖ ≤ 1}, r ≤ ε / 2 := by
      rintro p hp _ ⟨f, hf, rfl⟩
      exact (hn p hp f hf).le
    have hne_inner : ∀ p : ℝ × ℝ, ((fun f : (I → ℝ) →ᵇ ℝ ↦
        |∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n p.1 p.2) -
          ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt p.1 p.2) (muOpt p.1 p.2))|) ''
        {f : (I → ℝ) →ᵇ ℝ | ‖f‖ ≤ 1}).Nonempty := fun p ↦
      ⟨_, ⟨0, by simp, rfl⟩⟩
    have hbd_outer : ∀ r ∈ (fun p : ℝ × ℝ ↦
        sSup ((fun f : (I → ℝ) →ᵇ ℝ ↦
          |∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n p.1 p.2) -
            ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt p.1 p.2) (muOpt p.1 p.2))|) ''
          {f : (I → ℝ) →ᵇ ℝ | ‖f‖ ≤ 1})) '' K, r ≤ ε / 2 := by
      rintro _ ⟨p, hp, rfl⟩
      exact csSup_le (hne_inner p) (hbd_inner p hp)
    have hnn_outer : 0 ≤ sSup ((fun p : ℝ × ℝ ↦
        sSup ((fun f : (I → ℝ) →ᵇ ℝ ↦
          |∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n p.1 p.2) -
            ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt p.1 p.2) (muOpt p.1 p.2))|) ''
          {f : (I → ℝ) →ᵇ ℝ | ‖f‖ ≤ 1})) '' K) := by
      obtain ⟨p₀, hp₀⟩ := hKne
      have hinner_nn : 0 ≤ sSup ((fun f : (I → ℝ) →ᵇ ℝ ↦
          |∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n p₀.1 p₀.2) -
            ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt p₀.1 p₀.2)
              (muOpt p₀.1 p₀.2))|) '' {f : (I → ℝ) →ᵇ ℝ | ‖f‖ ≤ 1}) :=
        (abs_nonneg _).trans (le_csSup ⟨ε / 2, hbd_inner p₀ hp₀⟩ ⟨0, by simp, rfl⟩)
      exact hinner_nn.trans (le_csSup ⟨ε / 2, hbd_outer⟩ ⟨p₀, hp₀, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_outer]
    exact (csSup_le (hKne.image _) hbd_outer).trans_lt (by linarith)

/-- Compact-uniform convergence of `m ↦ ∫ f(π_I(ϕ)) dν_n(m, 1)` to
`m ↦ ∫ f(π_I(x)) dη(β(m, 1), μ(m, 1))` on any compact `K ⊆ (-1, 1)`
(`thm:locally uniform convergence expectations` specialized to `ρ = 1`). -/
theorem tendstoUniformlyOn_microProb_local_integral (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Ioo (-1 : ℝ) 1) :
    TendstoUniformlyOn
      (fun n (m : ℝ) ↦ ∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n m 1))
      (fun m ↦ ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt m 1) (muOpt m 1)))
      atTop K := by
  let K' : Set (ℝ × ℝ) := (fun m ↦ (m, (1 : ℝ))) '' K
  have hK' : IsCompact K' := hK.image (continuous_id.prodMk continuous_const)
  have hK'A : K' ⊆ domainA := Set.image_subset_iff.mpr fun m hm ↦
    mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr (hK_sub hm)⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hf0 : ‖f‖ = 0
  · filter_upwards with n m _
    have hf_eq : f = 0 := norm_eq_zero.mp hf0
    simpa [hf_eq] using hε
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    let g : (I → ℝ) →ᵇ ℝ := (‖f‖⁻¹ : ℝ) • f
    have hg_norm : ‖g‖ ≤ 1 := by
      dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf_pos), inv_mul_cancel₀ hf0]
    filter_upwards [tendsto_locallyUniform_microProb_expectation I hK' hK'A
      (ε / ‖f‖) (div_pos hε hf_pos)] with n hn m hm
    have hbd := hn (m, 1) (mem_image_of_mem _ hm) g hg_norm
    have h1 : ∫ ϕ, g (projNat I (spinZeroPad n ϕ)) ∂(microProb n m 1) =
        ‖f‖⁻¹ * ∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n m 1) := by
      simp [g, integral_const_mul]
    have h2 : ∫ x, g (projNat I x) ∂(grandCanonicalInf (betaOpt m 1) (muOpt m 1)) =
        ‖f‖⁻¹ * ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt m 1) (muOpt m 1)) := by
      simp [g, integral_const_mul]
    rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hf_pos)] at hbd
    rw [Real.dist_eq, abs_sub_comm]
    calc |∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n m 1) -
            ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt m 1) (muOpt m 1))|
        = ‖f‖ * (‖f‖⁻¹ * |∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n m 1) -
            ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt m 1) (muOpt m 1))|) := by
          field_simp [hf0]
      _ < ‖f‖ * (ε / ‖f‖) := mul_lt_mul_of_pos_left hbd hf_pos
      _ = ε := by field_simp [hf0]

end LocallyUniformExpectations

end Papers.arxiv_2310_02899
