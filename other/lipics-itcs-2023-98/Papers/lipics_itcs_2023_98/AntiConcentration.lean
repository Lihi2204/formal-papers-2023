module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.lipics_itcs_2023_98.Algorithm1

import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Anti-Concentration (Lemma 10) and High-Probability Certification (Lemma 9)

Formalizes the probabilistic core of Section 3 of `lipics-itcs-2023-98`:

* `HasBoundedDensity μ`: probability distributions on `ℝ` dominated by Lebesgue measure
  (equivalently, density bounded by `1`), satisfied by both `gaussianReal 0 1` and
  `uniformUnit = volume.restrict (Set.Icc 0 1)`.
* **Lemma 10 (`lemma10_row_anticoncentration`)** and its event-intersection form
  (`prob_abs_dot_trunc_inter_bound_le`): for i.i.d. entries with density `≤ 1` and `1 ≤ ‖y‖_∞ ≤ β`,
  `ℙ(|⟨Ā, y⟩| ≤ θ) ≤ 2θ + 2Mnβ / 2^b + n Q_D(M)`.
* **Lemma 9 (`lemma9_quantitative`, `lemma9_whp`)**: explicit non-asymptotic and asymptotic
  bounds proving `ℙ(∃ z ∈ ℤ^n \ {0}, z ∈ (2α√n) S_δ) → 0` (and hence `ALG(Ā) ≥ δ` w.h.p.) under
  the paper's exact conditions (1)–(3), combining global-truncation and per-row union bounds across
  the regimes `2m ≤ n` and `n < 2m`.
* Concrete Gaussian tail bound `Q_{N(0,1)}(t) ≤ 2 exp(-t^2 / 2)` and exact pushforward of
  `truncFixed b` on `Unif([0, 1])^n` to the uniform distribution on `{0, ..., 2^b - 1}^n`.
-/

public section

namespace Papers.lipics_itcs_2023_98

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

/-! ### Distributions with Density Bounded by 1 and Tail Function -/

/-- A probability measure `μ` on `ℝ` has *density bounded by 1* if `μ ≤ volume`. -/
structure HasBoundedDensity (μ : Measure ℝ) : Prop where
  /-- `μ` is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Every set has `μ`-measure at most its Lebesgue measure. -/
  le_volume : μ ≤ volume

/-- Any probability measure `μ = volume.withDensity f` with `f ≤ 1` satisfies
`HasBoundedDensity μ`. -/
theorem hasBoundedDensity_of_withDensity {μ : Measure ℝ} [hprob : IsProbabilityMeasure μ]
    {f : ℝ → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (hμ : μ = volume.withDensity f) :
    HasBoundedDensity μ where
  isProb := hprob
  le_volume := Measure.le_iff.2 fun s hs ↦ by
    rw [hμ, withDensity_apply f hs]
    calc ∫⁻ x in s, f x ∂volume
        ≤ ∫⁻ _x in s, (1 : ℝ≥0∞) ∂volume := lintegral_mono hf
      _ = volume s := by simp

/-- The two-sided tail function `Q_D(t) = ℙ_{z ∼ D}(|z| > t)` (Lemma 9). -/
noncomputable def tailFunc (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.real {z : ℝ | t < |z|}

/-- `tailFunc μ t` is always nonnegative. -/
theorem tailFunc_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ tailFunc μ t :=
  measureReal_nonneg

/-- For a bounded-density distribution `μ` and `M ≥ 0`, `1 - tailFunc μ M ≤ 2 * M`. -/
theorem one_sub_tailFunc_le {μ : Measure ℝ} (hμ : HasBoundedDensity μ) {M : ℝ} (hM : 0 ≤ M) :
    1 - tailFunc μ M ≤ 2 * M := by
  have := hμ.isProb
  have hmeas : MeasurableSet {z : ℝ | |z| ≤ M} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hcompl : {z : ℝ | M < |z|} = {z : ℝ | |z| ≤ M}ᶜ := by
    ext z; simp [not_le]
  have h1 : 1 - tailFunc μ M = μ.real {z : ℝ | |z| ≤ M} := by
    rw [tailFunc, hcompl, probReal_compl_eq_one_sub hmeas]
    ring
  rw [h1]
  have hset : {z : ℝ | |z| ≤ M} = Set.Icc (-M) M := by
    ext z; simp [abs_le]
  rw [hset]
  have hle : μ (Set.Icc (-M) M) ≤ ENNReal.ofReal (2 * M) := by
    calc μ (Set.Icc (-M) M) ≤ volume (Set.Icc (-M) M) := hμ.le_volume (Set.Icc (-M) M)
      _ = ENNReal.ofReal (M - -M) := Real.volume_Icc
      _ = ENNReal.ofReal (2 * M) := by ring_nf
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) hle

/-- Product measure of `n` i.i.d. copies of `μ` on `Fin n → ℝ`. -/
noncomputable def rowMeasure (n : ℕ) (μ : Measure ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ μ

/-- Product measure of `m × n` i.i.d. copies of `μ` on `Fin m → Fin n → ℝ`. -/
noncomputable def matrixMeasure (m n : ℕ) (μ : Measure ℝ) :
    Measure (Fin m → Fin n → ℝ) :=
  Measure.pi fun _ : Fin m ↦ rowMeasure n μ

/-- Explicit product-measure representation of `matrixMeasure`. -/
theorem matrixMeasure_eq_pi (m n : ℕ) (μ : Measure ℝ) :
    matrixMeasure m n μ = Measure.pi fun _ : Fin m ↦ rowMeasure n μ := by
  rfl

instance instIsProbabilityMeasureRowMeasure (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rowMeasure n μ) := by
  unfold rowMeasure
  infer_instance

instance instIsProbabilityMeasureMatrixMeasure (m n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (matrixMeasure m n μ) := by
  unfold matrixMeasure
  infer_instance

/-! ### Lemma 10: Row Anti-Concentration -/

/-- Core Fubini anti-concentration step: if `v ∼ μ^n` has density `≤ 1` and some coordinate of
`y` satisfies `|y i₀| ≥ 1`, then `ℙ(|⟨v, y⟩| ≤ θ) ≤ 2 θ`. -/
theorem prob_abs_dot_le_of_boundedDensity {n : ℕ} {μ : Measure ℝ}
    (hμ : HasBoundedDensity μ) (y : Fin n → ℝ) {i₀ : Fin n} (hy₀ : 1 ≤ |y i₀|)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (rowMeasure n μ).real {v : Fin n → ℝ | |dotProduct v y| ≤ θ} ≤ 2 * θ := by
  have := hμ.isProb
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ k =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i₀
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) i₀
    let ν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
    have hdot_eq : ∀ p : ℝ × (Fin k → ℝ),
        dotProduct (e.symm p) y =
          p.1 * y i₀ + ∑ j : Fin k, p.2 j * y (i₀.succAbove j) := by
      intro p
      simp only [dotProduct]
      rw [Fin.sum_univ_succAbove _ i₀]
      congr 1
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    let S : Set (ℝ × (Fin k → ℝ)) :=
      {p | |p.1 * y i₀ + ∑ j : Fin k, p.2 j * y (i₀.succAbove j)| ≤ θ}
    have hS_meas : MeasurableSet S := by
      refine measurableSet_le ?_ measurable_const
      refine continuous_abs.measurable.comp ?_
      refine (measurable_fst.mul measurable_const).add ?_
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp measurable_snd).mul measurable_const
    have hpre : e ⁻¹' S = {v : Fin (k + 1) → ℝ | |dotProduct v y| ≤ θ} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
      have hv : e.symm (e v) = v := e.symm_apply_apply v
      rw [← hdot_eq (e v), hv]
    have hmeas_eq : rowMeasure (k + 1) μ {v : Fin (k + 1) → ℝ | |dotProduct v y| ≤ θ} =
        (μ.prod ν) S := by
      rw [← hpre, ← hmp.measure_preimage hS_meas.nullMeasurableSet]
      rfl
    have hy0_ne : y i₀ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hy₀; linarith
    have hy0_pos : 0 < |y i₀| := lt_of_lt_of_le zero_lt_one hy₀
    have hslice : ∀ w : Fin k → ℝ,
        μ ((fun t : ℝ ↦ (t, w)) ⁻¹' S) ≤ ENNReal.ofReal (2 * θ) := by
      intro w
      let s := ∑ j : Fin k, w j * y (i₀.succAbove j)
      let c := -s / y i₀
      let r := θ / |y i₀|
      have hsub : (fun t : ℝ ↦ (t, w)) ⁻¹' S = Set.Icc (c - r) (c + r) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_Icc]
        have hrew : t * y i₀ + s = y i₀ * (t - c) := by
          dsimp only [c]; field_simp [hy0_ne]; ring
        rw [hrew, abs_mul, ← le_div_iff₀' hy0_pos, abs_le]
        constructor <;> intro h <;> constructor <;> linarith
      rw [hsub]
      calc μ (Set.Icc (c - r) (c + r))
          ≤ volume (Set.Icc (c - r) (c + r)) := hμ.le_volume (Set.Icc (c - r) (c + r))
        _ = ENNReal.ofReal ((c + r) - (c - r)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * r) := by ring_nf
        _ ≤ ENNReal.ofReal (2 * θ) := by
            apply ENNReal.ofReal_le_ofReal
            have hr : r ≤ θ := div_le_self hθ hy₀
            linarith
    have hbound : (μ.prod ν) S ≤ ENNReal.ofReal (2 * θ) := by
      rw [Measure.prod_apply_symm hS_meas]
      calc ∫⁻ w, μ ((fun t ↦ (t, w)) ⁻¹' S) ∂ν
          ≤ ∫⁻ _w, ENNReal.ofReal (2 * θ) ∂ν := lintegral_mono hslice
        _ = ENNReal.ofReal (2 * θ) := by simp
    rw [Measure.real, hmeas_eq]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hbound

/-- Event-intersection form of **Lemma 10**: bounding the bad inner-product event intersected with
`E = {∀ j, |A_j| ≤ M}` avoids paying `n Q_D(M)` inside the union bound over `U`. -/
theorem prob_abs_dot_trunc_inter_bound_le {n b : ℕ} {μ : Measure ℝ}
    (hμ : HasBoundedDensity μ) {M : ℝ} (hM : 0 ≤ M) {trunc : ℝ → ℝ}
    (htrunc : IsBitTruncation b M trunc) (y : Fin n → ℝ) {β θ : ℝ}
    (hy1 : 1 ≤ ‖y‖) (hyβ : ‖y‖ ≤ β) (hθ : 0 ≤ θ) :
    (rowMeasure n μ).real
      ({v : Fin n → ℝ | |dotProduct (fun j ↦ trunc (v j)) y| ≤ θ} ∩
        {v : Fin n → ℝ | ∀ j : Fin n, |v j| ≤ M}) ≤
      2 * θ + 2 * M * n * β / (2 : ℝ) ^ b := by
  have := hμ.isProb
  have hβ : 0 ≤ β := (norm_nonneg y).trans hyβ
  have hi0 : ∃ i₀ : Fin n, 1 ≤ |y i₀| := by
    by_contra h
    push Not at h
    have hlt : ‖y‖ < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      intro i
      simpa [Real.norm_eq_abs] using h i
    linarith
  obtain ⟨i₀, hi₀⟩ := hi0
  let θ' : ℝ := θ + M * n * β / (2 : ℝ) ^ b
  have hθ' : 0 ≤ θ' := by positivity
  have hsub :
      ({v : Fin n → ℝ | |dotProduct (fun j ↦ trunc (v j)) y| ≤ θ} ∩
        {v : Fin n → ℝ | ∀ j : Fin n, |v j| ≤ M}) ⊆
        {v : Fin n → ℝ | |dotProduct v y| ≤ θ'} := by
    rintro v ⟨hdot, hbd⟩
    change |dotProduct (fun j ↦ trunc (v j)) y| ≤ θ at hdot
    change ∀ j : Fin n, |v j| ≤ M at hbd
    change |dotProduct v y| ≤ θ'
    have hdiff : |dotProduct v y - dotProduct (fun j ↦ trunc (v j)) y| ≤
        M * n * β / (2 : ℝ) ^ b := by
      have hsum : dotProduct v y - dotProduct (fun j ↦ trunc (v j)) y =
          ∑ j : Fin n, (v j - trunc (v j)) * y j := by
        simp [dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      rw [hsum]
      calc |∑ j : Fin n, (v j - trunc (v j)) * y j|
          ≤ ∑ j : Fin n, |(v j - trunc (v j)) * y j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, (M / (2 : ℝ) ^ b) * β := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have herr : |v j - trunc (v j)| ≤ M / (2 : ℝ) ^ b := htrunc.approx (v j) (hbd j)
            have hyj : |y j| ≤ β := (norm_le_pi_norm y j).trans hyβ
            exact mul_le_mul herr hyj (abs_nonneg _) (by positivity)
        _ = M * n * β / (2 : ℝ) ^ b := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have htri : |dotProduct v y| ≤ |dotProduct (fun j ↦ trunc (v j)) y| +
        |dotProduct v y - dotProduct (fun j ↦ trunc (v j)) y| := by
      have := abs_add_le (dotProduct (fun j ↦ trunc (v j)) y)
        (dotProduct v y - dotProduct (fun j ↦ trunc (v j)) y)
      simpa only [add_sub_cancel] using this
    dsimp only [θ']
    linarith
  have hmono : (rowMeasure n μ).real
      ({v : Fin n → ℝ | |dotProduct (fun j ↦ trunc (v j)) y| ≤ θ} ∩
        {v : Fin n → ℝ | ∀ j : Fin n, |v j| ≤ M}) ≤
      (rowMeasure n μ).real {v : Fin n → ℝ | |dotProduct v y| ≤ θ'} :=
    measureReal_mono hsub
  have hbound := prob_abs_dot_le_of_boundedDensity hμ y hi₀ hθ'
  have heq : 2 * θ' = 2 * θ + 2 * M * n * β / (2 : ℝ) ^ b := by
    dsimp only [θ']; ring
  linarith

/-- Marginal tail union bound for a single row: `ℙ(∃ j, |v_j| > M) ≤ n Q_D(M)`. -/
theorem prob_row_exceeds_bound_le {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (M : ℝ) :
    (rowMeasure n μ).real {v : Fin n → ℝ | ∃ j : Fin n, M < |v j|} ≤
      (n : ℝ) * tailFunc μ M := by
  have hunion : {v : Fin n → ℝ | ∃ j : Fin n, M < |v j|} =
      ⋃ j : Fin n, {v : Fin n → ℝ | M < |v j|} := by
    ext v; simp
  rw [hunion]
  calc (rowMeasure n μ).real (⋃ j : Fin n, {v : Fin n → ℝ | M < |v j|})
      ≤ ∑ j : Fin n, (rowMeasure n μ).real {v : Fin n → ℝ | M < |v j|} :=
        measureReal_iUnion_fintype_le _
    _ = ∑ _j : Fin n, tailFunc μ M := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) j
        have hmeas : MeasurableSet {z : ℝ | M < |z|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        have hpre : Function.eval j ⁻¹' {z : ℝ | M < |z|} = {v : Fin n → ℝ | M < |v j|} := rfl
        rw [tailFunc, Measure.real, Measure.real, ← hpre, rowMeasure,
          hmp.measure_preimage hmeas.nullMeasurableSet]
    _ = (n : ℝ) * tailFunc μ M := by simp

/-- **Lemma 10** (`paper.md:168–172`): for a random vector `A ∈ ℝ^n` with i.i.d. entries from a
distribution with density `≤ 1`, its `b`-bit truncation `Ā`, any `y` with `1 ≤ ‖y‖_∞ ≤ β`, and
`θ ≥ 0`, `M ≥ 0`:
`ℙ(|⟨Ā, y⟩| ≤ θ) ≤ 2θ + 2Mnβ / 2^b + n Q_D(M)`. -/
theorem lemma10_row_anticoncentration {n b : ℕ} {μ : Measure ℝ}
    (hμ : HasBoundedDensity μ) {M : ℝ} (hM : 0 ≤ M) {trunc : ℝ → ℝ}
    (htrunc : IsBitTruncation b M trunc) (y : Fin n → ℝ) {β θ : ℝ}
    (hy1 : 1 ≤ ‖y‖) (hyβ : ‖y‖ ≤ β) (hθ : 0 ≤ θ) :
    (rowMeasure n μ).real {v : Fin n → ℝ | |dotProduct (fun j ↦ trunc (v j)) y| ≤ θ} ≤
      2 * θ + 2 * M * n * β / (2 : ℝ) ^ b + (n : ℝ) * tailFunc μ M := by
  have := hμ.isProb
  let S := {v : Fin n → ℝ | |dotProduct (fun j ↦ trunc (v j)) y| ≤ θ}
  let E := {v : Fin n → ℝ | ∀ j : Fin n, |v j| ≤ M}
  let Ec := {v : Fin n → ℝ | ∃ j : Fin n, M < |v j|}
  have hsub : S ⊆ (S ∩ E) ∪ Ec := by
    intro v hv
    by_cases hE : v ∈ E
    · exact Or.inl ⟨hv, hE⟩
    · refine Or.inr ?_
      change ∃ j : Fin n, M < |v j|
      have hnot : ¬ ∀ j : Fin n, |v j| ≤ M := hE
      push Not at hnot
      exact hnot
  calc (rowMeasure n μ).real S
      ≤ (rowMeasure n μ).real ((S ∩ E) ∪ Ec) := measureReal_mono hsub
    _ ≤ (rowMeasure n μ).real (S ∩ E) + (rowMeasure n μ).real Ec := measureReal_union_le _ _
    _ ≤ (2 * θ + 2 * M * n * β / (2 : ℝ) ^ b) + (n : ℝ) * tailFunc μ M :=
        add_le_add (prob_abs_dot_trunc_inter_bound_le hμ hM htrunc y hy1 hyβ hθ)
          (prob_row_exceeds_bound_le M)

/-! ### Counting Integer Vectors in `[-R, R]^n \ {0}` and Lemma 9 -/

/-- The finite set `U(n, R) = (ℤ^n ∩ [-R, R]^n) \ {0}` used in the proof of Lemma 9
(`paper.md:174`). -/
noncomputable def shortIntBox (n : ℕ) (R : ℝ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)).erase 0

/-- Every nonzero `z : Fin n → ℤ` with `∀ j, |(z j : ℝ)| ≤ R` belongs to `shortIntBox n R`. -/
theorem mem_shortIntBox_of_abs_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {z : Fin n → ℤ}
    (hz0 : z ≠ 0) (hz : ∀ j : Fin n, |(z j : ℝ)| ≤ R) :
    z ∈ shortIntBox n R := by
  rw [shortIntBox, Finset.mem_erase, Fintype.mem_piFinset]
  refine ⟨hz0, fun j ↦ ?_⟩
  rw [Finset.mem_Icc]
  have hna : (z j).natAbs ≤ ⌊R⌋₊ := by
    rw [Nat.le_floor_iff hR]
    have : ((z j).natAbs : ℝ) = |(z j : ℝ)| := by simp [Int.cast_abs]
    rw [this]
    exact hz j
  have h1 : -((z j).natAbs : ℤ) ≤ z j := by
    have := neg_abs_le (z j); rwa [← Int.natCast_natAbs] at this
  have h2 : z j ≤ ((z j).natAbs : ℤ) := by
    have := le_abs_self (z j); rwa [← Int.natCast_natAbs] at this
  omega

/-- Cardinality bound `|U(n, R)| ≤ (2R + 1)^n` for `R ≥ 0`. -/
theorem card_shortIntBox_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    ((shortIntBox n R).card : ℝ) ≤ (2 * R + 1) ^ n := by
  have hsub : (shortIntBox n R).card ≤
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)).card :=
    Finset.card_erase_le
  have hcard :
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)).card =
        (2 * ⌊R⌋₊ + 1) ^ n := by
    rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Int.card_Icc]
    omega
  have hcast : ((shortIntBox n R).card : ℝ) ≤ ((2 * ⌊R⌋₊ + 1 : ℕ) : ℝ) ^ n := by
    exact_mod_cast (hsub.trans_eq hcard)
  refine hcast.trans (pow_le_pow_left₀ (by positivity) ?_ n)
  have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  push_cast
  linarith

/-- The bad matrix event in Lemma 9 (`paper.md:178`): there exists a nonzero integer vector
`z ∈ ℤ^n \ {0}` in `(2α√n) S_δ` for the truncated matrix `truncMatrix trunc A`. -/
def badLatticeEvent (m n : ℕ) (trunc : ℝ → ℝ) (α δ : ℝ) :
    Set (Fin m → Fin n → ℝ) :=
  {A | ∃ z : Fin n → ℤ, z ≠ 0 ∧ (∀ j : Fin n, |(z j : ℝ)| ≤ 2 * α * Real.sqrt n) ∧
    ∀ i : Fin m, |dotProduct (fun j ↦ trunc (A i j)) (fun j ↦ (z j : ℝ))| ≤
      2 * α * Real.sqrt n * δ}

/-- Complement of `badLatticeEvent` implies the geometric no-short-vector hypothesis of
`certifyAlg1_eq_delta_of_no_short_int`. -/
theorem no_short_int_of_not_mem_badLatticeEvent {m n : ℕ} {trunc : ℝ → ℝ} {α δ : ℝ}
    {A : Fin m → Fin n → ℝ} (hA : A ∉ badLatticeEvent m n trunc α δ) :
    ∀ z : Fin n → ℤ, z ≠ 0 →
      (∃ i : Fin m, 2 * α * Real.sqrt n * δ <
          |dotProduct (truncMatrix trunc (Matrix.of A) i) (fun j ↦ (z j : ℝ))|) ∨
        (∃ j : Fin n, 2 * α * Real.sqrt n < |(z j : ℝ)|) := by
  intro z hz0
  by_contra h
  push Not at h
  refine hA ⟨z, hz0, h.2, fun i ↦ ?_⟩
  have hi := h.1 i
  have hrow : truncMatrix trunc (Matrix.of A) i = fun j ↦ trunc (A i j) := by
    ext j; simp
  rwa [hrow] at hi

/-- Helper: product probability over `m` independent rows of a row event `S`. -/
private theorem matrixMeasure_forall_rows {m n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {S : Set (Fin n → ℝ)} :
    (matrixMeasure m n μ).real {A : Fin m → Fin n → ℝ | ∀ i : Fin m, A i ∈ S} =
      ((rowMeasure n μ).real S) ^ m := by
  have hset : {A : Fin m → Fin n → ℝ | ∀ i : Fin m, A i ∈ S} =
      Set.univ.pi fun _ : Fin m ↦ S := by
    ext A; simp [Set.mem_pi]
  rw [hset, Measure.real, matrixMeasure, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rfl

/-- Per-row union bound for `badLatticeEvent` (Case B in our two-case proof of Lemma 9). -/
theorem prob_badLatticeEvent_le_perRow {m n b : ℕ} {μ : Measure ℝ}
    (hμ : HasBoundedDensity μ) {M : ℝ} (hM : 0 ≤ M) {trunc : ℝ → ℝ}
    (htrunc : IsBitTruncation b M trunc) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    (matrixMeasure m n μ).real (badLatticeEvent m n trunc α δ) ≤
      (4 * α * Real.sqrt n + 1) ^ n *
        (4 * α * Real.sqrt n * δ + 4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b +
          (n : ℝ) * tailFunc μ M) ^ m := by
  have := hμ.isProb
  let R : ℝ := 2 * α * Real.sqrt n
  have hR : 0 ≤ R := by positivity
  let U := shortIntBox n R
  have hsub : badLatticeEvent m n trunc α δ ⊆
      ⋃ z ∈ U, {A : Fin m → Fin n → ℝ |
        ∀ i : Fin m, |dotProduct (fun j ↦ trunc (A i j)) (fun j ↦ (z j : ℝ))| ≤ R * δ} := by
    rintro A ⟨z, hz0, hzR, hdot⟩
    exact Set.mem_biUnion (mem_shortIntBox_of_abs_le hR hz0 hzR) hdot
  let p : ℝ := 4 * α * Real.sqrt n * δ +
    4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b + (n : ℝ) * tailFunc μ M
  have hp_nonneg : 0 ≤ p := by
    have := tailFunc_nonneg μ M
    positivity
  calc (matrixMeasure m n μ).real (badLatticeEvent m n trunc α δ)
      ≤ (matrixMeasure m n μ).real (⋃ z ∈ U, {A : Fin m → Fin n → ℝ |
          ∀ i : Fin m, |dotProduct (fun j ↦ trunc (A i j)) (fun j ↦ (z j : ℝ))| ≤ R * δ}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ z ∈ U, (matrixMeasure m n μ).real {A : Fin m → Fin n → ℝ |
          ∀ i : Fin m, |dotProduct (fun j ↦ trunc (A i j)) (fun j ↦ (z j : ℝ))| ≤ R * δ} :=
        measureReal_biUnion_finset_le U _
    _ ≤ ∑ _z ∈ U, p ^ m := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        have hrow := matrixMeasure_forall_rows (m := m) (n := n) (μ := μ)
          (S := {v : Fin n → ℝ | |dotProduct (fun j ↦ trunc (v j)) (fun j ↦ (z j : ℝ))| ≤ R * δ})
        rw [show {A : Fin m → Fin n → ℝ |
            ∀ i : Fin m, |dotProduct (fun j ↦ trunc (A i j)) (fun j ↦ (z j : ℝ))| ≤ R * δ} =
            {A : Fin m → Fin n → ℝ | ∀ i : Fin m, A i ∈
              {v : Fin n → ℝ | |dotProduct (fun j ↦ trunc (v j)) (fun j ↦ (z j : ℝ))| ≤ R * δ}}
          from rfl, hrow]
        refine pow_le_pow_left₀ measureReal_nonneg ?_ m
        have hz0 : z ≠ 0 := (Finset.mem_erase.1 hz).1
        have hzR : ∀ j : Fin n, |(z j : ℝ)| ≤ R := by
          intro j
          have hmem := (Fintype.mem_piFinset.1 (Finset.mem_erase.1 hz).2) j
          rw [Finset.mem_Icc] at hmem
          have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
          rw [abs_le]
          constructor
          · have : (-(⌊R⌋₊ : ℝ)) ≤ (z j : ℝ) := by exact_mod_cast hmem.1
            linarith
          · have : (z j : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hmem.2
            linarith
        let y : Fin n → ℝ := fun j ↦ (z j : ℝ)
        have hy1 : 1 ≤ ‖y‖ := by
          obtain ⟨j, hj⟩ := Function.ne_iff.1 hz0
          have h1 : (1 : ℝ) ≤ |(z j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
          exact h1.trans (by simpa [y, Real.norm_eq_abs] using norm_le_pi_norm y j)
        have hyβ : ‖y‖ ≤ R := by
          rw [pi_norm_le_iff_of_nonneg hR]
          intro j
          simpa [y, Real.norm_eq_abs] using hzR j
        have h10 := lemma10_row_anticoncentration hμ hM htrunc y hy1 hyβ
          (mul_nonneg hR hδ)
        refine h10.trans_eq ?_
        dsimp only [p, R]
        ring
    _ = (U.card : ℝ) * p ^ m := by simp
    _ ≤ (2 * R + 1) ^ n * p ^ m :=
        mul_le_mul_of_nonneg_right (card_shortIntBox_le hR) (pow_nonneg hp_nonneg m)
    _ = (4 * α * Real.sqrt n + 1) ^ n * p ^ m := by
        dsimp only [R]; ring

/-- Global-truncation union bound for `badLatticeEvent` (Case A in our two-case proof of Lemma 9):
pulls `E^c = {∃ i, j, |A_{ij}| > M}` outside the union over `U`. -/
theorem prob_badLatticeEvent_le_global {m n b : ℕ} {μ : Measure ℝ}
    (hμ : HasBoundedDensity μ) {M : ℝ} (hM : 0 ≤ M) {trunc : ℝ → ℝ}
    (htrunc : IsBitTruncation b M trunc) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    (matrixMeasure m n μ).real (badLatticeEvent m n trunc α δ) ≤
      (m : ℝ) * (n : ℝ) * tailFunc μ M +
        (4 * α * Real.sqrt n + 1) ^ n *
          (4 * α * Real.sqrt n * δ + 4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b) ^ m := by
  have := hμ.isProb
  let R : ℝ := 2 * α * Real.sqrt n
  have hR : 0 ≤ R := by positivity
  let U := shortIntBox n R
  let E : Set (Fin m → Fin n → ℝ) := {A | ∀ i j, |A i j| ≤ M}
  let Ec : Set (Fin m → Fin n → ℝ) := {A | ∃ i : Fin m, ∃ j : Fin n, M < |A i j|}
  have hsplit : badLatticeEvent m n trunc α δ ⊆
      Ec ∪ ⋃ z ∈ U, {A : Fin m → Fin n → ℝ |
        ∀ i : Fin m, |dotProduct (fun j ↦ trunc (A i j)) (fun j ↦ (z j : ℝ))| ≤ R * δ ∧
          ∀ j : Fin n, |A i j| ≤ M} := by
    intro A hA
    by_cases hE : A ∈ E
    · refine Or.inr ?_
      obtain ⟨z, hz0, hzR, hdot⟩ := hA
      exact Set.mem_biUnion (mem_shortIntBox_of_abs_le hR hz0 hzR) fun i ↦ ⟨hdot i, hE i⟩
    · refine Or.inl ?_
      have hnot : ¬ ∀ i j, |A i j| ≤ M := hE
      push Not at hnot
      exact hnot
  have hEc : (matrixMeasure m n μ).real Ec ≤ (m : ℝ) * (n : ℝ) * tailFunc μ M := by
    have hunion : Ec = ⋃ i : Fin m, {A : Fin m → Fin n → ℝ | ∃ j : Fin n, M < |A i j|} := by
      ext A; simp [Ec]
    rw [hunion]
    calc (matrixMeasure m n μ).real (⋃ i : Fin m, {A | ∃ j : Fin n, M < |A i j|})
        ≤ ∑ i : Fin m, (matrixMeasure m n μ).real {A | ∃ j : Fin n, M < |A i j|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin m, (n : ℝ) * tailFunc μ M := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hmp := measurePreserving_eval (fun _ : Fin m ↦ rowMeasure n μ) i
          have hmeas : MeasurableSet {v : Fin n → ℝ | ∃ j : Fin n, M < |v j|} := by
            have : {v : Fin n → ℝ | ∃ j : Fin n, M < |v j|} =
                ⋃ j : Fin n, {v : Fin n → ℝ | M < |v j|} := by ext v; simp
            rw [this]
            exact MeasurableSet.iUnion fun j ↦
              measurableSet_lt measurable_const
                (continuous_abs.measurable.comp (measurable_pi_apply j))
          have hpre : Function.eval i ⁻¹' {v : Fin n → ℝ | ∃ j : Fin n, M < |v j|} =
              {A : Fin m → Fin n → ℝ | ∃ j : Fin n, M < |A i j|} := rfl
          have heq : (matrixMeasure m n μ).real {A | ∃ j : Fin n, M < |A i j|} =
              (rowMeasure n μ).real {v : Fin n → ℝ | ∃ j : Fin n, M < |v j|} := by
            rw [Measure.real, Measure.real, ← hpre, matrixMeasure,
              hmp.measure_preimage hmeas.nullMeasurableSet]
          rw [heq]
          exact prob_row_exceeds_bound_le M
      _ = (m : ℝ) * (n : ℝ) * tailFunc μ M := by simp [mul_assoc]
  let p : ℝ := 4 * α * Real.sqrt n * δ + 4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b
  have hp_nonneg : 0 ≤ p := by positivity
  have hU : (matrixMeasure m n μ).real
      (⋃ z ∈ U, {A : Fin m → Fin n → ℝ |
        ∀ i : Fin m, |dotProduct (fun j ↦ trunc (A i j)) (fun j ↦ (z j : ℝ))| ≤ R * δ ∧
          ∀ j : Fin n, |A i j| ≤ M}) ≤ (4 * α * Real.sqrt n + 1) ^ n * p ^ m := by
    calc _ ≤ ∑ z ∈ U, (matrixMeasure m n μ).real {A : Fin m → Fin n → ℝ |
            ∀ i : Fin m, |dotProduct (fun j ↦ trunc (A i j)) (fun j ↦ (z j : ℝ))| ≤ R * δ ∧
              ∀ j : Fin n, |A i j| ≤ M} :=
          measureReal_biUnion_finset_le U _
      _ ≤ ∑ _z ∈ U, p ^ m := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hrow := matrixMeasure_forall_rows (m := m) (n := n) (μ := μ)
            (S := {v : Fin n → ℝ | |dotProduct (fun j ↦ trunc (v j)) (fun j ↦ (z j : ℝ))| ≤ R * δ} ∩
              {v : Fin n → ℝ | ∀ j : Fin n, |v j| ≤ M})
          rw [show {A : Fin m → Fin n → ℝ |
              ∀ i : Fin m, |dotProduct (fun j ↦ trunc (A i j)) (fun j ↦ (z j : ℝ))| ≤ R * δ ∧
                ∀ j : Fin n, |A i j| ≤ M} =
              {A : Fin m → Fin n → ℝ | ∀ i : Fin m, A i ∈
                {v : Fin n → ℝ | |dotProduct (fun j ↦ trunc (v j)) (fun j ↦ (z j : ℝ))| ≤ R * δ} ∩
                  {v : Fin n → ℝ | ∀ j : Fin n, |v j| ≤ M}}
            from rfl, hrow]
          refine pow_le_pow_left₀ measureReal_nonneg ?_ m
          have hz0 : z ≠ 0 := (Finset.mem_erase.1 hz).1
          have hzR : ∀ j : Fin n, |(z j : ℝ)| ≤ R := by
            intro j
            have hmem := (Fintype.mem_piFinset.1 (Finset.mem_erase.1 hz).2) j
            rw [Finset.mem_Icc] at hmem
            have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
            rw [abs_le]
            constructor
            · have : (-(⌊R⌋₊ : ℝ)) ≤ (z j : ℝ) := by exact_mod_cast hmem.1
              linarith
            · have : (z j : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hmem.2
              linarith
          let y : Fin n → ℝ := fun j ↦ (z j : ℝ)
          have hy1 : 1 ≤ ‖y‖ := by
            obtain ⟨j, hj⟩ := Function.ne_iff.1 hz0
            have h1 : (1 : ℝ) ≤ |(z j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
            exact h1.trans (by simpa [y, Real.norm_eq_abs] using norm_le_pi_norm y j)
          have hyβ : ‖y‖ ≤ R := by
            rw [pi_norm_le_iff_of_nonneg hR]
            intro j
            simpa [y, Real.norm_eq_abs] using hzR j
          have h10 := prob_abs_dot_trunc_inter_bound_le hμ hM htrunc y hy1 hyβ
            (mul_nonneg hR hδ)
          refine h10.trans_eq ?_
          dsimp only [p, R]
          ring
      _ = (U.card : ℝ) * p ^ m := by simp
      _ ≤ (2 * R + 1) ^ n * p ^ m :=
          mul_le_mul_of_nonneg_right (card_shortIntBox_le hR) (pow_nonneg hp_nonneg m)
      _ = (4 * α * Real.sqrt n + 1) ^ n * p ^ m := by
          dsimp only [R]; ring
  calc (matrixMeasure m n μ).real (badLatticeEvent m n trunc α δ)
      ≤ (matrixMeasure m n μ).real (Ec ∪ ⋃ z ∈ U, {A : Fin m → Fin n → ℝ |
          ∀ i : Fin m, |dotProduct (fun j ↦ trunc (A i j)) (fun j ↦ (z j : ℝ))| ≤ R * δ ∧
            ∀ j : Fin n, |A i j| ≤ M}) := measureReal_mono hsplit
    _ ≤ (matrixMeasure m n μ).real Ec + _ := measureReal_union_le _ _
    _ ≤ (m : ℝ) * (n : ℝ) * tailFunc μ M + (4 * α * Real.sqrt n + 1) ^ n * p ^ m :=
        add_le_add hEc hU

/-- Quantitative non-asymptotic **Lemma 9** (`paper.md:158–164`): under the paper's exact
conditions (1)–(3) for `n ≥ 3`, `1 ≤ m ≤ n`, `α ≥ 1`, and `ε ∈ [0, 1/8]` with
`17 / √n + 4 ε ≤ 1`, the failure probability is at most `17 / √n + 4 ε`. -/
theorem lemma9_quantitative {m n b : ℕ} {μ : Measure ℝ}
    (hμ : HasBoundedDensity μ) {M : ℝ} (hM : 0 ≤ M) {trunc : ℝ → ℝ}
    (htrunc : IsBitTruncation b M trunc) {α δ ε : ℝ}
    (hn3 : 3 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) (hα : 1 ≤ α) (hδ0 : 0 < δ)
    (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8)
    (h1 : δ ≤ Real.exp (-4 * (n : ℝ) * Real.log (2 * α * Real.sqrt n) / m))
    (h2 : (n : ℝ) * tailFunc μ M * (2 * α * Real.sqrt n + 1) ^ ((n : ℝ) / m) ≤ ε)
    (h3 : 2 * Real.logb 2 (M * α * n) + 2 * (n : ℝ) * Real.logb 2 (2 * α * Real.sqrt n + 1) / m ≤ b)
    (hsmall : 17 / Real.sqrt n + 4 * ε ≤ 1) :
    (matrixMeasure m n μ).real (badLatticeEvent m n trunc α δ) ≤ 17 / Real.sqrt n + 4 * ε := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hnm : (1 : ℝ) ≤ (n : ℝ) / m := by
    rw [one_le_div hm_pos]; exact_mod_cast hmn
  let R : ℝ := 2 * α * Real.sqrt n
  have hR3 : 3 ≤ R := by
    have hsq : (9 : ℝ) ≤ (2 * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    have h2sq : 3 ≤ 2 * Real.sqrt n := by nlinarith
    dsimp only [R]
    nlinarith
  have hR_pos : 0 < R := by linarith
  have hR1_pos : 0 < R + 1 := by linarith
  have h2R1_pos : 0 < 2 * R + 1 := by linarith
  have h2R1_le_Rsq : 2 * R + 1 ≤ R ^ 2 := by nlinarith
  have h2R1_le_R1sq : 2 * R + 1 ≤ (R + 1) ^ 2 := by nlinarith
  -- Step 1: Bound (2R + 1)^(n/m) * (2R δ) ≤ 1 / √n.
  have hterm1 : (2 * R + 1) ^ ((n : ℝ) / m) * (2 * R * δ) ≤ 1 / Real.sqrt n := by
    have hδ_rpow : δ ≤ R ^ (-4 * ((n : ℝ) / m)) := by
      rw [Real.rpow_def_of_pos hR_pos]
      refine h1.trans_eq ?_
      congr 1; ring
    have hA : (2 * R + 1) ^ ((n : ℝ) / m) ≤ R ^ (2 * ((n : ℝ) / m)) := by
      calc (2 * R + 1) ^ ((n : ℝ) / m)
          ≤ (R ^ 2) ^ ((n : ℝ) / m) := Real.rpow_le_rpow h2R1_pos.le h2R1_le_Rsq (by positivity)
        _ = R ^ (2 * ((n : ℝ) / m)) := by
            rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]; norm_cast
    have hprod : (2 * R + 1) ^ ((n : ℝ) / m) * (2 * R * δ) ≤
        2 * R ^ (1 - 2 * ((n : ℝ) / m)) := by
      calc (2 * R + 1) ^ ((n : ℝ) / m) * (2 * R * δ)
          ≤ R ^ (2 * ((n : ℝ) / m)) * (2 * R * R ^ (-4 * ((n : ℝ) / m))) := by
            gcongr
        _ = 2 * (R ^ (2 * ((n : ℝ) / m)) * (R ^ (1 : ℝ) * R ^ (-4 * ((n : ℝ) / m)))) := by
            rw [Real.rpow_one]; ring
        _ = 2 * R ^ (1 - 2 * ((n : ℝ) / m)) := by
            rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
            congr 2; ring
    have hexp_le : R ^ (1 - 2 * ((n : ℝ) / m)) ≤ R ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc (2 * R + 1) ^ ((n : ℝ) / m) * (2 * R * δ)
        ≤ 2 * R ^ (1 - 2 * ((n : ℝ) / m)) := hprod
      _ ≤ 2 * R ^ (-1 : ℝ) := by gcongr
      _ = 2 / R := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ = 1 / (α * Real.sqrt n) := by dsimp only [R]; field_simp
      _ ≤ 1 / Real.sqrt n := by
          refine div_le_div_of_nonneg_left zero_le_one hsqrt_pos ?_
          nlinarith
  -- Step 2: Deduce M ≥ 1/4 from Condition 2 and density ≤ 1.
  have hM_ge : 1 / 4 ≤ M := by
    have hR1_ge : (1 : ℝ) ≤ (R + 1) ^ ((n : ℝ) / m) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hQ : tailFunc μ M ≤ ε := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hQ0 : 0 ≤ tailFunc μ M := tailFunc_nonneg μ M
      have h1' : tailFunc μ M ≤ (n : ℝ) * tailFunc μ M * (R + 1) ^ ((n : ℝ) / m) := by
        calc tailFunc μ M = 1 * tailFunc μ M * 1 := by ring
          _ ≤ (n : ℝ) * tailFunc μ M * (R + 1) ^ ((n : ℝ) / m) := by
              gcongr
      exact h1'.trans h2
    have hbd := one_sub_tailFunc_le hμ hM
    linarith
  -- Step 3: Bound (2R + 1)^(n/m) * (4 M α n √n / 2^b) ≤ 16 / √n.
  have hterm3 : (2 * R + 1) ^ ((n : ℝ) / m) *
      (4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b) ≤ 16 / Real.sqrt n := by
    have hMαn_pos : 0 < M * α * n := by positivity
    have h2b_ge : (M * α * n) ^ 2 * (R + 1) ^ (2 * ((n : ℝ) / m)) ≤ (2 : ℝ) ^ b := by
      have hlog : Real.logb 2 ((M * α * n) ^ 2 * (R + 1) ^ (2 * ((n : ℝ) / m))) ≤ b := by
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hR1_pos]
        have heq : ((2 : ℕ) : ℝ) * Real.logb 2 (M * α * n) +
            2 * ((n : ℝ) / m) * Real.logb 2 (R + 1) =
            2 * Real.logb 2 (M * α * n) +
              2 * (n : ℝ) * Real.logb 2 (2 * α * Real.sqrt n + 1) / m := by
          dsimp only [R]; push_cast; ring
        rw [heq]
        exact h3
      have h2rpow : (M * α * n) ^ 2 * (R + 1) ^ (2 * ((n : ℝ) / m)) =
          (2 : ℝ) ^ (Real.logb 2 ((M * α * n) ^ 2 * (R + 1) ^ (2 * ((n : ℝ) / m)))) :=
        (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
      rw [h2rpow, ← Real.rpow_natCast (2 : ℝ) b]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    have h2R1_pow : (2 * R + 1) ^ ((n : ℝ) / m) ≤ (R + 1) ^ (2 * ((n : ℝ) / m)) := by
      calc (2 * R + 1) ^ ((n : ℝ) / m)
          ≤ ((R + 1) ^ 2) ^ ((n : ℝ) / m) :=
            Real.rpow_le_rpow h2R1_pos.le h2R1_le_R1sq (by positivity)
        _ = (R + 1) ^ (2 * ((n : ℝ) / m)) := by
            rw [← Real.rpow_natCast (R + 1) 2, ← Real.rpow_mul hR1_pos.le]; norm_cast
    calc (2 * R + 1) ^ ((n : ℝ) / m) * (4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b)
        ≤ (R + 1) ^ (2 * ((n : ℝ) / m)) *
            (4 * M * α * (n : ℝ) * Real.sqrt n /
              ((M * α * n) ^ 2 * (R + 1) ^ (2 * ((n : ℝ) / m)))) := by
          gcongr
      _ = 4 / (M * α * Real.sqrt n) := by
          have hRpow_ne : (R + 1) ^ (2 * ((n : ℝ) / m)) ≠ 0 := by positivity
          field_simp [hRpow_ne, hMαn_pos.ne', hsqrt_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
      _ ≤ 16 / Real.sqrt n := by
          rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
          nlinarith
  -- Helper identity: (2R + 1)^n * q^m = ((2R + 1)^(n/m) * q)^m.
  have hpow_rewrite : ∀ q : ℝ, 0 ≤ q →
      (2 * R + 1) ^ n * q ^ m = ((2 * R + 1) ^ ((n : ℝ) / m) * q) ^ m := by
    intro q _hq
    rw [mul_pow, ← Real.rpow_natCast ((2 * R + 1) ^ ((n : ℝ) / m)) m,
      ← Real.rpow_mul h2R1_pos.le, div_mul_cancel₀ _ hm_pos.ne', Real.rpow_natCast]
  have hQ0 : 0 ≤ tailFunc μ M := tailFunc_nonneg μ M
  have hα0 : 0 ≤ α := by linarith
  -- Two-case split: 2m ≤ n (Case A, global E) vs n < 2m (Case B, per-row Lemma 10).
  by_cases hcase : 2 * m ≤ n
  · -- Case A: 2m ≤ n, so n/m ≥ 2 and (R + 1)^(n/m) ≥ 4n ≥ 4m.
    have hnm2 : (2 : ℝ) ≤ (n : ℝ) / m := by
      rw [le_div_iff₀ hm_pos]; exact_mod_cast hcase
    have hR1_sq : 4 * (m : ℝ) ≤ (R + 1) ^ ((n : ℝ) / m) := by
      have h1' : (R + 1) ^ (2 : ℝ) ≤ (R + 1) ^ ((n : ℝ) / m) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hnm2
      have h2' : 4 * (n : ℝ) ≤ (R + 1) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hRge : 2 * Real.sqrt n ≤ R := by dsimp only [R]; nlinarith
        have hsq : (2 * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
        nlinarith
      have hmn_r : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    have hmnQ : (m : ℝ) * (n : ℝ) * tailFunc μ M ≤ ε / 4 := by
      have hmul : 4 * (m : ℝ) * ((n : ℝ) * tailFunc μ M) ≤
          (R + 1) ^ ((n : ℝ) / m) * ((n : ℝ) * tailFunc μ M) :=
        mul_le_mul_of_nonneg_right hR1_sq (by positivity)
      linarith
    have hglob := prob_badLatticeEvent_le_global (m := m) (n := n) hμ hM htrunc hα0 hδ0.le
    have hbase : (2 * R + 1) ^ ((n : ℝ) / m) *
        (4 * α * Real.sqrt n * δ + 4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b) ≤
        17 / Real.sqrt n := by
      have heq : 4 * α * Real.sqrt n * δ = 2 * R * δ := by dsimp only [R]; ring
      have h17 : 1 / Real.sqrt n + 16 / Real.sqrt n = 17 / Real.sqrt n := by ring
      rw [heq, mul_add]
      linarith
    have hbase_le1 : (2 * R + 1) ^ ((n : ℝ) / m) *
        (4 * α * Real.sqrt n * δ + 4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b) ≤ 1 := by
      linarith
    have hpow_le : ((2 * R + 1) ^ ((n : ℝ) / m) *
        (4 * α * Real.sqrt n * δ + 4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b)) ^ m ≤
        17 / Real.sqrt n := by
      calc _ ≤ ((2 * R + 1) ^ ((n : ℝ) / m) *
            (4 * α * Real.sqrt n * δ + 4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b)) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) hbase_le1 hm1
        _ ≤ 17 / Real.sqrt n := by simpa using hbase
    have hRrew : 4 * α * Real.sqrt n + 1 = 2 * R + 1 := by dsimp only [R]; ring
    rw [hRrew, hpow_rewrite _ (by positivity)] at hglob
    linarith
  · -- Case B: n < 2m, so n/m < 2 and (2R + 1)^(n/m) ≤ 4 (R + 1)^(n/m).
    have hnm_lt2 : (n : ℝ) / m < 2 := by
      rw [div_lt_iff₀ hm_pos]; exact_mod_cast (not_le.1 hcase)
    have h2R1_le4 : (2 * R + 1) ^ ((n : ℝ) / m) ≤ 4 * (R + 1) ^ ((n : ℝ) / m) := by
      calc (2 * R + 1) ^ ((n : ℝ) / m)
          ≤ (2 * (R + 1)) ^ ((n : ℝ) / m) :=
            Real.rpow_le_rpow h2R1_pos.le (by linarith) (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) / m) * (R + 1) ^ ((n : ℝ) / m) :=
            Real.mul_rpow zero_le_two hR1_pos.le
        _ ≤ (2 : ℝ) ^ (2 : ℝ) * (R + 1) ^ ((n : ℝ) / m) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR1_pos.le _)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hnm_lt2.le
        _ = 4 * (R + 1) ^ ((n : ℝ) / m) := by norm_num
    have hterm2 : (2 * R + 1) ^ ((n : ℝ) / m) * ((n : ℝ) * tailFunc μ M) ≤ 4 * ε := by
      calc (2 * R + 1) ^ ((n : ℝ) / m) * ((n : ℝ) * tailFunc μ M)
          ≤ 4 * (R + 1) ^ ((n : ℝ) / m) * ((n : ℝ) * tailFunc μ M) :=
            mul_le_mul_of_nonneg_right h2R1_le4 (by positivity)
        _ = 4 * ((n : ℝ) * tailFunc μ M * (R + 1) ^ ((n : ℝ) / m)) := by ring
        _ ≤ 4 * ε := by linarith
    have hper := prob_badLatticeEvent_le_perRow (m := m) (n := n) hμ hM htrunc hα0 hδ0.le
    have hbase : (2 * R + 1) ^ ((n : ℝ) / m) *
        (4 * α * Real.sqrt n * δ + 4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b +
          (n : ℝ) * tailFunc μ M) ≤ 17 / Real.sqrt n + 4 * ε := by
      have heq : 4 * α * Real.sqrt n * δ = 2 * R * δ := by dsimp only [R]; ring
      have h17 : 1 / Real.sqrt n + 16 / Real.sqrt n = 17 / Real.sqrt n := by ring
      rw [heq, mul_add, mul_add]
      linarith
    have hpow_le : ((2 * R + 1) ^ ((n : ℝ) / m) *
        (4 * α * Real.sqrt n * δ + 4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b +
          (n : ℝ) * tailFunc μ M)) ^ m ≤ 17 / Real.sqrt n + 4 * ε := by
      calc _ ≤ ((2 * R + 1) ^ ((n : ℝ) / m) *
            (4 * α * Real.sqrt n * δ + 4 * M * α * (n : ℝ) * Real.sqrt n / (2 : ℝ) ^ b +
              (n : ℝ) * tailFunc μ M)) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (hbase.trans hsmall) hm1
        _ ≤ 17 / Real.sqrt n + 4 * ε := by simpa using hbase
    have hRrew : 4 * α * Real.sqrt n + 1 = 2 * R + 1 := by dsimp only [R]; ring
    rw [hRrew, hpow_rewrite _ (by positivity)] at hper
    exact hper.trans hpow_le

/-- Asymptotic **Lemma 9** (`paper.md:158–164`): under conditions (1)–(3), the failure probability
of Algorithm 1 vanishes as `n → ∞`, so `ALG(Ā) ≥ δ` with high probability. -/
theorem lemma9_whp {μ : Measure ℝ} (hμ : HasBoundedDensity μ)
    (m b : ℕ → ℕ) (trunc : ℕ → ℝ → ℝ) (α δ M : ℕ → ℝ)
    (hm1 : ∀ᶠ n in atTop, 1 ≤ m n)
    (hmn : ∀ᶠ n in atTop, m n ≤ n)
    (hα : ∀ᶠ n in atTop, 1 ≤ α n)
    (hδ0 : ∀ᶠ n in atTop, 0 < δ n)
    (hM0 : ∀ᶠ n in atTop, 0 ≤ M n)
    (htrunc : ∀ᶠ n in atTop, IsBitTruncation (b n) (M n) (trunc n))
    (h1 : ∀ᶠ n : ℕ in atTop,
      δ n ≤ Real.exp (-4 * (n : ℝ) * Real.log (2 * α n * Real.sqrt n) / m n))
    (h2 : Tendsto (fun n : ℕ ↦
      (n : ℝ) * tailFunc μ (M n) * (2 * α n * Real.sqrt n + 1) ^ ((n : ℝ) / m n)) atTop (𝓝 0))
    (h3 : ∀ᶠ n : ℕ in atTop,
      2 * Real.logb 2 (M n * α n * (n : ℝ)) +
        2 * (n : ℝ) * Real.logb 2 (2 * α n * Real.sqrt n + 1) / m n ≤ b n) :
    Tendsto (fun n ↦ (matrixMeasure (m n) n μ).real
      (badLatticeEvent (m n) n (trunc n) (α n) (δ n))) atTop (𝓝 0) := by
  let εSeq : ℕ → ℝ := fun n ↦
    (n : ℝ) * tailFunc μ (M n) * (2 * α n * Real.sqrt n + 1) ^ ((n : ℝ) / m n)
  let upper : ℕ → ℝ := fun n ↦ 17 / Real.sqrt n + 4 * εSeq n
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h17_zero : Tendsto (fun n : ℕ ↦ 17 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hupper_zero : Tendsto upper atTop (𝓝 0) := by
    simpa [upper] using h17_zero.add (h2.const_mul 4)
  have hε_small : ∀ᶠ n in atTop, εSeq n ≤ 1 / 8 :=
    h2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hupper_small : ∀ᶠ n in atTop, upper n ≤ 1 :=
    hupper_zero.eventually (ge_mem_nhds zero_lt_one)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper_zero
  filter_upwards [eventually_ge_atTop 3, hm1, hmn, hα, hδ0, hM0, htrunc, h1, h3,
    hε_small, hupper_small] with n hn3 hm1' hmn' hα' hδ0' hM0' htr' h1' h3' hε8' hup'
  have hε0' : 0 ≤ εSeq n := by
    dsimp only [εSeq]
    have hQ := tailFunc_nonneg μ (M n)
    have hbase : 0 ≤ 2 * α n * Real.sqrt n + 1 := by positivity
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hQ) (Real.rpow_nonneg hbase _)
  exact lemma9_quantitative hμ hM0' htr' hn3 hm1' hmn' hα' hδ0' hε0' hε8' h1' le_rfl h3' hup'

/-! ### Standard Gaussian Distribution: Density and Tail Bound -/

/-- The standard normal distribution `N(0, 1)` has density bounded by `1`
(since `(2π)^{-1/2} ≤ 1`). -/
theorem hasBoundedDensity_gaussianReal_zero_one :
    HasBoundedDensity (gaussianReal 0 1) where
  isProb := inferInstance
  le_volume := Measure.le_iff.2 fun s _hs ↦ by
    have hle := ProbabilityTheory.gaussianReal_le_ofReal_mul_volume (μ := 0) (v := 1) one_ne_zero s
    refine hle.trans ?_
    have hinv : (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 2 * Real.pi * (1 : ℝ≥0) := by
        have := Real.pi_gt_three; simp; linarith
      have hsq : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
        simpa using Real.sqrt_le_sqrt h1
      exact inv_le_one_of_one_le₀ hsq
    calc ENNReal.ofReal (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * volume s
        ≤ ENNReal.ofReal 1 * volume s := by
          gcongr
      _ = volume s := by simp

/-- Standard Gaussian upper tail bound `ℙ(Z > t) ≤ exp(-t^2 / 2)` for `t ≥ 0` via the
Chernoff/Laplace transform `𝔼[exp(t Z)] = exp(t^2 / 2)`. -/
theorem gaussianReal_tail_gt_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {z : ℝ | t < z} ≤ Real.exp (-t ^ 2 / 2) := by
  have hint : Integrable (fun z : ℝ ↦ Real.exp (t * z)) (gaussianReal 0 1) :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal t
  have hmgf : ∫ z : ℝ, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) :=
    TauCeti.Probability.gaussian_exp_integral t
  have hmarkov : Real.exp (t ^ 2) * (gaussianReal 0 1).real {z : ℝ | t < z} ≤
      ∫ z : ℝ, Real.exp (t * z) ∂gaussianReal 0 1 := by
    have hsub : {z : ℝ | t < z} ⊆ {z : ℝ | Real.exp (t ^ 2) ≤ Real.exp (t * z)} := by
      intro z hz
      change t < z at hz
      change Real.exp (t ^ 2) ≤ Real.exp (t * z)
      exact Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp (t ^ 2) * (gaussianReal 0 1).real {z : ℝ | t < z}
        ≤ Real.exp (t ^ 2) *
            (gaussianReal 0 1).real {z : ℝ | Real.exp (t ^ 2) ≤ Real.exp (t * z)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
      _ ≤ ∫ z : ℝ, Real.exp (t * z) ∂gaussianReal 0 1 :=
          mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint _
  rw [hmgf] at hmarkov
  have hpos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  rw [← le_div_iff₀' hpos] at hmarkov
  refine hmarkov.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1; ring

/-- Two-sided standard Gaussian tail bound `Q_{N(0,1)}(t) ≤ 2 exp(-t^2 / 2)` for `t ≥ 0`
(Section 3.1, proof of Theorem 1). -/
theorem tailFunc_gaussianReal_le {t : ℝ} (ht : 0 ≤ t) :
    tailFunc (gaussianReal 0 1) t ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  have hsub : {z : ℝ | t < |z|} ⊆ {z : ℝ | t < z} ∪ {z : ℝ | t < -z} := by
    intro z hz
    change t < |z| at hz
    rcases lt_abs.1 hz with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hneg : (gaussianReal 0 1).real {z : ℝ | t < -z} =
      (gaussianReal 0 1).real {z : ℝ | t < z} := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
    have hmeas : MeasurableSet {z : ℝ | t < z} := measurableSet_lt measurable_const measurable_id
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' {z : ℝ | t < z} = {z : ℝ | t < -z} := rfl
    rw [Measure.real, Measure.real, ← hpre, ← Measure.map_apply measurable_neg hmeas, hmap]
  calc tailFunc (gaussianReal 0 1) t
      ≤ (gaussianReal 0 1).real ({z : ℝ | t < z} ∪ {z : ℝ | t < -z}) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z : ℝ | t < z} + (gaussianReal 0 1).real {z : ℝ | t < -z} :=
        measureReal_union_le _ _
    _ = 2 * (gaussianReal 0 1).real {z : ℝ | t < z} := by rw [hneg]; ring
    _ ≤ 2 * Real.exp (-t ^ 2 / 2) := by linarith [gaussianReal_tail_gt_le ht]

/-! ### Uniform Distribution on `[0, 1]` and Pushforward to `{0, ..., 2^b - 1}^n` -/

/-- The uniform distribution `Unif([0, 1])` on `ℝ`. -/
noncomputable def uniformUnit : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `uniformUnit` is a probability measure. -/
instance instIsProbabilityMeasureUniformUnit : IsProbabilityMeasure uniformUnit where
  measure_univ := by
    rw [uniformUnit, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

/-- `uniformUnit` has density bounded by `1`. -/
theorem hasBoundedDensity_uniformUnit : HasBoundedDensity uniformUnit where
  isProb := instIsProbabilityMeasureUniformUnit
  le_volume := Measure.restrict_le_self

/-- `tailFunc uniformUnit 1 = 0` (Section 3.1, proof of Theorem 3). -/
theorem tailFunc_uniformUnit_one : tailFunc uniformUnit 1 = 0 := by
  rw [tailFunc, Measure.real, uniformUnit, Measure.restrict_apply
    (measurableSet_lt measurable_const continuous_abs.measurable)]
  have hempty : {z : ℝ | (1 : ℝ) < |z|} ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hlt h0 h1
    rw [abs_of_nonneg h0] at hlt
    linarith
  rw [hempty, measure_empty, ENNReal.toReal_zero]

/-- Extract a `b`-bit integer in `Fin (2 ^ b)` from a real `x` via `⌊2^b x⌋` clamped to
`[0, 2^b - 1]`. -/
noncomputable def floorBitsFin (b : ℕ) (x : ℝ) : Fin (2 ^ b) :=
  ⟨min (⌊(2 : ℝ) ^ b * x⌋.toNat) (2 ^ b - 1), by
    have hpos : 0 < 2 ^ b := by positivity
    omega⟩

/-- `floorBitsFin b` is measurable. -/
@[fun_prop]
theorem measurable_floorBitsFin (b : ℕ) : Measurable (floorBitsFin b) := by
  have hfl : Measurable (fun x : ℝ ↦ ⌊(2 : ℝ) ^ b * x⌋) :=
    Int.floor_mono.measurable.comp (measurable_const.mul measurable_id)
  have hmap : Measurable (fun k : ℤ ↦
      (⟨min k.toNat (2 ^ b - 1), by
        have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
        omega⟩ : Fin (2 ^ b))) :=
    measurable_from_top
  exact hmap.comp hfl

/-- On `x ∈ [0, 1)`, `truncFixed b x = (floorBitsFin b x : ℝ) / 2^b`. -/
theorem truncFixed_eq_floorBitsFin_div {b : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    truncFixed b x = ((floorBitsFin b x : ℕ) : ℝ) / (2 : ℝ) ^ b := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hnonneg : 0 ≤ (2 : ℝ) ^ b * x := mul_nonneg h2pos.le hx0
  have hlt : (2 : ℝ) ^ b * x < (2 : ℝ) ^ b := by nlinarith
  have hfl_nonneg : 0 ≤ ⌊(2 : ℝ) ^ b * x⌋ := Int.floor_nonneg.2 hnonneg
  have hfl_lt : ⌊(2 : ℝ) ^ b * x⌋ < ((2 ^ b : ℕ) : ℤ) := by
    rw [Int.floor_lt]
    simpa using hlt
  have htoNat_lt : ⌊(2 : ℝ) ^ b * x⌋.toNat < 2 ^ b := by omega
  have hmin : min ⌊(2 : ℝ) ^ b * x⌋.toNat (2 ^ b - 1) = ⌊(2 : ℝ) ^ b * x⌋.toNat := by omega
  have hcast : ((⌊(2 : ℝ) ^ b * x⌋.toNat : ℕ) : ℝ) = (⌊(2 : ℝ) ^ b * x⌋ : ℝ) := by
    have : ((⌊(2 : ℝ) ^ b * x⌋.toNat : ℕ) : ℤ) = ⌊(2 : ℝ) ^ b * x⌋ := Int.toNat_of_nonneg hfl_nonneg
    exact_mod_cast this
  rw [truncFixed_eq]
  simp only [floorBitsFin, hmin, hcast]

/-- Pushforward of `uniformUnit` under `floorBitsFin b` is the uniform distribution on
`Fin (2 ^ b)`. -/
theorem uniformUnit_map_floorBitsFin (b : ℕ) :
    uniformUnit.map (floorBitsFin b) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ b))).toMeasure := by
  classical
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  ext s _hs
  rw [Measure.map_apply (measurable_floorBitsFin b) (MeasurableSet.of_discrete)]
  have hsingle : ∀ k : Fin (2 ^ b),
      uniformUnit (floorBitsFin b ⁻¹' {k}) = ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    rw [uniformUnit, Measure.restrict_apply
      ((measurable_floorBitsFin b) (measurableSet_singleton k))]
    have hIco : Set.Ico ((k : ℝ) / (2 : ℝ) ^ b) (((k : ℕ) + 1 : ℝ) / (2 : ℝ) ^ b) ⊆
        (floorBitsFin b ⁻¹' {k}) ∩ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg k) h2pos.le).trans hx.1
      have hk1 : ((k : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast k.isLt
      have hx1 : x < 1 := hx.2.trans_le ((div_le_one h2pos).2 hk1)
      refine ⟨?_, hx0, hx1.le⟩
      have hge : (k : ℝ) ≤ (2 : ℝ) ^ b * x := by
        have := (div_le_iff₀ h2pos).1 hx.1; linarith
      have hlt' : (2 : ℝ) ^ b * x < (k : ℝ) + 1 := by
        have := (lt_div_iff₀ h2pos).1 hx.2; linarith
      have hfl : ⌊(2 : ℝ) ^ b * x⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]; exact ⟨by exact_mod_cast hge, by exact_mod_cast hlt'⟩
      ext
      simp only [floorBitsFin, hfl, Int.toNat_natCast]
      omega
    have hsubIcc : (floorBitsFin b ⁻¹' {k}) ∩ Set.Icc (0 : ℝ) 1 ⊆
        Set.Icc ((k : ℝ) / (2 : ℝ) ^ b) (((k : ℕ) + 1 : ℝ) / (2 : ℝ) ^ b) := by
      rintro x ⟨hxk, hx0, hx1⟩
      have hxval : min ⌊(2 : ℝ) ^ b * x⌋.toNat (2 ^ b - 1) = k.val :=
        congrArg Fin.val hxk
      have hfl0 : 0 ≤ ⌊(2 : ℝ) ^ b * x⌋ := Int.floor_nonneg.2 (mul_nonneg h2pos.le hx0)
      have hfl_le : ⌊(2 : ℝ) ^ b * x⌋ ≤ (2 ^ b : ℤ) := by
        rw [Int.floor_le_iff]
        have hmul : (2 : ℝ) ^ b * x ≤ (2 : ℝ) ^ b := by nlinarith
        have hcast : (((2 ^ b : ℤ) : ℝ)) = (2 : ℝ) ^ b := by norm_cast
        linarith
      by_cases htop : x = 1
      · subst htop
        have hfl1 : ⌊(2 : ℝ) ^ b * 1⌋ = (2 ^ b : ℤ) := by
          rw [mul_one]; exact_mod_cast Int.floor_natCast (2 ^ b)
        have hkv : k.val = 2 ^ b - 1 := by
          rw [hfl1] at hxval
          have : ((2 ^ b : ℤ)).toNat = 2 ^ b := by exact_mod_cast Int.toNat_natCast (2 ^ b)
          omega
        refine ⟨?_, ?_⟩
        · rw [div_le_one h2pos]; exact_mod_cast k.isLt.le
        · rw [one_le_div h2pos]
          have : (k : ℕ) + 1 = 2 ^ b := by omega
          exact_mod_cast this.ge
      · have hx1' : x < 1 := lt_of_le_of_ne hx1 htop
        have hfl_lt : ⌊(2 : ℝ) ^ b * x⌋ < ((2 ^ b : ℕ) : ℤ) := by
          rw [Int.floor_lt]; simpa using (mul_lt_of_lt_one_right h2pos hx1')
        have hfl_eq : ⌊(2 : ℝ) ^ b * x⌋ = (k : ℤ) := by omega
        have hge : (k : ℝ) ≤ (2 : ℝ) ^ b * x := by
          have := Int.floor_le ((2 : ℝ) ^ b * x); rw [hfl_eq] at this; exact_mod_cast this
        have hlt' : (2 : ℝ) ^ b * x < (k : ℝ) + 1 := by
          have := Int.lt_floor_add_one ((2 : ℝ) ^ b * x); rw [hfl_eq] at this; exact_mod_cast this
        exact ⟨(div_le_iff₀ h2pos).2 (by linarith), (le_div_iff₀ h2pos).2 (by linarith)⟩
    have hvol_eq : volume ((floorBitsFin b ⁻¹' {k}) ∩ Set.Icc (0 : ℝ) 1) =
        ENNReal.ofReal (1 / (2 : ℝ) ^ b) := by
      apply le_antisymm
      · calc volume ((floorBitsFin b ⁻¹' {k}) ∩ Set.Icc (0 : ℝ) 1)
            ≤ volume (Set.Icc ((k : ℝ) / (2 : ℝ) ^ b) (((k : ℕ) + 1 : ℝ) / (2 : ℝ) ^ b)) :=
              measure_mono hsubIcc
          _ = ENNReal.ofReal ((((k : ℕ) + 1 : ℝ) / (2 : ℝ) ^ b) - ((k : ℝ) / (2 : ℝ) ^ b)) :=
              Real.volume_Icc
          _ = ENNReal.ofReal (1 / (2 : ℝ) ^ b) := by congr 1; ring
      · calc ENNReal.ofReal (1 / (2 : ℝ) ^ b)
            = ENNReal.ofReal ((((k : ℕ) + 1 : ℝ) / (2 : ℝ) ^ b) - ((k : ℝ) / (2 : ℝ) ^ b)) := by
              congr 1; ring
          _ = volume (Set.Ico ((k : ℝ) / (2 : ℝ) ^ b) (((k : ℕ) + 1 : ℝ) / (2 : ℝ) ^ b)) :=
              Real.volume_Ico.symm
          _ ≤ volume ((floorBitsFin b ⁻¹' {k}) ∩ Set.Icc (0 : ℝ) 1) := measure_mono hIco
    rw [hvol_eq, one_div, ENNReal.ofReal_inv_of_pos h2pos]
    simp
  have hpre : floorBitsFin b ⁻¹' s =
      ⋃ k ∈ s.toFinite.toFinset, (floorBitsFin b ⁻¹' ({k} : Set (Fin (2 ^ b)))) := by
    ext x; simp
  rw [hpre, measure_biUnion_finset]
  · simp_rw [hsingle]
    rw [PMF.toMeasure_apply_fintype, Finset.sum_indicator_eq_sum_filter]
    have hflt : Finset.univ.filter (fun k ↦ k ∈ s) = s.toFinite.toFinset := by
      ext k; simp
    rw [hflt]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro i _ j _ hij
    exact Disjoint.preimage _ (Set.disjoint_singleton.2 hij)
  · intro i _
    exact (measurable_floorBitsFin b) (measurableSet_singleton i)

/-- Coordinatewise `floorBitsFin b` pushes `rowMeasure n uniformUnit` forward to the uniform
distribution on `Fin n → Fin (2 ^ b)`. -/
theorem rowMeasure_uniformUnit_map_floorBitsFin (n b : ℕ) :
    (rowMeasure n uniformUnit).map (fun v : Fin n → ℝ ↦ fun j : Fin n ↦ floorBitsFin b (v j)) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin (2 ^ b))).toMeasure := by
  classical
  have hprod : (rowMeasure n uniformUnit).map (fun v : Fin n → ℝ ↦ fun j ↦ floorBitsFin b (v j)) =
      Measure.pi fun _ : Fin n ↦ uniformUnit.map (floorBitsFin b) := by
    have hmeas : ∀ j : Fin n, Measurable (floorBitsFin b) := fun _ ↦ measurable_floorBitsFin b
    rw [rowMeasure]
    exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ uniformUnit) fun j ↦ (hmeas j).aemeasurable
  rw [hprod]
  simp_rw [uniformUnit_map_floorBitsFin b]
  ext s _hs
  have hbox : ∀ a : Fin n → Fin (2 ^ b),
      (Measure.pi fun _ : Fin n ↦
        (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ b))).toMeasure) {a} =
        ((Fintype.card (Fin n → Fin (2 ^ b)) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro a
    have hsing : ({a} : Set (Fin n → Fin (2 ^ b))) = Set.univ.pi fun j ↦ {a j} := by
      ext x; simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    have hcard : Fintype.card (Fin n → Fin (2 ^ b)) = (2 ^ b) ^ n := by simp
    rw [hcard]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    rw [← ENNReal.inv_pow]
    norm_cast
  have hs_union : s = ⋃ a ∈ s.toFinite.toFinset, ({a} : Set (Fin n → Fin (2 ^ b))) := by
    ext a; simp
  conv_lhs => rw [hs_union]
  rw [measure_biUnion_finset]
  · simp_rw [hbox]
    rw [PMF.toMeasure_apply_fintype, Finset.sum_indicator_eq_sum_filter]
    have hflt : Finset.univ.filter (fun a ↦ a ∈ s) = s.toFinite.toFinset := by
      ext a; simp
    rw [hflt]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro i _ j _ hij; exact Set.disjoint_singleton.2 hij
  · intro i _; exact measurableSet_singleton i

/-- Almost surely under `rowMeasure n uniformUnit`, every coordinate lies in `[0, 1)`, so
`truncFixed b (v j) = (floorBitsFin b (v j) : ℝ) / 2^b`. -/
theorem ae_truncFixed_eq_floorBitsFin_div (n b : ℕ) :
    ∀ᵐ v ∂rowMeasure n uniformUnit,
      ∀ j : Fin n, truncFixed b (v j) = ((floorBitsFin b (v j) : ℕ) : ℝ) / (2 : ℝ) ^ b := by
  have h1 : ∀ j : Fin n, ∀ᵐ v ∂rowMeasure n uniformUnit, 0 ≤ v j ∧ v j < 1 := by
    intro j
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ uniformUnit) j
    have hae1 : ∀ᵐ x ∂uniformUnit, 0 ≤ x ∧ x < 1 := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ (0 ≤ x ∧ x < 1)} ∩ Set.Icc (0 : ℝ) 1 ⊆ {1} := by
        rintro x ⟨hnot, h0, h1⟩
        simp only [Set.mem_singleton_iff]
        by_contra hne
        exact hnot ⟨h0, lt_of_le_of_ne h1 hne⟩
      have hmeas : MeasurableSet {x : ℝ | ¬ (0 ≤ x ∧ x < 1)} :=
        ((measurableSet_le measurable_const measurable_id).inter
          (measurableSet_lt measurable_id measurable_const)).compl
      rw [uniformUnit, Measure.restrict_apply hmeas]
      exact measure_mono_null hset Real.volume_singleton
    exact hmp.quasiMeasurePreserving.ae hae1
  filter_upwards [ae_all_iff.2 h1] with v hv j
  exact truncFixed_eq_floorBitsFin_div (hv j).1 (hv j).2

end Papers.lipics_itcs_2023_98
