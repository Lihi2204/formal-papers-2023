module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Oleyaeimotlagh, Taposh Banerjee,
   Ahmad Taha, Eugene John, "Quickest Change Detection in Statistically Periodic Processes with
   Unknown Post-Change Distribution", arXiv:2303.02826 (v1), https://arxiv.org/abs/2303.02826v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2303_02826.IsolationOptimality

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Multistream Single-Affected-Stream Extension and Mexican-Hat Wavelet Benchmark

Product-space multistream single-affected-stream joint detection-classification extension and
concrete verification of positivity, finiteness, and first-order asymptotic minimax optimality on
the `T = 100`, `M = 3` Mexican-hat (Marr) wavelet Gaussian benchmark model under standard Lean
axioms.

## Main declarations

* `multistreamPreDensity`, `multistreamAffectedDensity`, `isPosDensity_multistreamPreDensity`,
  `isPosDensity_multistreamAffectedDensity`, `multistream_minIsolationKLDiv_eq`,
  `multistream_jointIsolation_optimality`: product-space multistream extension with a single
  affected post-change stream.
* `marrWavelet`, `marrGrid`, `marrGaussianVar`, `marrPreChangeDensity`, `marrPostChangeDensity`,
  `marrWavelet_jointIsolation_optimality`: four-class Mexican-hat wavelet Gaussian benchmark model.

## Source correspondence & errata

* `arXiv:2303.02826v1`, Remark 1 (`main.tex:938-940`) and
  (`main.tex:1938-1955`).
* Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2303_02826

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology Asymptotics
open scoped ENNReal NNReal Nat

/-! ### Multistream single-affected-stream extension (`main.tex:938-940`) -/

section MultistreamIsolation

/-- Joint pre-change periodic slot density across `M` independent streams `s : Fin M` with
stream-wise pre-change slot densities `f s : Fin T → 𝒳 → ℝ`. -/
def multistreamPreDensity {T M : ℕ} {𝒳 : Type*} (f : Fin M → Fin T → 𝒳 → ℝ) (i : Fin T)
    (x : Fin M → 𝒳) : ℝ :=
  ∏ s : Fin M, f s i (x s)

/-- Definitional unfolding of `multistreamPreDensity`. -/
theorem multistreamPreDensity_def {T M : ℕ} {𝒳 : Type*} (f : Fin M → Fin T → 𝒳 → ℝ) :
    multistreamPreDensity f = fun i x ↦ ∏ s : Fin M, f s i (x s) := rfl

/-- Pointwise evaluation of `multistreamPreDensity`. -/
@[simp, grind =]
theorem multistreamPreDensity_apply {T M : ℕ} {𝒳 : Type*} (f : Fin M → Fin T → 𝒳 → ℝ)
    (i : Fin T) (x : Fin M → 𝒳) :
    multistreamPreDensity f i x = ∏ s : Fin M, f s i (x s) := rfl

/-- Joint post-change periodic slot density when stream `ℓ : Fin M` switches to `g ℓ` while all
other streams `s ≠ ℓ` remain at `f s`. -/
def multistreamAffectedDensity {T M : ℕ} {𝒳 : Type*} (f g : Fin M → Fin T → 𝒳 → ℝ) (ℓ : Fin M)
    (i : Fin T) (x : Fin M → 𝒳) : ℝ :=
  ∏ s : Fin M, if s = ℓ then g s i (x s) else f s i (x s)

/-- Definitional unfolding of `multistreamAffectedDensity`. -/
theorem multistreamAffectedDensity_def {T M : ℕ} {𝒳 : Type*} (f g : Fin M → Fin T → 𝒳 → ℝ) :
    multistreamAffectedDensity f g =
      fun ℓ i x ↦ ∏ s : Fin M, if s = ℓ then g s i (x s) else f s i (x s) := rfl

/-- Pointwise evaluation of `multistreamAffectedDensity`. -/
@[simp, grind =]
theorem multistreamAffectedDensity_apply {T M : ℕ} {𝒳 : Type*} (f g : Fin M → Fin T → 𝒳 → ℝ)
    (ℓ : Fin M) (i : Fin T) (x : Fin M → 𝒳) :
    multistreamAffectedDensity f g ℓ i x =
      ∏ s : Fin M, if s = ℓ then g s i (x s) else f s i (x s) := rfl

private lemma isPosDensity_pi_prod {M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [SigmaFinite μ] {h : Fin M → 𝒳 → ℝ} (hh : ∀ s, IsPosDensity μ (h s)) :
    IsPosDensity (Measure.pi fun _ : Fin M ↦ μ) (fun x : Fin M → 𝒳 ↦ ∏ s : Fin M, h s (x s)) := by
  refine ⟨Finset.measurable_prod _ fun s _ ↦ (hh s).measurable.comp (measurable_pi_apply s),
    fun x ↦ Finset.prod_pos fun s _ ↦ (hh s).pos (x s), ?_⟩
  rw [show (fun x : Fin M → 𝒳 ↦ ENNReal.ofReal (∏ s : Fin M, h s (x s))) =
      fun x : Fin M → 𝒳 ↦ ∏ s : Fin M, ENNReal.ofReal (h s (x s)) from
    funext fun x ↦ ENNReal.ofReal_prod_of_nonneg fun s _ ↦ ((hh s).pos (x s)).le,
    TauCeti.lintegral_fintype_prod_eq_prod _ fun s ↦ (hh s).measurable.ennreal_ofReal]
  simp [fun s ↦ (hh s).lintegral_eq_one]

/-- The product pre-change density `multistreamPreDensity f i` is strictly positive and integrates
to `1` under `Measure.pi (fun _ : Fin M ↦ μ)`. -/
theorem isPosDensity_multistreamPreDensity {T M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [SigmaFinite μ] {f : Fin M → Fin T → 𝒳 → ℝ}
    (hf : ∀ s i, IsPosDensity μ (f s i)) (i : Fin T) :
    IsPosDensity (Measure.pi fun _ : Fin M ↦ μ) (multistreamPreDensity f i) :=
  isPosDensity_pi_prod fun s ↦ hf s i

/-- Each single-affected-stream post-change density `multistreamAffectedDensity f g ℓ i` is
strictly positive and integrates to `1` under `Measure.pi (fun _ : Fin M ↦ μ)`. -/
theorem isPosDensity_multistreamAffectedDensity {T M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [SigmaFinite μ] {f g : Fin M → Fin T → 𝒳 → ℝ}
    (hf : ∀ s i, IsPosDensity μ (f s i)) (hg : ∀ s i, IsPosDensity μ (g s i))
    (ℓ : Fin M) (i : Fin T) :
    IsPosDensity (Measure.pi fun _ : Fin M ↦ μ) (multistreamAffectedDensity f g ℓ i) := by
  refine isPosDensity_pi_prod (h := fun s x ↦ if s = ℓ then g s i x else f s i x) fun s ↦ ?_
  split_ifs <;> [exact hg s i; exact hf s i]

private lemma klDiv_pi_prod_eq_sum {M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [SigmaFinite μ] {h₁ h₂ : Fin M → 𝒳 → ℝ} (hh₁ : ∀ s, IsPosDensity μ (h₁ s))
    (hh₂ : ∀ s, IsPosDensity μ (h₂ s)) :
    klDiv (densityMeasure (Measure.pi fun _ : Fin M ↦ μ) (fun x ↦ ∏ s : Fin M, h₁ s (x s)))
        (densityMeasure (Measure.pi fun _ : Fin M ↦ μ) (fun x ↦ ∏ s : Fin M, h₂ s (x s))) =
      ∑ s : Fin M, klDiv (densityMeasure μ (h₁ s)) (densityMeasure μ (h₂ s)) := by
  have heq {h : Fin M → 𝒳 → ℝ} (hh : ∀ s, IsPosDensity μ (h s)) :
      densityMeasure (Measure.pi fun _ : Fin M ↦ μ) (fun x ↦ ∏ s : Fin M, h s (x s)) =
        Measure.pi fun s : Fin M ↦ densityMeasure μ (h s) := by
    let _ (s : Fin M) : IsProbabilityMeasure (densityMeasure μ (h s)) :=
      (hh s).isDensity.isProbabilityMeasure_densityMeasure
    rw [show (Measure.pi fun s : Fin M ↦ densityMeasure μ (h s)) =
        Measure.pi fun s : Fin M ↦ μ.withDensity (fun x ↦ ENNReal.ofReal (h s x)) by
      simp only [densityMeasure_def],
      TauCeti.pi_withDensity (fun _ : Fin M ↦ μ) (fun s ↦ (hh s).measurable.ennreal_ofReal),
      densityMeasure_def]
    congr 1; funext x; exact ENNReal.ofReal_prod_of_nonneg fun s _ ↦ ((hh s).pos (x s)).le
  let _ (s : Fin M) : IsProbabilityMeasure (densityMeasure μ (h₁ s)) :=
    (hh₁ s).isDensity.isProbabilityMeasure_densityMeasure
  let _ (s : Fin M) : IsProbabilityMeasure (densityMeasure μ (h₂ s)) :=
    (hh₂ s).isDensity.isProbabilityMeasure_densityMeasure
  rw [heq hh₁, heq hh₂, InformationTheory.klDiv_pi_eq_sum]

/-- Exact minimum pairwise KL separation `I^* = \min_{1 \le s \le M} I(g^{(s)} \| f^{(s)})` for the
multistream model in which at most one stream `s : Fin M` changes from `f s` to `g s`. -/
theorem multistream_minIsolationKLDiv_eq {T M : ℕ} [NeZero M] {𝒳 : Type*}
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ] {f g : Fin M → Fin T → 𝒳 → ℝ}
    (hf : ∀ s i, IsPosDensity μ (f s i)) (hg : ∀ s i, IsPosDensity μ (g s i)) :
    minIsolationKLDiv (Measure.pi fun _ : Fin M ↦ μ)
        (multistreamPreDensity f) (multistreamAffectedDensity f g) =
      Finset.univ.inf' Finset.univ_nonempty fun s : Fin M ↦ periodicKLDiv μ (g s) (f s) := by
  let μπ := Measure.pi fun _ : Fin M ↦ μ
  have h0 (ℓ : Fin M) : isolationKLDiv μπ (multistreamPreDensity f)
      (multistreamAffectedDensity f g) ℓ 0 = periodicKLDiv μ (g ℓ) (f ℓ) := by
    rw [isolationKLDiv_zero, periodicKLDiv_def, periodicKLDiv_def,
      multistreamAffectedDensity_def, multistreamPreDensity_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [klDiv_pi_prod_eq_sum (h₁ := fun s x ↦ if s = ℓ then g s i x else f s i x)
      (h₂ := fun s x ↦ f s i x) (fun s ↦ by split_ifs <;> [exact hg s i; exact hf s i])
      (fun s ↦ hf s i)]
    refine (Finset.sum_eq_single ℓ (fun s _ hsℓ ↦ by
      simp only [hsℓ, ↓reduceIte]
      let _ := (hf s i).isDensity.isProbabilityMeasure_densityMeasure; exact klDiv_self _)
      (fun h ↦ absurd (Finset.mem_univ ℓ) h)).trans (by simp)
  have hsucc (ℓ r : Fin M) (hrℓ : r ≠ ℓ) : isolationKLDiv μπ (multistreamPreDensity f)
      (multistreamAffectedDensity f g) ℓ r.succ =
      periodicKLDiv μ (g ℓ) (f ℓ) + periodicKLDiv μ (f r) (g r) := by
    rw [isolationKLDiv_succ, periodicKLDiv_def, periodicKLDiv_def, periodicKLDiv_def,
      ← ENNReal.add_div, ← Finset.sum_add_distrib, multistreamAffectedDensity_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [klDiv_pi_prod_eq_sum (h₁ := fun s x ↦ if s = ℓ then g s i x else f s i x)
      (h₂ := fun s x ↦ if s = r then g s i x else f s i x)
      (fun s ↦ by split_ifs <;> [exact hg s i; exact hf s i])
      (fun s ↦ by split_ifs <;> [exact hg s i; exact hf s i]),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
    refine congrArg₂ (· + ·) (by simp [hrℓ.symm]) ?_
    refine (Finset.sum_eq_single r (fun s hs hsr ↦ by
      have hsℓ : s ≠ ℓ := (Finset.mem_erase.mp hs).1
      simp only [hsℓ, hsr, ↓reduceIte]
      let _ := (hf s i).isDensity.isProbabilityMeasure_densityMeasure; exact klDiv_self _)
      (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hrℓ, Finset.mem_univ r⟩) h)).trans (by simp [hrℓ])
  rw [minIsolationKLDiv_def]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun ℓ _ ↦ le_antisymm
    ((Finset.inf'_le _ (Finset.mem_erase.mpr
      ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩)).trans_eq (h0 ℓ))
    (Finset.le_inf' _ _ fun m hm ↦ ?_)
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨r, rfl⟩
  · exact (h0 ℓ).symm.le
  · rw [hsucc ℓ r (fun h ↦ (Finset.mem_erase.mp hm).1 (congrArg Fin.succ h))]; exact le_self_add

/-- First-order asymptotic minimax optimality of joint detection-classification on the multistream
single-affected-stream model whenever `0 < I(g^{(s)} \| f^{(s)}) < \infty` for every stream `s`. -/
theorem multistream_jointIsolation_optimality {T M : ℕ} [NeZero T] [NeZero M] {𝒳 : Type*}
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ] {f g : Fin M → Fin T → 𝒳 → ℝ}
    (hf : ∀ s i, IsPosDensity μ (f s i)) (hg : ∀ s i, IsPosDensity μ (g s i))
    (hpos : ∀ s : Fin M, 0 < periodicKLDiv μ (g s) (f s))
    (hfin : ∀ s : Fin M, periodicKLDiv μ (g s) (f s) ≠ ⊤) :
    let μπ := Measure.pi fun _ : Fin M ↦ μ
    let g₀ := multistreamPreDensity f
    let g₁ := multistreamAffectedDensity f g
    IsAsymptoticIsolationAdmissible μπ g₀ g₁
      (fun β ↦ jointIsolationStoppingTime g₀ g₁ (Real.log (4 * (M : ℝ) * β)))
      (fun β ↦ jointIsolationDecision g₀ g₁ (Real.log (4 * (M : ℝ) * β))) ∧
    (∀ β : ℝ, maxWorstCaseLordenDelay μπ g₀ g₁
      (jointIsolationStoppingTime g₀ g₁ (Real.log (4 * (M : ℝ) * β))) < ⊤) ∧
    ((fun β : ℝ ↦ (maxWorstCaseLordenDelay μπ g₀ g₁
        (jointIsolationStoppingTime g₀ g₁ (Real.log (4 * (M : ℝ) * β)))).toReal)
      ~[atTop] fun β : ℝ ↦ Real.log β / (minIsolationKLDiv μπ g₀ g₁).toReal) := by
  have hI_eq := multistream_minIsolationKLDiv_eq hf hg
  have hpos' : 0 < minIsolationKLDiv (Measure.pi fun _ : Fin M ↦ μ)
      (multistreamPreDensity f) (multistreamAffectedDensity f g) := by
    rw [hI_eq, Finset.lt_inf'_iff]; exact fun s _ ↦ hpos s
  have hfin' : minIsolationKLDiv (Measure.pi fun _ : Fin M ↦ μ)
      (multistreamPreDensity f) (multistreamAffectedDensity f g) ≠ ⊤ := by
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun s : Fin M ↦ periodicKLDiv μ (g s) (f s))
    rw [hI_eq]; intro htop; exact hfin s (hs.symm.trans htop)
  have hopt := jointIsolation_asymptotic_optimality
    (isPosDensity_multistreamPreDensity hf) (isPosDensity_multistreamAffectedDensity hf hg)
    hpos' hfin'
  exact ⟨hopt.1, hopt.2.1, hopt.2.2.1⟩

end MultistreamIsolation

/-! ### Mexican-hat (Marr) wavelet four-class Gaussian benchmark (`main.tex:1938-1955`) -/

section MarrWaveletModel

/-- Continuous-time Mexican-hat (Marr) wavelet
`\psi(t) = \frac{2}{(9\pi)^{1/4}} (1 - t^2) e^{-t^2 / 2}`. -/
noncomputable def marrWavelet (t : ℝ) : ℝ :=
  (2 / (9 * Real.pi) ^ ((1 : ℝ) / 4)) * (1 - t ^ 2) * Real.exp (-t ^ 2 / 2)

/-- Definitional unfolding of `marrWavelet`. -/
theorem marrWavelet_def (t : ℝ) :
    marrWavelet t = (2 / (9 * Real.pi) ^ ((1 : ℝ) / 4)) * (1 - t ^ 2) * Real.exp (-t ^ 2 / 2) :=
  rfl

/-- Centered `100`-point sampling grid `t_i = (i - 50) / 10` for `i : Fin 100`. -/
noncomputable def marrGrid (i : Fin 100) : ℝ := ((i.1 : ℝ) - 50) / 10

/-- Definitional unfolding of `marrGrid`. -/
theorem marrGrid_def (i : Fin 100) : marrGrid i = ((i.1 : ℝ) - 50) / 10 := rfl

/-- Common additive Gaussian observation noise variance `\sigma^2 = 0.01 = 1/100`. -/
noncomputable def marrGaussianVar : ℝ≥0 := 1 / 100

/-- Definitional unfolding of `marrGaussianVar`. -/
theorem marrGaussianVar_def : marrGaussianVar = 1 / 100 := rfl

/-- Pre-change slot density `\mathcal{N}(\psi(t_i), 0.01)` on `ℝ` for the `T = 100` Mexican-hat
wavelet model. -/
noncomputable def marrPreChangeDensity (i : Fin 100) (x : ℝ) : ℝ :=
  gaussianPDFReal (marrWavelet (marrGrid i)) marrGaussianVar x

/-- Definitional unfolding of `marrPreChangeDensity`. -/
theorem marrPreChangeDensity_def (i : Fin 100) (x : ℝ) :
    marrPreChangeDensity i x = gaussianPDFReal (marrWavelet (marrGrid i)) marrGaussianVar x := rfl

/-- Post-change slot densities for the `M = 3` anomalous wavelet classes (`0`: shift up by `1/2`,
`1`: amplitude scaling by `2`, `2`: unit time delay `\psi(t_i - 1)`) with variance `0.01`. -/
noncomputable def marrPostChangeDensity (ℓ : Fin 3) (i : Fin 100) (x : ℝ) : ℝ :=
  match ℓ with
  | ⟨0, _⟩ => gaussianPDFReal (marrWavelet (marrGrid i) + 1 / 2) marrGaussianVar x
  | ⟨1, _⟩ => gaussianPDFReal (2 * marrWavelet (marrGrid i)) marrGaussianVar x
  | ⟨2, _⟩ => gaussianPDFReal (marrWavelet (marrGrid i - 1)) marrGaussianVar x

/-- Definitional unfolding of `marrPostChangeDensity`. -/
theorem marrPostChangeDensity_def (ℓ : Fin 3) (i : Fin 100) (x : ℝ) :
    marrPostChangeDensity ℓ i x =
      match ℓ with
      | ⟨0, _⟩ => gaussianPDFReal (marrWavelet (marrGrid i) + 1 / 2) marrGaussianVar x
      | ⟨1, _⟩ => gaussianPDFReal (2 * marrWavelet (marrGrid i)) marrGaussianVar x
      | ⟨2, _⟩ => gaussianPDFReal (marrWavelet (marrGrid i - 1)) marrGaussianVar x := rfl

private lemma marrGaussianVar_ne_zero : marrGaussianVar ≠ 0 := by rw [marrGaussianVar_def]; norm_num

private lemma isPosDensity_gaussianPDFReal_volume (m : ℝ) :
    IsPosDensity volume (gaussianPDFReal m marrGaussianVar) :=
  ⟨measurable_gaussianPDFReal m marrGaussianVar,
   fun x ↦ gaussianPDFReal_pos m marrGaussianVar x marrGaussianVar_ne_zero,
   lintegral_gaussianPDFReal_eq_one m marrGaussianVar_ne_zero⟩

private lemma densityMeasure_gaussianPDFReal_eq_gaussianReal (m : ℝ) :
    densityMeasure volume (gaussianPDFReal m marrGaussianVar) = gaussianReal m marrGaussianVar := by
  rw [gaussianReal_of_var_ne_zero m marrGaussianVar_ne_zero, densityMeasure_def]
  congr 1

private lemma marrWavelet_zero_bounds : 1 / 2 < marrWavelet 0 ∧ marrWavelet 0 < 1 := by
  rw [marrWavelet_def]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three; have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hbase_pos : 0 < 9 * Real.pi := by linarith
  have h2 : ((2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have h3 : ((3 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 3 := by
    have h0 : (0 : ℝ) ≤ 3 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  have hpow_gt : (2 : ℝ) < (9 * Real.pi) ^ ((1 : ℝ) / 4) :=
    h2 ▸ Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
  have hpow_lt : (9 * Real.pi) ^ ((1 : ℝ) / 4) < 3 :=
    h3 ▸ Real.rpow_lt_rpow hbase_pos.le (by linarith) (by norm_num)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_one (by positivity)).mpr (by linarith)⟩

private lemma marrWavelet_neg_one : marrWavelet (-1) = 0 := by rw [marrWavelet_def]; norm_num

/-- Positivity and finiteness of `minIsolationKLDiv` together with first-order asymptotic minimax
optimality of unwindowed and window-limited (`L_\beta = \lceil 1.1 \log \beta / I^* \rceil_+`)
joint detection-classification rules on the `T = 100`, `M = 3` Mexican-hat wavelet Gaussian model.
-/
theorem marrWavelet_jointIsolation_optimality :
    (∀ i, IsPosDensity volume (marrPreChangeDensity i)) ∧
    (∀ ℓ i, IsPosDensity volume (marrPostChangeDensity ℓ i)) ∧
    0 < minIsolationKLDiv volume marrPreChangeDensity marrPostChangeDensity ∧
    minIsolationKLDiv volume marrPreChangeDensity marrPostChangeDensity ≠ ⊤ ∧
    IsAsymptoticIsolationAdmissible volume marrPreChangeDensity marrPostChangeDensity
      (fun β ↦ jointIsolationStoppingTime marrPreChangeDensity marrPostChangeDensity
        (Real.log (4 * 3 * β)))
      (fun β ↦ jointIsolationDecision marrPreChangeDensity marrPostChangeDensity
        (Real.log (4 * 3 * β))) ∧
    ((fun β : ℝ ↦ (maxWorstCaseLordenDelay volume marrPreChangeDensity marrPostChangeDensity
        (jointIsolationStoppingTime marrPreChangeDensity marrPostChangeDensity
          (Real.log (4 * 3 * β)))).toReal)
      ~[atTop] fun β : ℝ ↦ Real.log β /
        (minIsolationKLDiv volume marrPreChangeDensity marrPostChangeDensity).toReal) ∧
    (let L : ℝ → ℕ := fun β ↦ ⌈(Real.log β /
        (minIsolationKLDiv volume marrPreChangeDensity marrPostChangeDensity).toReal) *
        (1 + 1 / 10)⌉₊;
      IsAsymptoticIsolationAdmissible volume marrPreChangeDensity marrPostChangeDensity
        (fun β ↦ windowJointIsolationStoppingTime marrPreChangeDensity marrPostChangeDensity
          (L β) (Real.log (4 * 3 * β)))
        (fun β ↦ windowJointIsolationDecision marrPreChangeDensity marrPostChangeDensity
          (L β) (Real.log (4 * 3 * β))) ∧
      ((fun β : ℝ ↦ (maxWorstCaseLordenDelay volume marrPreChangeDensity marrPostChangeDensity
          (windowJointIsolationStoppingTime marrPreChangeDensity marrPostChangeDensity
            (L β) (Real.log (4 * 3 * β)))).toReal)
        ~[atTop] fun β : ℝ ↦ Real.log β /
          (minIsolationKLDiv volume marrPreChangeDensity marrPostChangeDensity).toReal)) := by
  set f := marrPreChangeDensity; set g := marrPostChangeDensity
  have hg₀ : ∀ i, IsPosDensity volume (f i) := fun i ↦ by
    rw [show f i = gaussianPDFReal (marrWavelet (marrGrid i)) marrGaussianVar from
      funext (marrPreChangeDensity_def i)]; exact isPosDensity_gaussianPDFReal_volume _
  have hg : ∀ ℓ i, IsPosDensity volume (g ℓ i) := fun ℓ i ↦ by
    fin_cases ℓ
    · rw [show g ⟨0, by omega⟩ i =
        gaussianPDFReal (marrWavelet (marrGrid i) + 1 / 2) marrGaussianVar from
        funext (marrPostChangeDensity_def ⟨0, by omega⟩ i)]
      exact isPosDensity_gaussianPDFReal_volume _
    · rw [show g ⟨1, by omega⟩ i =
        gaussianPDFReal (2 * marrWavelet (marrGrid i)) marrGaussianVar from
        funext (marrPostChangeDensity_def ⟨1, by omega⟩ i)]
      exact isPosDensity_gaussianPDFReal_volume _
    · rw [show g ⟨2, by omega⟩ i =
        gaussianPDFReal (marrWavelet (marrGrid i - 1)) marrGaussianVar from
        funext (marrPostChangeDensity_def ⟨2, by omega⟩ i)]
      exact isPosDensity_gaussianPDFReal_volume _
  have hkl_slot (m₁ m₂ : ℝ) : klDiv (densityMeasure volume (gaussianPDFReal m₁ marrGaussianVar))
      (densityMeasure volume (gaussianPDFReal m₂ marrGaussianVar)) =
      ENNReal.ofReal ((m₁ - m₂) ^ 2 / (2 * (marrGaussianVar : ℝ))) := by
    rw [densityMeasure_gaussianPDFReal_eq_gaussianReal,
      densityMeasure_gaussianPDFReal_eq_gaussianReal,
      InformationTheory.klDiv_gaussianReal_same_var m₁ m₂ marrGaussianVar_ne_zero]
  let meanOf (m : Fin 4) (i : Fin 100) : ℝ := match m with
    | ⟨0, _⟩ => marrWavelet (marrGrid i) | ⟨1, _⟩ => marrWavelet (marrGrid i) + 1 / 2
    | ⟨2, _⟩ => 2 * marrWavelet (marrGrid i) | ⟨3, _⟩ => marrWavelet (marrGrid i - 1)
  have hregime (m : Fin 4) (i : Fin 100) :
      allRegimeDensity f g m i = gaussianPDFReal (meanOf m i) marrGaussianVar := by
    fin_cases m <;> rfl
  let i₅₀ : Fin 100 := ⟨50, by omega⟩
  have hg₅₀ : marrGrid i₅₀ = 0 := by simp [marrGrid_def, i₅₀]
  obtain ⟨hc_lo, hc_hi⟩ := marrWavelet_zero_bounds
  have hmean₅₀_inj : Function.Injective (fun m : Fin 4 ↦ meanOf m i₅₀) := by
    intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;>
      simp only [meanOf, hg₅₀, zero_sub, marrWavelet_neg_one] at h <;> first | rfl | linarith
  have hpos_pair (ℓ : Fin 3) (m : Fin 4) (hm : m ≠ ℓ.succ) :
      0 < isolationKLDiv volume f g ℓ m := by
    rw [isolationKLDiv_def, periodicKLDiv_def]
    refine ENNReal.div_pos ?_ (ENNReal.natCast_ne_top 100)
    have hlt : 0 < klDiv (densityMeasure volume (g ℓ i₅₀))
        (densityMeasure volume (allRegimeDensity f g m i₅₀)) := by
      have hℓ_eq : g ℓ i₅₀ = gaussianPDFReal (meanOf ℓ.succ i₅₀) marrGaussianVar := by
        fin_cases ℓ <;> rfl
      rw [hℓ_eq, hregime m i₅₀, hkl_slot, ENNReal.ofReal_pos]
      have hsq : 0 < (meanOf ℓ.succ i₅₀ - meanOf m i₅₀) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hm (hmean₅₀_inj h.symm))
      have hv : (0 : ℝ) < (marrGaussianVar : ℝ) :=
        NNReal.coe_pos.mpr (by rw [marrGaussianVar_def]; norm_num)
      positivity
    exact (hlt.trans_le (Finset.single_le_sum
      (f := fun i : Fin 100 ↦ klDiv (densityMeasure volume (g ℓ i))
        (densityMeasure volume (allRegimeDensity f g m i)))
      (fun _ _ ↦ zero_le) (Finset.mem_univ i₅₀))).ne'
  have hfin_pair (ℓ : Fin 3) (m : Fin 4) : isolationKLDiv volume f g ℓ m ≠ ⊤ := by
    rw [isolationKLDiv_def, periodicKLDiv_ne_top_iff]; intro i
    have hℓ_eq : g ℓ i = gaussianPDFReal (meanOf ℓ.succ i) marrGaussianVar := by
      fin_cases ℓ <;> rfl
    rw [hℓ_eq, hregime m i, hkl_slot]; exact ENNReal.ofReal_ne_top
  obtain ⟨ℓ₀, m₀, hm₀_ne, hm₀_eq⟩ := exists_eq_minIsolationKLDiv volume f g
  have hpos : 0 < minIsolationKLDiv volume f g := hm₀_eq ▸ hpos_pair ℓ₀ m₀ hm₀_ne
  have hfin : minIsolationKLDiv volume f g ≠ ⊤ := hm₀_eq ▸ hfin_pair ℓ₀ m₀
  have hunw := jointIsolation_asymptotic_optimality hg₀ hg hpos hfin
  have hL := (liminf_window_div_log_gt (g₀ := f) (ε := 1 / 10) hpos hfin (by norm_num)).1
  have hwin := windowJointIsolation_asymptotic_optimality hg₀ hg hpos hfin hL
  refine ⟨hg₀, hg, hpos, hfin, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using hunw.1
  · simpa only [Nat.cast_ofNat] using hunw.2.2.1
  · dsimp only
    exact ⟨by simpa only [Nat.cast_ofNat] using hwin.1,
      by simpa only [Nat.cast_ofNat] using hwin.2.2.1⟩

end MarrWaveletModel

end Papers.arxiv_2303_02826
