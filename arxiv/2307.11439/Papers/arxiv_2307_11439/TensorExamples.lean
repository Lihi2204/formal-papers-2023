module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2307_11439.TensorModel

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Ginibre and Diluted Random Tensor Examples

Real and complex Ginibre random tensors (`\label{Example}`, item 1), finite-$N$ diluted measures
(`\eqref{ConvexDistr}`), standard-axioms refutation of the literal normalization in
`\eqref{ConvexDistr}` and of constant $p_N = 1/3$ under $(N^k p_N)^{-1/2}$ scaling, and the
repaired diluted random tensor theorem (`\label{Example}`, item 2).

## Main declarations

- `realGinibreMeasure`, `realGinibreTensor`, `isRandomTensorModel_realGinibre`,
  `complexGinibreMeasure`, `complexGinibreTensor`, `isRandomTensorModel_complexGinibre`:
  repaired order-$2k$ ($N^{k/2}$-normalized) real and complex Ginibre random tensors.
- `realGinibreLiteralTensor`, `complexGinibreLiteralTensor`, `not_example1_literal_sqrtN`:
  standard-Lean-axioms disproof showing literal $\sqrt{N}$ Ginibre scaling fails
  `IsRandomTensorModel` for every $k \ge 2$.
- `dilutedMeasure`, `isProbabilityMeasure_dilutedMeasure`, `integrable_dilutedMeasure`,
  `integral_dilutedMeasure`, `integral_norm_sq_pos_of_singleton_zero`: diluted measure
  $(1 - p)\delta_0 + p\mu$ and positivity of $\int \|y\|^2\,d\mu$ when $\mu(\{0\}) = 0$.
- `dilutedTensorMeasure`, `dilutedTensor`, `dilutedLiteralSigma`, `dilutedLiteralTensor`:
  diluted tensor ensembles under repaired $(N^k p_N)^{-1/2}$ and literal $\sigma_N^{-2}$
  normalizations.
- `not_example2_literal_normalization`: standard-Lean-axioms disproof of both the literal
  $\sigma_N^{-2}$ scaling in `\eqref{ConvexDistr}` and constant $p_N = 1/3$ without $p_N \to 0$.
- `isRandomTensorModel_diluted`, `isRandomTensorModel_diluted_of_singleton_zero`: repaired
  diluted random tensor theorem under $p_N \to 0 \lor \int y\,d\mu = 0$.

## Source correspondence

Formalizes Example `\label{Example}` (items 1 and 2, `\eqref{ConvexDistr}`) of
`arXiv:2307.11439v1`.

## Formalization Notes

In Example `\label{Example}`, item 1 (`tensor-hyper.tex:135`) states the matrix-case scaling
$\sqrt{N} M_N$ rather than the order-$2k$ scaling $N^{k/2} M_N$ required for `Hypothesis`
`\ref{TensorModel}`; see `not_example1_literal_sqrtN` for the disproof at $k \ge 2$. In item 2
(`\eqref{ConvexDistr}`), the literal scaling $\sigma_N^{-2}(x - \alpha p_N)$ with
$\sigma_N = N^k p_N(\beta^2 - |\alpha|^2 p_N)$ yields $N^k \mathbb{E}[|m_N|^2] =
\sigma_N^{-3} \to 0$ rather than $\beta^2$, and even under the intended $(N^k p_N)^{-1/2}$
scaling the limit is $(\beta^2 - p_\infty|\alpha|^2, \mathbb{E}[y^2] - p_\infty\alpha^2)$
unless $p_N \to 0$ or $\alpha = 0$; see `not_example2_literal_normalization` and
`isRandomTensorModel_diluted`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2307_11439

section PiModelHelper

private lemma integral_eval_pi {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    (ν : Measure α) [IsProbabilityMeasure ν] (idx : ι) {f : α → E}
    (hf : AEStronglyMeasurable f ν) :
    ∫ ω : ι → α, f (ω idx) ∂(Measure.pi fun _ ↦ ν) = ∫ x, f x ∂ν := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ ν) idx
  have hf' : AEStronglyMeasurable f (Measure.map (Function.eval idx) (Measure.pi fun _ ↦ ν)) := by
    rwa [hmp.map_eq]
  have hmap := integral_map (μ := Measure.pi fun _ : ι ↦ ν) (φ := Function.eval idx)
    (f := f) (measurable_pi_apply idx).aemeasurable hf'
  rw [hmp.map_eq] at hmap
  exact hmap.symm

private lemma isRandomTensorModel_pi {α : Type*} [MeasurableSpace α]
    (ν : ℕ → Measure α) [∀ N, IsProbabilityMeasure (ν N)]
    {k : ℕ} (f : ℕ → α → ℂ) (hf_meas : ∀ N, Measurable (f N))
    (c : ℝ) (c' : ℂ)
    (hcent : ∀ N, ∫ x, f N x ∂(ν N) = 0)
    (hmom : ∀ N ℓ : ℕ, Integrable (fun x ↦ ‖f N x‖ ^ ℓ) (ν N))
    (hc_pos : 0 < c)
    (habs : Tendsto (fun N : ℕ ↦ if 0 < N then
      (N : ℝ) ^ k * ∫ x, ‖f N x‖ ^ 2 ∂(ν N) else 0) atTop (𝓝 c))
    (hsq : Tendsto (fun N : ℕ ↦ if 0 < N then
      (N : ℂ) ^ k * ∫ x, (f N x) ^ 2 ∂(ν N) else 0) atTop (𝓝 c'))
    (hhigher : ∀ ℓ₁ ℓ₂ : ℕ, 2 < ℓ₁ + ℓ₂ →
      Tendsto (fun N : ℕ ↦ if 0 < N then
        (N : ℂ) ^ k * ∫ x, (f N x) ^ ℓ₁ * star (f N x) ^ ℓ₂ ∂(ν N) else 0) atTop (𝓝 0)) :
    IsRandomTensorModel (fun N ↦ Measure.pi fun _ : Fin (2 * k) → Fin N ↦ ν N) k
      (fun N ω idx ↦ f N (ω idx)) c c' :=
  { isProb := fun _ ↦ inferInstance
    indep := fun N ↦ iIndepFun_pi (X := fun _ x ↦ f N x) fun _ ↦ (hf_meas N).aemeasurable
    identDistrib := fun N idx₁ idx₂ ↦
      ({ aemeasurable_fst := (measurable_pi_apply idx₁).aemeasurable
         aemeasurable_snd := (measurable_pi_apply idx₂).aemeasurable
         map_eq := by
           rw [(measurePreserving_eval (fun _ : Fin (2 * k) → Fin N ↦ ν N) idx₁).map_eq,
             (measurePreserving_eval (fun _ : Fin (2 * k) → Fin N ↦ ν N) idx₂).map_eq] } :
        IdentDistrib (Function.eval idx₁) (Function.eval idx₂)
          (Measure.pi fun _ : Fin (2 * k) → Fin N ↦ ν N)
          (Measure.pi fun _ : Fin (2 * k) → Fin N ↦ ν N)).comp (hf_meas N)
    aestronglyMeasurable_m := fun N idx ↦
      ((hf_meas N).comp (measurable_pi_apply idx)).aestronglyMeasurable
    centered := fun N idx ↦ by
      rw [integral_eval_pi (ν N) idx (hf_meas N).aestronglyMeasurable, hcent N]
    integrable_norm_pow := fun N idx ℓ ↦
      let hmp := measurePreserving_eval (fun _ : Fin (2 * k) → Fin N ↦ ν N) idx
      hmp.integrable_comp_of_integrable (g := fun x ↦ ‖f N x‖ ^ ℓ) (hmom N ℓ)
    hc_pos := hc_pos
    tendsto_abs_sq := habs.congr fun N ↦ by
      by_cases hN : 0 < N
      · simp only [hN, ↓reduceIte, ↓reduceDIte]
        rw [integral_eval_pi (ν N) ((fun _ ↦ ⟨0, hN⟩) : Fin (2 * k) → Fin N)
          ((hf_meas N).norm.pow_const 2).aestronglyMeasurable]
      · simp [hN]
    tendsto_sq := hsq.congr fun N ↦ by
      by_cases hN : 0 < N
      · simp only [hN, ↓reduceIte, ↓reduceDIte]
        rw [integral_eval_pi (ν N) ((fun _ ↦ ⟨0, hN⟩) : Fin (2 * k) → Fin N)
          ((hf_meas N).pow_const 2).aestronglyMeasurable]
      · simp [hN]
    tendsto_higher := fun ℓ₁ ℓ₂ hℓ ↦ (hhigher ℓ₁ ℓ₂ hℓ).congr fun N ↦ by
      by_cases hN : 0 < N
      · simp only [hN, ↓reduceIte, ↓reduceDIte]
        have hm : Measurable (fun x ↦ (f N x) ^ ℓ₁ * star (f N x) ^ ℓ₂) :=
          ((hf_meas N).pow_const ℓ₁).mul
            ((Complex.continuous_conj.measurable.comp (hf_meas N)).pow_const ℓ₂)
        rw [integral_eval_pi (ν N) ((fun _ ↦ ⟨0, hN⟩) : Fin (2 * k) → Fin N)
          hm.aestronglyMeasurable]
      · simp [hN] }

end PiModelHelper

section GinibreEnsembles

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv : Var[fun x : ℝ ↦ x; gaussianReal (0 : ℝ) 1] = 1 := by
    simp [variance_fun_id_gaussianReal]
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simpa [integral_id_gaussianReal] using hv

private lemma integrable_abs_pow_gaussianReal (ℓ : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ ℓ) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs] using
    (memLp_id_gaussianReal (μ := 0) (v := 1) ℓ).integrable_norm_pow'

/-- Product standard real Gaussian measure on the entries of a $2k$-tensor. -/
noncomputable def realGinibreMeasure (k N : ℕ) : Measure ((Fin (2 * k) → Fin N) → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

theorem realGinibreMeasure_def (k N : ℕ) :
    realGinibreMeasure k N = Measure.pi fun _ ↦ gaussianReal 0 1 := by
  rw [realGinibreMeasure]

/-- Real Ginibre random tensor of order $2k$ scaled by $N^{-k/2}$. -/
noncomputable def realGinibreTensor (k N : ℕ) :
    ((Fin (2 * k) → Fin N) → ℝ) → (Fin (2 * k) → Fin N) → ℂ :=
  fun ω idx ↦ (((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (ω idx : ℂ)

theorem realGinibreTensor_def (k N : ℕ) :
    realGinibreTensor k N =
      fun ω idx ↦ (((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (ω idx : ℂ) := by
  funext ω idx; rw [realGinibreTensor]

@[simp]
theorem realGinibreTensor_apply (k N : ℕ) (ω : (Fin (2 * k) → Fin N) → ℝ)
    (idx : Fin (2 * k) → Fin N) :
    realGinibreTensor k N ω idx = (((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (ω idx : ℂ) := by
  rw [realGinibreTensor_def]

/-- The real Ginibre random tensor of order $2k$ satisfies `IsRandomTensorModel` with parameter
$(1, 1)$ for every $k \ge 1$. -/
theorem isRandomTensorModel_realGinibre {k : ℕ} (hk : 1 ≤ k) :
    IsRandomTensorModel (realGinibreMeasure k) k (realGinibreTensor k) 1 1 := by
  let s : ℕ → ℝ := fun N ↦ (Real.sqrt ((N : ℝ) ^ k))⁻¹
  refine isRandomTensorModel_pi (fun _ ↦ gaussianReal 0 1)
    (fun N x ↦ ((s N : ℝ) : ℂ) * (x : ℂ)) (fun _ ↦ by fun_prop) 1 1 ?_ ?_ zero_lt_one ?_ ?_ ?_
  · intro N
    have h0 : ∫ x : ℝ, (x : ℂ) ∂(gaussianReal 0 1) =
        ((∫ x : ℝ, x ∂(gaussianReal 0 1) : ℝ) : ℂ) := integral_ofReal
    rw [integral_const_mul, h0, integral_id_gaussianReal, Complex.ofReal_zero, mul_zero]
  · intro N ℓ
    simpa [s, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] using
      (integrable_abs_pow_gaussianReal ℓ).const_mul (|s N| ^ ℓ)
  · refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) tendsto_const_nhds
    have hpos : 0 < N := by omega
    have hs_nn : 0 ≤ s N := by positivity
    simp only [hpos, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nn,
      Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul, integral_sq_gaussianReal_zero_one,
      mul_one]
    have hs_sq : s N ^ 2 = ((N : ℝ) ^ k)⁻¹ := by
      dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by positivity)]
    rw [hs_sq, mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega)))]
  · refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) tendsto_const_nhds
    have hpos : 0 < N := by omega
    simp only [hpos, ↓reduceIte, mul_pow, integral_const_mul]
    have hfn : (fun x : ℝ ↦ (x : ℂ) ^ 2) = fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) := by
      funext x; simp
    have hof : ∫ x : ℝ, ((x ^ 2 : ℝ) : ℂ) ∂(gaussianReal 0 1) =
        ((∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) : ℝ) : ℂ) := integral_ofReal
    have hs_sq : s N ^ 2 = ((N : ℝ) ^ k)⁻¹ := by
      dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by positivity)]
    rw [hfn, hof, integral_sq_gaussianReal_zero_one, Complex.ofReal_one, mul_one,
      ← Complex.ofReal_pow, hs_sq, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega)))]
  · intro ℓ₁ ℓ₂ hℓ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C : ℝ := ∫ x : ℝ, |x| ^ (ℓ₁ + ℓ₂) ∂(gaussianReal 0 1)
    have hC_lim : Tendsto (fun N : ℕ ↦ s N * C) atTop (𝓝 (0 * C)) :=
      ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        ((tendsto_pow_atTop (by omega : k ≠ 0)).comp tendsto_natCast_atTop_atTop))).mul_const C)
    rw [zero_mul] at hC_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hC_lim
    have hpos : 0 < N := by omega
    have hs_nn : 0 ≤ s N := by positivity
    have hs_le : s N ≤ 1 := inv_le_one_of_one_le₀
      ((Real.le_sqrt (by positivity) (by positivity)).mpr (by
        rw [one_pow]; exact one_le_pow₀ (by exact_mod_cast hN)))
    have hpow_le : s N ^ (ℓ₁ + ℓ₂) ≤ s N ^ 3 := pow_le_pow_of_le_one hs_nn hs_le (by omega)
    have hint_nn : 0 ≤ C := integral_nonneg fun _ ↦ by positivity
    simp only [hpos, ↓reduceIte, norm_mul, norm_pow, Complex.norm_natCast]
    have hbd : ‖∫ x : ℝ, (((s N : ℂ) * (x : ℂ)) ^ ℓ₁ * star ((s N : ℂ) * (x : ℂ)) ^ ℓ₂)
          ∂(gaussianReal 0 1)‖ ≤ s N ^ (ℓ₁ + ℓ₂) * C := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      have hfn : (fun x : ℝ ↦ ‖((s N : ℂ) * (x : ℂ)) ^ ℓ₁ *
            star ((s N : ℂ) * (x : ℂ)) ^ ℓ₂‖) =
          fun x : ℝ ↦ s N ^ (ℓ₁ + ℓ₂) * |x| ^ (ℓ₁ + ℓ₂) := by
        funext x
        rw [norm_mul, norm_pow, norm_pow, norm_star, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hs_nn, Real.norm_eq_abs, mul_pow, mul_pow]
        rw [show s N ^ ℓ₁ * |x| ^ ℓ₁ * (s N ^ ℓ₂ * |x| ^ ℓ₂) =
            (s N ^ ℓ₁ * s N ^ ℓ₂) * (|x| ^ ℓ₁ * |x| ^ ℓ₂) by ring, ← pow_add, ← pow_add]
      rw [hfn, integral_const_mul]
    have hs_sq : s N ^ 2 = ((N : ℝ) ^ k)⁻¹ := by
      dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by positivity)]
    calc (N : ℝ) ^ k * ‖∫ x : ℝ, (((s N : ℂ) * (x : ℂ)) ^ ℓ₁ *
            star ((s N : ℂ) * (x : ℂ)) ^ ℓ₂) ∂(gaussianReal 0 1)‖
        ≤ (N : ℝ) ^ k * (s N ^ (ℓ₁ + ℓ₂) * C) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ ≤ (N : ℝ) ^ k * (s N ^ 3 * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hint_nn) (by positivity)
      _ = ((N : ℝ) ^ k * (s N) ^ 2) * (s N * C) := by ring
      _ = s N * C := by
          rw [hs_sq, mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))), one_mul]

/-- Product of two independent standard real Gaussian measures on $\mathbb{R} \times \mathbb{R}$
over all $2k$-tensor indices. -/
noncomputable def complexGinibreMeasure (k N : ℕ) :
    Measure ((Fin (2 * k) → Fin N) → ℝ × ℝ) :=
  Measure.pi fun _ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)

theorem complexGinibreMeasure_def (k N : ℕ) :
    complexGinibreMeasure k N =
      Measure.pi fun _ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [complexGinibreMeasure]

/-- Complex Ginibre random tensor of order $2k$ scaled by $(2N^k)^{-1/2}$. -/
noncomputable def complexGinibreTensor (k N : ℕ) :
    ((Fin (2 * k) → Fin N) → ℝ × ℝ) → (Fin (2 * k) → Fin N) → ℂ :=
  fun ω idx ↦
    (((Real.sqrt (2 * (N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * ((ω idx).1 + Complex.I * (ω idx).2)

theorem complexGinibreTensor_def (k N : ℕ) :
    complexGinibreTensor k N = fun ω idx ↦
      (((Real.sqrt (2 * (N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * ((ω idx).1 + Complex.I * (ω idx).2) := by
  funext ω idx; rw [complexGinibreTensor]

@[simp]
theorem complexGinibreTensor_apply (k N : ℕ) (ω : (Fin (2 * k) → Fin N) → ℝ × ℝ)
    (idx : Fin (2 * k) → Fin N) :
    complexGinibreTensor k N ω idx =
      (((Real.sqrt (2 * (N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) *
        ((ω idx).1 + Complex.I * (ω idx).2) := by
  rw [complexGinibreTensor_def]

private lemma integrable_stdComplex_norm_pow (ℓ : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ^ ℓ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ^ ℓ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by fun_prop
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (2 : ℝ) ^ ℓ * (|p.1| ^ ℓ + |p.2| ^ ℓ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (((integrable_abs_pow_gaussianReal ℓ).comp_fst (gaussianReal 0 1)).add
      ((integrable_abs_pow_gaussianReal ℓ).comp_snd (gaussianReal 0 1))).const_mul _
  refine hdom.mono' hm (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ |p.1| + |p.2| := by
    calc ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖
        ≤ ‖(p.1 : ℂ)‖ + ‖Complex.I * (p.2 : ℂ)‖ := norm_add_le _ _
      _ = |p.1| + |p.2| := by simp [Complex.norm_real, Real.norm_eq_abs]
  have h2 : |p.1| + |p.2| ≤ 2 * max |p.1| |p.2| := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ^ ℓ
      ≤ (2 * max |p.1| |p.2|) ^ ℓ := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) ℓ
    _ = 2 ^ ℓ * (max |p.1| |p.2|) ^ ℓ := mul_pow _ _ _
    _ ≤ 2 ^ ℓ * (|p.1| ^ ℓ + |p.2| ^ ℓ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total |p.1| |p.2| with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

/-- The complex Ginibre random tensor of order $2k$ satisfies `IsRandomTensorModel` with
parameter $(1, 0)$ for every $k \ge 1$. -/
theorem isRandomTensorModel_complexGinibre {k : ℕ} (hk : 1 ≤ k) :
    IsRandomTensorModel (complexGinibreMeasure k) k (complexGinibreTensor k) 1 0 := by
  let ν₁ := gaussianReal (0 : ℝ) 1
  let ν₂ := ν₁.prod ν₁
  let z : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
  let s : ℕ → ℝ := fun N ↦ (Real.sqrt (2 * (N : ℝ) ^ k))⁻¹
  have hmean1 : ∫ x : ℝ, (x : ℂ) ∂ν₁ = 0 := by
    have hof : ∫ x : ℝ, (x : ℂ) ∂ν₁ = ((∫ x : ℝ, x ∂ν₁ : ℝ) : ℂ) := integral_ofReal
    rw [hof, show ν₁ = gaussianReal 0 1 from rfl, integral_id_gaussianReal, Complex.ofReal_zero]
  have hz_int1 : Integrable z ν₂ := by
    refine (integrable_stdComplex_norm_pow 1).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    simp [z]
  have hz_cent : ∫ p : ℝ × ℝ, z p ∂ν₂ = 0 := by
    rw [integral_prod z hz_int1]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, z (x, y) ∂ν₁ = (x : ℂ) := fun x ↦ by
      have hint : Integrable (fun y : ℝ ↦ (y : ℂ)) ν₁ :=
        ((integrable_abs_pow_gaussianReal 1).mono' (by fun_prop)
          (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])).congr (ae_of_all _ fun _ ↦ rfl)
      rw [show (fun y : ℝ ↦ z (x, y)) = fun y : ℝ ↦ (x : ℂ) + Complex.I * (y : ℂ) from rfl,
        integral_add (integrable_const _) (hint.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, hmean1, mul_zero, add_zero]
    simp_rw [hinner]
    exact hmean1
  have hz_abs_sq : ∫ p : ℝ × ℝ, ‖z p‖ ^ 2 ∂ν₂ = 2 := by
    have hfn : (fun p : ℝ × ℝ ↦ ‖z p‖ ^ 2) = fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
      funext p
      have hnsq : ‖z p‖ ^ 2 = Complex.normSq (z p) := (Complex.normSq_eq_norm_sq (z p)).symm
      rw [hnsq]; simp [z, Complex.normSq_apply, sq]
    have hp1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) ν₂ := by
      simpa [sq_abs] using (integrable_abs_pow_gaussianReal 2).comp_fst ν₁
    have hp2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) ν₂ := by
      simpa [sq_abs] using (integrable_abs_pow_gaussianReal 2).comp_snd ν₁
    rw [hfn, integral_add hp1 hp2, integral_prod _ hp1, integral_prod _ hp2]
    simp only [ν₁, integral_const, probReal_univ, one_smul, integral_sq_gaussianReal_zero_one]
    norm_num
  have hz_sq : ∫ p : ℝ × ℝ, (z p) ^ 2 ∂ν₂ = 0 := by
    have hfn : (fun p : ℝ × ℝ ↦ (z p) ^ 2) =
        fun p : ℝ × ℝ ↦ ((p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2) +
          2 * Complex.I * ((p.1 : ℂ) * (p.2 : ℂ)) := by
      funext p; simp only [z]; ring_nf; simp [Complex.I_sq]; ring
    have hp1c : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ 2) ν₂ := by
      have h1 : Integrable (fun x : ℝ ↦ (x : ℂ) ^ 2) ν₁ := by
        simpa using (integrable_abs_pow_gaussianReal 2).mono' (by fun_prop)
          (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])
      exact h1.comp_fst ν₁
    have hp2c : Integrable (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ 2) ν₂ := by
      have h2 : Integrable (fun x : ℝ ↦ (x : ℂ) ^ 2) ν₁ := by
        simpa using (integrable_abs_pow_gaussianReal 2).mono' (by fun_prop)
          (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])
      exact h2.comp_snd ν₁
    have hp12 : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (p.2 : ℂ)) ν₂ :=
      (integrable_stdComplex_norm_pow 2).mono' (by fun_prop) (ae_of_all _ fun p ↦ by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have hnsq : ‖z p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq]; simp [z, Complex.normSq_apply, sq]
        dsimp only [z] at hnsq
        rw [hnsq]
        nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg (|p.1| - |p.2|)])
    have hsub : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2) ν₂ := hp1c.sub hp2c
    have hmul : Integrable (fun p : ℝ × ℝ ↦ 2 * Complex.I * ((p.1 : ℂ) * (p.2 : ℂ))) ν₂ :=
      hp12.const_mul _
    rw [hfn, integral_add hsub hmul, integral_sub hp1c hp2c, integral_const_mul,
      integral_prod _ hp1c, integral_prod _ hp2c,
      integral_prod_mul (fun x : ℝ ↦ (x : ℂ)) (fun y : ℝ ↦ (y : ℂ))]
    have hsq1 : ∫ x : ℝ, (x : ℂ) ^ 2 ∂ν₁ = 1 := by
      have hfn1 : (fun x : ℝ ↦ (x : ℂ) ^ 2) = fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) := by
        funext x; simp
      have hof : ∫ x : ℝ, ((x ^ 2 : ℝ) : ℂ) ∂ν₁ = ((∫ x : ℝ, x ^ 2 ∂ν₁ : ℝ) : ℂ) :=
        integral_ofReal
      rw [hfn1, hof, show ν₁ = gaussianReal 0 1 from rfl,
        integral_sq_gaussianReal_zero_one, Complex.ofReal_one]
    simp only [integral_const, probReal_univ, one_smul, hsq1, hmean1]
    ring
  refine isRandomTensorModel_pi (fun _ ↦ ν₂) (fun N p ↦ ((s N : ℝ) : ℂ) * z p)
    (fun _ ↦ by fun_prop) 1 0 ?_ ?_ zero_lt_one ?_ ?_ ?_
  · intro N; rw [integral_const_mul, hz_cent, mul_zero]
  · intro N ℓ
    simpa [s, norm_mul, Complex.norm_real, mul_pow] using
      (integrable_stdComplex_norm_pow ℓ).const_mul (|s N| ^ ℓ)
  · refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) tendsto_const_nhds
    have hpos : 0 < N := by omega
    have hs_nn : 0 ≤ s N := by positivity
    simp only [hpos, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nn, mul_pow,
      integral_const_mul, hz_abs_sq]
    have hs_sq : s N ^ 2 = (2 * (N : ℝ) ^ k)⁻¹ := by
      dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hN0 : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
    rw [hs_sq]
    field_simp
  · refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) tendsto_const_nhds
    have hpos : 0 < N := by omega
    simp only [hpos, ↓reduceIte, mul_pow, integral_const_mul, hz_sq, mul_zero]
  · intro ℓ₁ ℓ₂ hℓ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C : ℝ := ∫ p : ℝ × ℝ, ‖z p‖ ^ (ℓ₁ + ℓ₂) ∂ν₂
    have hs_lim : Tendsto s atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (((tendsto_pow_atTop (by omega : k ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          zero_lt_two))
    have hC_lim : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * s N * C) atTop (𝓝 ((1 / 2 : ℝ) * 0 * C)) :=
      (hs_lim.const_mul (1 / 2 : ℝ)).mul_const C
    rw [mul_zero, zero_mul] at hC_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hC_lim
    have hpos : 0 < N := by omega
    have hs_nn : 0 ≤ s N := by positivity
    have hs_le : s N ≤ 1 := inv_le_one_of_one_le₀
      ((Real.le_sqrt (by positivity) (by positivity)).mpr (by
        rw [one_pow]
        have h1 : (1 : ℝ) ≤ (N : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hN)
        linarith))
    have hpow_le : s N ^ (ℓ₁ + ℓ₂) ≤ s N ^ 3 := pow_le_pow_of_le_one hs_nn hs_le (by omega)
    have hint_nn : 0 ≤ C := integral_nonneg fun _ ↦ by positivity
    simp only [hpos, ↓reduceIte, norm_mul, norm_pow, Complex.norm_natCast]
    have hbd : ‖∫ p : ℝ × ℝ, (((s N : ℂ) * z p) ^ ℓ₁ * star ((s N : ℂ) * z p) ^ ℓ₂) ∂ν₂‖ ≤
        s N ^ (ℓ₁ + ℓ₂) * C := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      have hfn : (fun p : ℝ × ℝ ↦ ‖((s N : ℂ) * z p) ^ ℓ₁ * star ((s N : ℂ) * z p) ^ ℓ₂‖) =
          fun p : ℝ × ℝ ↦ s N ^ (ℓ₁ + ℓ₂) * ‖z p‖ ^ (ℓ₁ + ℓ₂) := by
        funext p
        rw [norm_mul, norm_pow, norm_pow, norm_star, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs_nn, mul_pow, mul_pow]
        rw [show s N ^ ℓ₁ * ‖z p‖ ^ ℓ₁ * (s N ^ ℓ₂ * ‖z p‖ ^ ℓ₂) =
            (s N ^ ℓ₁ * s N ^ ℓ₂) * (‖z p‖ ^ ℓ₁ * ‖z p‖ ^ ℓ₂) by ring, ← pow_add, ← pow_add]
      rw [hfn, integral_const_mul]
    have hs_sq : s N ^ 2 = (2 * (N : ℝ) ^ k)⁻¹ := by
      dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hN0 : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
    calc (N : ℝ) ^ k * ‖∫ p : ℝ × ℝ, (((s N : ℂ) * z p) ^ ℓ₁ *
            star ((s N : ℂ) * z p) ^ ℓ₂) ∂ν₂‖
        ≤ (N : ℝ) ^ k * (s N ^ (ℓ₁ + ℓ₂) * C) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ ≤ (N : ℝ) ^ k * (s N ^ 3 * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hint_nn) (by positivity)
      _ = ((N : ℝ) ^ k * (s N) ^ 2) * (s N * C) := by ring
      _ = (1 / 2 : ℝ) * s N * C := by rw [hs_sq]; field_simp

/-- Literal $\sqrt{N}$-normalized real Ginibre tensor as written in `\label{Example}` item 1
(`tensor-hyper.tex:135`): $N^{-1/2} G_N$. -/
noncomputable def realGinibreLiteralTensor (k N : ℕ) :
    ((Fin (2 * k) → Fin N) → ℝ) → (Fin (2 * k) → Fin N) → ℂ :=
  fun ω idx ↦ (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (ω idx : ℂ)

theorem realGinibreLiteralTensor_def (k N : ℕ) :
    realGinibreLiteralTensor k N =
      fun ω idx ↦ (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (ω idx : ℂ) := by
  funext ω idx; rw [realGinibreLiteralTensor]

@[simp]
theorem realGinibreLiteralTensor_apply (k N : ℕ) (ω : (Fin (2 * k) → Fin N) → ℝ)
    (idx : Fin (2 * k) → Fin N) :
    realGinibreLiteralTensor k N ω idx = (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (ω idx : ℂ) := by
  rw [realGinibreLiteralTensor_def]

/-- Literal $\sqrt{N}$-normalized complex Ginibre tensor as written in `\label{Example}` item 1
(`tensor-hyper.tex:135`): $(2N)^{-1/2} (X_N + i Y_N)$. -/
noncomputable def complexGinibreLiteralTensor (k N : ℕ) :
    ((Fin (2 * k) → Fin N) → ℝ × ℝ) → (Fin (2 * k) → Fin N) → ℂ :=
  fun ω idx ↦
    (((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) * ((ω idx).1 + Complex.I * (ω idx).2)

theorem complexGinibreLiteralTensor_def (k N : ℕ) :
    complexGinibreLiteralTensor k N = fun ω idx ↦
      (((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) * ((ω idx).1 + Complex.I * (ω idx).2) := by
  funext ω idx; rw [complexGinibreLiteralTensor]

@[simp]
theorem complexGinibreLiteralTensor_apply (k N : ℕ) (ω : (Fin (2 * k) → Fin N) → ℝ × ℝ)
    (idx : Fin (2 * k) → Fin N) :
    complexGinibreLiteralTensor k N ω idx =
      (((Real.sqrt (2 * (N : ℝ)))⁻¹ : ℝ) : ℂ) * ((ω idx).1 + Complex.I * (ω idx).2) := by
  rw [complexGinibreLiteralTensor_def]

/-- Standard-Lean-axioms disproof of `\label{Example}` item 1 (`tensor-hyper.tex:135`): for
every $k \ge 2$, the literal $\sqrt{N}$ scaling gives $N^k \mathbb{E}[\|m_N\|^2] = N^{k-1} \to
\infty$, refuting `IsRandomTensorModel` for both real and complex Ginibre tensors. -/
theorem not_example1_literal_sqrtN {k : ℕ} (hk : 2 ≤ k) :
    (Tendsto (fun N : ℕ ↦ if hN : 0 < N then
        (N : ℝ) ^ k * ∫ ω, ‖realGinibreLiteralTensor k N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2
          ∂(realGinibreMeasure k N) else 0) atTop atTop ∧
      ¬ ∃ (c : ℝ) (c' : ℂ),
        IsRandomTensorModel (realGinibreMeasure k) k (realGinibreLiteralTensor k) c c') ∧
    (Tendsto (fun N : ℕ ↦ if hN : 0 < N then
        (N : ℝ) ^ k * ∫ ω, ‖complexGinibreLiteralTensor k N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2
          ∂(complexGinibreMeasure k N) else 0) atTop atTop ∧
      ¬ ∃ (c : ℝ) (c' : ℂ),
        IsRandomTensorModel (complexGinibreMeasure k) k (complexGinibreLiteralTensor k) c c') := by
  have hpow_div : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (k - 1)) atTop atTop :=
    (tendsto_pow_atTop (by omega : k - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hreal_div : Tendsto (fun N : ℕ ↦ if hN : 0 < N then
      (N : ℝ) ^ k * ∫ ω, ‖realGinibreLiteralTensor k N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2
        ∂(realGinibreMeasure k N) else 0) atTop atTop := by
    refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hpow_div
    have hpos : 0 < N := by omega
    have hr_nn : 0 ≤ (Real.sqrt (N : ℝ))⁻¹ := by positivity
    have hcomp : (fun ω : (Fin (2 * k) → Fin N) → ℝ ↦
          ‖realGinibreLiteralTensor k N ω (fun _ ↦ ⟨0, hpos⟩)‖ ^ 2) =
        fun ω ↦ (fun x : ℝ ↦ ((Real.sqrt (N : ℝ))⁻¹ * |x|) ^ 2) (ω (fun _ ↦ ⟨0, hpos⟩)) := by
      funext ω
      rw [realGinibreLiteralTensor_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_nn, Complex.norm_real, Real.norm_eq_abs]
    have hint := integral_eval_pi (gaussianReal 0 1)
      ((fun _ ↦ ⟨0, hpos⟩) : Fin (2 * k) → Fin N)
      (f := fun x : ℝ ↦ ((Real.sqrt (N : ℝ))⁻¹ * |x|) ^ 2) (by fun_prop)
    dsimp only
    simp only [hpos, ↓reduceDIte]
    rw [realGinibreMeasure_def, hcomp, hint]
    simp only [mul_pow, integral_const_mul, sq_abs,
      integral_sq_gaussianReal_zero_one, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [mul_assoc, mul_inv_cancel₀ hN0, mul_one]
  have hreal_not : ¬ ∃ (c : ℝ) (c' : ℂ),
      IsRandomTensorModel (realGinibreMeasure k) k (realGinibreLiteralTensor k) c c' := by
    rintro ⟨c, c', hM⟩
    have h1 := hM.tendsto_abs_sq.eventually (eventually_lt_nhds (lt_add_one c))
    have h2 := hreal_div.eventually (eventually_ge_atTop (c + 1))
    obtain ⟨N, hlt, hge⟩ := (h1.and h2).exists
    linarith
  have hcplx_div : Tendsto (fun N : ℕ ↦ if hN : 0 < N then
      (N : ℝ) ^ k * ∫ ω, ‖complexGinibreLiteralTensor k N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2
        ∂(complexGinibreMeasure k N) else 0) atTop atTop := by
    refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hpow_div
    have hpos : 0 < N := by omega
    have hr_nn : 0 ≤ (Real.sqrt (2 * (N : ℝ)))⁻¹ := by positivity
    let ν₁ := gaussianReal (0 : ℝ) 1
    let ν₂ := ν₁.prod ν₁
    let z : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
    have hz_abs_sq : ∫ p : ℝ × ℝ, ‖z p‖ ^ 2 ∂ν₂ = 2 := by
      have hfn : (fun p : ℝ × ℝ ↦ ‖z p‖ ^ 2) = fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
        funext p
        rw [← Complex.normSq_eq_norm_sq]
        simp [z, Complex.normSq_apply, sq]
      have hp1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) ν₂ := by
        simpa [sq_abs] using (integrable_abs_pow_gaussianReal 2).comp_fst ν₁
      have hp2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) ν₂ := by
        simpa [sq_abs] using (integrable_abs_pow_gaussianReal 2).comp_snd ν₁
      rw [hfn, integral_add hp1 hp2, integral_prod _ hp1, integral_prod _ hp2]
      simp only [ν₁, integral_const, probReal_univ, one_smul, integral_sq_gaussianReal_zero_one]
      norm_num
    have hcomp : (fun ω : (Fin (2 * k) → Fin N) → ℝ × ℝ ↦
          ‖complexGinibreLiteralTensor k N ω (fun _ ↦ ⟨0, hpos⟩)‖ ^ 2) =
        fun ω ↦ (fun p : ℝ × ℝ ↦ ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ‖z p‖) ^ 2)
          (ω (fun _ ↦ ⟨0, hpos⟩)) := by
      funext ω
      rw [complexGinibreLiteralTensor_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_nn]
    have hint := integral_eval_pi ν₂ ((fun _ ↦ ⟨0, hpos⟩) : Fin (2 * k) → Fin N)
      (f := fun p : ℝ × ℝ ↦ ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ‖z p‖) ^ 2) (by fun_prop)
    dsimp only
    simp only [hpos, ↓reduceDIte]
    rw [complexGinibreMeasure_def, hcomp, hint]
    simp only [mul_pow, integral_const_mul, hz_abs_sq, inv_pow,
      Real.sq_sqrt (mul_nonneg zero_le_two (Nat.cast_nonneg N))]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    field_simp
  have hcplx_not : ¬ ∃ (c : ℝ) (c' : ℂ),
      IsRandomTensorModel (complexGinibreMeasure k) k (complexGinibreLiteralTensor k) c c' := by
    rintro ⟨c, c', hM⟩
    have h1 := hM.tendsto_abs_sq.eventually (eventually_lt_nhds (lt_add_one c))
    have h2 := hcplx_div.eventually (eventually_ge_atTop (c + 1))
    obtain ⟨N, hlt, hge⟩ := (h1.and h2).exists
    linarith
  exact ⟨⟨hreal_div, hreal_not⟩, ⟨hcplx_div, hcplx_not⟩⟩

end GinibreEnsembles

section DilutedMeasureAndTensor

/-- Diluted probability measure $(1 - p)\delta_0 + p\mu$ on $\mathbb{C}$. -/
noncomputable def dilutedMeasure (p : ℝ) (μ : Measure ℂ) : Measure ℂ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • μ

theorem dilutedMeasure_def (p : ℝ) (μ : Measure ℂ) :
    dilutedMeasure p μ = ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • μ := by
  rw [dilutedMeasure]

/-- For $0 \le p \le 1$ and a probability measure $\mu$, `dilutedMeasure p μ` is a probability
measure. -/
theorem isProbabilityMeasure_dilutedMeasure {p : ℝ} {μ : Measure ℂ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (dilutedMeasure p μ) where
  measure_univ := by
    rw [dilutedMeasure_def]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
    simp

/-- Any $\mu$-integrable function is integrable with respect to `dilutedMeasure p μ`. -/
theorem integrable_dilutedMeasure {E : Type*} [NormedAddCommGroup E] {p : ℝ} {μ : Measure ℂ}
    {f : ℂ → E} (hf : Integrable f μ) : Integrable f (dilutedMeasure p μ) := by
  rw [dilutedMeasure_def]
  refine Integrable.add_measure ?_ ?_
  · by_cases h0 : ENNReal.ofReal (1 - p) = 0
    · simp [h0]
    · exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · by_cases hp : ENNReal.ofReal p = 0
    · simp [hp]
    · exact hf.smul_measure ENNReal.ofReal_ne_top

/-- Integration against `dilutedMeasure p μ` for $0 \le p \le 1$. -/
theorem integral_dilutedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} {μ : Measure ℂ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℂ → E}
    (hf : Integrable f μ) :
    ∫ x, f x ∂(dilutedMeasure p μ) = (1 - p) • f 0 + p • ∫ x, f x ∂μ := by
  have h1 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac 0) := by
    by_cases h0 : ENNReal.ofReal (1 - p) = 0
    · simp [h0]
    · exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal p • μ) := by
    by_cases hp : ENNReal.ofReal p = 0
    · simp [hp]
    · exact hf.smul_measure ENNReal.ofReal_ne_top
  rw [dilutedMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    ENNReal.toReal_ofReal hp0]

/-- If a probability measure $\mu$ on $\mathbb{C}$ has $\mu(\{0\}) = 0$ and finite second moment,
then $\int \|y\|^2\,d\mu > 0$. -/
theorem integral_norm_sq_pos_of_singleton_zero {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun y : ℂ ↦ ‖y‖ ^ 2) μ) (h0 : μ {0} = 0) :
    0 < ∫ y, ‖y‖ ^ 2 ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ by positivity) fun heq ↦ ?_
  have hae : ∀ᵐ y ∂μ, ‖y‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hsq).mp heq.symm
  have hne : μ {y : ℂ | y ≠ 0} = 0 := by
    rw [← ae_iff]
    filter_upwards [hae] with y hy
    simpa [sq_eq_zero_iff] using hy
  have huniv : μ Set.univ ≤ μ {0} + μ {y : ℂ | y ≠ 0} :=
    (measure_mono (fun y _ ↦ by by_cases hy : y = 0 <;> simp [hy])).trans
      (measure_union_le _ _)
  rw [measure_univ, h0, hne, add_zero] at huniv
  exact one_ne_zero (le_antisymm huniv bot_le)

/-- Product diluted measure on the entries of a $2k$-tensor. -/
noncomputable def dilutedTensorMeasure (k : ℕ) (p : ℕ → ℝ) (μ : Measure ℂ) (N : ℕ) :
    Measure ((Fin (2 * k) → Fin N) → ℂ) :=
  Measure.pi fun _ ↦ dilutedMeasure (p N) μ

theorem dilutedTensorMeasure_def (k : ℕ) (p : ℕ → ℝ) (μ : Measure ℂ) (N : ℕ) :
    dilutedTensorMeasure k p μ N = Measure.pi fun _ ↦ dilutedMeasure (p N) μ := by
  rw [dilutedTensorMeasure]

/-- Centered diluted random tensor scaled by $(N^k p_N)^{-1/2}$. -/
noncomputable def dilutedTensor (k : ℕ) (p : ℕ → ℝ) (μ : Measure ℂ) (N : ℕ) :
    ((Fin (2 * k) → Fin N) → ℂ) → (Fin (2 * k) → Fin N) → ℂ :=
  fun ω idx ↦ (((Real.sqrt ((N : ℝ) ^ k * p N))⁻¹ : ℝ) : ℂ) * (ω idx - (p N : ℂ) * ∫ y, y ∂μ)

theorem dilutedTensor_def (k : ℕ) (p : ℕ → ℝ) (μ : Measure ℂ) (N : ℕ) :
    dilutedTensor k p μ N = fun ω idx ↦
      (((Real.sqrt ((N : ℝ) ^ k * p N))⁻¹ : ℝ) : ℂ) * (ω idx - (p N : ℂ) * ∫ y, y ∂μ) := by
  funext ω idx; rw [dilutedTensor]

@[simp]
theorem dilutedTensor_apply (k : ℕ) (p : ℕ → ℝ) (μ : Measure ℂ) (N : ℕ)
    (ω : (Fin (2 * k) → Fin N) → ℂ) (idx : Fin (2 * k) → Fin N) :
    dilutedTensor k p μ N ω idx =
      (((Real.sqrt ((N : ℝ) ^ k * p N))⁻¹ : ℝ) : ℂ) * (ω idx - (p N : ℂ) * ∫ y, y ∂μ) := by
  rw [dilutedTensor_def]

/-- The quantity $\sigma_N = N^k p_N(\beta^2 - |\alpha|^2 p_N)$ in the literal formula of
`\eqref{ConvexDistr}`. -/
noncomputable def dilutedLiteralSigma (k : ℕ) (p : ℕ → ℝ) (μ : Measure ℂ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ k * p N * ((∫ y, ‖y‖ ^ 2 ∂μ) - ‖∫ y, y ∂μ‖ ^ 2 * p N)

theorem dilutedLiteralSigma_def (k : ℕ) (p : ℕ → ℝ) (μ : Measure ℂ) (N : ℕ) :
    dilutedLiteralSigma k p μ N =
      (N : ℝ) ^ k * p N * ((∫ y, ‖y‖ ^ 2 ∂μ) - ‖∫ y, y ∂μ‖ ^ 2 * p N) := by
  rw [dilutedLiteralSigma]

/-- Diluted random tensor with the literal $\sigma_N^{-2}$ scaling of `\eqref{ConvexDistr}`. -/
noncomputable def dilutedLiteralTensor (k : ℕ) (p : ℕ → ℝ) (μ : Measure ℂ) (N : ℕ) :
    ((Fin (2 * k) → Fin N) → ℂ) → (Fin (2 * k) → Fin N) → ℂ :=
  fun ω idx ↦
    (((dilutedLiteralSigma k p μ N ^ 2)⁻¹ : ℝ) : ℂ) * (ω idx - (p N : ℂ) * ∫ y, y ∂μ)

theorem dilutedLiteralTensor_def (k : ℕ) (p : ℕ → ℝ) (μ : Measure ℂ) (N : ℕ) :
    dilutedLiteralTensor k p μ N = fun ω idx ↦
      (((dilutedLiteralSigma k p μ N ^ 2)⁻¹ : ℝ) : ℂ) *
        (ω idx - (p N : ℂ) * ∫ y, y ∂μ) := by
  funext ω idx; rw [dilutedLiteralTensor]

@[simp]
theorem dilutedLiteralTensor_apply (k : ℕ) (p : ℕ → ℝ) (μ : Measure ℂ) (N : ℕ)
    (ω : (Fin (2 * k) → Fin N) → ℂ) (idx : Fin (2 * k) → Fin N) :
    dilutedLiteralTensor k p μ N ω idx =
      (((dilutedLiteralSigma k p μ N ^ 2)⁻¹ : ℝ) : ℂ) *
        (ω idx - (p N : ℂ) * ∫ y, y ∂μ) := by
  rw [dilutedLiteralTensor_def]

private lemma integrable_pow_of_integrable_norm_pow {μ : Measure ℂ}
    (hmom : ∀ ℓ : ℕ, Integrable (fun y : ℂ ↦ ‖y‖ ^ ℓ) μ) (ℓ : ℕ) :
    Integrable (fun y : ℂ ↦ y ^ ℓ) μ :=
  (hmom ℓ).mono' (continuous_pow ℓ).aestronglyMeasurable (ae_of_all _ fun y ↦ by simp)

private lemma integrable_sub_const_norm_pow {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hmom : ∀ ℓ : ℕ, Integrable (fun y : ℂ ↦ ‖y‖ ^ ℓ) μ) (a : ℂ) (ℓ : ℕ) :
    Integrable (fun y : ℂ ↦ ‖y - a‖ ^ ℓ) μ := by
  have hm : AEStronglyMeasurable (fun y : ℂ ↦ ‖y - a‖ ^ ℓ) μ := by fun_prop
  have hdom : Integrable (fun y : ℂ ↦ (2 : ℝ) ^ ℓ * (‖y‖ ^ ℓ + ‖a‖ ^ ℓ)) μ :=
    ((hmom ℓ).add (integrable_const _)).const_mul _
  refine hdom.mono' hm (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖y - a‖ ≤ 2 * max ‖y‖ ‖a‖ :=
    (norm_sub_le y a).trans
      (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  calc ‖y - a‖ ^ ℓ
      ≤ (2 * max ‖y‖ ‖a‖) ^ ℓ := pow_le_pow_left₀ (norm_nonneg _) h1 ℓ
    _ = 2 ^ ℓ * (max ‖y‖ ‖a‖) ^ ℓ := mul_pow _ _ _
    _ ≤ 2 ^ ℓ * (‖y‖ ^ ℓ + ‖a‖ ^ ℓ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total ‖y‖ ‖a‖ with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

private lemma integral_diluted_sub_center {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hmom : ∀ ℓ : ℕ, Integrable (fun y : ℂ ↦ ‖y‖ ^ ℓ) μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let α : ℂ := ∫ y, y ∂μ
    let ν := dilutedMeasure p μ
    ∫ x, (x - (p : ℂ) * α) ∂ν = 0 := by
  intro α ν
  have hy1 : Integrable (fun y : ℂ ↦ y) μ := by
    simpa using integrable_pow_of_integrable_norm_pow hmom 1
  have hsub : Integrable (fun y : ℂ ↦ y - (p : ℂ) * α) μ := hy1.sub (integrable_const _)
  rw [integral_dilutedMeasure hp0 hp1 hsub, integral_sub hy1 (integrable_const _),
    integral_const, probReal_univ, one_smul, zero_sub, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_one]
  dsimp only [α]
  ring

private lemma integral_diluted_norm_sq {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hmom : ∀ ℓ : ℕ, Integrable (fun y : ℂ ↦ ‖y‖ ^ ℓ) μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let α : ℂ := ∫ y, y ∂μ
    let c : ℝ := ∫ y, ‖y‖ ^ 2 ∂μ
    ∫ x, ‖x - (p : ℂ) * α‖ ^ 2 ∂(dilutedMeasure p μ) = p * (c - p * ‖α‖ ^ 2) := by
  intro α c
  let ν := dilutedMeasure p μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_dilutedMeasure hp0 hp1
  have hν_int1 : Integrable (fun x : ℂ ↦ x) ν :=
    integrable_dilutedMeasure (by simpa using integrable_pow_of_integrable_norm_pow hmom 1)
  have hν_int2 : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) ν := integrable_dilutedMeasure (hmom 2)
  have hmean : ∫ x, x ∂ν = (p : ℂ) * α := by
    have hy1 : Integrable (fun y : ℂ ↦ y) μ := by
      simpa using integrable_pow_of_integrable_norm_pow hmom 1
    rw [integral_dilutedMeasure hp0 hp1 hy1, smul_zero, zero_add, Complex.real_smul]
  have hsq_mean : ∫ x, ‖x‖ ^ 2 ∂ν = p * c := by
    rw [integral_dilutedMeasure hp0 hp1 (hmom 2)]
    simp [smul_eq_mul, c]
  have hmul1 : Integrable (fun x : ℂ ↦ x * star ((p : ℂ) * α)) ν := hν_int1.mul_const _
  have hmul2 : Integrable (fun x : ℂ ↦ (p : ℂ) * α * star x) ν :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hν_int1.aestronglyMeasurable |> fun hm ↦
      (hν_int1.norm.mono' hm (ae_of_all _ fun x ↦ by simp)).const_mul _)
  have hmul0 : Integrable (fun x : ℂ ↦ x * star x) ν := by
    have hfn : (fun x : ℂ ↦ x * star x) = fun x : ℂ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      funext x; simp [Complex.mul_conj']
    rw [hfn]
    exact (hν_int2.mono' (by fun_prop) (ae_of_all _ fun x ↦ by simp))
  have hsub1 : Integrable (fun x : ℂ ↦ x * star x - x * star ((p : ℂ) * α)) ν :=
    hmul0.sub hmul1
  have hsub2 : Integrable (fun x : ℂ ↦ x * star x - x * star ((p : ℂ) * α) -
      (p : ℂ) * α * star x) ν := hsub1.sub hmul2
  have hof : ((∫ x : ℂ, ‖x - (p : ℂ) * α‖ ^ 2 ∂ν : ℝ) : ℂ) =
      ∫ x : ℂ, ((‖x - (p : ℂ) * α‖ ^ 2 : ℝ) : ℂ) ∂ν := (integral_ofReal (𝕜 := ℂ)).symm
  rw [← Complex.ofReal_inj]
  change ((∫ x : ℂ, ‖x - (p : ℂ) * α‖ ^ 2 ∂ν : ℝ) : ℂ) = ((p * (c - p * ‖α‖ ^ 2) : ℝ) : ℂ)
  rw [hof]
  have hfn : (fun x : ℂ ↦ ((‖x - (p : ℂ) * α‖ ^ 2 : ℝ) : ℂ)) =
      fun x : ℂ ↦ x * star x - x * star ((p : ℂ) * α) -
        (p : ℂ) * α * star x + ((p : ℂ) * α) * star ((p : ℂ) * α) := by
    funext x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, sub_mul, star_sub]
    ring
  rw [hfn, integral_add hsub2 (integrable_const _), integral_sub hsub1 hmul2,
    integral_sub hmul0 hmul1, integral_mul_const, integral_const_mul, Complex.star_def,
    integral_conj, ← Complex.star_def, hmean, integral_const, probReal_univ, one_smul]
  have h0 : ∫ x : ℂ, x * star x ∂ν = ((p * c : ℝ) : ℂ) := by
    have hfn0 : (fun x : ℂ ↦ x * star x) = fun x : ℂ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      funext x; simp [Complex.mul_conj']
    have hof0 : ∫ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) ∂ν = ((∫ x : ℂ, ‖x‖ ^ 2 ∂ν : ℝ) : ℂ) :=
      integral_ofReal
    rw [hfn0, hof0, hsq_mean]
  rw [h0]
  have hnorm_sq : ((p : ℂ) * α) * star ((p : ℂ) * α) = ((p ^ 2 * ‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']
    simp [Complex.norm_real, Real.norm_of_nonneg hp0, mul_pow]
  rw [hnorm_sq]
  push_cast
  ring

private lemma integral_diluted_sq {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hmom : ∀ ℓ : ℕ, Integrable (fun y : ℂ ↦ ‖y‖ ^ ℓ) μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let α : ℂ := ∫ y, y ∂μ
    let c' : ℂ := ∫ y, y ^ 2 ∂μ
    ∫ x, (x - (p : ℂ) * α) ^ 2 ∂(dilutedMeasure p μ) = (p : ℂ) * (c' - (p : ℂ) * α ^ 2) := by
  intro α c'
  let ν := dilutedMeasure p μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_dilutedMeasure hp0 hp1
  have hν_int1 : Integrable (fun x : ℂ ↦ x) ν :=
    integrable_dilutedMeasure (by simpa using integrable_pow_of_integrable_norm_pow hmom 1)
  have hν_int2 : Integrable (fun x : ℂ ↦ x ^ 2) ν :=
    integrable_dilutedMeasure (integrable_pow_of_integrable_norm_pow hmom 2)
  have hmean : ∫ x, x ∂ν = (p : ℂ) * α := by
    have hy1 : Integrable (fun y : ℂ ↦ y) μ := by
      simpa using integrable_pow_of_integrable_norm_pow hmom 1
    rw [integral_dilutedMeasure hp0 hp1 hy1, smul_zero, zero_add, Complex.real_smul]
  have hsq : ∫ x, x ^ 2 ∂ν = (p : ℂ) * c' := by
    rw [integral_dilutedMeasure hp0 hp1 (integrable_pow_of_integrable_norm_pow hmom 2)]
    simp [Complex.real_smul, c']
  have hfn : (fun x : ℂ ↦ (x - (p : ℂ) * α) ^ 2) =
      fun x : ℂ ↦ x ^ 2 - (2 * ((p : ℂ) * α)) * x + ((p : ℂ) * α) ^ 2 := by
    funext x; ring
  have hsub : Integrable (fun x : ℂ ↦ x ^ 2 - (2 * ((p : ℂ) * α)) * x) ν :=
    hν_int2.sub (hν_int1.const_mul _)
  rw [hfn, integral_add hsub (integrable_const _), integral_sub hν_int2 (hν_int1.const_mul _),
    integral_const_mul, hsq, hmean, integral_const, probReal_univ, one_smul]
  ring

/-- Standard-Lean-axioms disproof of Example `\label{Example}`, item 2 (`\eqref{ConvexDistr}`):
1. With the literal $\sigma_N^{-2}(x - \alpha p_N)$ normalization, $k = 1$, $\mu = \delta_1$, and
   $p_N = (\sqrt{N} + 3)^{-1} \in (0, 1/2)$ (so $N p_N \to \infty$), the rescaled second moment
   $N \mathbb{E}[|m_N|^2]$ tends to $0$, refuting `IsRandomTensorModel` for every $(c, c')$.
2. Even with the repaired $(N p_N)^{-1/2}$ normalization, taking constant $p_N = 1/3 \in (0, 1/2)$
   and $\mu = \delta_1$ yields $N \mathbb{E}[|m_N|^2] = 2/3 \ne 1 = \int \|y\|^2\,d\mu$,
   refuting the announced parameter $(\int \|y\|^2\,d\mu, \int y^2\,d\mu)$ when $p_N \not\to 0$
   and $\alpha \ne 0$. -/
theorem not_example2_literal_normalization :
    let μ : Measure ℂ := Measure.dirac 1
    let p_lit : ℕ → ℝ := fun N ↦ (Real.sqrt N + 3)⁻¹
    let p_const : ℕ → ℝ := fun _ ↦ (1 : ℝ) / 3
    (IsProbabilityMeasure μ ∧ μ {0} = 0 ∧
        (∀ ℓ : ℕ, Integrable (fun y : ℂ ↦ ‖y‖ ^ ℓ) μ)) ∧
      ((∀ N : ℕ, 0 < p_lit N ∧ p_lit N < 1 / 2) ∧
        Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 1 * p_lit N) atTop atTop ∧
        Tendsto (fun N : ℕ ↦ if hN : 0 < N then
            (N : ℝ) * ∫ ω, ‖dilutedLiteralTensor 1 p_lit μ N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2
              ∂(dilutedTensorMeasure 1 p_lit μ N) else 0) atTop (𝓝 0) ∧
        ¬ ∃ (c : ℝ) (c' : ℂ),
            IsRandomTensorModel (dilutedTensorMeasure 1 p_lit μ) 1
              (dilutedLiteralTensor 1 p_lit μ) c c') ∧
      ((∀ N : ℕ, 0 < p_const N ∧ p_const N < 1 / 2) ∧
        Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 1 * p_const N) atTop atTop ∧
        (∀ N : ℕ, (hN : 0 < N) →
          (N : ℝ) * ∫ ω, ‖dilutedTensor 1 p_const μ N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2
            ∂(dilutedTensorMeasure 1 p_const μ N) = 2 / 3) ∧
        (∫ y, ‖y‖ ^ 2 ∂μ = 1 ∧ ∫ y, y ^ 2 ∂μ = 1) ∧
        ¬ IsRandomTensorModel (dilutedTensorMeasure 1 p_const μ) 1
            (dilutedTensor 1 p_const μ) (∫ y, ‖y‖ ^ 2 ∂μ) (∫ y, y ^ 2 ∂μ)) := by
  intro μ p_lit p_const
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hμ_zero : μ {0} = 0 := by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hμ_mom : ∀ ℓ : ℕ, Integrable (fun y : ℂ ↦ ‖y‖ ^ ℓ) μ := fun _ ↦
    integrable_dirac eNorm_lt_top
  have hα : ∫ y, y ∂μ = 1 := by simp [μ]
  have hβ : ∫ y, ‖y‖ ^ 2 ∂μ = 1 := by simp [μ]
  have hc' : ∫ y, y ^ 2 ∂μ = 1 := by simp [μ]
  have hp_lit_bd : ∀ N : ℕ, 0 < p_lit N ∧ p_lit N < 1 / 2 := fun N ↦ by
    have hsq_nn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    refine ⟨inv_pos.mpr (by linarith), ?_⟩
    rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
    linarith
  have hp_lit_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 1 * p_lit N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    let B : ℝ := max (2 * b) 3
    obtain ⟨M, hM⟩ := exists_nat_gt (B ^ 2)
    refine ⟨M, fun N hN ↦ ?_⟩
    have hB_nn : 0 ≤ B := le_trans (by norm_num) (le_max_right (2 * b) 3)
    have hBN : B ^ 2 < (N : ℝ) := hM.trans_le (by exact_mod_cast hN)
    have hsqrt_ge : B ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq hB_nn]
      exact Real.sqrt_le_sqrt hBN.le
    have hsqrt3 : 3 ≤ Real.sqrt N := (le_max_right (2 * b) 3).trans hsqrt_ge
    have hsqrt_pos : 0 < Real.sqrt N := by linarith
    have hden : Real.sqrt N + 3 ≤ 2 * Real.sqrt N := by linarith
    have hNsq : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt (by positivity)).symm
    have hdiv : Real.sqrt N / 2 ≤ (N : ℝ) ^ 1 * p_lit N := by
      rw [pow_one]
      calc Real.sqrt N / 2
          = (Real.sqrt N * Real.sqrt N) / (2 * Real.sqrt N) := by
              field_simp [hsqrt_pos.ne']
        _ ≤ (Real.sqrt N * Real.sqrt N) / (Real.sqrt N + 3) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) hden
        _ = (N : ℝ) * p_lit N := by rw [← hNsq, div_eq_mul_inv]
    have hb_le : b ≤ Real.sqrt N / 2 := by
      have : 2 * b ≤ B := le_max_left (2 * b) 3
      linarith
    exact hb_le.trans hdiv
  have hσ_lim : Tendsto (fun N : ℕ ↦ dilutedLiteralSigma 1 p_lit μ N) atTop atTop := by
    have hge : ∀ N : ℕ, (1 / 2 : ℝ) * ((N : ℝ) ^ 1 * p_lit N) ≤
        dilutedLiteralSigma 1 p_lit μ N := fun N ↦ by
      rw [dilutedLiteralSigma_def, hα, hβ]
      simp only [norm_one, one_pow, one_mul]
      have hp12 : 1 / 2 ≤ 1 - p_lit N := by linarith [(hp_lit_bd N).2]
      calc (1 / 2 : ℝ) * ((N : ℝ) ^ 1 * p_lit N)
          = (N : ℝ) ^ 1 * p_lit N * (1 / 2) := by ring
        _ ≤ (N : ℝ) ^ 1 * p_lit N * (1 - p_lit N) :=
            mul_le_mul_of_nonneg_left hp12
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) 1) (hp_lit_bd N).1.le)
    exact tendsto_atTop_mono hge (hp_lit_lim.const_mul_atTop (by norm_num))
  have hlit_moment_lim : Tendsto (fun N : ℕ ↦ if hN : 0 < N then
      (N : ℝ) * ∫ ω, ‖dilutedLiteralTensor 1 p_lit μ N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2
        ∂(dilutedTensorMeasure 1 p_lit μ N) else 0) atTop (𝓝 0) := by
    have hcub_lim : Tendsto (fun N : ℕ ↦ (dilutedLiteralSigma 1 p_lit μ N ^ 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hσ_lim)
    refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hcub_lim
    have hpos : 0 < N := by omega
    have hp1 : p_lit N ≤ 1 := (hp_lit_bd N).2.le.trans (by norm_num)
    have : IsProbabilityMeasure (dilutedMeasure (p_lit N) μ) :=
      isProbabilityMeasure_dilutedMeasure (hp_lit_bd N).1.le hp1
    have hσ_pos : 0 < dilutedLiteralSigma 1 p_lit μ N := by
      rw [dilutedLiteralSigma_def, hα, hβ]
      simp only [norm_one, one_pow, one_mul, pow_one]
      have hNposR : (0 : ℝ) < N := by exact_mod_cast hpos
      exact mul_pos (mul_pos hNposR (hp_lit_bd N).1) (by linarith [(hp_lit_bd N).2])
    have heval : ∫ ω, ‖dilutedLiteralTensor 1 p_lit μ N ω (fun _ ↦ ⟨0, hpos⟩)‖ ^ 2
          ∂(dilutedTensorMeasure 1 p_lit μ N) =
        ∫ x, ‖(((dilutedLiteralSigma 1 p_lit μ N ^ 2)⁻¹ : ℝ) : ℂ) * (x - (p_lit N : ℂ))‖ ^ 2
          ∂(dilutedMeasure (p_lit N) μ) := by
      rw [dilutedTensorMeasure_def]
      have hcomp : (fun ω : (Fin (2 * 1) → Fin N) → ℂ ↦
            ‖dilutedLiteralTensor 1 p_lit μ N ω (fun _ ↦ ⟨0, hpos⟩)‖ ^ 2) =
          fun ω ↦ (fun x : ℂ ↦ ‖(((dilutedLiteralSigma 1 p_lit μ N ^ 2)⁻¹ : ℝ) : ℂ) *
            (x - (p_lit N : ℂ))‖ ^ 2) (ω (fun _ ↦ ⟨0, hpos⟩)) := by
        funext ω; simp [dilutedLiteralTensor_apply, hα]
      rw [hcomp]
      exact integral_eval_pi (dilutedMeasure (p_lit N) μ)
        ((fun _ ↦ ⟨0, hpos⟩) : Fin (2 * 1) → Fin N)
        (f := fun x : ℂ ↦ ‖(((dilutedLiteralSigma 1 p_lit μ N ^ 2)⁻¹ : ℝ) : ℂ) *
          (x - (p_lit N : ℂ))‖ ^ 2) (by fun_prop)
    simp only [hpos, ↓reduceDIte, heval]
    have hnn : 0 ≤ (dilutedLiteralSigma 1 p_lit μ N ^ 2)⁻¹ := by positivity
    simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, mul_pow]
    rw [integral_const_mul]
    have hsub : ∫ x : ℂ, ‖x - (p_lit N : ℂ)‖ ^ 2 ∂(dilutedMeasure (p_lit N) μ) =
        p_lit N * (1 - p_lit N) := by
      have hid := integral_diluted_norm_sq hμ_mom (hp_lit_bd N).1.le hp1
      simpa [hα, hβ] using hid
    rw [hsub]
    have hσeq : dilutedLiteralSigma 1 p_lit μ N = (N : ℝ) * p_lit N * (1 - p_lit N) := by
      simp [dilutedLiteralSigma_def, hα, hβ]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp0 : p_lit N ≠ 0 := (hp_lit_bd N).1.ne'
    have h1p0 : 1 - p_lit N ≠ 0 := by linarith [(hp_lit_bd N).2]
    rw [hσeq]
    field_simp
  have hnot_lit : ¬ ∃ (c : ℝ) (c' : ℂ),
      IsRandomTensorModel (dilutedTensorMeasure 1 p_lit μ) 1
        (dilutedLiteralTensor 1 p_lit μ) c c' := by
    rintro ⟨c, c', hM⟩
    have huniq := tendsto_nhds_unique hM.tendsto_abs_sq (by simpa using hlit_moment_lim)
    linarith [hM.hc_pos]
  have hconst_bd : ∀ N : ℕ, 0 < p_const N ∧ p_const N < 1 / 2 := fun _ ↦ by norm_num [p_const]
  have hconst_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 1 * p_const N) atTop atTop := by
    simpa [pow_one, p_const] using
      tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 3)
  have hconst_eq : ∀ N : ℕ, (hN : 0 < N) →
      (N : ℝ) * ∫ ω, ‖dilutedTensor 1 p_const μ N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2
        ∂(dilutedTensorMeasure 1 p_const μ N) = 2 / 3 := fun N hN ↦ by
    have hp1 : p_const N ≤ 1 := (hconst_bd N).2.le.trans (by norm_num)
    have : IsProbabilityMeasure (dilutedMeasure (p_const N) μ) :=
      isProbabilityMeasure_dilutedMeasure (hconst_bd N).1.le hp1
    have heval : ∫ ω, ‖dilutedTensor 1 p_const μ N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2
          ∂(dilutedTensorMeasure 1 p_const μ N) =
        ∫ x, ‖(((Real.sqrt ((N : ℝ) ^ 1 * p_const N))⁻¹ : ℝ) : ℂ) * (x - (p_const N : ℂ))‖ ^ 2
          ∂(dilutedMeasure (p_const N) μ) := by
      rw [dilutedTensorMeasure_def]
      have hcomp : (fun ω : (Fin (2 * 1) → Fin N) → ℂ ↦
            ‖dilutedTensor 1 p_const μ N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2) =
          fun ω ↦ (fun x : ℂ ↦ ‖(((Real.sqrt ((N : ℝ) ^ 1 * p_const N))⁻¹ : ℝ) : ℂ) *
            (x - (p_const N : ℂ))‖ ^ 2) (ω (fun _ ↦ ⟨0, hN⟩)) := by
        funext ω; simp [dilutedTensor_apply, hα]
      rw [hcomp]
      exact integral_eval_pi (dilutedMeasure (p_const N) μ)
        ((fun _ ↦ ⟨0, hN⟩) : Fin (2 * 1) → Fin N)
        (f := fun x : ℂ ↦ ‖(((Real.sqrt ((N : ℝ) ^ 1 * p_const N))⁻¹ : ℝ) : ℂ) *
          (x - (p_const N : ℂ))‖ ^ 2) (by fun_prop)
    rw [heval]
    have hnn : 0 ≤ (Real.sqrt ((N : ℝ) ^ 1 * p_const N))⁻¹ := by positivity
    simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, mul_pow]
    rw [integral_const_mul]
    have hsub : ∫ x : ℂ, ‖x - (p_const N : ℂ)‖ ^ 2 ∂(dilutedMeasure (p_const N) μ) =
        p_const N * (1 - p_const N) := by
      have hid := integral_diluted_norm_sq hμ_mom (hconst_bd N).1.le hp1
      simpa [hα, hβ] using hid
    rw [hsub, inv_pow, Real.sq_sqrt (by positivity)]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [p_const, pow_one]
    field_simp
    norm_num
  have hnot_const : ¬ IsRandomTensorModel (dilutedTensorMeasure 1 p_const μ) 1
      (dilutedTensor 1 p_const μ) (∫ y, ‖y‖ ^ 2 ∂μ) (∫ y, y ^ 2 ∂μ) := by
    intro hM
    have hlim : Tendsto (fun N : ℕ ↦ if hN : 0 < N then
        (N : ℝ) ^ 1 * ∫ ω, ‖dilutedTensor 1 p_const μ N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2
          ∂(dilutedTensorMeasure 1 p_const μ N) else 0) atTop (𝓝 (2 / 3)) := by
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) tendsto_const_nhds
      have hpos : 0 < N := by omega
      simp only [hpos, ↓reduceDIte, pow_one]
      exact (hconst_eq N hpos).symm
    have huniq := tendsto_nhds_unique hM.tendsto_abs_sq hlim
    rw [hβ] at huniq
    norm_num at huniq
  exact ⟨⟨hμ_prob, hμ_zero, hμ_mom⟩,
    ⟨hp_lit_bd, hp_lit_lim, hlit_moment_lim, hnot_lit⟩,
    ⟨hconst_bd, hconst_lim, hconst_eq, ⟨hβ, hc'⟩, hnot_const⟩⟩

/-- Repaired diluted random tensor theorem (`\label{Example}`, item 2): with the scaling
$(N^k p_N)^{-1/2}(x - \alpha p_N)$, assuming $p_N \in (0, 1]$, $N^k p_N \to \infty$,
$0 < \int \|y\|^2\,d\mu$, and $p_N \to 0 \lor \int y\,d\mu = 0$, the diluted tensor satisfies
`IsRandomTensorModel` with parameter $(\int \|y\|^2\,d\mu, \int y^2\,d\mu)$. -/
theorem isRandomTensorModel_diluted {k : ℕ} {μ : Measure ℂ}
    [IsProbabilityMeasure μ] (hmom : ∀ ℓ : ℕ, Integrable (fun y : ℂ ↦ ‖y‖ ^ ℓ) μ)
    (hpos : 0 < ∫ y, ‖y‖ ^ 2 ∂μ) {p : ℕ → ℝ} (hp : ∀ N, 0 < p N ∧ p N ≤ 1)
    (hNp : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ k * p N) atTop atTop)
    (hzero : Tendsto p atTop (𝓝 0) ∨ ∫ y, y ∂μ = 0) :
    IsRandomTensorModel (dilutedTensorMeasure k p μ) k (dilutedTensor k p μ)
      (∫ y, ‖y‖ ^ 2 ∂μ) (∫ y, y ^ 2 ∂μ) := by
  let α : ℂ := ∫ y, y ∂μ
  let c : ℝ := ∫ y, ‖y‖ ^ 2 ∂μ
  let c' : ℂ := ∫ y, y ^ 2 ∂μ
  let ν : ℕ → Measure ℂ := fun N ↦ dilutedMeasure (p N) μ
  have : ∀ N, IsProbabilityMeasure (ν N) := fun N ↦
    isProbabilityMeasure_dilutedMeasure (hp N).1.le (hp N).2
  let s : ℕ → ℝ := fun N ↦ (Real.sqrt ((N : ℝ) ^ k * p N))⁻¹
  refine isRandomTensorModel_pi ν (fun N x ↦ ((s N : ℝ) : ℂ) * (x - (p N : ℂ) * α))
    (fun _ ↦ by fun_prop) c c' ?_ ?_ hpos ?_ ?_ ?_
  · intro N
    rw [integral_const_mul, integral_diluted_sub_center hmom (hp N).1.le (hp N).2, mul_zero]
  · intro N ℓ
    have hint : Integrable (fun x : ℂ ↦ ‖x - (p N : ℂ) * α‖ ^ ℓ) (ν N) :=
      integrable_dilutedMeasure (integrable_sub_const_norm_pow hmom ((p N : ℂ) * α) ℓ)
    simpa [norm_mul, Complex.norm_real, mul_pow] using hint.const_mul (|s N| ^ ℓ)
  · have hc_lim : Tendsto (fun N : ℕ ↦ c - p N * ‖α‖ ^ 2) atTop (𝓝 c) := by
      rcases hzero with hp0 | hα0
      · simpa using tendsto_const_nhds.sub (hp0.mul_const (‖α‖ ^ 2))
      · simp [α, hα0]
    refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hc_lim
    have hposN : 0 < N := by omega
    have hs_nn : 0 ≤ s N := by positivity
    simp only [hposN, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nn, mul_pow,
      integral_const_mul]
    have hnsq := integral_diluted_norm_sq hmom (hp N).1.le (hp N).2
    dsimp only at hnsq
    have hs_sq : s N ^ 2 = ((N : ℝ) ^ k * p N)⁻¹ := by
      dsimp only [s]
      rw [inv_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) k) (hp N).1.le)]
    have hNk : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
    have hpN : p N ≠ 0 := (hp N).1.ne'
    rw [hnsq, hs_sq]
    dsimp only [c, α]
    field_simp
  · have hc'_lim : Tendsto (fun N : ℕ ↦ c' - (p N : ℂ) * α ^ 2) atTop (𝓝 c') := by
      rcases hzero with hp0 | hα0
      · have hpC : Tendsto (fun N ↦ (p N : ℂ)) atTop (𝓝 0) :=
          (Complex.continuous_ofReal.tendsto 0).comp hp0
        simpa using tendsto_const_nhds.sub (hpC.mul_const (α ^ 2))
      · simp [α, hα0]
    refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hc'_lim
    have hposN : 0 < N := by omega
    simp only [hposN, ↓reduceIte, mul_pow, integral_const_mul]
    have hsq := integral_diluted_sq hmom (hp N).1.le (hp N).2
    dsimp only at hsq
    have hs_sq : s N ^ 2 = ((N : ℝ) ^ k * p N)⁻¹ := by
      dsimp only [s]
      rw [inv_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) k) (hp N).1.le)]
    have hNk : (N : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
    have hpN : (p N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp N).1.ne'
    rw [hsq, ← Complex.ofReal_pow, hs_sq, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    dsimp only [c', α]
    field_simp
  · intro ℓ₁ ℓ₂ hℓ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C : ℝ := ‖α‖ ^ (ℓ₁ + ℓ₂) + ∫ y : ℂ, (‖y‖ + ‖α‖) ^ (ℓ₁ + ℓ₂) ∂μ
    have hs_lim : Tendsto s atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hNp)
    have hC_lim : Tendsto (fun N : ℕ ↦ s N * C) atTop (𝓝 (0 * C)) := hs_lim.mul_const C
    rw [zero_mul] at hC_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_atTop.mpr ⟨1, fun N hN ↦ hN⟩).and (hNp.eventually (eventually_ge_atTop 1))
        |>.mono fun N ⟨hN1, hNp1⟩ ↦ ?_) hC_lim
    have hposN : 0 < N := by omega
    have hs_nn : 0 ≤ s N := by positivity
    have hs_le : s N ≤ 1 := inv_le_one_of_one_le₀
      ((Real.le_sqrt (by positivity) (by positivity)).mpr (by simpa using hNp1))
    have hpow_le : s N ^ (ℓ₁ + ℓ₂) ≤ s N ^ 3 := pow_le_pow_of_le_one hs_nn hs_le (by omega)
    have hint_norm : Integrable (fun y : ℂ ↦ (‖y‖ + ‖α‖) ^ (ℓ₁ + ℓ₂)) μ := by
      have hm : AEStronglyMeasurable (fun y : ℂ ↦ (‖y‖ + ‖α‖) ^ (ℓ₁ + ℓ₂)) μ := by fun_prop
      have hdom : Integrable (fun y : ℂ ↦ (2 : ℝ) ^ (ℓ₁ + ℓ₂) *
          (‖y‖ ^ (ℓ₁ + ℓ₂) + ‖α‖ ^ (ℓ₁ + ℓ₂))) μ :=
        ((hmom (ℓ₁ + ℓ₂)).add (integrable_const _)).const_mul _
      refine hdom.mono' hm (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg α)) _)]
      have h1 : ‖y‖ + ‖α‖ ≤ 2 * max ‖y‖ ‖α‖ := by
        rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
      calc (‖y‖ + ‖α‖) ^ (ℓ₁ + ℓ₂)
          ≤ (2 * max ‖y‖ ‖α‖) ^ (ℓ₁ + ℓ₂) :=
            pow_le_pow_left₀ (add_nonneg (norm_nonneg y) (norm_nonneg α)) h1 _
        _ = 2 ^ (ℓ₁ + ℓ₂) * (max ‖y‖ ‖α‖) ^ (ℓ₁ + ℓ₂) := mul_pow _ _ _
        _ ≤ 2 ^ (ℓ₁ + ℓ₂) * (‖y‖ ^ (ℓ₁ + ℓ₂) + ‖α‖ ^ (ℓ₁ + ℓ₂)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total ‖y‖ ‖α‖ with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
            · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    have hint_dil : ∫ x : ℂ, ‖x - (p N : ℂ) * α‖ ^ (ℓ₁ + ℓ₂) ∂(ν N) ≤ p N * C := by
      rw [integral_dilutedMeasure (hp N).1.le (hp N).2
        (integrable_sub_const_norm_pow hmom ((p N : ℂ) * α) (ℓ₁ + ℓ₂))]
      simp only [smul_eq_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hp N).1.le, mul_pow]
      have hp_pow : p N ^ (ℓ₁ + ℓ₂) ≤ p N := by
        simpa using pow_le_pow_of_le_one (hp N).1.le (hp N).2 (by omega : 1 ≤ ℓ₁ + ℓ₂)
      have h1m_le : 1 - p N ≤ 1 := by linarith [(hp N).1]
      have hterm1 : (1 - p N) * (p N ^ (ℓ₁ + ℓ₂) * ‖α‖ ^ (ℓ₁ + ℓ₂)) ≤ p N * ‖α‖ ^ (ℓ₁ + ℓ₂) := by
        calc (1 - p N) * (p N ^ (ℓ₁ + ℓ₂) * ‖α‖ ^ (ℓ₁ + ℓ₂))
            ≤ 1 * (p N * ‖α‖ ^ (ℓ₁ + ℓ₂)) :=
              mul_le_mul h1m_le (mul_le_mul_of_nonneg_right hp_pow (by positivity))
                (mul_nonneg (pow_nonneg (hp N).1.le _) (by positivity)) zero_le_one
          _ = p N * ‖α‖ ^ (ℓ₁ + ℓ₂) := one_mul _
      have hterm2 : p N * ∫ y : ℂ, ‖y - (p N : ℂ) * α‖ ^ (ℓ₁ + ℓ₂) ∂μ ≤
          p N * ∫ y : ℂ, (‖y‖ + ‖α‖) ^ (ℓ₁ + ℓ₂) ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ by positivity) hint_norm (ae_of_all _ fun y ↦ ?_)) (hp N).1.le
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        calc ‖y - (p N : ℂ) * α‖
            ≤ ‖y‖ + ‖(p N : ℂ) * α‖ := norm_sub_le _ _
          _ = ‖y‖ + p N * ‖α‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp N).1.le]
          _ ≤ ‖y‖ + 1 * ‖α‖ := by gcongr; exact (hp N).2
          _ = ‖y‖ + ‖α‖ := by rw [one_mul]
      calc (1 - p N) * (p N ^ (ℓ₁ + ℓ₂) * ‖α‖ ^ (ℓ₁ + ℓ₂)) +
              p N * ∫ y : ℂ, ‖y - (p N : ℂ) * α‖ ^ (ℓ₁ + ℓ₂) ∂μ
          ≤ p N * ‖α‖ ^ (ℓ₁ + ℓ₂) + p N * ∫ y : ℂ, (‖y‖ + ‖α‖) ^ (ℓ₁ + ℓ₂) ∂μ :=
            add_le_add hterm1 hterm2
        _ = p N * C := by dsimp only [C]; ring
    have hC_nn : 0 ≤ C := by
      have : 0 ≤ ∫ y : ℂ, (‖y‖ + ‖α‖) ^ (ℓ₁ + ℓ₂) ∂μ :=
        integral_nonneg fun y ↦ pow_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg α)) _
      positivity
    simp only [hposN, ↓reduceIte, norm_mul, norm_pow, Complex.norm_natCast]
    have hbd : ‖∫ x : ℂ, (((s N : ℂ) * (x - (p N : ℂ) * α)) ^ ℓ₁ *
            star ((s N : ℂ) * (x - (p N : ℂ) * α)) ^ ℓ₂) ∂(ν N)‖ ≤
        s N ^ (ℓ₁ + ℓ₂) * (p N * C) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hfn : (fun x : ℂ ↦ ‖((s N : ℂ) * (x - (p N : ℂ) * α)) ^ ℓ₁ *
            star ((s N : ℂ) * (x - (p N : ℂ) * α)) ^ ℓ₂‖) =
          fun x : ℂ ↦ s N ^ (ℓ₁ + ℓ₂) * ‖x - (p N : ℂ) * α‖ ^ (ℓ₁ + ℓ₂) := by
        funext x
        rw [norm_mul, norm_pow, norm_pow, norm_star, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs_nn, mul_pow, mul_pow]
        rw [show s N ^ ℓ₁ * ‖x - (p N : ℂ) * α‖ ^ ℓ₁ * (s N ^ ℓ₂ * ‖x - (p N : ℂ) * α‖ ^ ℓ₂) =
            (s N ^ ℓ₁ * s N ^ ℓ₂) *
              (‖x - (p N : ℂ) * α‖ ^ ℓ₁ * ‖x - (p N : ℂ) * α‖ ^ ℓ₂) by ring,
          ← pow_add, ← pow_add]
      rw [hfn, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hint_dil (by positivity)
    have hs_sq : s N ^ 2 = ((N : ℝ) ^ k * p N)⁻¹ := by
      dsimp only [s]
      rw [inv_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) k) (hp N).1.le)]
    calc (N : ℝ) ^ k * ‖∫ x : ℂ, (((s N : ℂ) * (x - (p N : ℂ) * α)) ^ ℓ₁ *
            star ((s N : ℂ) * (x - (p N : ℂ) * α)) ^ ℓ₂) ∂(ν N)‖
        ≤ (N : ℝ) ^ k * (s N ^ (ℓ₁ + ℓ₂) * (p N * C)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ ≤ (N : ℝ) ^ k * (s N ^ 3 * (p N * C)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (hp N).1.le hC_nn)) (by positivity)
      _ = ((N : ℝ) ^ k * p N * (s N) ^ 2) * (s N * C) := by ring
      _ = s N * C := by
          rw [hs_sq,
            mul_inv_cancel₀ (mul_pos (pow_pos (by exact_mod_cast hposN) k) (hp N).1).ne', one_mul]

/-- Corollary of `isRandomTensorModel_diluted` assuming $\mu(\{0\}) = 0$ instead of
$0 < \int \|y\|^2\,d\mu$. -/
theorem isRandomTensorModel_diluted_of_singleton_zero {k : ℕ} {μ : Measure ℂ}
    [IsProbabilityMeasure μ] (hmom : ∀ ℓ : ℕ, Integrable (fun y : ℂ ↦ ‖y‖ ^ ℓ) μ)
    (h0 : μ {0} = 0) {p : ℕ → ℝ} (hp : ∀ N, 0 < p N ∧ p N ≤ 1)
    (hNp : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ k * p N) atTop atTop)
    (hzero : Tendsto p atTop (𝓝 0) ∨ ∫ y, y ∂μ = 0) :
    IsRandomTensorModel (dilutedTensorMeasure k p μ) k (dilutedTensor k p μ)
      (∫ y, ‖y‖ ^ 2 ∂μ) (∫ y, y ^ 2 ∂μ) :=
  isRandomTensorModel_diluted hmom (integral_norm_sq_pos_of_singleton_zero (hmom 2) h0) hp hNp
    hzero

end DilutedMeasureAndTensor

end Papers.arxiv_2307_11439
