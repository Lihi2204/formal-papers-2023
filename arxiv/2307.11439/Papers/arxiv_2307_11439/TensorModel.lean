module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2307_11439.PermCondExp

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Random Tensor Model and $\mathfrak{S}_k$-Covariance Convergence

The centered i.i.d. complex random tensor assumption `IsRandomTensorModel` with parameter $(c, c')$
(`Hypothesis \ref{TensorModel}`), scalar and $\mathfrak{S}_k$-valued covariance convergence
(`\eqref{Formule0}`, Section `\ref{Sec:ProofCov}`), entry-product integrability, and finite
real/complex non-vacuity witnesses.

## Main declarations

- `IsRandomTensorModel`: centered i.i.d. tensor sequence with moment limits $(c, c')$.
- `IsRandomTensorModel.integrable_prod_entries`, `IsRandomTensorModel.tendsto_mixedMoment`:
  integrability of finite entry products and asymptotic scaled mixed moments $N^k \mathbb{E}[x^m
  \overline{x}^n]$.
- `tendsto_phiN_mul_conjTranspose`, `tendsto_phiN_mul`: scalar covariance convergence
  (`\eqref{Formule0}`).
- `tendsto_condExpCoeff_mul_conjTranspose`, `tendsto_condExpCoeff_conjTranspose_mul`,
  `tendsto_condExpCoeff_mul`: $\mathfrak{S}_k$-covariance convergence (`\eqref{Formule1}`–
  `\eqref{Formule3}`).
- `exists_isRandomTensorModel_real`, `exists_isRandomTensorModel_complex`: non-vacuity witnesses.

## Source correspondence

Formalizes Assumption `\label{TensorModel}` and Section `\label{Sec:ProofCov}` (`\eqref{Formule0}`
and covariance limits for `\eqref{Formule1}`–`\eqref{Formule3}`) of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix NNReal Topology

namespace Papers.arxiv_2307_11439

section RandomTensorModelAndCovariance

/-- Centered i.i.d. complex random tensor sequence $M_N \in (\mathbb{C}^N)^{\otimes 2k}$ with
finite moments of all orders and normalized moment limits $N^k \mathbb{E}[|m_N|^2] \to c > 0$,
$N^k \mathbb{E}[m_N^2] \to c'$, and $N^k \mathbb{E}[m_N^{\ell_1} \overline{m_N}^{\ell_2}] \to 0$
for $\ell_1 + \ell_2 > 2$. -/
structure IsRandomTensorModel {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) (k : ℕ)
    (M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ) (c : ℝ) (c' : ℂ) : Prop where
  /-- Each $\mu_N$ is a probability measure. -/
  isProb (N : ℕ) : IsProbabilityMeasure (μ N)
  /-- The tensor entries $(M_N(\mathbf{i}))_{\mathbf{i}}$ are mutually independent. -/
  indep (N : ℕ) : iIndepFun (fun idx ω ↦ M N ω idx) (μ N)
  /-- Any two entries of $M_N$ are identically distributed. -/
  identDistrib (N : ℕ) (idx₁ idx₂ : Fin (2 * k) → Fin N) :
    IdentDistrib (fun ω ↦ M N ω idx₁) (fun ω ↦ M N ω idx₂) (μ N) (μ N)
  /-- Every entry of $M_N$ is almost everywhere strongly measurable. -/
  aestronglyMeasurable_m (N : ℕ) (idx : Fin (2 * k) → Fin N) :
    AEStronglyMeasurable (fun ω ↦ M N ω idx) (μ N)
  /-- Every entry of $M_N$ is centered. -/
  centered (N : ℕ) (idx : Fin (2 * k) → Fin N) : ∫ ω, M N ω idx ∂(μ N) = 0
  /-- Every entry of $M_N$ has finite absolute moments of all orders. -/
  integrable_norm_pow (N : ℕ) (idx : Fin (2 * k) → Fin N) (ℓ : ℕ) :
    Integrable (fun ω ↦ ‖M N ω idx‖ ^ ℓ) (μ N)
  /-- The variance parameter $c$ is strictly positive. -/
  hc_pos : 0 < c
  /-- Convergence of the rescaled second absolute moment $N^k \mathbb{E}[|m_N|^2] \to c$. -/
  tendsto_abs_sq : Tendsto (fun N : ℕ ↦ if hN : 0 < N then
      (N : ℝ) ^ k * ∫ ω, ‖M N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2 ∂(μ N) else 0) atTop (𝓝 c)
  /-- Convergence of the rescaled second holomorphic moment $N^k \mathbb{E}[m_N^2] \to c'$. -/
  tendsto_sq : Tendsto (fun N : ℕ ↦ if hN : 0 < N then
      (N : ℂ) ^ k * ∫ ω, (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ 2 ∂(μ N) else 0) atTop (𝓝 c')
  /-- Vanishing of higher rescaled mixed moments for $\ell_1 + \ell_2 > 2$. -/
  tendsto_higher (ℓ₁ ℓ₂ : ℕ) (hℓ : 2 < ℓ₁ + ℓ₂) : Tendsto (fun N : ℕ ↦ if hN : 0 < N then
      (N : ℂ) ^ k * ∫ ω, (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ ℓ₁ *
        star (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ ℓ₂ ∂(μ N) else 0) atTop (𝓝 0)

/-- Any finite product of tensor entries (or their conjugates) is integrable under
`IsRandomTensorModel`. -/
theorem IsRandomTensorModel.integrable_prod_entries {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c') (N : ℕ)
    {ι : Type*} [Fintype ι] (idx : ι → Fin (2 * k) → Fin N) (adj : ι → Bool) :
    Integrable (fun ω ↦ ∏ t : ι, if adj t then star (M N ω (idx t)) else M N ω (idx t))
      (μ N) := by
  classical
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · have hm : AEStronglyMeasurable
        (fun ω ↦ ∏ t : ι, if adj t then star (M N ω (idx t)) else M N ω (idx t)) (μ N) :=
      Finset.aestronglyMeasurable_fun_prod Finset.univ fun t _ ↦ by
        cases adj t
        · exact hM.aestronglyMeasurable_m N (idx t)
        · exact Complex.continuous_conj.comp_aestronglyMeasurable
            (hM.aestronglyMeasurable_m N (idx t))
    have hsum_int : Integrable
        (fun ω ↦ ∑ t : ι, ‖M N ω (idx t)‖ ^ Fintype.card ι) (μ N) :=
      integrable_finsetSum _ fun t _ ↦ hM.integrable_norm_pow N (idx t) (Fintype.card ι)
    refine hsum_int.mono' hm (ae_of_all (μ N) fun ω ↦ ?_)
    rw [norm_prod]
    obtain ⟨t₀, -, ht₀⟩ :=
      Finset.exists_max_image (Finset.univ : Finset ι) (fun t ↦ ‖M N ω (idx t)‖) hne
    calc ∏ t : ι, ‖if adj t then star (M N ω (idx t)) else M N ω (idx t)‖
        = ∏ t : ι, ‖M N ω (idx t)‖ := Finset.prod_congr rfl fun t _ ↦ by cases adj t <;> simp
      _ ≤ ∏ _t : ι, ‖M N ω (idx t₀)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ ht₀ t (Finset.mem_univ t)
      _ = ‖M N ω (idx t₀)‖ ^ Fintype.card ι := by simp
      _ ≤ ∑ t : ι, ‖M N ω (idx t)‖ ^ Fintype.card ι :=
          Finset.single_le_sum (f := fun t : ι ↦ ‖M N ω (idx t)‖ ^ Fintype.card ι)
            (fun _ _ ↦ by positivity) (Finset.mem_univ t₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : IsEmpty ι := Finset.univ_eq_empty_iff.1 hne
    have := hM.isProb N
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact integrable_const (1 : ℂ)

/-- Normalized limit of `N^k * ∫ (M ^ m * (star M) ^ n)` for `1 ≤ m + n`. -/
theorem IsRandomTensorModel.tendsto_mixedMoment {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    (m n : ℕ) (hmn : 1 ≤ m + n) :
    Tendsto (fun N : ℕ ↦ if hN : 0 < N then
        (N : ℂ) ^ k * ∫ ω, (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ m *
          star (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ n ∂(μ N) else 0)
      atTop (𝓝 (if m + n = 2 then
        if m = 1 then (c : ℂ) else if m = 2 then c' else star c' else 0)) := by
  by_cases hgt : 2 < m + n
  · simp only [show m + n ≠ 2 by omega, ↓reduceIte]; exact hM.tendsto_higher m n hgt
  · have hcases : m + n = 1 ∨ m + n = 2 := by omega
    rcases hcases with h1 | h2
    · simp only [show m + n ≠ 2 by omega, ↓reduceIte]
      have hzero : ∀ N : ℕ, (if hN : 0 < N then (N : ℂ) ^ k * ∫ ω,
          (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ m * star (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ n ∂(μ N) else 0) = 0 :=
        fun N ↦ by
          by_cases hN : 0 < N
          · simp only [hN, ↓reduceDIte]
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · have hn1 : n = 1 := by omega
              subst hn1
              simp only [pow_zero, pow_one, one_mul, Complex.star_def, integral_conj, hM.centered,
                map_zero, mul_zero]
            · have hm1 : m = 1 := by omega
              have hn0 : n = 0 := by omega
              subst hm1; subst hn0
              simp only [pow_one, pow_zero, mul_one, hM.centered, mul_zero]
          · simp [hN]
      simp_rw [hzero]; exact tendsto_const_nhds
    · simp only [h2, ↓reduceIte]
      rcases lt_trichotomy m 1 with hm0 | rfl | hm2
      · have hm' : m = 0 := by omega
        have hn' : n = 2 := by omega
        subst hm'; subst hn'
        simp only [OfNat.zero_ne_ofNat, ↓reduceIte, pow_zero, one_mul]
        have hconj := (Complex.continuous_conj.tendsto c').comp hM.tendsto_sq
        refine hconj.congr fun N ↦ ?_
        by_cases hN : 0 < N
        · simp only [hN, ↓reduceDIte, Function.comp_apply]
          rw [← Complex.star_def, star_mul', star_pow, star_natCast, Complex.star_def,
            ← integral_conj]
          simp only [← Complex.star_def, star_pow]
        · simp [hN]
      · have hn1 : n = 1 := by omega
        subst hn1
        simp only [↓reduceIte, pow_one]
        refine ((Complex.continuous_ofReal.tendsto c).comp hM.tendsto_abs_sq).congr fun N ↦ ?_
        by_cases hN : 0 < N
        · simp only [hN, ↓reduceDIte, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_pow,
            Complex.ofReal_natCast]
          have hof :
              ((∫ ω, ‖M N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2 ∂(μ N) : ℝ) : ℂ) =
                ∫ ω, ((‖M N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2 : ℝ) : ℂ) ∂(μ N) :=
            (integral_ofReal (𝕜 := ℂ)).symm
          rw [hof]; congr 2; funext ω
          simp [Complex.mul_conj']
        · simp [hN]
      · have hm' : m = 2 := by omega
        have hn' : n = 0 := by omega
        subst hm'; subst hn'
        simpa using hM.tendsto_sq

private def joinIdxEquiv (N k : ℕ) :
    (Fin k → Fin N) × (Fin k → Fin N) ≃ (Fin (2 * k) → Fin N) where
  toFun p := joinIdx p.1 p.2
  invFun x := (fun r ↦ x ⟨r.1, by omega⟩, fun r ↦ x ⟨r.1 + k, by omega⟩)
  left_inv p := Prod.ext (funext fun r ↦ joinIdx_lt p.1 p.2 r.isLt)
    (funext fun r ↦ joinIdx_ge p.1 p.2 r.isLt)
  right_inv x := funext fun r ↦ by
    by_cases hr : (r : ℕ) < k
    · exact joinIdx_lt (fun r ↦ x ⟨r.1, by omega⟩) (fun r ↦ x ⟨r.1 + k, by omega⟩) hr
    · have hr' : r.1 < 2 * k := r.isLt
      have hlt : r.1 - k < k := by omega
      have h1 : (⟨(r.1 - k) + k, by omega⟩ : Fin (2 * k)) = r := Fin.ext (by simp; omega)
      calc joinIdx (fun r ↦ x ⟨r.1, by omega⟩) (fun r ↦ x ⟨r.1 + k, by omega⟩) r
          = joinIdx (fun r ↦ x ⟨r.1, by omega⟩) (fun r ↦ x ⟨r.1 + k, by omega⟩)
              (⟨(r.1 - k) + k, by omega⟩ : Fin (2 * k)) := by rw [h1]
        _ = x (⟨(r.1 - k) + k, by omega⟩ : Fin (2 * k)) := joinIdx_ge _ _ hlt
        _ = x r := by rw [h1]

private lemma tendsto_avg_perm_diag {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin (2 * k)))
    {α : ℕ → ℂ} {L : ℂ} (hα : Tendsto α atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ) ^ (2 * k))⁻¹ *
        ∑ x : Fin (2 * k) → Fin N, if x ∘ ⇑σ₁ = x ∘ ⇑σ₂ then α N else 0)
      atTop (𝓝 (if σ₁ = σ₂ then L else 0)) := by
  classical
  have hsum : ∀ N : ℕ, 1 ≤ N → ((N : ℂ) ^ (2 * k))⁻¹ *
      (∑ x : Fin (2 * k) → Fin N, if x ∘ ⇑σ₁ = x ∘ ⇑σ₂ then α N else 0) =
      (((N : ℂ) ^ TauCeti.orbitCount (σ₁ * σ₂⁻¹)) / ((N : ℂ) ^ (2 * k))) * α N := fun N _ ↦ by
    have hcond : ∀ x : Fin (2 * k) → Fin N,
        (x ∘ ⇑σ₁ = x ∘ ⇑σ₂) ↔ (x ∘ ⇑(σ₁ * σ₂⁻¹) = x) := fun x ↦
      ⟨fun h ↦ by funext r; simpa [Equiv.Perm.mul_apply] using congr_fun h (σ₂⁻¹ r),
       fun h ↦ by funext r; simpa [Equiv.Perm.mul_apply] using congr_fun h (σ₂ r)⟩
    simp_rw [hcond, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_fixed_by_perm, Nat.cast_pow, div_eq_inv_mul, mul_assoc]
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hsum N hN).symm⟩) ?_
  by_cases hσ : σ₁ = σ₂
  · subst hσ; simp only [mul_inv_cancel, TauCeti.orbitCount_one, Nat.card_eq_fintype_card,
      Fintype.card_fin, ↓reduceIte]
    refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hα
    dsimp only; rw [div_self (pow_ne_zero (2 * k) (Nat.cast_ne_zero.mpr (by omega))), one_mul]
  · simp only [hσ, ↓reduceIte]
    have hlt : TauCeti.orbitCount (σ₁ * σ₂⁻¹) < 2 * k := by
      rw [← cycleCount_def]
      have hle := cycleCount_le (σ₁ * σ₂⁻¹)
      have hne : cycleCount (σ₁ * σ₂⁻¹) ≠ 2 * k := by
        rw [ne_eq, cycleCount_eq_iff]; exact fun h ↦ hσ (mul_inv_eq_one.mp h)
      omega
    simpa using (tendsto_natCast_pow_div_pow hlt).mul hα

private lemma integrable_mul_entries {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (N : ℕ) (a b : Fin (2 * k) → Fin N) :
    Integrable (fun ω ↦ M N ω a * star (M N ω b)) (μ N) ∧
      Integrable (fun ω ↦ M N ω a * M N ω b) (μ N) :=
  have hma : MemLp (fun ω ↦ M N ω a) 2 (μ N) :=
    (memLp_two_iff_integrable_sq_norm (hM.aestronglyMeasurable_m N a)).mpr
      (hM.integrable_norm_pow N a 2)
  have hmb : MemLp (fun ω ↦ M N ω b) 2 (μ N) :=
    (memLp_two_iff_integrable_sq_norm (hM.aestronglyMeasurable_m N b)).mpr
      (hM.integrable_norm_pow N b 2)
  have hmbs : MemLp (fun ω ↦ star (M N ω b)) 2 (μ N) :=
    (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable (hM.aestronglyMeasurable_m N b))).mpr
      (by simpa [norm_star] using hM.integrable_norm_pow N b 2)
  ⟨MemLp.integrable_mul hma hmbs, MemLp.integrable_mul hma hmb⟩

/-- Scalar $^*$-covariance convergence:
$\Phi_N(M_{N,\sigma} M_{N,\sigma'}^*) \to c\,\delta_{\sigma,\sigma'}$. -/
theorem tendsto_phiN_mul_conjTranspose {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (σ σ' : Equiv.Perm (Fin (2 * k))) :
    Tendsto (fun N ↦ phiN (μ N) N k (fun ω ↦ flattening (M N ω) σ * (flattening (M N ω) σ')ᴴ))
      atTop (𝓝 (if σ = σ' then (c : ℂ) else 0)) := by
  classical
  let α : ℕ → ℂ := fun N ↦ if hN : 0 < N then
    (((N : ℝ) ^ k * ∫ ω, ‖M N ω (fun _ ↦ ⟨0, hN⟩)‖ ^ 2 ∂(μ N) : ℝ) : ℂ) else 0
  have hα : Tendsto α atTop (𝓝 (c : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto c).comp hM.tendsto_abs_sq).congr fun N ↦ by
      by_cases hN : 0 < N <;> simp [α, hN]
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) (tendsto_avg_perm_diag σ σ' hα)
  dsimp only; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : 0 < N := by omega
  have hphi : phiN (μ N) N k (fun ω ↦ flattening (M N ω) σ * (flattening (M N ω) σ')ᴴ) =
      ((N : ℂ) ^ k)⁻¹ * ∑ x : Fin (2 * k) → Fin N,
        ∫ ω, M N ω (x ∘ ⇑σ) * star (M N ω (x ∘ ⇑σ')) ∂(μ N) := by
    rw [phiN_def]; simp only [normTrace_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, flattening_apply, integral_const_mul]; congr 1
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_mul_entries hM N _ _).1]
    simp_rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_entries hM N _ _).1]
    rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv (joinIdxEquiv N k) _ _ fun _ ↦ rfl
  rw [hphi, show ((N : ℂ) ^ (2 * k))⁻¹ = ((N : ℂ) ^ k)⁻¹ * ((N : ℂ) ^ k)⁻¹ by
    rw [two_mul, pow_add, mul_inv], mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hEq : x ∘ ⇑σ = x ∘ ⇑σ'
  · rw [ite_eq_left hEq]
    have hid : IdentDistrib (fun ω ↦ M N ω (x ∘ ⇑σ) * star (M N ω (x ∘ ⇑σ)))
        (fun ω ↦ M N ω (fun _ ↦ ⟨0, hNpos⟩) * star (M N ω (fun _ ↦ ⟨0, hNpos⟩))) (μ N) (μ N) :=
      (hM.identDistrib N (x ∘ ⇑σ) (fun _ ↦ ⟨0, hNpos⟩)).comp
        (measurable_id.mul Complex.continuous_conj.measurable)
    rw [← hEq, hid.integral_eq]
    have hsq : (∫ ω, M N ω (fun _ ↦ ⟨0, hNpos⟩) * star (M N ω (fun _ ↦ ⟨0, hNpos⟩)) ∂(μ N)) =
        ((∫ ω, ‖M N ω (fun _ ↦ ⟨0, hNpos⟩)‖ ^ 2 ∂(μ N) : ℝ) : ℂ) := by
      simp_rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]; exact integral_ofReal
    rw [hsq]; simp [α, hNpos, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hN0)]
  · rw [ite_eq_right hEq, mul_zero]
    have hind : IndepFun (fun ω ↦ M N ω (x ∘ ⇑σ)) (fun ω ↦ star (M N ω (x ∘ ⇑σ'))) (μ N) :=
      ((hM.indep N).indepFun hEq).comp measurable_id Complex.continuous_conj.measurable
    rw [hind.integral_fun_mul_eq_mul_integral (hM.aestronglyMeasurable_m N _)
      (Complex.continuous_conj.comp_aestronglyMeasurable (hM.aestronglyMeasurable_m N _)),
      hM.centered N _, zero_mul]

/-- Scalar holomorphic covariance convergence:
$\Phi_N(M_{N,\sigma} M_{N,\sigma'}) \to c'\,\delta_{\sigma,\tau\sigma'}$. -/
theorem tendsto_phiN_mul {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (σ σ' : Equiv.Perm (Fin (2 * k))) :
    Tendsto (fun N ↦ phiN (μ N) N k (fun ω ↦ flattening (M N ω) σ * flattening (M N ω) σ'))
      atTop (𝓝 (if σ = swapPerm k * σ' then c' else 0)) := by
  classical
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    (tendsto_avg_perm_diag σ (swapPerm k * σ') hM.tendsto_sq)
  dsimp only; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : 0 < N := by omega
  have hphi : phiN (μ N) N k (fun ω ↦ flattening (M N ω) σ * flattening (M N ω) σ') =
      ((N : ℂ) ^ k)⁻¹ * ∑ x : Fin (2 * k) → Fin N,
        ∫ ω, M N ω (x ∘ ⇑σ) * M N ω (x ∘ ⇑(swapPerm k * σ')) ∂(μ N) := by
    rw [phiN_def]; simp only [normTrace_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      flattening_apply, integral_const_mul]; congr 1
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_mul_entries hM N _ _).2]
    simp_rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_entries hM N _ _).2]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (joinIdxEquiv N k) _ _ fun ⟨i, j⟩ ↦ ?_
    have hj : joinIdx j i ∘ ⇑σ' = joinIdxEquiv N k (i, j) ∘ ⇑(swapPerm k * σ') := by
      change joinIdx j i ∘ ⇑σ' = joinIdx i j ∘ ⇑(swapPerm k * σ')
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, joinIdx_comp_swapPerm]
    have hi : joinIdx i j ∘ ⇑σ = joinIdxEquiv N k (i, j) ∘ ⇑σ := rfl
    dsimp only; rw [hi, hj]
  rw [hphi, show ((N : ℂ) ^ (2 * k))⁻¹ = ((N : ℂ) ^ k)⁻¹ * ((N : ℂ) ^ k)⁻¹ by
    rw [two_mul, pow_add, mul_inv], mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hEq : x ∘ ⇑σ = x ∘ ⇑(swapPerm k * σ')
  · rw [ite_eq_left hEq]
    have hid : IdentDistrib (fun ω ↦ (M N ω (x ∘ ⇑σ)) ^ 2)
        (fun ω ↦ (M N ω (fun _ ↦ ⟨0, hNpos⟩)) ^ 2) (μ N) (μ N) :=
      (hM.identDistrib N (x ∘ ⇑σ) (fun _ ↦ ⟨0, hNpos⟩)).comp (measurable_id.pow_const 2)
    simp_rw [← hEq, ← sq]; rw [hid.integral_eq]
    simp [hNpos, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hN0)]
  · rw [ite_eq_right hEq, mul_zero,
      ((hM.indep N).indepFun hEq).integral_fun_mul_eq_mul_integral
        (hM.aestronglyMeasurable_m N _) (hM.aestronglyMeasurable_m N _), hM.centered N _, zero_mul]

/-- Operator-valued $^*$-covariance convergence: the $\eta'$-coefficient of
$\mathcal{E}_N(M_{N,\sigma} U_{N,\eta} M_{N,\sigma'}^*)$ converges to
`if σ = permGluing η' η * σ' then (c : ℂ) else 0`. -/
theorem tendsto_condExpCoeff_mul_conjTranspose {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (σ σ' : Equiv.Perm (Fin (2 * k)))
    (η η' : Equiv.Perm (Fin k)) :
    Tendsto (fun N ↦ (condExpCoeff (μ N) N k (fun ω ↦
        flattening (M N ω) σ * permMatrix N k η * (flattening (M N ω) σ')ᴴ)).coeff η')
      atTop (𝓝 (if σ = permGluing η' η * σ' then (c : ℂ) else 0)) :=
  (tendsto_phiN_mul_conjTranspose hM σ (permGluing η' η * σ')).congr fun N ↦ by
    rw [condExpCoeff_coeff, phiN_def, phiN_def]
    refine integral_congr_ae (ae_of_all (μ N) fun ω ↦ ?_)
    dsimp only; rw [← permMatrix_mul_flattening_conjTranspose_mul_conjTranspose]
    simp only [Matrix.mul_assoc]

/-- Operator-valued adjoint covariance convergence: the $\eta'$-coefficient of
$\mathcal{E}_N(M_{N,\sigma}^* U_{N,\eta} M_{N,\sigma'})$ converges to
`if σ = permGluing η η' * σ' then (c : ℂ) else 0`. -/
theorem tendsto_condExpCoeff_conjTranspose_mul {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (σ σ' : Equiv.Perm (Fin (2 * k)))
    (η η' : Equiv.Perm (Fin k)) :
    Tendsto (fun N ↦ (condExpCoeff (μ N) N k (fun ω ↦
        (flattening (M N ω) σ)ᴴ * permMatrix N k η * flattening (M N ω) σ')).coeff η')
      atTop (𝓝 (if σ = permGluing η η' * σ' then (c : ℂ) else 0)) := by
  rw [show (if σ = permGluing η η' * σ' then (c : ℂ) else 0) =
      if permGluing η η' * σ' = σ then (c : ℂ) else 0 by
    by_cases h : σ = permGluing η η' * σ' <;> simp [h, eq_comm]]
  exact (tendsto_phiN_mul_conjTranspose hM (permGluing η η' * σ') σ).congr fun N ↦ by
    rw [condExpCoeff_coeff, phiN_def, phiN_def]
    refine integral_congr_ae (ae_of_all (μ N) fun ω ↦ ?_)
    dsimp only; rw [← permMatrix_mul_flattening_mul_conjTranspose, normTrace_mul_comm]
    simp only [Matrix.mul_assoc]

/-- Operator-valued holomorphic covariance convergence: the $\eta'$-coefficient of
$\mathcal{E}_N(M_{N,\sigma} U_{N,\eta} M_{N,\sigma'})$ converges to
`if σ = swapPerm k * permGluing η η' * σ' then c' else 0`. -/
theorem tendsto_condExpCoeff_mul {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (σ σ' : Equiv.Perm (Fin (2 * k)))
    (η η' : Equiv.Perm (Fin k)) :
    Tendsto (fun N ↦ (condExpCoeff (μ N) N k (fun ω ↦
        flattening (M N ω) σ * permMatrix N k η * flattening (M N ω) σ')).coeff η')
      atTop (𝓝 (if σ = swapPerm k * permGluing η η' * σ' then c' else 0)) := by
  rw [mul_assoc (swapPerm k)]
  exact (tendsto_phiN_mul hM σ (permGluing η η' * σ')).congr fun N ↦ by
    rw [condExpCoeff_coeff, phiN_def, phiN_def]
    refine integral_congr_ae (ae_of_all (μ N) fun ω ↦ ?_)
    dsimp only; rw [← permMatrix_mul_flattening_mul_conjTranspose]; simp only [Matrix.mul_assoc]

private lemma isRandomTensorModel_of_uniform_unit_atoms {k n : ℕ} [NeZero n] (hk : 1 ≤ k)
    (g : Fin n → ℂ) (c' : ℂ) (hnorm : ∀ t, ‖g t‖ = 1) (hzero : ∑ t : Fin n, g t = 0)
    (hsq : ((n : ℂ))⁻¹ * ∑ t : Fin n, (g t) ^ 2 = c') :
    let ν : Measure (Fin n) := uniformOn Set.univ
    let μ : ∀ N, Measure ((Fin (2 * k) → Fin N) → Fin n) := fun _ ↦ Measure.pi fun _ ↦ ν
    let M : ∀ N, ((Fin (2 * k) → Fin N) → Fin n) → (Fin (2 * k) → Fin N) → ℂ :=
      fun N ω idx ↦ (((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * g (ω idx)
    IsRandomTensorModel μ k M 1 c' := by
  intro ν μ M
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hmeas_g : ∀ N : ℕ, Measurable (fun t : Fin n ↦
      (((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * g t) := fun _ ↦ measurable_of_finite _
  have hint_unif : ∀ f : Fin n → ℂ, ∫ t, f t ∂ν = ((n : ℂ))⁻¹ * ∑ t : Fin n, f t := fun f ↦ by
    rw [integral_fintype Integrable.of_finite]
    have hpt : ∀ t : Fin n, ν.real {t} = (n : ℝ)⁻¹ := fun t ↦ by
      rw [measureReal_def, uniformOn_univ, Measure.count_singleton' MeasurableSet.of_discrete,
        Fintype.card_fin]; simp [ENNReal.toReal_natCast, one_div]
    simp_rw [hpt, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum]
  have hint_eval : ∀ (N : ℕ) (idx : Fin (2 * k) → Fin N) (f : Fin n → ℂ),
      ∫ ω, f (ω idx) ∂(μ N) = ∫ t, f t ∂ν := fun N idx f ↦ by
    have hmap := integral_map (μ := μ N) (φ := Function.eval idx)
      (measurable_pi_apply idx).aemeasurable (f := f) (measurable_of_finite f).aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Fin (2 * k) → Fin N ↦ ν) idx).map_eq] at hmap
    exact hmap.symm
  refine
    { isProb := fun _ ↦ inferInstance
      indep := fun N ↦ iIndepFun_pi (X := fun _ t ↦ (((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * g t)
        fun _ ↦ (hmeas_g N).aemeasurable
      identDistrib := fun N idx₁ idx₂ ↦
        ({ aemeasurable_fst := (measurable_pi_apply idx₁).aemeasurable
           aemeasurable_snd := (measurable_pi_apply idx₂).aemeasurable
           map_eq := by rw [(measurePreserving_eval (fun _ ↦ ν) idx₁).map_eq,
             (measurePreserving_eval (fun _ ↦ ν) idx₂).map_eq] } :
          IdentDistrib (Function.eval idx₁) (Function.eval idx₂) (μ N) (μ N)).comp (hmeas_g N)
      aestronglyMeasurable_m := fun N idx ↦
        ((hmeas_g N).comp (measurable_pi_apply idx)).aestronglyMeasurable
      centered := fun N idx ↦ by
        rw [hint_eval N idx (fun t ↦ (((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * g t),
          hint_unif, ← Finset.mul_sum, hzero, mul_zero, mul_zero]
      integrable_norm_pow := fun _ _ _ ↦ Integrable.of_finite
      hc_pos := zero_lt_one
      tendsto_abs_sq := Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ by
        have hpos : 0 < N := by omega
        have hnn : 0 ≤ (Real.sqrt ((N : ℝ) ^ k))⁻¹ := by positivity
        have hpt : ∀ ω, ‖M N ω (fun _ ↦ ⟨0, hpos⟩)‖ ^ 2 = ((N : ℝ) ^ k)⁻¹ := fun ω ↦ by
          rw [show M N ω (fun _ ↦ ⟨0, hpos⟩) =
            (((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * g (ω (fun _ ↦ ⟨0, hpos⟩)) from rfl,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, hnorm, mul_one, inv_pow,
            Real.sq_sqrt (by positivity)]
        simp only [hpos, ↓reduceDIte, hpt, integral_const, probReal_univ, one_smul]
        exact (mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega)))).symm⟩)
        tendsto_const_nhds
      tendsto_sq := Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ by
        have hpos : 0 < N := by omega
        simp only [hpos, ↓reduceDIte]
        rw [hint_eval N (fun _ ↦ ⟨0, hpos⟩)
          (fun t ↦ ((((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * g t) ^ 2), hint_unif]
        simp_rw [mul_pow, ← Finset.mul_sum]
        rw [show ((((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ)) ^ 2 = ((N : ℂ) ^ k)⁻¹ by
            rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by positivity)]; simp,
          mul_left_comm ((n : ℂ)⁻¹), hsq, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))), one_mul]⟩)
        tendsto_const_nhds
      tendsto_higher := fun ℓ₁ ℓ₂ hℓ ↦ by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
          (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
        have hpos : 0 < N := by omega
        simp only [hpos, ↓reduceDIte, norm_mul, norm_pow, Complex.norm_natCast]
        have hscale_le : (Real.sqrt ((N : ℝ) ^ k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
          ((Real.le_sqrt (by positivity) (by positivity)).mpr (by
            rw [one_pow]; exact one_le_pow₀ (by exact_mod_cast hN)))
        have hbd : ∀ ω, ‖M N ω (fun _ ↦ ⟨0, hpos⟩) ^ ℓ₁ *
            star (M N ω (fun _ ↦ ⟨0, hpos⟩)) ^ ℓ₂‖ ≤ (Real.sqrt ((N : ℝ) ^ k))⁻¹ ^ 3 := fun ω ↦ by
          rw [norm_mul, norm_pow, norm_pow, norm_star, show ‖M N ω (fun _ ↦ ⟨0, hpos⟩)‖ =
            (Real.sqrt ((N : ℝ) ^ k))⁻¹ by simp [M, hnorm], ← pow_add]
          exact pow_le_pow_of_le_one (by positivity) hscale_le (by omega)
        calc (N : ℝ) ^ k * ‖∫ ω, M N ω (fun _ ↦ ⟨0, hpos⟩) ^ ℓ₁ *
                star (M N ω (fun _ ↦ ⟨0, hpos⟩)) ^ ℓ₂ ∂(μ N)‖
            ≤ (N : ℝ) ^ k * (Real.sqrt ((N : ℝ) ^ k))⁻¹ ^ 3 :=
              mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
                ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                  (integrable_const _) (ae_of_all _ hbd)).trans (by simp))) (by positivity)
          _ = (Real.sqrt ((N : ℝ) ^ k))⁻¹ := by
              rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, inv_pow,
                Real.sq_sqrt (by positivity), ← mul_assoc,
                mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))), one_mul]
          _ ≤ (Real.sqrt (N : ℝ))⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr (by exact_mod_cast hpos))
              (Real.sqrt_le_sqrt (le_self_pow₀ (by exact_mod_cast hN) (by omega))) }

/-- Non-vacuity witness (real case): for every $k \ge 1$, there exists a random tensor model with
parameter $(1, 1)$ (independent scaled Rademacher entries). -/
theorem exists_isRandomTensorModel_real {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N)) (μ : ∀ N, Measure (Ω N))
      (M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ),
      IsRandomTensorModel μ k M 1 1 :=
  ⟨fun N ↦ (Fin (2 * k) → Fin N) → Fin 2, fun _ ↦ inferInstance,
    fun _ ↦ Measure.pi fun _ ↦ uniformOn Set.univ,
    fun N ω idx ↦ (((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (![1, -1] : Fin 2 → ℂ) (ω idx),
    isRandomTensorModel_of_uniform_unit_atoms hk (![1, -1] : Fin 2 → ℂ) 1
      (fun t ↦ by fin_cases t <;> simp) (by simp [Fin.sum_univ_two])
      (by simp [Fin.sum_univ_two]; norm_num)⟩

/-- Non-vacuity witness (complex case): for every $k \ge 1$, there exists a random tensor model
with parameter $(1, 0)$ (independent scaled uniform fourth roots of unity). -/
theorem exists_isRandomTensorModel_complex {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N)) (μ : ∀ N, Measure (Ω N))
      (M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ),
      IsRandomTensorModel μ k M 1 0 :=
  ⟨fun N ↦ (Fin (2 * k) → Fin N) → Fin 4, fun _ ↦ inferInstance,
    fun _ ↦ Measure.pi fun _ ↦ uniformOn Set.univ,
    fun N ω idx ↦ (((Real.sqrt ((N : ℝ) ^ k))⁻¹ : ℝ) : ℂ) *
      (![1, -1, Complex.I, -Complex.I] : Fin 4 → ℂ) (ω idx),
    isRandomTensorModel_of_uniform_unit_atoms hk (![1, -1, Complex.I, -Complex.I] : Fin 4 → ℂ) 0
      (fun t ↦ by fin_cases t <;> simp) (by simp [Fin.sum_univ_four]) (by simp [Fin.sum_univ_four])⟩

end RandomTensorModelAndCovariance

end Papers.arxiv_2307_11439
