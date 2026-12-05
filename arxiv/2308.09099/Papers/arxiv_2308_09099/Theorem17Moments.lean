module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099,
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09099.OverlapMoments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Exponential Overlap Concentration (Theorem 1.7) and Polynomial Overlap Moments

This module completes the proof of Dey–Wu's exponential overlap concentration bound
(`\cite{DW21a}*{Theorem 1.7}`, `\label{thm1}` in `arXiv:2308.09099`) by integrating the
smart-path differential inequality from `OverlapMoments` over $r \in [0, 1]$ and decoupling the
$r = 0$ endpoint via Hubbard–Stratonovich Gaussian linearization and Hoeffding's lemma, and
deduces the $2p$-th overlap moment bounds
$\mathbb{E}\langle ((\Delta^2 \Lambda (\mathbf{R}_{12} - \mathbf{q}))_s)^{2p} \rangle \le C N^{-p}$
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

section SmartPathIntegration

private lemma hasDerivAt_eta_param (γ α β r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ γ + 2 * α * β ^ 2 * (1 - s)) (-2 * α * β ^ 2) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := (hasDerivAt_id r).const_sub 1
  have h2 : HasDerivAt (fun s : ℝ ↦ γ + 2 * α * β ^ 2 * (1 - s))
      (2 * α * β ^ 2 * (-1)) r := (h1.const_mul (2 * α * β ^ 2)).const_add γ
  refine h2.congr_deriv ?_
  ring

private noncomputable def replicaOverlapMgfEtaDeriv {m N : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (species : Fin N → Fin m) (q : Fin m → ℝ) (h γ β r : ℝ)
    (x : (Fin N → Bool) → ℝ) : ℝ :=
  (-2 * indefiniteIndicator Δ2 * β ^ 2 * (N : ℝ)) *
    ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
      replicaWeight h x σ₁ * replicaWeight h x σ₂ *
        overlapQuadForm Δ2 lam (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s) *
        mskOverlapWeight Δ2 lam species q
          (γ + 2 * indefiniteIndicator Δ2 * β ^ 2 * (1 - r)) σ₁ σ₂

private lemma hasDerivAt_replicaOverlapMgf_eta {m N : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (species : Fin N → Fin m) (q : Fin m → ℝ) (h γ β r : ℝ)
    (x : (Fin N → Bool) → ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ replicaOverlapMgf Δ2 lam species q h
        (γ + 2 * indefiniteIndicator Δ2 * β ^ 2 * (1 - s)) x)
      (replicaOverlapMgfEtaDeriv Δ2 lam species q h γ β r x) r := by
  let α := indefiniteIndicator Δ2
  let η : ℝ → ℝ := fun s ↦ γ + 2 * α * β ^ 2 * (1 - s)
  let Pform : (Fin N → Bool) → (Fin N → Bool) → ℝ := fun σ₁ σ₂ ↦
    overlapQuadForm Δ2 lam (fun k ↦ speciesOverlap species σ₁ σ₂ k - q k)
  have hterm : ∀ σ₁ σ₂ : Fin N → Bool,
      HasDerivAt
        (fun s : ℝ ↦ replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q (η s) σ₁ σ₂)
        ((-2 * α * β ^ 2 * (N : ℝ)) *
          (replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            Pform σ₁ σ₂ * mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂)) r := by
    intro σ₁ σ₂
    have hexp_lin : HasDerivAt (fun s : ℝ ↦ η s * (N : ℝ) * Pform σ₁ σ₂)
        ((-2 * α * β ^ 2) * (N : ℝ) * Pform σ₁ σ₂) r :=
      ((hasDerivAt_eta_param γ α β r).mul_const (N : ℝ)).mul_const (Pform σ₁ σ₂)
    have hW : HasDerivAt (fun s : ℝ ↦ mskOverlapWeight Δ2 lam species q (η s) σ₁ σ₂)
        (mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂ *
          ((-2 * α * β ^ 2) * (N : ℝ) * Pform σ₁ σ₂)) r := by
      simpa only [mskOverlapWeight_def, Pform] using hexp_lin.exp
    refine (hW.const_mul (replicaWeight h x σ₁ * replicaWeight h x σ₂)).congr_deriv ?_
    ring
  have hinner : ∀ σ₁ : Fin N → Bool,
      HasDerivAt
        (fun s : ℝ ↦ ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q (η s) σ₁ σ₂)
        (∑ σ₂ : Fin N → Bool, (-2 * α * β ^ 2 * (N : ℝ)) *
          (replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            Pform σ₁ σ₂ * mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂)) r := fun σ₁ ↦
    HasDerivAt.fun_sum fun σ₂ _ ↦ hterm σ₁ σ₂
  have houter := HasDerivAt.fun_sum fun σ₁ (_ : σ₁ ∈ Finset.univ) ↦ hinner σ₁
  simpa only [replicaOverlapMgf_def] using houter.congr_deriv (by
    dsimp only [replicaOverlapMgfEtaDeriv, α, η, Pform]
    simp_rw [Finset.mul_sum])

private lemma replicaOverlapMgf_uniform_bounds_Icc {m N : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (species : Fin N → Fin m) (q : Fin m → ℝ) (h γ β : ℝ) (hγ : 0 ≤ γ) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : (Fin N → Bool) → ℝ,
      |replicaOverlapMgf Δ2 lam species q h
        (γ + 2 * indefiniteIndicator Δ2 * β ^ 2 * (1 - r)) x| ≤ M ∧
      |replicaOverlapMgfEtaDeriv Δ2 lam species q h γ β r x| ≤ M := by
  let α := indefiniteIndicator Δ2
  let η : ℝ → ℝ := fun r ↦ γ + 2 * α * β ^ 2 * (1 - r)
  let Pform : (Fin N → Bool) → (Fin N → Bool) → ℝ := fun σ₁ σ₂ ↦
    overlapQuadForm Δ2 lam (fun k ↦ speciesOverlap species σ₁ σ₂ k - q k)
  let Qmax : ℝ := ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, Pform σ₁ σ₂
  have hP_nn : ∀ σ₁ σ₂ : Fin N → Bool, 0 ≤ Pform σ₁ σ₂ := fun σ₁ σ₂ ↦
    overlapQuadForm_nonneg Δ2 lam _
  have hQmax_nn : 0 ≤ Qmax :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hP_nn _ _
  have hP_le_Qmax : ∀ σ₁ σ₂ : Fin N → Bool, Pform σ₁ σ₂ ≤ Qmax := fun σ₁ σ₂ ↦ by
    dsimp only [Qmax]
    exact (Finset.single_le_sum (fun τ₂ _ ↦ hP_nn σ₁ τ₂) (Finset.mem_univ σ₂)).trans
      (Finset.single_le_sum (fun τ₁ _ ↦ Finset.sum_nonneg fun τ₂ _ ↦ hP_nn τ₁ τ₂)
        (Finset.mem_univ σ₁))
  let ηMax : ℝ := γ + 2 * α * β ^ 2
  have hα_pos : 0 < α := by linarith [one_le_indefiniteIndicator Δ2]
  have hη_bounds : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ η r ∧ η r ≤ ηMax := by
    intro r hr
    have h1 : 0 ≤ 2 * α * β ^ 2 * (1 - r) := mul_nonneg (by positivity) (sub_nonneg.mpr hr.2)
    have h2 : 2 * α * β ^ 2 * (1 - r) ≤ 2 * α * β ^ 2 :=
      mul_le_of_le_one_right (by positivity) (by linarith [hr.1])
    exact ⟨by dsimp [η]; linarith, by dsimp [η, ηMax]; linarith⟩
  let Wmax : ℝ := Real.exp (ηMax * (N : ℝ) * Qmax)
  have hW_nn : ∀ (r : ℝ) (σ₁ σ₂ : Fin N → Bool),
      0 ≤ mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂ := fun r σ₁ σ₂ ↦ by
    rw [mskOverlapWeight_def]; exact (Real.exp_pos _).le
  have hW_le : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ σ₁ σ₂ : Fin N → Bool,
      mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂ ≤ Wmax := by
    intro r hr σ₁ σ₂
    rw [mskOverlapWeight_def]
    refine Real.exp_le_exp.mpr ?_
    have h1 : η r * (N : ℝ) * Pform σ₁ σ₂ ≤ ηMax * (N : ℝ) * Pform σ₁ σ₂ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hη_bounds r hr).2 (Nat.cast_nonneg N))
        (hP_nn σ₁ σ₂)
    exact h1.trans (mul_le_mul_of_nonneg_left (hP_le_Qmax σ₁ σ₂)
      (mul_nonneg (by linarith [(hη_bounds r hr).1, (hη_bounds r hr).2]) (Nat.cast_nonneg N)))
  let M : ℝ := (2 * α * β ^ 2 * (N : ℝ) * Qmax + 1) * Wmax + 1
  refine ⟨M, by positivity, fun r hr x ↦ ?_⟩
  have hZ_pos : 0 < replicaPartition h x := by
    rw [replicaPartition_def]
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw_nn : ∀ σ : Fin N → Bool, 0 ≤ replicaWeight h x σ := fun σ ↦ by
    rw [replicaWeight_def]; exact div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hw_sum : ∑ σ : Fin N → Bool, replicaWeight h x σ = 1 := by
    simp only [replicaWeight_def, ← Finset.sum_div, ← replicaPartition_def]
    exact div_self hZ_pos.ne'
  have h0_nn : 0 ≤ replicaOverlapMgf Δ2 lam species q h (η r) x := by
    rw [replicaOverlapMgf_def]
    exact Finset.sum_nonneg fun σ₁ _ ↦ Finset.sum_nonneg fun σ₂ _ ↦
      mul_nonneg (mul_nonneg (hw_nn σ₁) (hw_nn σ₂)) (hW_nn r σ₁ σ₂)
  have h0_le : replicaOverlapMgf Δ2 lam species q h (η r) x ≤ Wmax := by
    rw [replicaOverlapMgf_def]
    calc ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂
        ≤ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            replicaWeight h x σ₁ * replicaWeight h x σ₂ * Wmax :=
          Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦
            mul_le_mul_of_nonneg_left (hW_le r hr σ₁ σ₂) (mul_nonneg (hw_nn σ₁) (hw_nn σ₂))
      _ = Wmax := by simp only [← Finset.sum_mul, ← Finset.mul_sum, hw_sum]; ring
  have h0 : |replicaOverlapMgf Δ2 lam species q h (η r) x| ≤ M := by
    rw [abs_of_nonneg h0_nn]
    have hW_pos : 0 ≤ Wmax := (Real.exp_pos _).le
    nlinarith [show 0 ≤ 2 * α * β ^ 2 * (N : ℝ) * Qmax by positivity]
  have hsum_d_nn : 0 ≤ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
      replicaWeight h x σ₁ * replicaWeight h x σ₂ *
        Pform σ₁ σ₂ * mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂ :=
    Finset.sum_nonneg fun σ₁ _ ↦ Finset.sum_nonneg fun σ₂ _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hw_nn σ₁) (hw_nn σ₂))
        (hP_nn σ₁ σ₂)) (hW_nn r σ₁ σ₂)
  have hsum_d_le : (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
      replicaWeight h x σ₁ * replicaWeight h x σ₂ *
        Pform σ₁ σ₂ * mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂) ≤ Qmax * Wmax := by
    calc ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            Pform σ₁ σ₂ * mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂
        ≤ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            replicaWeight h x σ₁ * replicaWeight h x σ₂ * (Qmax * Wmax) := by
          refine Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦ ?_
          have hpw : Pform σ₁ σ₂ * mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂ ≤ Qmax * Wmax :=
            mul_le_mul (hP_le_Qmax σ₁ σ₂) (hW_le r hr σ₁ σ₂) (hW_nn r σ₁ σ₂) hQmax_nn
          have hc : 0 ≤ replicaWeight h x σ₁ * replicaWeight h x σ₂ :=
            mul_nonneg (hw_nn σ₁) (hw_nn σ₂)
          nlinarith
      _ = Qmax * Wmax := by simp only [← Finset.sum_mul, ← Finset.mul_sum, hw_sum]; ring
  have hd : |replicaOverlapMgfEtaDeriv Δ2 lam species q h γ β r x| ≤ M := by
    dsimp only [replicaOverlapMgfEtaDeriv, α, η, Pform]
    have hneg_pref : -2 * α * β ^ 2 * (N : ℝ) ≤ 0 := by
      have : 0 ≤ 2 * α * β ^ 2 * (N : ℝ) := by positivity
      linarith
    rw [abs_mul, abs_of_nonpos hneg_pref, abs_of_nonneg hsum_d_nn]
    have h1 : (2 * α * β ^ 2 * (N : ℝ)) *
        (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            Pform σ₁ σ₂ * mskOverlapWeight Δ2 lam species q (η r) σ₁ σ₂) ≤
        (2 * α * β ^ 2 * (N : ℝ)) * (Qmax * Wmax) :=
      mul_le_mul_of_nonneg_left hsum_d_le (by positivity)
    have hW_pos : 0 ≤ Wmax := (Real.exp_pos _).le
    have hpref_eq : -(-2 * α * β ^ 2 * (N : ℝ)) = 2 * α * β ^ 2 * (N : ℝ) := by ring
    rw [hpref_eq]
    dsimp only [M]
    nlinarith
  exact ⟨h0, hd⟩

private lemma continuous_replicaOverlapMgf_pair {m N : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (species : Fin N → Fin m) (q : Fin m → ℝ) (h γ β : ℝ) :
    Continuous (fun p : ℝ × ((Fin N → Bool) → ℝ) ↦
      replicaOverlapMgf Δ2 lam species q h
        (γ + 2 * indefiniteIndicator Δ2 * β ^ 2 * (1 - p.1)) p.2) := by
  simp only [replicaOverlapMgf_def, replicaWeight_def, replicaPartition_def, mskOverlapWeight_def]
  fun_prop
    (disch := intro p; exact (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')

private lemma continuous_replicaOverlapMgfEtaDeriv_pair {m N : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (species : Fin N → Fin m) (q : Fin m → ℝ) (h γ β : ℝ) :
    Continuous (fun p : ℝ × ((Fin N → Bool) → ℝ) ↦
      replicaOverlapMgfEtaDeriv Δ2 lam species q h γ β p.1 p.2) := by
  simp only [replicaOverlapMgfEtaDeriv, replicaWeight_def, replicaPartition_def,
    mskOverlapWeight_def]
  fun_prop
    (disch := intro p; exact (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')

/-- **Smart-path interpolation inequality (`r = 1` vs `r = 0`)**: for $0 \le \gamma$, integrating
the smart-path differential inequality over $r \in [0, 1]$ yields
$\mathbb{E}\langle \exp(\gamma N \mathcal{P}(\mathbf{R}_{12} - \mathbf{q})) \rangle \le
\mathbb{E}_{\xi}\langle \exp((\gamma + 2\alpha\beta^2) N
\mathcal{P}(\mathbf{R}_{12} - \mathbf{q})) \rangle_{\mathrm{cav}}$. -/
theorem integral_replicaOverlapMgf_end_le_start {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {species : Fin N → Fin m} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} (hg : IsMskDisorder Δ2 species P g)
    (β : ℝ) {q : Fin m → ℝ} (hq : ∀ s, 0 ≤ q s) (h : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    let P_ξ : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)
    ∫ ω, replicaOverlapMgf Δ2 (lamN N species) species q h γ (mskField β N (g ω)) ∂P ≤
      ∫ ξ : Fin N → ℝ,
        replicaOverlapMgf Δ2 (lamN N species) species q h
          (γ + 2 * indefiniteIndicator Δ2 * β ^ 2)
          (cavityField Δ2 (lamN N species) species β q ξ) ∂P_ξ := by
  intro P_ξ
  obtain ⟨hP, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  have : IsProbabilityMeasure P_ξ := inferInstance
  let P' : Measure (Ω × (Fin N → ℝ)) := P.prod P_ξ
  let u : (Ω × (Fin N → ℝ)) → (Fin N → Bool) → ℝ := fun p ↦ mskField β N (g p.1)
  let v : (Ω × (Fin N → ℝ)) → (Fin N → Bool) → ℝ :=
    fun p ↦ cavityField Δ2 (lamN N species) species β q p.2
  let α := indefiniteIndicator Δ2
  let η : ℝ → ℝ := fun r ↦ γ + 2 * α * β ^ 2 * (1 - r)
  let G : ℝ → ((Fin N → Bool) → ℝ) → ℝ := fun r x ↦
    replicaOverlapMgf Δ2 (lamN N species) species q h (η r) x
  let Φ : ℝ → ℝ := fun r ↦ ∫ p, G r (gaussianSmartPath u v r p) ∂P'
  obtain ⟨hu_gauss_P, hu_mean_P⟩ := mskField_hasGaussianLaw_and_mean hg β
  obtain ⟨hv_gauss_ξ, hv_mean_ξ⟩ :=
    cavityField_hasGaussianLaw_and_mean Δ2 (lamN N species) species β q
  have hu_meas : Measurable (fun ω : Ω ↦ mskField β N (g ω)) := by
    refine Measurable.of_eval fun σ ↦ ?_
    simp only [mskField_def]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ?_)
    exact ((hmeas_g i j).mul_const _).mul_const _
  have hv_cont :
      Continuous (fun ξ : Fin N → ℝ ↦ cavityField Δ2 (lamN N species) species β q ξ) := by
    refine continuous_pi fun σ ↦ ?_
    simp only [cavityField_def]; fun_prop
  have hu_gauss : HasGaussianLaw u P' := by
    have hmap : P'.map Prod.fst = P := by
      dsimp only [P']
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    refine ⟨(hu_meas.comp measurable_fst).aemeasurable, ?_⟩
    have heq : P'.map u = P.map (fun ω ↦ mskField β N (g ω)) := by
      rw [← hmap, Measure.map_map hu_meas measurable_fst]
      rfl
    rw [heq]; exact hu_gauss_P.isGaussian_map
  have hv_gauss : HasGaussianLaw v P' := by
    have hmap : P'.map Prod.snd = P_ξ := by
      dsimp only [P']
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    refine ⟨(hv_cont.measurable.comp measurable_snd).aemeasurable, ?_⟩
    have heq : P'.map v = P_ξ.map (fun ξ ↦ cavityField Δ2 (lamN N species) species β q ξ) := by
      rw [← hmap, Measure.map_map hv_cont.measurable measurable_snd]
      rfl
    rw [heq]; exact hv_gauss_ξ.isGaussian_map
  have hu_mean : ∀ σ : Fin N → Bool, ∫ p, u p σ ∂P' = 0 := fun σ ↦ by
    have hint : Integrable (fun ω : Ω ↦ mskField β N (g ω) σ) P :=
      (hu_gauss_P.map_fun (ContinuousLinearMap.proj σ)).integrable
    dsimp only [P', u]
    rw [MeasureTheory.integral_prod _ (hint.comp_fst P_ξ)]
    simp [integral_const, hu_mean_P σ]
  have hv_mean : ∀ σ : Fin N → Bool, ∫ p, v p σ ∂P' = 0 := fun σ ↦ by
    have hint : Integrable
        (fun ξ : Fin N → ℝ ↦ cavityField Δ2 (lamN N species) species β q ξ σ) P_ξ :=
      (hv_gauss_ξ.map_fun (ContinuousLinearMap.proj σ)).integrable
    dsimp only [P', v]
    rw [MeasureTheory.integral_prod _ (hint.comp_snd P)]
    simp [P_ξ, hv_mean_ξ]
  have hfst_snd : IndepFun (Prod.fst : Ω × (Fin N → ℝ) → Ω) Prod.snd P' := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have h1 : (Prod.fst : Ω × (Fin N → ℝ) → Ω) ⁻¹' s = s ×ˢ Set.univ := by ext p; simp
    have h2 : (Prod.snd : Ω × (Fin N → ℝ) → Fin N → ℝ) ⁻¹' t = Set.univ ×ˢ t := by ext p; simp
    have h3 : (s ×ˢ (Set.univ : Set (Fin N → ℝ))) ∩ ((Set.univ : Set Ω) ×ˢ t) = s ×ˢ t := by
      ext p; simp
    rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp [measure_univ]
  have huv_indep : IndepFun u v P' := hfst_snd.comp hu_meas hv_cont.measurable
  obtain ⟨M, hM_pos, hM_bound⟩ :=
    replicaOverlapMgf_uniform_bounds_Icc Δ2 (lamN N species) species q h γ β hγ
  have hpath_cont : ∀ p : Ω × (Fin N → ℝ), Continuous (fun r : ℝ ↦ gaussianSmartPath u v r p) := by
    intro p; refine continuous_pi fun σ ↦ ?_
    simp only [gaussianSmartPath_apply]
    exact ((Real.continuous_sqrt.comp continuous_id).mul continuous_const).add
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const)
  have hpath_meas : ∀ r : ℝ, Measurable (gaussianSmartPath u v r) := fun r ↦ by
    refine Measurable.of_eval fun σ ↦ ?_
    simp only [gaussianSmartPath_apply]
    exact (((measurable_pi_apply σ).comp (hu_meas.comp measurable_fst)).const_mul _).add
      (((measurable_pi_apply σ).comp (hv_cont.measurable.comp measurable_snd)).const_mul _)
  have hG_cont := continuous_replicaOverlapMgf_pair Δ2 (lamN N species) species q h γ β
  have hGd_cont := continuous_replicaOverlapMgfEtaDeriv_pair Δ2 (lamN N species) species q h γ β
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro r_seq hr_x hr_lim
    change Filter.Tendsto (fun n ↦ Φ (r_seq n).1) Filter.atTop (nhds (Φ hr_x.1))
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Filter.Eventually.of_forall fun n ↦
        ((hG_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
          (hpath_meas (r_seq n).1)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun p ↦ ?_)
      (integrable_const M)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · rw [Real.norm_eq_abs]; exact (hM_bound (r_seq n).1 (r_seq n).2 _).1
    · have hpair : Filter.Tendsto (fun n ↦ ((r_seq n).1, gaussianSmartPath u v (r_seq n).1 p))
          Filter.atTop (nhds (hr_x.1, gaussianSmartPath u v hr_x.1 p)) :=
        ((continuous_subtype_val.tendsto hr_x).comp hr_lim).prodMk_nhds
          ((hpath_cont p).continuousAt.tendsto.comp
            ((continuous_subtype_val.tendsto hr_x).comp hr_lim))
      exact hG_cont.continuousAt.tendsto.comp hpair
  have hΦ_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Φ
        ((∫ p, replicaOverlapMgfEtaDeriv Δ2 (lamN N species) species q h γ β r
            (gaussianSmartPath u v r p) ∂P') +
          (∫ p, gaussianSmartPathOp u v P' (G r) (gaussianSmartPath u v r p) ∂P')) r := by
    intro r hr
    have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
    obtain ⟨M₂, _hM₂_pos, hM₂_bound⟩ :=
      replicaOverlapMgf_bound_and_deriv_bounds Δ2 (lamN N species) species q h (η r)
    have hsp := hasDerivAt_integral_gaussianSmartPath hu_gauss hv_gauss hu_mean hv_mean
      huv_indep (contDiff_replicaOverlapMgf Δ2 (lamN N species) species q h (η r))
      ⟨M₂, 0, fun x ↦ by
        obtain ⟨b0, b1, b2⟩ := hM₂_bound x
        refine ⟨by simpa using b0, by simpa using b1, ?_⟩
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
          show (1 : ℕ) = 0 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
        simpa using b2⟩ hr
    rw [hasDerivAt_iff_tendsto_slope] at hsp ⊢
    let D₁ : ℝ := ∫ p, replicaOverlapMgfEtaDeriv Δ2 (lamN N species) species q h γ β r
      (gaussianSmartPath u v r p) ∂P'
    have hI_int : ∀ (t : ℝ) (s : ℝ),
        Integrable (fun p ↦ G t (gaussianSmartPath u v s p)) P' := by
      intro t s
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · refine (integrable_const M).mono'
          (((hG_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
            (hpath_meas s)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs]; exact (hM_bound t ht _).1
      · obtain ⟨M_t, _, hM_t⟩ :=
          replicaOverlapMgf_bound_and_deriv_bounds Δ2 (lamN N species) species q h (η t)
        refine (integrable_const M_t).mono'
          (((hG_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
            (hpath_meas s)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p ↦ ?_)
        exact (hM_t _).1
    have hsplit_slope : ∀ᶠ s in nhdsWithin r {r}ᶜ,
        slope Φ r s =
          (∫ p, (s - r)⁻¹ *
            (G s (gaussianSmartPath u v s p) - G r (gaussianSmartPath u v s p)) ∂P') +
          slope (fun t ↦ ∫ p, G r (gaussianSmartPath u v t p) ∂P') r s := by
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [slope_def_field, slope_def_field]
      have hdiff : Φ s - Φ r =
          (∫ p, G s (gaussianSmartPath u v s p) - G r (gaussianSmartPath u v s p) ∂P') +
          ((∫ p, G r (gaussianSmartPath u v s p) ∂P') -
            (∫ p, G r (gaussianSmartPath u v r p) ∂P')) := by
        simp only [Φ]
        rw [integral_sub (hI_int s s) (hI_int r s)]
        ring
      rw [hdiff, div_eq_inv_mul, div_eq_inv_mul, mul_add, integral_const_mul]
    have hfirst_lim : Filter.Tendsto
        (fun s ↦ ∫ p, (s - r)⁻¹ *
          (G s (gaussianSmartPath u v s p) - G r (gaussianSmartPath u v s p)) ∂P')
        (nhdsWithin r {r}ᶜ) (nhds D₁) := by
      rw [Filter.tendsto_iff_seq_tendsto]
      intro s hs_lim
      rw [tendsto_nhdsWithin_iff] at hs_lim
      obtain ⟨hs_r, hs_ne⟩ := hs_lim
      have hs_ioo : ∀ᶠ n in Filter.atTop, s n ∈ Set.Ioo (0 : ℝ) 1 :=
        hs_r.eventually (Ioo_mem_nhds hr.1 hr.2)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hs_ioo
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hs_ne
      let N₂ : ℕ := max N₀ N₁
      let s' : ℕ → ℝ := fun n ↦ s (n + N₂)
      have hs'_ioo : ∀ n : ℕ, s' n ∈ Set.Ioo (0 : ℝ) 1 :=
        fun n ↦ hN₀ (n + N₂) (le_trans (le_max_left N₀ N₁) (by omega))
      have hs'_ne : ∀ n : ℕ, s' n ≠ r :=
        fun n ↦ hN₁ (n + N₂) (le_trans (le_max_right N₀ N₁) (by omega))
      have hs'_r : Filter.Tendsto s' Filter.atTop (nhds r) :=
        hs_r.comp (Filter.tendsto_add_atTop_nat N₂)
      have hmvt : ∀ (n : ℕ) (p : Ω × (Fin N → ℝ)), ∃ c ∈ Set.Icc (0 : ℝ) 1,
          |c - r| ≤ |s' n - r| ∧
          (s' n - r)⁻¹ * (G (s' n) (gaussianSmartPath u v (s' n) p) -
            G r (gaussianSmartPath u v (s' n) p)) =
            replicaOverlapMgfEtaDeriv Δ2 (lamN N species) species q h γ β c
              (gaussianSmartPath u v (s' n) p) := by
        intro n p
        set x := gaussianSmartPath u v (s' n) p
        have hs'_icc : s' n ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hs'_ioo n)
        rcases lt_or_gt_of_ne (hs'_ne n) with hlt | hgt
        · obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ G t x)
            (fun t ↦ replicaOverlapMgfEtaDeriv Δ2 (lamN N species) species q h γ β t x) hlt
            (fun t _ ↦ (hasDerivAt_replicaOverlapMgf_eta
              Δ2 (lamN N species) species q h γ β t x).continuousAt.continuousWithinAt)
            (fun t _ ↦ hasDerivAt_replicaOverlapMgf_eta Δ2 (lamN N species) species q h γ β t x)
          refine ⟨c, ⟨le_trans hs'_icc.1 hc_ioo.1.le, le_trans hc_ioo.2.le hr_icc.2⟩, ?_, ?_⟩
          · rw [abs_of_neg (sub_neg.mpr hc_ioo.2), abs_of_neg (sub_neg.mpr hlt)]
            linarith [hc_ioo.1]
          · rw [hc_eq, div_eq_inv_mul]
            have hneg : -(r - s' n) = s' n - r := by ring
            rw [← hneg, inv_neg]; ring
        · obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ G t x)
            (fun t ↦ replicaOverlapMgfEtaDeriv Δ2 (lamN N species) species q h γ β t x) hgt
            (fun t _ ↦ (hasDerivAt_replicaOverlapMgf_eta
              Δ2 (lamN N species) species q h γ β t x).continuousAt.continuousWithinAt)
            (fun t _ ↦ hasDerivAt_replicaOverlapMgf_eta Δ2 (lamN N species) species q h γ β t x)
          refine ⟨c, ⟨le_trans hr_icc.1 hc_ioo.1.le, le_trans hc_ioo.2.le hs'_icc.2⟩, ?_, ?_⟩
          · rw [abs_of_pos (sub_pos.mpr hc_ioo.1), abs_of_pos (sub_pos.mpr hgt)]
            linarith [hc_ioo.2]
          · rw [hc_eq, div_eq_inv_mul]
      rw [← Filter.tendsto_add_atTop_iff_nat N₂]
      change Filter.Tendsto (fun n ↦ ∫ p, (s' n - r)⁻¹ *
        (G (s' n) (gaussianSmartPath u v (s' n) p) -
          G r (gaussianSmartPath u v (s' n) p)) ∂P') Filter.atTop (nhds D₁)
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
        (Filter.Eventually.of_forall fun n ↦
          ((hI_int (s' n) (s' n)).sub (hI_int r (s' n))).const_mul _ |>.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun p ↦ ?_)
        (integrable_const M)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      · obtain ⟨c, hc_icc, _, hc_eq⟩ := hmvt n p
        rw [Real.norm_eq_abs, hc_eq]
        exact (hM_bound c hc_icc _).2
      · let c_seq : ℕ → ℝ := fun n ↦ Classical.choose (hmvt n p)
        have hc_spec : ∀ n, c_seq n ∈ Set.Icc (0 : ℝ) 1 ∧ |c_seq n - r| ≤ |s' n - r| ∧
            (s' n - r)⁻¹ * (G (s' n) (gaussianSmartPath u v (s' n) p) -
              G r (gaussianSmartPath u v (s' n) p)) =
              replicaOverlapMgfEtaDeriv Δ2 (lamN N species) species q h γ β (c_seq n)
                (gaussianSmartPath u v (s' n) p) := fun n ↦ Classical.choose_spec (hmvt n p)
        have hc_r : Filter.Tendsto c_seq Filter.atTop (nhds r) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ by simpa [Real.norm_eq_abs] using (hc_spec n).2.1) ?_
          have := tendsto_iff_norm_sub_tendsto_zero.mp hs'_r
          simpa [Real.norm_eq_abs] using this
        have hpair : Filter.Tendsto
            (fun n ↦ (c_seq n, gaussianSmartPath u v (s' n) p))
            Filter.atTop (nhds (r, gaussianSmartPath u v r p)) :=
          hc_r.prodMk_nhds ((hpath_cont p).continuousAt.tendsto.comp hs'_r)
        have hlim := hGd_cont.continuousAt.tendsto.comp hpair
        refine hlim.congr fun n ↦ (hc_spec n).2.2.symm
    have hsum_lim := hfirst_lim.add hsp
    have hlim_eq :
        D₁ + (1 / 2 : ℝ) * ∑ i : Fin N → Bool, ∑ j : Fin N → Bool,
          ((∫ p, u p i * u p j ∂P') - (∫ p, v p i * v p j ∂P')) *
            ∫ p, fderiv ℝ (fun y ↦
              fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r))
                y (Pi.single j 1)) (gaussianSmartPath u v r p) (Pi.single i 1) ∂P' =
        (∫ p, replicaOverlapMgfEtaDeriv Δ2 (lamN N species) species q h γ β r
            (gaussianSmartPath u v r p) ∂P') +
          (∫ p, gaussianSmartPathOp u v P' (G r) (gaussianSmartPath u v r p) ∂P') := by
      dsimp only [D₁, G]
      congr 1
      have hfd1_cd : ContDiff ℝ 1
          (fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r))) :=
        (contDiff_replicaOverlapMgf Δ2 (lamN N species) species q h (η r)).fderiv_right
          (m := 1) (by norm_num)
      have hop_int : ∀ i j : Fin N → Bool,
          Integrable (fun p ↦ fderiv ℝ (fun y ↦
            fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r)) y (Pi.single j 1))
            (gaussianSmartPath u v r p) (Pi.single i 1)) P' := by
        intro i j
        have h1 : ContDiff ℝ 1 (fun y : (Fin N → Bool) → ℝ ↦
            fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r)) y
              (Pi.single j (1 : ℝ))) :=
          (contDiff_const (c := ContinuousLinearMap.apply ℝ ℝ
            (Pi.single j (1 : ℝ) : (Fin N → Bool) → ℝ))).clm_apply hfd1_cd
        have h2 : Continuous (fun y ↦ fderiv ℝ (fun z ↦
            fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r)) z (Pi.single j 1))
            y (Pi.single i 1)) :=
          (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const
        refine (integrable_const M₂).mono'
          ((h2.measurable.comp (hpath_meas r)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        have hclm : fderiv ℝ (fun z ↦
            fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r)) z (Pi.single j 1))
            (gaussianSmartPath u v r p) =
            (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp
              (fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r)))
                (gaussianSmartPath u v r p)) := by
          have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp
            (gaussianSmartPath u v r p)
            ((hfd1_cd.differentiable (by simp) (gaussianSmartPath u v r p)).hasFDerivAt)
          exact hcomp.fderiv
        rw [hclm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          ← Real.norm_eq_abs]
        have hn1 : ‖(Pi.single i (1 : ℝ) : (Fin N → Bool) → ℝ)‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro τ; by_cases hτ : τ = i <;> simp [hτ]
        have hn2 : ‖(Pi.single j (1 : ℝ) : (Fin N → Bool) → ℝ)‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro τ; by_cases hτ : τ = j <;> simp [hτ]
        have hop1 : ‖fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r)))
            (gaussianSmartPath u v r p) (Pi.single i 1) (Pi.single j 1)‖ ≤
            ‖fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r)))
              (gaussianSmartPath u v r p)‖ *
              ‖(Pi.single i (1 : ℝ) : (Fin N → Bool) → ℝ)‖ *
              ‖(Pi.single j (1 : ℝ) : (Fin N → Bool) → ℝ)‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        have hM₂_nn : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM₂_bound 0).2.2
        calc ‖fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r)))
              (gaussianSmartPath u v r p) (Pi.single i 1) (Pi.single j 1)‖
            ≤ ‖fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 (lamN N species) species q h (η r)))
                (gaussianSmartPath u v r p)‖ *
                ‖(Pi.single i (1 : ℝ) : (Fin N → Bool) → ℝ)‖ *
                ‖(Pi.single j (1 : ℝ) : (Fin N → Bool) → ℝ)‖ := hop1
          _ ≤ M₂ * 1 * 1 :=
              mul_le_mul (mul_le_mul (hM₂_bound _).2.2 hn1 (norm_nonneg _) hM₂_nn)
                hn2 (norm_nonneg _) (mul_nonneg hM₂_nn zero_le_one)
          _ = M₂ := by ring
      simp_rw [gaussianSmartPathOp_apply]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hop_int i j).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hop_int i j).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
    rw [hlim_eq] at hsum_lim
    exact hsum_lim.congr' (hsplit_slope.mono fun _ h ↦ h.symm)
  have hΦ_deriv_nonpos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv Φ r ≤ 0 := by
    intro r hr
    rw [(hΦ_deriv r hr).deriv]
    have hα_nn : 0 ≤ α := by linarith [one_le_indefiniteIndicator Δ2]
    have hηr : 0 ≤ η r := by
      have : 0 ≤ 2 * α * β ^ 2 * (1 - r) :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg β)) (by linarith [hr.2])
      dsimp [η]; linarith
    have hint1 : Integrable (fun p ↦ replicaOverlapMgfEtaDeriv Δ2 (lamN N species) species q h γ β r
        (gaussianSmartPath u v r p)) P' := by
      refine (integrable_const M).mono'
        (((hGd_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
          (hpath_meas r)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs]; exact (hM_bound r (Set.Ioo_subset_Icc_self hr) _).2
    have hint2 : Integrable (fun p ↦ gaussianSmartPathOp u v P' (G r)
        (gaussianSmartPath u v r p)) P' := by
      obtain ⟨M₂, _, hM₂⟩ :=
        replicaOverlapMgf_bound_and_deriv_bounds Δ2 (lamN N species) species q h (η r)
      let c_cov : (Fin N → Bool) → (Fin N → Bool) → ℝ := fun σ₁ σ₂ ↦
        (∫ p, u p σ₁ * u p σ₂ ∂P') - (∫ p, v p σ₁ * v p σ₂ ∂P')
      let B : ℝ := (1 / 2 : ℝ) * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, |c_cov σ₁ σ₂|) * M₂
      have hfd1_cd : ContDiff ℝ 1 (fderiv ℝ (G r)) :=
        (contDiff_replicaOverlapMgf Δ2 (lamN N species) species q h (η r)).fderiv_right
          (m := 1) (by norm_num)
      have hop_cont : Continuous (gaussianSmartPathOp u v P' (G r)) := by
        dsimp only [gaussianSmartPathOp_def]; fun_prop
      refine (integrable_const B).mono'
        ((hop_cont.measurable.comp (hpath_meas r)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, gaussianSmartPathOp_apply]
      set x := gaussianSmartPath u v r p
      calc |(1 / 2 : ℝ) * ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            c_cov σ₁ σ₂ *
              fderiv ℝ (fun y ↦ fderiv ℝ (G r) y (Pi.single σ₂ 1)) x (Pi.single σ₁ 1)|
          ≤ (1 / 2 : ℝ) * ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
              |c_cov σ₁ σ₂| * M₂ := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun σ₁ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun σ₂ _ ↦ ?_))) (by norm_num)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hfd2 : |fderiv ℝ (fun y ↦ fderiv ℝ (G r) y (Pi.single σ₂ 1)) x
                (Pi.single σ₁ 1)| ≤ M₂ := by
              have hclm : fderiv ℝ (fun y ↦ fderiv ℝ (G r) y (Pi.single σ₂ 1)) x =
                  (ContinuousLinearMap.apply ℝ ℝ (Pi.single σ₂ 1)).comp
                    (fderiv ℝ (fderiv ℝ (G r)) x) := by
                have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single σ₂ 1)).hasFDerivAt.comp x
                  ((hfd1_cd.differentiable (by simp) x).hasFDerivAt)
                exact hcomp.fderiv
              rw [hclm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
                ← Real.norm_eq_abs]
              have hn1 : ‖(Pi.single σ₁ (1 : ℝ) : (Fin N → Bool) → ℝ)‖ ≤ 1 := by
                rw [pi_norm_le_iff_of_nonneg zero_le_one]
                intro τ; by_cases hτ : τ = σ₁ <;> simp [hτ]
              have hn2 : ‖(Pi.single σ₂ (1 : ℝ) : (Fin N → Bool) → ℝ)‖ ≤ 1 := by
                rw [pi_norm_le_iff_of_nonneg zero_le_one]
                intro τ; by_cases hτ : τ = σ₂ <;> simp [hτ]
              have hM₂_nn : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM₂ 0).2.2
              have hop1 : ‖fderiv ℝ (fderiv ℝ (G r)) x (Pi.single σ₁ 1) (Pi.single σ₂ 1)‖ ≤
                  ‖fderiv ℝ (fderiv ℝ (G r)) x‖ *
                    ‖(Pi.single σ₁ (1 : ℝ) : (Fin N → Bool) → ℝ)‖ *
                    ‖(Pi.single σ₂ (1 : ℝ) : (Fin N → Bool) → ℝ)‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
              calc ‖fderiv ℝ (fderiv ℝ (G r)) x (Pi.single σ₁ 1) (Pi.single σ₂ 1)‖
                  ≤ ‖fderiv ℝ (fderiv ℝ (G r)) x‖ *
                      ‖(Pi.single σ₁ (1 : ℝ) : (Fin N → Bool) → ℝ)‖ *
                      ‖(Pi.single σ₂ (1 : ℝ) : (Fin N → Bool) → ℝ)‖ := hop1
                _ ≤ M₂ * 1 * 1 :=
                    mul_le_mul (mul_le_mul (hM₂ x).2.2 hn1 (norm_nonneg _) hM₂_nn)
                      hn2 (norm_nonneg _) (mul_nonneg hM₂_nn zero_le_one)
                _ = M₂ := by ring
            exact hfd2
        _ = B := by simp only [B, ← Finset.sum_mul]; ring
    rw [← integral_add hint1 hint2]
    refine integral_nonpos_of_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have hineq := gaussianSmartPathOp_replicaOverlapMgf_ineq hN hΔ2 hΔ2_symm hg β hq h hηr
      (gaussianSmartPath u v r p)
    dsimp only [replicaOverlapMgfEtaDeriv] at *
    dsimp only [G, α, η, u, v] at *
    simp only [Pi.zero_apply] at *
    linarith
  have hanti : AntitoneOn Φ (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hΦ_cont
      (fun r hr ↦ (hΦ_deriv r
        (by simpa [interior_Icc] using hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ hΦ_deriv_nonpos r (by simpa [interior_Icc] using hr))
  have h10 : Φ 1 ≤ Φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hΦ1 : Φ 1 =
      ∫ ω, replicaOverlapMgf Δ2 (lamN N species) species q h γ (mskField β N (g ω)) ∂P := by
    have hpath1 : ∀ p : Ω × (Fin N → ℝ), gaussianSmartPath u v 1 p = mskField β N (g p.1) := by
      intro p; ext σ; simp [gaussianSmartPath_apply, u]
    have hη1 : η 1 = γ := by dsimp [η]; ring
    have hint1 : Integrable (fun ω : Ω ↦
        replicaOverlapMgf Δ2 (lamN N species) species q h (η 1) (mskField β N (g ω))) P := by
      refine (integrable_const M).mono'
        (((hG_cont.comp ((continuous_const (y := (1 : ℝ))).prodMk continuous_id)).measurable.comp
          hu_meas).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (hM_bound 1 ⟨zero_le_one, le_rfl⟩ (mskField β N (g ω))).1
    dsimp only [Φ, G, P']
    simp_rw [hpath1]
    rw [MeasureTheory.integral_prod _ (hint1.comp_fst P_ξ)]
    simp [integral_const, hη1]
  have hΦ0 : Φ 0 =
      ∫ ξ : Fin N → ℝ,
        replicaOverlapMgf Δ2 (lamN N species) species q h
          (γ + 2 * indefiniteIndicator Δ2 * β ^ 2)
          (cavityField Δ2 (lamN N species) species β q ξ) ∂P_ξ := by
    have hpath0 : ∀ p : Ω × (Fin N → ℝ),
        gaussianSmartPath u v 0 p = cavityField Δ2 (lamN N species) species β q p.2 := by
      intro p; ext σ; simp [gaussianSmartPath_apply, v]
    have hη0 : η 0 = γ + 2 * indefiniteIndicator Δ2 * β ^ 2 := by dsimp [η]; ring
    have hint0 : Integrable (fun ξ : Fin N → ℝ ↦
        replicaOverlapMgf Δ2 (lamN N species) species q h (η 0)
          (cavityField Δ2 (lamN N species) species β q ξ)) P_ξ := by
      refine (integrable_const M).mono'
        (((hG_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).measurable.comp
          hv_cont.measurable).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (hM_bound 0 ⟨le_rfl, zero_le_one⟩
        (cavityField Δ2 (lamN N species) species β q ξ)).1
    dsimp only [Φ, G, P']
    simp_rw [hpath0]
    rw [MeasureTheory.integral_prod _ (hint0.comp_snd P)]
    simp [integral_const, hη0]
  rwa [hΦ1, hΦ0] at h10

end SmartPathIntegration

section HubbardStratonovichAndTheorem17

private noncomputable def hsCoeff {m N : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2_symm : Δ2.IsSymm) (species : Fin N → Fin m) (η : ℝ)
    (z : Fin m → ℝ) (i : Fin N) : ℝ :=
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lamN N species)
  (∑ j : Fin m, z j * Real.sqrt (2 * η * |hM.eigenvalues j|) *
    (hM.eigenvectorBasis j).ofLp (species i)) /
    Real.sqrt ((speciesSet species (species i)).card : ℝ)

private lemma hsCoeff_sq_sum_le {m N : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2_symm : Δ2.IsSymm) (species : Fin N → Fin m) {η : ℝ} (hη : 0 ≤ η)
    (z : Fin m → ℝ) :
    ∑ i : Fin N, (hsCoeff hΔ2_symm species η z i) ^ 2 ≤
      ∑ j : Fin m,
        2 * η * |(symmProfile_isHermitian hΔ2_symm (lam := lamN N species)).eigenvalues j| *
          z j ^ 2 := by
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lamN N species)
  let c : Fin m → ℝ := fun j ↦ z j * Real.sqrt (2 * η * |hM.eigenvalues j|)
  have hpart : ∀ f : Fin N → ℝ,
      ∑ i : Fin N, f i = ∑ s : Fin m, ∑ i ∈ speciesSet species s, f i := by
    intro f
    rw [← Finset.sum_biUnion (fun s _ t _ hst ↦ speciesSet_disjoint species hst),
      biUnion_speciesSet]
  rw [hpart]
  have hblock : ∀ s : Fin m,
      (∑ i ∈ speciesSet species s, (hsCoeff hΔ2_symm species η z i) ^ 2) ≤
        (∑ j : Fin m, c j * (hM.eigenvectorBasis j).ofLp s) ^ 2 := by
    intro s
    rcases eq_or_ne (speciesSet species s).card 0 with hc | hc
    · have hempty : speciesSet species s = ∅ := Finset.card_eq_zero.mp hc
      simp [hempty, sq_nonneg]
    · have hterm : ∀ i ∈ speciesSet species s,
          (hsCoeff hΔ2_symm species η z i) ^ 2 =
            (∑ j : Fin m, c j * (hM.eigenvectorBasis j).ofLp s) ^ 2 /
              ((speciesSet species s).card : ℝ) := by
        intro i hi
        have his : species i = s := mem_speciesSet_iff.mp hi
        simp only [hsCoeff, his, c]
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hc_ne : ((speciesSet species s).card : ℝ) ≠ 0 := by exact_mod_cast hc
      rw [mul_div_cancel₀ _ hc_ne]
  have horth : ∀ j₁ j₂ : Fin m,
      (∑ s : Fin m, (hM.eigenvectorBasis j₁).ofLp s * (hM.eigenvectorBasis j₂).ofLp s) =
        if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have horth2 := hM.eigenvectorBasis.orthonormal.2
    by_cases hj : j₁ = j₂
    · subst hj
      have hn := hM.eigenvectorBasis.orthonormal.1 j₁
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow] at hn
      simpa [sq] using hn
    · have hi := horth2 hj
      dsimp only at hi
      rw [PiLp.inner_apply] at hi
      simpa [hj, mul_comm] using hi
  calc ∑ s : Fin m, ∑ i ∈ speciesSet species s, (hsCoeff hΔ2_symm species η z i) ^ 2
      ≤ ∑ s : Fin m, (∑ j : Fin m, c j * (hM.eigenvectorBasis j).ofLp s) ^ 2 :=
        Finset.sum_le_sum fun s _ ↦ hblock s
    _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m, c j₁ * c j₂ *
          ∑ s : Fin m, (hM.eigenvectorBasis j₁).ofLp s * (hM.eigenvectorBasis j₂).ofLp s := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ j : Fin m, c j ^ 2 := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        simp_rw [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
        simp [sq]
    _ = ∑ j : Fin m, 2 * η * |hM.eigenvalues j| * z j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [c]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring

private noncomputable def hsBoundCoeff {m N : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2_symm : Δ2.IsSymm) (species : Fin N → Fin m) (η : ℝ) (j : Fin m) : ℝ :=
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lamN N species)
  2 * ∑ i : Fin N,
    |(Real.sqrt (2 * η * |hM.eigenvalues j|) * (hM.eigenvectorBasis j).ofLp (species i)) /
        Real.sqrt ((speciesSet species (species i)).card : ℝ)|

private lemma hsExp_le_prod_cosh {m N : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2_symm : Δ2.IsSymm) (species : Fin N → Fin m) {q : Fin m → ℝ}
    (hq_mem : q ∈ Set.Icc (0 : Fin m → ℝ) 1) (η : ℝ) (z : Fin m → ℝ)
    (σ₁ σ₂ : Fin N → Bool) :
    ∏ i : Fin N, Real.exp (hsCoeff hΔ2_symm species η z i *
      (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i))) ≤
    ∏ j : Fin m, (Real.exp (hsBoundCoeff hΔ2_symm species η j * z j) +
      Real.exp (-hsBoundCoeff hΔ2_symm species η j * z j)) := by
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lamN N species)
  let C := hsBoundCoeff hΔ2_symm species η
  rw [← Real.exp_sum]
  have hlin : (∑ i : Fin N, hsCoeff hΔ2_symm species η z i *
        (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i))) ≤
      ∑ j : Fin m, C j * |z j| := by
    have hexp : (∑ i : Fin N, hsCoeff hΔ2_symm species η z i *
          (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i))) =
        ∑ j : Fin m, z j * ∑ i : Fin N,
          (Real.sqrt (2 * η * |hM.eigenvalues j|) *
              (hM.eigenvectorBasis j).ofLp (species i)) /
            Real.sqrt ((speciesSet species (species i)).card : ℝ) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i)) := by
      simp_rw [hsCoeff, Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm |z j|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |∑ i : Fin N, (Real.sqrt (2 * η * |hM.eigenvalues j|) *
            (hM.eigenvectorBasis j).ofLp (species i)) /
            Real.sqrt ((speciesSet species (species i)).card : ℝ) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i))|
        ≤ ∑ i : Fin N, |(Real.sqrt (2 * η * |hM.eigenvalues j|) *
            (hM.eigenvectorBasis j).ofLp (species i)) /
            Real.sqrt ((speciesSet species (species i)).card : ℝ) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ C j := by
          dsimp only [C, hsBoundCoeff]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hs1 : |isingSpin (σ₁ i) * isingSpin (σ₂ i)| ≤ 1 := by
            rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
          have hq1 : |q (species i)| ≤ 1 := by
            rw [abs_of_nonneg (hq_mem.1 _)]; exact hq_mem.2 _
          have h2 : |isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i)| ≤ 2 := by
            linarith [abs_sub (isingSpin (σ₁ i) * isingSpin (σ₂ i)) (q (species i))]
          rw [abs_mul]
          calc |Real.sqrt (2 * η * |hM.eigenvalues j|) * (hM.eigenvectorBasis j).ofLp (species i) /
                  Real.sqrt ((speciesSet species (species i)).card : ℝ)| *
                |isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i)|
              ≤ |Real.sqrt (2 * η * |hM.eigenvalues j|) *
                  (hM.eigenvectorBasis j).ofLp (species i) /
                  Real.sqrt ((speciesSet species (species i)).card : ℝ)| * 2 :=
                mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
            _ = 2 * |Real.sqrt (2 * η * |hM.eigenvalues j|) *
                  (hM.eigenvectorBasis j).ofLp (species i) /
                  Real.sqrt ((speciesSet species (species i)).card : ℝ)| := mul_comm _ _
  calc Real.exp (∑ i : Fin N, hsCoeff hΔ2_symm species η z i *
          (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i)))
      ≤ Real.exp (∑ j : Fin m, C j * |z j|) := Real.exp_le_exp.mpr hlin
    _ = ∏ j : Fin m, Real.exp (C j * |z j|) := Real.exp_sum _ _
    _ ≤ ∏ j : Fin m, (Real.exp (C j * z j) + Real.exp (-C j * z j)) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
        rcases le_total 0 (z j) with hz | hz
        · rw [abs_of_nonneg hz]; linarith [(Real.exp_pos (-C j * z j)).le]
        · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]; linarith [(Real.exp_pos (C j * z j)).le]

private lemma stdGaussianPi_indep_and_law (k : ℕ) :
    iIndepFun (fun (j : Fin k) (z : Fin k → ℝ) ↦ z j)
        (Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)) ∧
      ∀ j : Fin k, HasLaw (fun z : Fin k → ℝ ↦ z j) (gaussianReal 0 1)
        (Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)) :=
  ⟨iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) j).map_eq⟩⟩

private lemma integrable_pi_finset_prod {m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ_cont : ∀ j, Continuous (φ j)) (hφ_nn : ∀ j x, 0 ≤ φ j x)
    (hφ_int : ∀ j, Integrable (φ j) (gaussianReal 0 1)) :
    Integrable (fun z : Fin m → ℝ ↦ ∏ j : Fin m, φ j (z j))
      (Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)) := by
  let P_z : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)
  obtain ⟨hind_z, hlaw_z⟩ := stdGaussianPi_indep_and_law m
  let g_fac : Fin m → (Fin m → ℝ) → ℝ := fun j z ↦ φ j (z j)
  have hg_ind : iIndepFun g_fac P_z := hind_z.comp φ fun j ↦ (hφ_cont j).measurable
  have hg_meas : ∀ j : Fin m, Measurable (g_fac j) :=
    fun j ↦ (hφ_cont j).measurable.comp (measurable_pi_apply j)
  have hg_int : ∀ j : Fin m, Integrable (g_fac j) P_z := fun j ↦ by
    have hm := hφ_int j
    rw [← (hlaw_z j).map_eq] at hm
    exact hm.comp_measurable (measurable_pi_apply j)
  refine ⟨(continuous_finsetProd Finset.univ fun j _ ↦
    (hφ_cont j).comp (continuous_apply j)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hlin_eq :
      (∫⁻ z : Fin m → ℝ, ENNReal.ofReal ‖∏ j : Fin m, φ j (z j)‖ ∂P_z) =
      ∫⁻ z : Fin m → ℝ, ∏ j : Fin m, ENNReal.ofReal (g_fac j z) ∂P_z := by
    refine lintegral_congr fun z ↦ ?_
    have hnn : 0 ≤ ∏ j : Fin m, φ j (z j) := Finset.prod_nonneg fun j _ ↦ hφ_nn j (z j)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hφ_nn j (z j)
  change (∫⁻ z : Fin m → ℝ, ENNReal.ofReal ‖∏ j : Fin m, φ j (z j)‖ ∂P_z) < ⊤
  rw [hlin_eq, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun j z ↦ ENNReal.ofReal (g_fac j z))
    (hg_ind.comp (fun _ x ↦ ENNReal.ofReal x) fun _ ↦ ENNReal.measurable_ofReal)
    fun j ↦ ENNReal.measurable_ofReal.comp (hg_meas j)]
  refine ENNReal.prod_lt_top fun j _ ↦ ?_
  have hl : (∫⁻ z : Fin m → ℝ, ENNReal.ofReal (g_fac j z) ∂P_z) =
      ∫⁻ z : Fin m → ℝ, ENNReal.ofReal ‖g_fac j z‖ ∂P_z := by
    refine lintegral_congr fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn j (z j))]
  rw [hl]
  have hfin := (hg_int j).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hfin
  exact hfin

private lemma mskOverlapWeight_eq_integral_gaussian {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2_symm : Δ2.IsSymm)
    (species : Fin N → Fin m) (q : Fin m → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (σ₁ σ₂ : Fin N → Bool) :
    mskOverlapWeight Δ2 (lamN N species) species q η σ₁ σ₂ =
      ∫ z : Fin m → ℝ,
        (∏ i : Fin N, Real.exp (hsCoeff hΔ2_symm species η z i *
          (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i))))
        ∂(Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)) := by
  let lamN' := lamN N species
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lamN')
  let P_z : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)
  let x : Fin m → ℝ := fun s ↦ speciesOverlap species σ₁ σ₂ s - q s
  let a : Fin m → ℝ := fun j ↦
    Real.sqrt (2 * η * |hM.eigenvalues j|) * Real.sqrt N *
      ∑ s : Fin m, (hM.eigenvectorBasis j).ofLp s * (Real.sqrt (lamN' s) * x s)
  have hprod_eq : ∀ z : Fin m → ℝ,
      (∏ i : Fin N, Real.exp (hsCoeff hΔ2_symm species η z i *
        (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i)))) =
      ∏ j : Fin m, Real.exp (a j * z j) := by
    intro z
    rw [← Real.exp_sum, ← Real.exp_sum]
    congr 1
    have hpart : ∀ f : Fin N → ℝ,
        ∑ i : Fin N, f i = ∑ s : Fin m, ∑ i ∈ speciesSet species s, f i := by
      intro f
      rw [← Finset.sum_biUnion (fun s _ t _ hst ↦ speciesSet_disjoint species hst),
        biUnion_speciesSet]
    rw [hpart]
    have hblock : ∀ s : Fin m,
        (∑ i ∈ speciesSet species s, hsCoeff hΔ2_symm species η z i *
          (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i))) =
          (∑ j : Fin m, z j * Real.sqrt (2 * η * |hM.eigenvalues j|) *
            (hM.eigenvectorBasis j).ofLp s) * (Real.sqrt N * (Real.sqrt (lamN' s) * x s)) := by
      intro s
      rcases eq_or_ne (speciesSet species s).card 0 with hc | hc
      · have hempty : speciesSet species s = ∅ := Finset.card_eq_zero.mp hc
        have hlam0 : lamN' s = 0 := by simp [lamN', lamN_def, hc]
        simp [hempty, hlam0]
      · have hc_pos : (0 : ℝ) < ((speciesSet species s).card : ℝ) :=
          by exact_mod_cast Nat.pos_of_ne_zero hc
        have hsum_spin :
            (∑ i ∈ speciesSet species s, (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q s)) =
              ((speciesSet species s).card : ℝ) * x s := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          have hov : (∑ i ∈ speciesSet species s, isingSpin (σ₁ i) * isingSpin (σ₂ i)) =
              ((speciesSet species s).card : ℝ) * speciesOverlap species σ₁ σ₂ s := by
            rw [speciesOverlap_def, one_div, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
          rw [hov]; dsimp only [x]; ring
        have hterm : ∀ i ∈ speciesSet species s,
            hsCoeff hΔ2_symm species η z i * (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i)) =
              ((∑ j : Fin m, z j * Real.sqrt (2 * η * |hM.eigenvalues j|) *
                  (hM.eigenvectorBasis j).ofLp s) /
                Real.sqrt ((speciesSet species s).card : ℝ)) *
                (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q s) := by
          intro i hi
          have his : species i = s := mem_speciesSet_iff.mp hi
          simp only [hsCoeff, his]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_spin]
        have hsqrt_card : Real.sqrt N * Real.sqrt (lamN' s) =
            Real.sqrt ((speciesSet species s).card : ℝ) := by
          dsimp only [lamN']
          rw [← Real.sqrt_mul (Nat.cast_nonneg N), lamN_def,
            mul_div_cancel₀ _ (by positivity)]
        have hsq_c : Real.sqrt ((speciesSet species s).card : ℝ) *
            Real.sqrt ((speciesSet species s).card : ℝ) = ((speciesSet species s).card : ℝ) :=
          Real.mul_self_sqrt hc_pos.le
        have hne_c : Real.sqrt ((speciesSet species s).card : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr hc_pos).ne'
        have hdiv : ((speciesSet species s).card : ℝ) /
            Real.sqrt ((speciesSet species s).card : ℝ) =
            Real.sqrt ((speciesSet species s).card : ℝ) :=
          (div_eq_iff hne_c).mpr hsq_c.symm
        rw [← mul_assoc (Real.sqrt N), hsqrt_card]
        calc ((∑ j : Fin m, z j * Real.sqrt (2 * η * |hM.eigenvalues j|) *
                (hM.eigenvectorBasis j).ofLp s) /
              Real.sqrt ((speciesSet species s).card : ℝ)) *
              (((speciesSet species s).card : ℝ) * x s)
            = (∑ j : Fin m, z j * Real.sqrt (2 * η * |hM.eigenvalues j|) *
                (hM.eigenvectorBasis j).ofLp s) *
                (((speciesSet species s).card : ℝ) / Real.sqrt ((speciesSet species s).card : ℝ)) *
                x s := by ring
          _ = (∑ j : Fin m, z j * Real.sqrt (2 * η * |hM.eigenvalues j|) *
                (hM.eigenvectorBasis j).ofLp s) *
                Real.sqrt ((speciesSet species s).card : ℝ) * x s := by rw [hdiv]
          _ = _ := by ring
    simp_rw [hblock, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hprod_eq]
  obtain ⟨hind_z, hlaw_z⟩ := stdGaussianPi_indep_and_law m
  change iIndepFun _ P_z at hind_z
  change ∀ j : Fin m, HasLaw _ _ P_z at hlaw_z
  have hcont_exp : ∀ j : Fin m, AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (a j * x))
      (P_z.map fun z : Fin m → ℝ ↦ z j) :=
    fun j ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [hind_z.integral_fun_prod_comp (fun j ↦ (measurable_pi_apply j).aemeasurable) hcont_exp]
  have hfac : ∀ j : Fin m, (∫ z : Fin m → ℝ, Real.exp (a j * z j) ∂P_z) =
      Real.exp (a j ^ 2 / 2) := fun j ↦ by
    have hmap : (∫ z : Fin m → ℝ, Real.exp (a j * z j) ∂P_z) =
        ∫ t : ℝ, Real.exp (a j * t) ∂gaussianReal 0 1 := by
      rw [← (hlaw_z j).map_eq, integral_map (hlaw_z j).aemeasurable (by fun_prop)]
    rw [hmap, TauCeti.Probability.gaussian_exp_integral (a j)]
  simp_rw [hfac, ← Real.exp_sum, mskOverlapWeight_def, overlapQuadForm_eq_sum_eigenvalues hΔ2_symm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [a, x]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg N)]
  ring

private lemma cavity_site_factorization {N : ℕ} (a c r : Fin N → ℝ) :
    let w : (Fin N → Bool) → ℝ := fun σ ↦
      Real.exp (∑ i : Fin N, a i * isingSpin (σ i)) /
        ∑ τ : Fin N → Bool, Real.exp (∑ i : Fin N, a i * isingSpin (τ i))
    ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
      w σ₁ * w σ₂ * ∏ i : Fin N, Real.exp (c i * (isingSpin (σ₁ i) * isingSpin (σ₂ i) - r i)) =
    ∏ i : Fin N,
      (((1 + Real.tanh (a i) ^ 2) / 2) * Real.exp (c i * (1 - r i)) +
       ((1 - Real.tanh (a i) ^ 2) / 2) * Real.exp (c i * (-1 - r i))) := by
  intro w
  let Z : Fin N → ℝ := fun i ↦ Real.exp (a i) + Real.exp (-a i)
  have hZ_pos : ∀ i : Fin N, 0 < Z i := fun i ↦ add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hZ_sum : (∑ τ : Fin N → Bool, Real.exp (∑ i : Fin N, a i * isingSpin (τ i))) =
      ∏ i : Fin N, Z i := by
    have hexp : ∀ τ : Fin N → Bool,
        Real.exp (∑ i : Fin N, a i * isingSpin (τ i)) =
          ∏ i : Fin N, Real.exp (a i * isingSpin (τ i)) := fun τ ↦ Real.exp_sum _ _
    simp_rw [hexp, ← Fintype.prod_sum (fun (i : Fin N) (b : Bool) ↦ Real.exp (a i * isingSpin b))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Z]
  let p : Fin N → Bool → ℝ := fun i b ↦ Real.exp (a i * isingSpin b) / Z i
  have hw_prod : ∀ σ : Fin N → Bool, w σ = ∏ i : Fin N, p i (σ i) := by
    intro σ
    dsimp only [w, p]
    rw [Real.exp_sum, hZ_sum, Finset.prod_div_distrib]
  let e : ((Fin N → Bool) × (Fin N → Bool)) ≃ (Fin N → Bool × Bool) :=
    { toFun := fun q i ↦ (q.1 i, q.2 i)
      invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_pair :
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        w σ₁ * w σ₂ * ∏ i : Fin N, Real.exp (c i * (isingSpin (σ₁ i) * isingSpin (σ₂ i) - r i))) =
      ∑ q : Fin N → Bool × Bool, ∏ i : Fin N,
        (p i (q i).1 * p i (q i).2 *
          Real.exp (c i * (isingSpin (q i).1 * isingSpin (q i).2 - r i))) := by
    rw [(Fintype.sum_prod_type fun q : (Fin N → Bool) × (Fin N → Bool) ↦
      w q.1 * w q.2 *
        ∏ i : Fin N, Real.exp (c i * (isingSpin (q.1 i) * isingSpin (q.2 i) - r i))).symm]
    refine Fintype.sum_equiv e _ _ fun ⟨σ₁, σ₂⟩ ↦ ?_
    rw [hw_prod σ₁, hw_prod σ₂, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  rw [hsum_pair,
    ← Fintype.prod_sum (fun (i : Fin N) (b : Bool × Bool) ↦
      p i b.1 * p i b.2 * Real.exp (c i * (isingSpin b.1 * isingSpin b.2 - r i)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, isingSpin_true, isingSpin_false]
  have hdiag : p i true * p i true + p i false * p i false = (1 + Real.tanh (a i) ^ 2) / 2 := by
    dsimp only [p, Z]
    rw [Real.tanh_eq]
    have hpos : Real.exp (a i) + Real.exp (-a i) ≠ 0 := (hZ_pos i).ne'
    simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg]
    field_simp [hpos]; ring
  have hoff : p i true * p i false + p i false * p i true = (1 - Real.tanh (a i) ^ 2) / 2 := by
    dsimp only [p, Z]
    rw [Real.tanh_eq]
    have hpos : Real.exp (a i) + Real.exp (-a i) ≠ 0 := (hZ_pos i).ne'
    simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg]
    field_simp [hpos]; ring
  have h11 : (1 : ℝ) * 1 - r i = 1 - r i := by ring
  have hn11 : (-1 : ℝ) * (-1) - r i = 1 - r i := by ring
  have h1n : (1 : ℝ) * (-1) - r i = -1 - r i := by ring
  have hn1 : (-1 : ℝ) * 1 - r i = -1 - r i := by ring
  rw [h11, hn11, h1n, hn1]
  calc (p i true * p i true * Real.exp (c i * (1 - r i)) +
          p i true * p i false * Real.exp (c i * (-1 - r i))) +
        (p i false * p i true * Real.exp (c i * (-1 - r i)) +
          p i false * p i false * Real.exp (c i * (1 - r i)))
      = (p i true * p i true + p i false * p i false) * Real.exp (c i * (1 - r i)) +
        (p i true * p i false + p i false * p i true) * Real.exp (c i * (-1 - r i)) := by ring
    _ = ((1 + Real.tanh (a i) ^ 2) / 2) * Real.exp (c i * (1 - r i)) +
        ((1 - Real.tanh (a i) ^ 2) / 2) * Real.exp (c i * (-1 - r i)) := by rw [hdiag, hoff]

/-- **Hubbard–Stratonovich Gaussian decoupling at the cavity endpoint ($t = 0$)**:
when $0 \le \eta$ and $2\eta < \beta_c(\Delta^2, \lambda_N)^2$, for any fixed point $\mathbf{q}$
of `fpStep`,
$$\mathbb{E}_{\xi}
\langle \exp(\eta N \mathcal{P}(\mathbf{R}_{12} - \mathbf{q})) \rangle_{\mathrm{cav}}
\le \det(I - 2\eta \mathcal{V})^{-1/2}.$$ -/
theorem integral_replicaOverlapMgf_cavity_le_det {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2_symm : Δ2.IsSymm)
    {species : Fin N → Fin m} (β h : ℝ) {q : Fin m → ℝ}
    (hq_mem : q ∈ Set.Icc (0 : Fin m → ℝ) 1)
    (hq_fp : fpStep Δ2 (lamN N species) β h q = q)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : 2 * η < (βc Δ2 (lamN N species)) ^ 2) :
    let P_ξ : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)
    ∫ ξ : Fin N → ℝ,
        replicaOverlapMgf Δ2 (lamN N species) species q h η
          (cavityField Δ2 (lamN N species) species β q ξ) ∂P_ξ ≤
      ((1 - (2 * η) • symmProfileAbs Δ2 (lamN N species)).det) ^ (-(1 / 2 : ℝ)) := by
  intro P_ξ
  let lamN' := lamN N species
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lamN')
  let P_z : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)
  have hZ_pos : ∀ ξ : Fin N → ℝ,
      0 < replicaPartition h (cavityField Δ2 lamN' species β q ξ) := fun ξ ↦ by
    rw [replicaPartition_def]
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw_nn : ∀ (ξ : Fin N → ℝ) (σ : Fin N → Bool),
      0 ≤ replicaWeight h (cavityField Δ2 lamN' species β q ξ) σ := fun ξ σ ↦ by
    rw [replicaWeight_def]; exact div_nonneg (Real.exp_pos _).le (hZ_pos ξ).le
  have hw_sum : ∀ ξ : Fin N → ℝ,
      ∑ σ : Fin N → Bool, replicaWeight h (cavityField Δ2 lamN' species β q ξ) σ = 1 := fun ξ ↦ by
    simp only [replicaWeight_def, ← Finset.sum_div, ← replicaPartition_def]
    exact div_self (hZ_pos ξ).ne'
  let C := hsBoundCoeff hΔ2_symm species η
  have hC_cont : ∀ j : Fin m, Continuous (fun x : ℝ ↦ Real.exp (C j * x) + Real.exp (-C j * x)) :=
    fun j ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hC_nn : ∀ (j : Fin m) (x : ℝ), 0 ≤ Real.exp (C j * x) + Real.exp (-C j * x) :=
    fun _ _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hC_int : ∀ j : Fin m,
      Integrable (fun x : ℝ ↦ Real.exp (C j * x) + Real.exp (-C j * x)) (gaussianReal 0 1) :=
    fun j ↦ (integrable_exp_mul_gaussianReal (C j)).add (integrable_exp_mul_gaussianReal (-C j))
  have hdom_z_int : Integrable (fun z : Fin m → ℝ ↦
      ∏ j : Fin m, (Real.exp (C j * z j) + Real.exp (-C j * z j))) P_z :=
    integrable_pi_finset_prod hC_cont hC_nn hC_int
  let F : (Fin N → ℝ) → (Fin m → ℝ) → ℝ := fun ξ z ↦
    ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
      replicaWeight h (cavityField Δ2 lamN' species β q ξ) σ₁ *
        replicaWeight h (cavityField Δ2 lamN' species β q ξ) σ₂ *
        ∏ i : Fin N, Real.exp (hsCoeff hΔ2_symm species η z i *
          (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i)))
  have hF_rew : ∀ ξ : Fin N → ℝ,
      replicaOverlapMgf Δ2 lamN' species q h η (cavityField Δ2 lamN' species β q ξ) =
        ∫ z : Fin m → ℝ, F ξ z ∂P_z := by
    intro ξ
    have hterm_int : ∀ σ₁ σ₂ : Fin N → Bool,
        Integrable (fun z : Fin m → ℝ ↦
          replicaWeight h (cavityField Δ2 lamN' species β q ξ) σ₁ *
            replicaWeight h (cavityField Δ2 lamN' species β q ξ) σ₂ *
            ∏ i : Fin N, Real.exp (hsCoeff hΔ2_symm species η z i *
              (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i)))) P_z := by
      intro σ₁ σ₂
      refine (hdom_z_int.mono' ?_ (ae_of_all _ fun z ↦ ?_)).const_mul _
      · exact (continuous_finsetProd Finset.univ fun i _ ↦ by
          dsimp only [hsCoeff]; fun_prop).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
        exact hsExp_le_prod_cosh hΔ2_symm species hq_mem η z σ₁ σ₂
    rw [replicaOverlapMgf_def]
    dsimp only [F]
    rw [integral_finsetSum _ fun σ₁ _ ↦ integrable_finsetSum _ fun σ₂ _ ↦ hterm_int σ₁ σ₂]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [integral_finsetSum _ fun σ₂ _ ↦ hterm_int σ₁ σ₂]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    rw [integral_const_mul, mskOverlapWeight_eq_integral_gaussian hN hΔ2_symm species q hη0 σ₁ σ₂]
  change (∫ ξ : Fin N → ℝ,
      replicaOverlapMgf Δ2 lamN' species q h η (cavityField Δ2 lamN' species β q ξ) ∂P_ξ) ≤ _
  simp_rw [hF_rew]
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Finset.measurable_sum _ fun σ₁ _ ↦ Finset.measurable_sum _ fun σ₂ _ ↦ ?_
    have h_cw : Measurable (fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦
        replicaWeight h (cavityField Δ2 lamN' species β q p.1) σ₁ *
          replicaWeight h (cavityField Δ2 lamN' species β q p.1) σ₂) := by
      have hcw1 : Continuous (fun ξ : Fin N → ℝ ↦
          replicaWeight h (cavityField Δ2 lamN' species β q ξ) σ₁) := by
        simp only [replicaWeight_def, replicaPartition_def, cavityField_def]
        fun_prop (disch := intro _; exact
          (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
      have hcw2 : Continuous (fun ξ : Fin N → ℝ ↦
          replicaWeight h (cavityField Δ2 lamN' species β q ξ) σ₂) := by
        simp only [replicaWeight_def, replicaPartition_def, cavityField_def]
        fun_prop (disch := intro _; exact
          (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
      exact (hcw1.comp continuous_fst).mul (hcw2.comp continuous_fst) |>.measurable
    have h_exp : Measurable (fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦
        ∏ i : Fin N, Real.exp (hsCoeff hΔ2_symm species η p.2 i *
          (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i)))) := by
      have hcont : Continuous (fun z : Fin m → ℝ ↦ ∏ i : Fin N,
          Real.exp (hsCoeff hΔ2_symm species η z i *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i) - q (species i)))) :=
        continuous_finsetProd Finset.univ fun i _ ↦ by dsimp only [hsCoeff]; fun_prop
      exact (hcont.comp continuous_snd).measurable
    exact h_cw.mul h_exp
  have hF_int_prod : Integrable (Function.uncurry F) (P_ξ.prod P_z) := by
    refine (hdom_z_int.comp_snd P_ξ).mono' hF_meas.aestronglyMeasurable
      (ae_of_all _ fun ⟨ξ, z⟩ ↦ ?_)
    have hF_nn : 0 ≤ F ξ z := Finset.sum_nonneg fun σ₁ _ ↦ Finset.sum_nonneg fun σ₂ _ ↦
      mul_nonneg (mul_nonneg (hw_nn ξ σ₁) (hw_nn ξ σ₂))
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    change |F ξ z| ≤ _
    rw [abs_of_nonneg hF_nn]
    calc F ξ z
        ≤ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            replicaWeight h (cavityField Δ2 lamN' species β q ξ) σ₁ *
              replicaWeight h (cavityField Δ2 lamN' species β q ξ) σ₂ *
              ∏ j : Fin m, (Real.exp (C j * z j) + Real.exp (-C j * z j)) :=
          Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦
            mul_le_mul_of_nonneg_left (hsExp_le_prod_cosh hΔ2_symm species hq_mem η z σ₁ σ₂)
              (mul_nonneg (hw_nn ξ σ₁) (hw_nn ξ σ₂))
      _ = ∏ j : Fin m, (Real.exp (C j * z j) + Real.exp (-C j * z j)) := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hw_sum]; ring
  rw [integral_integral_swap hF_int_prod]
  let G : (Fin m → ℝ) → ℝ := fun z ↦
    Real.exp ((1 / 2 : ℝ) * ∑ i : Fin N, (hsCoeff hΔ2_symm species η z i) ^ 2)
  let G_eig : (Fin m → ℝ) → ℝ := fun z ↦
    ∏ j : Fin m, Real.exp ((η * |hM.eigenvalues j|) * z j ^ 2)
  have hinner_le : ∀ z : Fin m → ℝ, (∫ ξ : Fin N → ℝ, F ξ z ∂P_ξ) ≤ G_eig z := by
    intro z
    let b_coef : Fin N → ℝ := fun i ↦
      β * Real.sqrt ((Δ2 * Matrix.diagonal lamN').mulVec q (species i))
    have hF_fac : ∀ ξ : Fin N → ℝ,
        F ξ z = ∏ i : Fin N,
          (((1 + Real.tanh (b_coef i * ξ i + h) ^ 2) / 2) *
              Real.exp (hsCoeff hΔ2_symm species η z i * (1 - q (species i))) +
            ((1 - Real.tanh (b_coef i * ξ i + h) ^ 2) / 2) *
              Real.exp (hsCoeff hΔ2_symm species η z i * (-1 - q (species i)))) := by
      intro ξ
      have hrew := cavity_site_factorization (fun i ↦ b_coef i * ξ i + h)
        (hsCoeff hΔ2_symm species η z) (fun i ↦ q (species i))
      have harg : (fun σ : Fin N → Bool ↦
          Real.exp (∑ i : Fin N, (b_coef i * ξ i + h) * isingSpin (σ i)) /
            ∑ τ : Fin N → Bool, Real.exp (∑ i : Fin N, (b_coef i * ξ i + h) * isingSpin (τ i))) =
          replicaWeight h (cavityField Δ2 lamN' species β q ξ) := by
        ext σ
        rw [replicaWeight_def, replicaPartition_def]
        have hsum_eq : ∀ τ : Fin N → Bool,
            ∑ i : Fin N, (b_coef i * ξ i + h) * isingSpin (τ i) =
              cavityField Δ2 lamN' species β q ξ τ + h * ∑ i : Fin N, isingSpin (τ i) := by
          intro τ; rw [cavityField_def, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [b_coef]; ring
        simp_rw [hsum_eq]
      dsimp only [F]
      simpa only [← harg] using hrew
    simp_rw [hF_fac]
    have hind_ξ : iIndepFun (fun (i : Fin N) (ξ : Fin N → ℝ) ↦ ξ i) P_ξ :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hlaw_ξ : ∀ i : Fin N, HasLaw (fun ξ : Fin N → ℝ ↦ ξ i) (gaussianReal 0 1) P_ξ :=
      fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i).map_eq⟩
    let siteFn : Fin N → ℝ → ℝ := fun i x ↦
      ((1 + Real.tanh (b_coef i * x + h) ^ 2) / 2) *
          Real.exp (hsCoeff hΔ2_symm species η z i * (1 - q (species i))) +
        ((1 - Real.tanh (b_coef i * x + h) ^ 2) / 2) *
          Real.exp (hsCoeff hΔ2_symm species η z i * (-1 - q (species i)))
    have hsite_cont : ∀ i : Fin N, Continuous (siteFn i) :=
      fun i ↦ by dsimp only [siteFn]; fun_prop
    have hsite_aesm : ∀ i : Fin N, AEStronglyMeasurable (siteFn i) (P_ξ.map fun ξ ↦ ξ i) :=
      fun i ↦ (hsite_cont i).aestronglyMeasurable
    rw [hind_ξ.integral_fun_prod_comp (fun i ↦ (measurable_pi_apply i).aemeasurable) hsite_aesm]
    have hsite_int : ∀ i : Fin N, (∫ ξ : Fin N → ℝ, siteFn i (ξ i) ∂P_ξ) ≤
        Real.exp ((1 / 2 : ℝ) * (hsCoeff hΔ2_symm species η z i) ^ 2) := by
      intro i
      have hmap : (∫ ξ : Fin N → ℝ, siteFn i (ξ i) ∂P_ξ) =
          ∫ x : ℝ, siteFn i x ∂gaussianReal 0 1 := by
        rw [← (hlaw_ξ i).map_eq,
          integral_map (hlaw_ξ i).aemeasurable (hsite_cont i).aestronglyMeasurable]
      have htanh_int : Integrable (fun x : ℝ ↦ Real.tanh (b_coef i * x + h) ^ 2)
          (gaussianReal 0 1) := by
        refine Integrable.of_bound
          ((Real.continuous_tanh.comp (by fun_prop)).pow 2).aestronglyMeasurable 1
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : 1 - Real.tanh (b_coef i * x + h) ^ 2 = 1 / Real.cosh (b_coef i * x + h) ^ 2 :=
          Real.one_sub_tanh_sq _
        linarith [show 0 ≤ 1 / Real.cosh (b_coef i * x + h) ^ 2 by positivity]
      have hfp_i : (∫ x : ℝ, Real.tanh (b_coef i * x + h) ^ 2 ∂gaussianReal 0 1) =
          q (species i) := by
        have heq_fp : (∫ x : ℝ, Real.tanh (b_coef i * x + h) ^ 2 ∂gaussianReal 0 1) =
            fpStep Δ2 lamN' β h q (species i) := by
          rw [fpStep_def]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only [b_coef]; ring_nf
        rw [heq_fp, hq_fp]
      let c₁ := Real.exp (hsCoeff hΔ2_symm species η z i * (1 - q (species i)))
      let c₂ := Real.exp (hsCoeff hΔ2_symm species η z i * (-1 - q (species i)))
      have hlin_site : (∫ x : ℝ, siteFn i x ∂gaussianReal 0 1) =
          ((1 + q (species i)) / 2) * c₁ + ((1 - q (species i)) / 2) * c₂ := by
        have hsplit_fn : (fun x : ℝ ↦ siteFn i x) = fun x : ℝ ↦
            ((c₁ / 2) + (c₂ / 2)) + ((c₁ / 2 - c₂ / 2) * Real.tanh (b_coef i * x + h) ^ 2) := by
          ext x; dsimp only [siteFn, c₁, c₂]; ring
        have hmu : (gaussianReal 0 1).real Set.univ = 1 := by simp
        rw [hsplit_fn, integral_add (integrable_const _) (htanh_int.const_mul _),
          integral_const, integral_const_mul, hfp_i, hmu, smul_eq_mul, one_mul]
        ring
      rw [hmap, hlin_site]
      have hq0 : 0 ≤ q (species i) := hq_mem.1 (species i)
      have hq1 : q (species i) ≤ 1 := hq_mem.2 (species i)
      exact hoeffding_rademacher ⟨by linarith, hq1⟩ (hsCoeff hΔ2_symm species η z i)
    calc ∏ i : Fin N, (∫ ξ : Fin N → ℝ, siteFn i (ξ i) ∂P_ξ)
        ≤ ∏ i : Fin N, Real.exp ((1 / 2 : ℝ) * (hsCoeff hΔ2_symm species η z i) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun ξ ↦ ?_) fun i _ ↦ hsite_int i
          dsimp only [siteFn]
          have ht1 : Real.tanh (b_coef i * ξ i + h) ^ 2 ≤ 1 := by
            have h1 : 1 - Real.tanh (b_coef i * ξ i + h) ^ 2 =
                1 / Real.cosh (b_coef i * ξ i + h) ^ 2 := Real.one_sub_tanh_sq _
            linarith [show 0 ≤ 1 / Real.cosh (b_coef i * ξ i + h) ^ 2 by positivity]
          have ht0 : 0 ≤ Real.tanh (b_coef i * ξ i + h) ^ 2 := sq_nonneg _
          exact add_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)
            (mul_nonneg (by linarith) (Real.exp_pos _).le)
      _ = G z := by rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ G_eig z := by
          dsimp only [G, G_eig]
          rw [← Real.exp_sum]
          refine Real.exp_le_exp.mpr ?_
          have hsq := hsCoeff_sq_sum_le hΔ2_symm species hη0 z
          calc (1 / 2 : ℝ) * ∑ i : Fin N, (hsCoeff hΔ2_symm species η z i) ^ 2
              ≤ (1 / 2 : ℝ) * ∑ j : Fin m, 2 * η * |hM.eigenvalues j| * z j ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ = ∑ j : Fin m, η * |hM.eigenvalues j| * z j ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hc_lt : ∀ j : Fin m, η * |hM.eigenvalues j| < 1 / 2 := by
    intro j
    have heig := abs_eigenvalues_symmProfile_le_inv_sq_βc hΔ2_symm lamN' j
    have hβc_pos : 0 < (βc Δ2 lamN') ^ 2 := lt_of_le_of_lt (by positivity) hη
    have hβc_ne : βc Δ2 lamN' ≠ 0 := by
      intro hz; simp [hz] at hβc_pos
    have hmul1 : η * |hM.eigenvalues j| ≤ η * (βc Δ2 lamN')⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left heig hη0
    have hlt2 : η * (βc Δ2 lamN')⁻¹ ^ 2 < ((βc Δ2 lamN') ^ 2 / 2) * (βc Δ2 lamN')⁻¹ ^ 2 := by
      refine mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have hid : ((βc Δ2 lamN') ^ 2 / 2) * (βc Δ2 lamN')⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow]; field_simp [hβc_ne]
    linarith
  have hG_eig_int : Integrable G_eig P_z :=
    integrable_pi_finset_prod
      (fun j ↦ Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
      (fun _ _ ↦ (Real.exp_pos _).le)
      (fun j ↦ (gaussianReal_mgf_sq (hc_lt j)).1)
  have houter_int : Integrable (fun z : Fin m → ℝ ↦ ∫ ξ : Fin N → ℝ, F ξ z ∂P_ξ) P_z :=
    hF_int_prod.integral_prod_right
  calc (∫ z : Fin m → ℝ, ∫ ξ : Fin N → ℝ, F ξ z ∂P_ξ ∂P_z)
      ≤ ∫ z : Fin m → ℝ, G_eig z ∂P_z :=
        integral_mono houter_int hG_eig_int hinner_le
    _ = ∏ j : Fin m, (1 - 2 * (η * |hM.eigenvalues j|)) ^ (-(1 / 2 : ℝ)) := by
        obtain ⟨hind_z, hlaw_z⟩ := stdGaussianPi_indep_and_law m
        change iIndepFun _ P_z at hind_z
        change ∀ j : Fin m, HasLaw _ _ P_z at hlaw_z
        have hcont_exp : ∀ j : Fin m, AEStronglyMeasurable
            (fun x : ℝ ↦ Real.exp (η * |hM.eigenvalues j| * x ^ 2))
            (P_z.map fun z : Fin m → ℝ ↦ z j) :=
          fun j ↦ (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable
        dsimp only [G_eig]
        rw [hind_z.integral_fun_prod_comp (fun j ↦ (measurable_pi_apply j).aemeasurable) hcont_exp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hmap : (∫ z : Fin m → ℝ, Real.exp (η * |hM.eigenvalues j| * z j ^ 2) ∂P_z) =
            ∫ x : ℝ, Real.exp (η * |hM.eigenvalues j| * x ^ 2) ∂gaussianReal 0 1 := by
          rw [← (hlaw_z j).map_eq, integral_map (hlaw_z j).aemeasurable (by fun_prop)]
        rw [hmap, (gaussianReal_mgf_sq (hc_lt j)).2]
    _ = ((1 - (2 * η) • symmProfileAbs Δ2 lamN').det) ^ (-(1 / 2 : ℝ)) := by
        rw [det_one_sub_smul_symmProfileAbs hΔ2_symm lamN' (2 * η)]
        have hprod_rpow : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ), (∀ j ∈ s, 0 ≤ f j) →
            (∏ j ∈ s, f j ^ (-(1 / 2 : ℝ))) = (∏ j ∈ s, f j) ^ (-(1 / 2 : ℝ)) := by
          intro s f hf
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s' ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
              Real.mul_rpow (hf a (Finset.mem_insert_self a s'))
                (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
        rw [hprod_rpow Finset.univ (fun j ↦ 1 - 2 * (η * |hM.eigenvalues j|)) fun j _ ↦ ?_]
        · congr 1
          refine Finset.prod_congr rfl fun j _ ↦ by ring
        · linarith [hc_lt j]

/-- **Dey–Wu exponential overlap concentration (`\cite{DW21a}*{Theorem 1.7}`)**,
with the missing lower bound $0 \le \gamma$ restored (cf.
`erratum_thm1_negative_gamma_counterexample`): for $N > 0$,
$0 \le \beta < \beta_0(\Delta^2, \lambda_N)$, $0 \le \gamma$, and
$2\gamma < \beta_c(\Delta^2, \lambda_N)^2 - 4 \alpha(\Delta^2) \beta^2$, at the fixed point
`q = mskFixedPoint Δ2 (lamN N species) β h`,
$$\mathbb{E}\langle \exp(\gamma N \mathcal{P}(\mathbf{R}_{12} - \mathbf{q})) \rangle \le
\det(I - (2\gamma + 4\alpha(\Delta^2)\beta^2)\mathcal{V})^{-1/2}.$$ -/
theorem thm1_overlap_concentration {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {species : Fin N → Fin m} (hlamN : ∀ s, 0 < lamN N species s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} (hg : IsMskDisorder Δ2 species P g)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 (lamN N species)) (h : ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : 2 * γ < (βc Δ2 (lamN N species)) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2) :
    let q := mskFixedPoint Δ2 (lamN N species) β h
    ∫ ω, replicaOverlapMgf Δ2 (lamN N species) species q h γ (mskField β N (g ω)) ∂P ≤
      ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) •
        symmProfileAbs Δ2 (lamN N species)).det) ^ (-(1 / 2 : ℝ)) := by
  intro q
  obtain ⟨hq_mem, hq_fp⟩ := mskFixedPoint_spec hΔ2 hΔ2_symm hlamN hβ0 hβ h
  have hη0 : 0 ≤ γ + 2 * indefiniteIndicator Δ2 * β ^ 2 := by
    have hα : 0 ≤ indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
    positivity
  have hη : 2 * (γ + 2 * indefiniteIndicator Δ2 * β ^ 2) < (βc Δ2 (lamN N species)) ^ 2 := by
    linarith
  have h1 := integral_replicaOverlapMgf_end_le_start hN hΔ2 hΔ2_symm hg β
    (fun s ↦ hq_mem.1 s) h hγ0
  have h2 := integral_replicaOverlapMgf_cavity_le_det hN hΔ2_symm β h hq_mem hq_fp hη0 hη
  have hrew : 2 * (γ + 2 * indefiniteIndicator Δ2 * β ^ 2) =
      2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2 := by ring
  rw [hrew] at h2
  exact h1.trans h2

/-- Specialization of `thm1_overlap_concentration` under the paper's standing identification
$\lambda_{s, N} = \lambda_s$ (`∀ s, lamN N species s = lam s`). -/
theorem thm1_overlap_concentration_of_eq {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {species : Fin N → Fin m} (hlam_eq : ∀ s, lamN N species s = lam s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} (hg : IsMskDisorder Δ2 species P g)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam) (h : ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : 2 * γ < (βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2) :
    let q := mskFixedPoint Δ2 lam β h
    ∫ ω, replicaOverlapMgf Δ2 lam species q h γ (mskField β N (g ω)) ∂P ≤
      ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) •
        symmProfileAbs Δ2 lam).det) ^ (-(1 / 2 : ℝ)) := by
  have hlam_fun : lamN N species = lam := funext hlam_eq
  have hlamN_pos : ∀ s, 0 < lamN N species s := fun s ↦ by
    rw [hlam_eq s]; exact (hlam.2.1 s).1
  have hmain := thm1_overlap_concentration hN hΔ2 hΔ2_symm hlamN_pos hg hβ0
    (hlam_fun ▸ hβ) h hγ0 (hlam_fun ▸ hγ)
  simpa only [hlam_fun] using hmain

end HubbardStratonovichAndTheorem17

end Papers.arxiv_2308_09099
