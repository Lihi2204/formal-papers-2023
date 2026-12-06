module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Hao Sun, Liang Ding,
   Dacheng Tao, "Efficient Federated Learning via Local Adaptive Amended Optimizer with Linear
   Speedup", arXiv:2308.00522 (v1), https://arxiv.org/abs/2308.00522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00522.AppendixBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Canonical Product Probability Spaces and Trajectory Rollouts for FedLADA

Canonical product probability spaces and finite-prefix Fubini disintegration lemmas for the
stochastic convergence analysis of `arXiv:2308.00522v1`:

1. **Product-coordinate update and finite-prefix Fubini lemmas**:
   `integral_pi_update`, `integral_pi_update_inner_eq_zero`, `integral_pi_update_norm_sq_le`,
   `prefixRestrict`, `measurePreserving_prefixRestrict`, `traj_step_cond_le`, and
   `traj_step_cond_eq`.
2. **Canonical round and trajectory probability measures**:
   `RoundNoise`, `roundNoiseMeasure`, `RoundSample`, `roundMeasure`, `TrajSample`, `trajMeasure`,
   closed-loop stochastic oracles (`roundClientOracle`, `trajOracle`), and prefix/trajectory
   rollouts (`prefixRollout`, `trajRollout`, `roundLocalRollout`, `roundLocalGrad`, `roundDetEMA`).

## Main declarations

- `Papers.arxiv_2308_00522.integral_pi_update`,
  `Papers.arxiv_2308_00522.integral_pi_update_inner_eq_zero`,
  `Papers.arxiv_2308_00522.integral_pi_update_norm_sq_le`
- `Papers.arxiv_2308_00522.prefixRestrict`,
  `Papers.arxiv_2308_00522.measurePreserving_prefixRestrict`,
  `Papers.arxiv_2308_00522.traj_step_cond_le`,
  `Papers.arxiv_2308_00522.traj_step_cond_eq`
- `Papers.arxiv_2308_00522.RoundNoise`, `Papers.arxiv_2308_00522.roundNoiseMeasure`,
  `Papers.arxiv_2308_00522.RoundSample`, `Papers.arxiv_2308_00522.roundMeasure`,
  `Papers.arxiv_2308_00522.TrajSample`, `Papers.arxiv_2308_00522.trajMeasure`,
  `Papers.arxiv_2308_00522.roundClientOracle`, `Papers.arxiv_2308_00522.trajOracle`,
  `Papers.arxiv_2308_00522.trajActiveSet`, `Papers.arxiv_2308_00522.prefixRollout`,
  `Papers.arxiv_2308_00522.trajRollout`
- `Papers.arxiv_2308_00522.roundLocalRollout`, `Papers.arxiv_2308_00522.roundLocalGrad`,
  `Papers.arxiv_2308_00522.roundDetEMA`

## Source correspondence

- `src/method.tex:116-134`: Independent per-round active subset
  and mini-batch gradient trajectory space.
- `src/appendix.tex:216-256`: Conditional expectation notation `𝔼_{K|t}` across rounds.
-/

public section

namespace Papers.arxiv_2308_00522

open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-! ### Section 1: Product-Measure Update and Finite-Prefix Splitting Lemmas -/

section ProductMeasureTools

private def piUpdateEquiv {ι Ω : Type*} [DecidableEq ι] (i₀ : ι) :
    (ι → Ω) ≃ (Ω × ({j : ι // j ≠ i₀} → Ω)) where
  toFun ξ := (ξ i₀, fun j ↦ ξ j.1)
  invFun p j := if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
  left_inv ξ := by
    ext j
    by_cases h : j = i₀ <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun j ↦ by simp [j.2])

private def piUpdateMeasEquiv {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] (i₀ : ι) :
    (ι → Ω) ≃ᵐ (Ω × ({j : ι // j ≠ i₀} → Ω)) where
  toEquiv := piUpdateEquiv i₀
  measurable_toFun :=
    (measurable_pi_apply i₀).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  measurable_invFun :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases h : j = i₀
      · subst h
        have hfun : (fun p : Ω × ({k : ι // k ≠ j} → Ω) ↦
            (piUpdateEquiv (Ω := Ω) j).symm p j) = fun p ↦ p.1 := by
          ext p
          simp [piUpdateEquiv]
        rw [hfun]
        exact measurable_fst
      · have hfun : (fun p : Ω × ({k : ι // k ≠ i₀} → Ω) ↦
            (piUpdateEquiv (Ω := Ω) i₀).symm p j) =
            fun p ↦ p.2 (⟨j, h⟩ : {k : ι // k ≠ i₀}) := by
          ext p
          simp [piUpdateEquiv, h]
        rw [hfun]
        exact (measurable_pi_apply (⟨j, h⟩ : {k : ι // k ≠ i₀})).comp measurable_snd

private lemma piUpdateMeasEquiv_symm_apply_self {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (i₀ : ι) (p : Ω × ({j : ι // j ≠ i₀} → Ω)) :
    (piUpdateMeasEquiv i₀).symm p i₀ = p.1 := by
  change (if h : i₀ = i₀ then p.1 else p.2 ⟨i₀, h⟩) = p.1
  split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma piUpdateMeasEquiv_symm_apply_ne {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (i₀ : ι) (p : Ω × ({j : ι // j ≠ i₀} → Ω)) {j : ι} (hj : j ≠ i₀) :
    (piUpdateMeasEquiv i₀).symm p j = p.2 ⟨j, hj⟩ := by
  change (if h : j = i₀ then p.1 else p.2 ⟨j, h⟩) = p.2 ⟨j, hj⟩
  split_ifs with h
  · exact absurd h hj
  · rfl

private lemma piUpdateMeasEquiv_symm_eq_update {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (i₀ : ι) (ξ : ι → Ω) (x : Ω) :
    (piUpdateMeasEquiv i₀).symm (x, (piUpdateMeasEquiv i₀ ξ).2) = Function.update ξ i₀ x := by
  ext j
  by_cases h : j = i₀
  · subst h
    simp [piUpdateMeasEquiv, piUpdateEquiv]
  · simp [piUpdateMeasEquiv, piUpdateEquiv, h]

private lemma measurePreserving_piUpdateMeasEquiv {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (i₀ : ι) :
    MeasurePreserving (piUpdateMeasEquiv i₀) (Measure.pi μ)
      ((μ i₀).prod (Measure.pi fun j : {j : ι // j ≠ i₀} ↦ μ j.1)) := by
  let e : (Ω × ({j : ι // j ≠ i₀} → Ω)) ≃ᵐ (ι → Ω) := (piUpdateMeasEquiv i₀).symm
  refine MeasurePreserving.symm e ⟨e.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  have hpre :
      e ⁻¹' Set.univ.pi s = (s i₀) ×ˢ Set.univ.pi (fun j : {j : ι // j ≠ i₀} ↦ s j.1) := by
    ext ⟨x, ξ'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, e]
    constructor
    · intro h
      refine ⟨?_, fun j ↦ ?_⟩
      · simpa [piUpdateMeasEquiv_symm_apply_self] using h i₀
      · simpa [piUpdateMeasEquiv_symm_apply_ne i₀ _ j.2] using h j.1
    · rintro ⟨hx, hξ'⟩ j
      by_cases hj : j = i₀
      · subst hj; simpa [piUpdateMeasEquiv_symm_apply_self] using hx
      · simpa [piUpdateMeasEquiv_symm_apply_ne i₀ _ hj] using hξ' ⟨j, hj⟩
  rw [e.map_apply, hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod :
      (∏ j : ι, μ j (s j)) =
        μ i₀ (s i₀) * ∏ j : {j : ι // j ≠ i₀}, μ j.1 (s j.1) := by
    have h1 : (∏ j : ι, μ j (s j)) =
        μ i₀ (s i₀) * ∏ j ∈ Finset.univ.erase i₀, μ j (s j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ μ j (s j)) (Finset.mem_univ i₀)).symm
    have h2 : (∏ j : {j : ι // j ≠ i₀}, μ j.1 (s j.1)) =
        ∏ j ∈ Finset.univ.erase i₀, μ j (s j) :=
      (Finset.prod_subtype (Finset.univ.erase i₀)
        (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
        (fun j ↦ μ j (s j))).symm
    rw [h1, h2]
  exact hprod.symm

/-- Conditional Fubini disintegration at a single coordinate `i₀ : ι` on a finite product of
probability measures:
`∫ ξ, f ξ ∂(Measure.pi μ) = ∫ ξ', ∫ x, f (Function.update ξ' i₀ x) ∂(μ i₀) ∂(Measure.pi μ)`. -/
theorem integral_pi_update {ι Ω E : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (i₀ : ι) (f : (ι → Ω) → E) (hf : Integrable f (Measure.pi μ)) :
    ∫ ξ, f ξ ∂Measure.pi μ =
      ∫ ξ', (∫ x, f (Function.update ξ' i₀ x) ∂μ i₀) ∂Measure.pi μ := by
  let ν_rest : Measure ({j : ι // j ≠ i₀} → Ω) := Measure.pi fun j ↦ μ j.1
  let e : (ι → Ω) ≃ᵐ (Ω × ({j : ι // j ≠ i₀} → Ω)) := piUpdateMeasEquiv i₀
  have hmp : MeasurePreserving e (Measure.pi μ) ((μ i₀).prod ν_rest) :=
    measurePreserving_piUpdateMeasEquiv μ i₀
  have hf_comp : Integrable (fun p : Ω × ({j : ι // j ≠ i₀} → Ω) ↦ f (e.symm p))
      ((μ i₀).prod ν_rest) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hLHS :
      ∫ ξ, f ξ ∂Measure.pi μ =
        ∫ ξ_rest, (∫ x, f (e.symm (x, ξ_rest)) ∂μ i₀) ∂ν_rest := by
    rw [← hmp.symm.integral_comp e.symm.measurableEmbedding f]
    exact integral_prod_symm (fun p ↦ f (e.symm p)) hf_comp
  let g : ({j : ι // j ≠ i₀} → Ω) → E := fun ξ_rest ↦ ∫ x, f (e.symm (x, ξ_rest)) ∂μ i₀
  have hg_int : Integrable g ν_rest := hf_comp.integral_prod_right
  have hRHS_eq :
      (fun ξ' : ι → Ω ↦ ∫ x, f (Function.update ξ' i₀ x) ∂μ i₀) =
        fun ξ' ↦ g (e ξ').2 := by
    ext1 ξ'
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← piUpdateMeasEquiv_symm_eq_update i₀ ξ' x]
  have hcomp := hmp.integral_comp e.measurableEmbedding (fun p : Ω × _ ↦ g p.2)
  have hg_prod_int : Integrable (fun p : Ω × ({j : ι // j ≠ i₀} → Ω) ↦ g p.2)
      ((μ i₀).prod ν_rest) :=
    hg_int.comp_snd (μ i₀)
  rw [hRHS_eq]
  change ∫ ξ, f ξ ∂Measure.pi μ = ∫ ξ', (fun p : Ω × _ ↦ g p.2) (e ξ') ∂Measure.pi μ
  rw [hcomp, integral_prod (fun p : Ω × ({j : ι // j ≠ i₀} → Ω) ↦ g p.2) hg_prod_int]
  dsimp only
  rw [integral_const, probReal_univ, one_smul]
  exact hLHS

/-- Orthogonality of a stochastic inner product when both the test vector `V` and query point
`x_pt` are independent of coordinate `i₀`. -/
theorem integral_pi_update_inner_eq_zero {ι Ω : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (i₀ : ι)
    (V x_pt : (ι → Ω) → EuclideanSpace ℝ (Fin d))
    (g_est : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hV_ind : ∀ ξ x, V (Function.update ξ i₀ x) = V ξ)
    (hx_ind : ∀ ξ x, x_pt (Function.update ξ i₀ x) = x_pt ξ)
    (hInt : Integrable (fun ξ ↦ ⟪V ξ, g_est (x_pt ξ) (ξ i₀) - gradF (x_pt ξ)⟫) (Measure.pi μ))
    (hg_int : ∀ x, Integrable (g_est x) (μ i₀))
    (hunbiased : ∀ x, ∫ ω, g_est x ω ∂μ i₀ = gradF x) :
    ∫ ξ, ⟪V ξ, g_est (x_pt ξ) (ξ i₀) - gradF (x_pt ξ)⟫ ∂Measure.pi μ = 0 := by
  rw [integral_pi_update μ i₀ _ hInt]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
  change ∫ x, ⟪V (Function.update ξ' i₀ x),
      g_est (x_pt (Function.update ξ' i₀ x)) (Function.update ξ' i₀ x i₀) -
        gradF (x_pt (Function.update ξ' i₀ x))⟫ ∂μ i₀ = 0
  have hfun :
      (fun x ↦ ⟪V (Function.update ξ' i₀ x),
          g_est (x_pt (Function.update ξ' i₀ x)) (Function.update ξ' i₀ x i₀) -
            gradF (x_pt (Function.update ξ' i₀ x))⟫) =
        fun x ↦ ⟪V ξ', g_est (x_pt ξ') x - gradF (x_pt ξ')⟫ := by
    ext x
    rw [hV_ind ξ' x, hx_ind ξ' x, Function.update_self]
  rw [hfun]
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (V ξ')
  have hsub_int : Integrable (fun x ↦ g_est (x_pt ξ') x - gradF (x_pt ξ')) (μ i₀) :=
    (hg_int (x_pt ξ')).sub (integrable_const _)
  have hcomm := T.integral_comp_comm hsub_int
  change ∫ x, T (g_est (x_pt ξ') x - gradF (x_pt ξ')) ∂μ i₀ = 0
  rw [hcomm, integral_sub (hg_int (x_pt ξ')) (integrable_const _),
    integral_const, probReal_univ, one_smul, hunbiased (x_pt ξ'), sub_self, map_zero]

/-- Conditional variance bound at a single coordinate `i₀ : ι` when `x_pt` is independent of
coordinate `i₀`. -/
theorem integral_pi_update_norm_sq_le {ι Ω : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (i₀ : ι) (x_pt : (ι → Ω) → EuclideanSpace ℝ (Fin d))
    (g_est : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {σ_l : ℝ}
    (hx_ind : ∀ ξ x, x_pt (Function.update ξ i₀ x) = x_pt ξ)
    (hInt : Integrable (fun ξ ↦ ‖g_est (x_pt ξ) (ξ i₀) - gradF (x_pt ξ)‖ ^ 2) (Measure.pi μ))
    (hvar : ∀ x, ∫ ω, ‖g_est x ω - gradF x‖ ^ 2 ∂μ i₀ ≤ σ_l ^ 2) :
    ∫ ξ, ‖g_est (x_pt ξ) (ξ i₀) - gradF (x_pt ξ)‖ ^ 2 ∂Measure.pi μ ≤ σ_l ^ 2 := by
  rw [integral_pi_update μ i₀ _ hInt]
  calc
    ∫ ξ', (∫ x, ‖g_est (x_pt (Function.update ξ' i₀ x))
        (Function.update ξ' i₀ x i₀) - gradF (x_pt (Function.update ξ' i₀ x))‖ ^ 2 ∂μ i₀)
        ∂Measure.pi μ
      = ∫ ξ', (∫ x, ‖g_est (x_pt ξ') x - gradF (x_pt ξ')‖ ^ 2 ∂μ i₀) ∂Measure.pi μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hx_ind ξ' x, Function.update_self]
    _ ≤ ∫ _ξ', σ_l ^ 2 ∂Measure.pi μ := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun ξ' ↦ hvar (x_pt ξ'))
    _ = σ_l ^ 2 := by rw [integral_const, probReal_univ, one_smul]

/-- Finite prefix projection `Fin n → α` from an infinite trajectory `ℕ → α`. -/
@[expose]
def prefixRestrict {α : Type*} (n : ℕ) (ω : ℕ → α) : Fin n → α :=
  fun k ↦ ω k.1

/-- Equivalence between `Fin n` and `↥(Finset.range n)`. -/
private def finRangeEquiv (n : ℕ) : Fin n ≃ ↥(Finset.range n) where
  toFun k := ⟨k.1, Finset.mem_range.mpr k.2⟩
  invFun j := ⟨j.1, Finset.mem_range.mp j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Measurability of `prefixRestrict n`. -/
theorem measurable_prefixRestrict {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (prefixRestrict (α := α) n) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1

/-- Pushing forward the infinite product measure `infinitePi (fun _ ↦ ν)` by
`prefixRestrict n` produces the finite product measure `Measure.pi (fun _ : Fin n ↦ ν)`. -/
theorem measurePreserving_prefixRestrict {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (prefixRestrict (α := α) n)
      (Measure.infinitePi fun _ : ℕ ↦ ν) (Measure.pi fun _ : Fin n ↦ ν) := by
  refine ⟨measurable_prefixRestrict n, ?_⟩
  let e : (Fin n → α) ≃ᵐ (↥(Finset.range n) → α) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.range n) ↦ α) (finRangeEquiv n)
  have hcomp :
      prefixRestrict (α := α) n = e.symm ∘ (Finset.range n).restrict := by
    ext ω k
    change ω k.1 =
      (Equiv.piCongrLeft (fun _ : ↥(Finset.range n) ↦ α) (finRangeEquiv n)).symm
        ((Finset.range n).restrict ω) k
    rw [Equiv.piCongrLeft_symm_apply]
    rfl
  rw [hcomp, ← Measure.map_map e.symm.measurable (Finset.measurable_restrict _),
    Measure.infinitePi_map_restrict]
  exact ((measurePreserving_piCongrLeft (fun _ : ↥(Finset.range n) ↦ ν)
    (finRangeEquiv n)).symm).map_eq

/-- Fubini expectation step for functions depending on `prefixRestrict (t + 1)`:
if `∫ x_t, Φ (Fin.snoc hist x_t) ∂ν ≤ Ψ hist` for every prefix `hist : Fin t → α`, then
`∫ ω, Φ (prefixRestrict (t + 1) ω) ∂(infinitePi fun _ ↦ ν) ≤ ∫ ω, Ψ (prefixRestrict t ω) ∂(...)`. -/
theorem traj_step_cond_le {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (t : ℕ)
    (Φ : (Fin (t + 1) → α) → ℝ) (Ψ : (Fin t → α) → ℝ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin (t + 1) ↦ ν))
    (hΨ_int : Integrable Ψ (Measure.pi fun _ : Fin t ↦ ν))
    (hstep : ∀ hist : Fin t → α, ∫ x_t, Φ (Fin.snoc hist x_t) ∂ν ≤ Ψ hist) :
    ∫ ω, Φ (prefixRestrict (t + 1) ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) ≤
      ∫ ω, Ψ (prefixRestrict t ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) := by
  have hmp1 := measurePreserving_prefixRestrict ν (t + 1)
  have hmp0 := measurePreserving_prefixRestrict ν t
  have hΦ_aesm : AEStronglyMeasurable Φ
      (Measure.map (prefixRestrict (α := α) (t + 1)) (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
    rw [hmp1.map_eq]; exact hΦ_int.aestronglyMeasurable
  have hΨ_aesm : AEStronglyMeasurable Ψ
      (Measure.map (prefixRestrict (α := α) t) (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
    rw [hmp0.map_eq]; exact hΨ_int.aestronglyMeasurable
  have hLHS :
      ∫ ω, Φ (prefixRestrict (t + 1) ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
        ∫ y, Φ y ∂(Measure.pi fun _ : Fin (t + 1) ↦ ν) := by
    rw [← hmp1.map_eq, ← integral_map (measurable_prefixRestrict _).aemeasurable hΦ_aesm]
  have hRHS :
      ∫ ω, Ψ (prefixRestrict t ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
        ∫ y, Ψ y ∂(Measure.pi fun _ : Fin t ↦ ν) := by
    rw [← hmp0.map_eq, ← integral_map (measurable_prefixRestrict _).aemeasurable hΨ_aesm]
  rw [hLHS, hRHS]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ α) (Fin.last t)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (t + 1) ↦ ν)
      (ν.prod (Measure.pi fun _ : Fin t ↦ ν)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ ν) (Fin.last t)
  have hsnoc : ∀ p : α × (Fin t → α), e.symm p = Fin.snoc p.2 p.1 := by
    rintro ⟨x_t, hist⟩
    ext i
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    change (Fin.insertNth (α := fun _ ↦ α) (Fin.last t) x_t hist) i =
      (Fin.snoc (α := fun _ ↦ α) hist x_t) i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.insertNth_apply_same, Fin.snoc_last]
    · have hcast : (Fin.last t).succAbove j = j.castSucc := by rw [Fin.succAbove_last]
      calc
        Fin.insertNth (α := fun _ ↦ α) (Fin.last t) x_t hist j.castSucc
          = Fin.insertNth (α := fun _ ↦ α) (Fin.last t) x_t hist ((Fin.last t).succAbove j) := by
            rw [hcast]
        _ = hist j := Fin.insertNth_apply_succAbove _ _ _ _
        _ = Fin.snoc (α := fun _ ↦ α) hist x_t j.castSucc := by rw [Fin.snoc_castSucc]
  have hfun : (fun p : α × (Fin t → α) ↦ Φ (Fin.snoc p.2 p.1)) = Φ ∘ e.symm :=
    funext fun p ↦ congrArg Φ (hsnoc p).symm
  have hΦ_prod : Integrable (fun p : α × (Fin t → α) ↦ Φ (Fin.snoc p.2 p.1))
      (ν.prod (Measure.pi fun _ : Fin t ↦ ν)) := by
    rw [hfun]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hΦ_int
  rw [← he.symm.integral_comp e.symm.measurableEmbedding Φ]
  simp_rw [hsnoc]
  rw [integral_prod_symm (fun p : α × (Fin t → α) ↦ Φ (Fin.snoc p.2 p.1)) hΦ_prod]
  exact integral_mono hΦ_prod.integral_prod_right hΨ_int hstep

/-- Equality version of `traj_step_cond_le`. -/
theorem traj_step_cond_eq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (t : ℕ)
    (Φ : (Fin (t + 1) → α) → ℝ) (Ψ : (Fin t → α) → ℝ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin (t + 1) ↦ ν))
    (hΨ_int : Integrable Ψ (Measure.pi fun _ : Fin t ↦ ν))
    (hstep : ∀ hist : Fin t → α, ∫ x_t, Φ (Fin.snoc hist x_t) ∂ν = Ψ hist) :
    ∫ ω, Φ (prefixRestrict (t + 1) ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
      ∫ ω, Ψ (prefixRestrict t ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) := by
  refine le_antisymm (traj_step_cond_le ν t Φ Ψ hΦ_int hΨ_int fun h ↦ (hstep h).le) ?_
  have hneg := traj_step_cond_le ν t (fun z ↦ -Φ z) (fun h ↦ -Ψ h) hΦ_int.neg hΨ_int.neg
    fun h ↦ by rw [integral_neg, hstep h]
  simp only [integral_neg] at hneg
  linarith

end ProductMeasureTools

/-! ### Section 2: Canonical Round and Trajectory Probability Spaces and Oracles -/

section TrajectorySpaces

/-- Per-round mini-batch stochastic noise across all `m` clients and `K` local steps. -/
abbrev RoundNoise (m K : ℕ) (Ω : Type*) := Fin m × Fin K → Ω

/-- Product probability measure `roundNoiseMeasure m K μ = ⨂_{(i, s)} μ` on `RoundNoise m K Ω`. -/
@[expose]
def roundNoiseMeasure (m K : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Measure (RoundNoise m K Ω) :=
  Measure.pi fun _ ↦ μ

theorem roundNoiseMeasure_def (m K : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    roundNoiseMeasure m K μ = Measure.pi fun _ : Fin m × Fin K ↦ μ := rfl

theorem isProbabilityMeasure_roundNoiseMeasure (m K : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (roundNoiseMeasure m K μ) := by
  rw [roundNoiseMeasure_def]
  infer_instance

/-- Single communication round outcome `(S_t, ξ_t)`: active subset `S_t` and local noise `ξ_t`. -/
abbrev RoundSample (m K : ℕ) (Ω : Type*) := Finset (Fin m) × RoundNoise m K Ω

/-- Single-round probability measure `(uniformSubsetMeasure m S).prod (roundNoiseMeasure m K μ)`. -/
@[expose]
def roundMeasure (m S K : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Measure (RoundSample m K Ω) :=
  (uniformSubsetMeasure m S).prod (roundNoiseMeasure m K μ)

theorem roundMeasure_def (m S K : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    roundMeasure m S K μ = (uniformSubsetMeasure m S).prod (roundNoiseMeasure m K μ) := rfl

theorem isFiniteMeasure_roundMeasure (m S K : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (roundMeasure m S K μ) := by
  have : IsFiniteMeasure (uniformSubsetMeasure m S) :=
    isFiniteMeasure_uniformSubsetMeasure m S
  have : IsProbabilityMeasure (roundNoiseMeasure m K μ) :=
    isProbabilityMeasure_roundNoiseMeasure m K μ
  rw [roundMeasure_def]
  infer_instance

theorem isProbabilityMeasure_roundMeasure {m S K : ℕ} (hSm : S ≤ m) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (roundMeasure m S K μ) := by
  have : IsProbabilityMeasure (uniformSubsetMeasure m S) :=
    isProbabilityMeasure_uniformSubsetMeasure hSm
  have : IsProbabilityMeasure (roundNoiseMeasure m K μ) :=
    isProbabilityMeasure_roundNoiseMeasure m K μ
  rw [roundMeasure_def]
  infer_instance

/-- Full infinite trajectory sample `ℕ → RoundSample m K Ω` across rounds `t = 0, 1, ...`. -/
abbrev TrajSample (m K : ℕ) (Ω : Type*) := ℕ → RoundSample m K Ω

/-- Canonical infinite product probability measure over all communication rounds `t : ℕ`. -/
@[expose]
def trajMeasure (m S K : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Measure (TrajSample m K Ω) :=
  Measure.infinitePi fun _ ↦ roundMeasure m S K μ

theorem trajMeasure_def (m S K : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    trajMeasure m S K μ = Measure.infinitePi fun _ ↦ roundMeasure m S K μ := rfl

theorem isProbabilityMeasure_trajMeasure {m S K : ℕ} (hSm : S ≤ m) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (trajMeasure m S K μ) := by
  have : IsProbabilityMeasure (roundMeasure m S K μ) :=
    isProbabilityMeasure_roundMeasure hSm μ
  rw [trajMeasure_def]
  infer_instance

/-- Almost every `RoundSample m K Ω` under `roundMeasure` has active set cardinality `S`. -/
theorem ae_roundMeasure_card {m S K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ᵐ p ∂roundMeasure m S K μ, p.1.card = S := by
  have : IsFiniteMeasure (uniformSubsetMeasure m S) :=
    isFiniteMeasure_uniformSubsetMeasure m S
  have : IsProbabilityMeasure (roundNoiseMeasure m K μ) :=
    isProbabilityMeasure_roundNoiseMeasure m K μ
  exact Measure.quasiMeasurePreserving_fst.ae (ae_card_uniformSubsetMeasure m S)

/-- Almost every `RoundSample m K Ω` under `roundMeasure` (`0 < S`) has nonempty active set. -/
theorem ae_roundMeasure_nonempty {m S K : ℕ} (hS : 0 < S) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ᵐ p ∂roundMeasure m S K μ, p.1.Nonempty :=
  (ae_roundMeasure_card μ).mono fun _ hcard ↦ Finset.card_pos.mp (hcard ▸ hS)

/-- Almost every prefix `hist : Fin n → RoundSample m K Ω` has nonempty active sets everywhere. -/
theorem ae_pi_roundMeasure_nonempty {m S K n : ℕ} (hS : 0 < S) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ᵐ hist : Fin n → RoundSample m K Ω ∂(Measure.pi fun _ ↦ roundMeasure m S K μ),
      ∀ r : Fin n, (hist r).1.Nonempty ∧ (hist r).1.card = S := by
  have : ∀ _ : Fin n, IsFiniteMeasure (roundMeasure m S K μ) :=
    fun _ ↦ isFiniteMeasure_roundMeasure m S K μ
  rw [MeasureTheory.ae_all_iff]
  intro r
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ roundMeasure m S K μ) r).ae
    ((ae_roundMeasure_nonempty hS μ).and (ae_roundMeasure_card μ))

/-- Active client set sequence extracted from a trajectory sample `ω`. -/
@[expose]
def trajActiveSet {m K : ℕ} {Ω : Type*} (ω : TrajSample m K Ω) (t : ℕ) : Finset (Fin m) :=
  (ω t).1

theorem trajActiveSet_def {m K : ℕ} {Ω : Type*} (ω : TrajSample m K Ω) (t : ℕ) :
    trajActiveSet ω t = (ω t).1 := rfl

/-- Almost every trajectory `ω` under `trajMeasure` (`0 < S ≤ m`) has `(trajActiveSet ω t).card = S`
and `(trajActiveSet ω t).Nonempty` for every round `t : ℕ`. -/
theorem ae_trajMeasure_activeSet {m S K : ℕ} (hS : 0 < S) (hSm : S ≤ m) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂trajMeasure m S K μ,
      ∀ t : ℕ, (trajActiveSet ω t).Nonempty ∧ (trajActiveSet ω t).card = S := by
  have : IsProbabilityMeasure (roundMeasure m S K μ) :=
    isProbabilityMeasure_roundMeasure hSm μ
  rw [MeasureTheory.ae_all_iff]
  intro t
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ roundMeasure m S K μ) t
  exact hmp.quasiMeasurePreserving.ae
    ((ae_roundMeasure_nonempty hS μ).and (ae_roundMeasure_card μ))

/-- Per-round stochastic gradient oracle driven by `ξ : RoundNoise m K Ω`:
at local step `s ∈ [1, K]`, queries `g_est i x (ξ (i, ⟨s - 1, _⟩))`; falls back to
`gradF_loc i x` outside `[1, K]`. -/
@[expose]
def roundClientOracle {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (s : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if h : 1 ≤ s ∧ s ≤ cfg.K then g_est i x (ξ (i, ⟨s - 1, by omega⟩)) else gradF_loc i x

theorem roundClientOracle_apply_of_mem {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) {s : ℕ} (hs1 : 1 ≤ s) (hsK : s ≤ cfg.K)
    (x : EuclideanSpace ℝ (Fin d)) :
    roundClientOracle cfg gradF_loc g_est ξ i s x =
      g_est i x (ξ (i, ⟨s - 1, by omega⟩)) := by
  change (if _ : 1 ≤ s ∧ s ≤ cfg.K then g_est i x (ξ (i, ⟨s - 1, by omega⟩)) else gradF_loc i x) =
    g_est i x (ξ (i, ⟨s - 1, by omega⟩))
  split_ifs with h
  · rfl
  · exact absurd ⟨hs1, hsK⟩ h

theorem roundClientOracle_apply_of_not_mem {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) {s : ℕ} (hs : ¬(1 ≤ s ∧ s ≤ cfg.K))
    (x : EuclideanSpace ℝ (Fin d)) :
    roundClientOracle cfg gradF_loc g_est ξ i s x = gradF_loc i x := by
  change (if _ : 1 ≤ s ∧ s ≤ cfg.K then g_est i x (ξ (i, ⟨s - 1, by omega⟩)) else gradF_loc i x) =
    gradF_loc i x
  split_ifs
  rfl

/-- Trajectory stochastic gradient oracle induced by `ω : TrajSample m cfg.K Ω`. -/
@[expose]
def trajOracle {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ω : TrajSample m cfg.K Ω) (t : ℕ) :
    Fin m → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  roundClientOracle cfg gradF_loc g_est (ω t).2

theorem trajOracle_def {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ω : TrajSample m cfg.K Ω) (t : ℕ) :
    trajOracle cfg gradF_loc g_est ω t = roundClientOracle cfg gradF_loc g_est (ω t).2 := rfl

/-- Closed-loop global FedLADA trajectory induced by `ω : TrajSample m cfg.K Ω`. -/
@[expose]
def trajRollout {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : TrajSample m cfg.K Ω) (t : ℕ) :
    FedLADAGlobalState d :=
  closedLoopGlobalRollout cfg (trajActiveSet ω) x₀ (trajOracle cfg gradF_loc g_est ω) t

@[simp]
theorem trajRollout_zero {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : TrajSample m cfg.K Ω) :
    trajRollout cfg gradF_loc g_est x₀ ω 0 = fedLADAGlobalInit cfg x₀ := rfl

theorem trajRollout_eq_closedLoop {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : TrajSample m cfg.K Ω) (t : ℕ) :
    trajRollout cfg gradF_loc g_est x₀ ω t =
      closedLoopGlobalRollout cfg (trajActiveSet ω) x₀ (trajOracle cfg gradF_loc g_est ω) t := rfl

/-- Single-round local rollout under `roundClientOracle`. -/
@[expose]
def roundLocalRollout {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) : FedLADALocalState d :=
  closedLoopLocalRollout cfg st.x st.v st.ga (roundClientOracle cfg gradF_loc g_est ξ i) τ

@[simp]
theorem roundLocalRollout_zero {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) :
    roundLocalRollout cfg st gradF_loc g_est ξ i 0 = fedLADALocalInit st.x st.v := rfl

@[simp]
theorem roundLocalRollout_succ {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (k : ℕ) :
    roundLocalRollout cfg st gradF_loc g_est ξ i (k + 1) =
      let loc := roundLocalRollout cfg st gradF_loc g_est ξ i k
      fedLADALocalStep cfg st.ga loc
        (roundClientOracle cfg gradF_loc g_est ξ i (k + 1) loc.x) := rfl

/-- Single-round feedback gradient sequence `g_{i,τ}^t` induced by `roundClientOracle`. -/
@[expose]
def roundLocalGrad {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) : EuclideanSpace ℝ (Fin d) :=
  closedLoopFeedback cfg st.x st.v st.ga (roundClientOracle cfg gradF_loc g_est ξ i) τ

theorem roundLocalGrad_def {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) :
    roundLocalGrad cfg st gradF_loc g_est ξ i τ =
      roundClientOracle cfg gradF_loc g_est ξ i τ
        (roundLocalRollout cfg st gradF_loc g_est ξ i (τ - 1)).x := rfl

/-- Deterministic-gradient EMA trajectory `m̄_{i,τ}^t` along the stochastic local iterates
`roundLocalRollout`: `m̄_{i,0} = 0` and `m̄_{i,n+1} = β₁ m̄_{i,n} + (1 - β₁) ∇F_i(x_{i,n})`. -/
@[expose]
def roundDetEMA {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | n + 1 =>
    cfg.β₁ • roundDetEMA cfg st gradF_loc g_est ξ i n +
      (1 - cfg.β₁) • gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i n).x

@[simp]
theorem roundDetEMA_zero {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) :
    roundDetEMA cfg st gradF_loc g_est ξ i 0 = 0 := rfl

@[simp]
theorem roundDetEMA_succ {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (n : ℕ) :
    roundDetEMA cfg st gradF_loc g_est ξ i (n + 1) =
      cfg.β₁ • roundDetEMA cfg st gradF_loc g_est ξ i n +
        (1 - cfg.β₁) • gradF_loc i (roundLocalRollout cfg st gradF_loc g_est ξ i n).x := rfl

theorem roundLocalRollout_eq_fedLADALocalRollout {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (τ : ℕ) :
    roundLocalRollout cfg st gradF_loc g_est ξ i τ =
      fedLADALocalRollout cfg st.x st.v st.ga
        (roundLocalGrad cfg st gradF_loc g_est ξ i) τ :=
  (fedLADALocalRollout_closedLoopFeedback cfg st.x st.v st.ga
    (roundClientOracle cfg gradF_loc g_est ξ i) τ).symm

/-- Finite-prefix rollout `Fin t → RoundSample m K Ω` returning the server state at round `t`. -/
@[expose]
def prefixRollout {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → (Fin t → RoundSample m cfg.K Ω) → FedLADAGlobalState d
  | 0, _ => fedLADAGlobalInit cfg x₀
  | t + 1, hist =>
    let prev := prefixRollout cfg gradF_loc g_est x₀ t (Fin.init hist)
    let sample := hist (Fin.last t)
    fedLADARoundStep cfg sample.1 prev (roundLocalGrad cfg prev gradF_loc g_est sample.2)

@[simp]
theorem prefixRollout_zero {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (hist : Fin 0 → RoundSample m cfg.K Ω) :
    prefixRollout cfg gradF_loc g_est x₀ 0 hist = fedLADAGlobalInit cfg x₀ := rfl

theorem prefixRollout_succ {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (hist : Fin (t + 1) → RoundSample m cfg.K Ω) :
    prefixRollout cfg gradF_loc g_est x₀ (t + 1) hist =
      let prev := prefixRollout cfg gradF_loc g_est x₀ t (Fin.init hist)
      let sample := hist (Fin.last t)
      fedLADARoundStep cfg sample.1 prev (roundLocalGrad cfg prev gradF_loc g_est sample.2) := rfl

@[simp]
theorem prefixRollout_snoc {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (hist : Fin t → RoundSample m cfg.K Ω)
    (sample : RoundSample m cfg.K Ω) :
    prefixRollout cfg gradF_loc g_est x₀ (t + 1) (Fin.snoc hist sample) =
      fedLADARoundStep cfg sample.1
        (prefixRollout cfg gradF_loc g_est x₀ t hist)
        (roundLocalGrad cfg (prefixRollout cfg gradF_loc g_est x₀ t hist)
          gradF_loc g_est sample.2) := by
  simp [prefixRollout, Fin.init_snoc, Fin.snoc_last]

theorem trajRollout_eq_prefixRollout {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : TrajSample m cfg.K Ω) (t : ℕ) :
    trajRollout cfg gradF_loc g_est x₀ ω t =
      prefixRollout cfg gradF_loc g_est x₀ t (prefixRestrict t ω) := by
  induction t with
  | zero => rfl
  | succ n ih =>
    have hinit : Fin.init (prefixRestrict (n + 1) ω) = prefixRestrict n ω := by
      funext k
      rfl
    have hlast : prefixRestrict (n + 1) ω (Fin.last n) = ω n := rfl
    rw [trajRollout_eq_closedLoop, closedLoopGlobalRollout_succ]
    rw [prefixRollout_succ, hinit, hlast]
    rw [← trajRollout_eq_closedLoop, ← ih]
    rfl

end TrajectorySpaces

end

end Papers.arxiv_2308_00522
