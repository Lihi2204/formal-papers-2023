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

public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.SimplexBasic
public import Papers.arxiv_2310_02899.KLAndWeakEquiv

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Monoid

/-!
# Microcanonical Symmetry, Coordinate Expectations, Kernel Measurability, and Gibbs Mixture

Label permutation invariance (`microSignTerm_map_perm`, `microMeasureRaw_map_perm`,
`microProb_map_perm`), coordinate expectations under `microProb` (`integral_coord_microProb`,
`integral_abs_coord_microProb`, `integral_sum_coord_microProb`,
`integral_sum_abs_coord_microProb`), kernel measurability (`measurable_simplexMeasure`,
`measurable_microSignTerm`, `measurable_microMeasureRaw`, `measurable_microPartitionFn`,
`measurable_microProb`, `measurable_integral_microProb`), and the finite-volume Gibbs mixture
and measure (`gibbsMixtureMeasureRaw`, `gibbsPartitionFn`, `gibbsMixtureProb`, `gibbsMeasure`,
`halfConstrainedPartitionFn`) for `arXiv:2310.02899v1`.

Approximate-delta convergence and the `c`-cut Radon–Nikodym decomposition live in
`Papers.arxiv_2310_02899.MicrocanonicalCut`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v1`):

- `sec:Main results` (`main.tex:280-292`): `gibbsMixtureMeasureRaw`, `gibbsPartitionFn`,
  `gibbsMixtureProb`, `gibbsMeasure`.
- `sec:Microcanonical probability measures` (`main.tex:796`): `microMeasureRaw_map_perm`,
  `microProb_map_perm`.
- `sec:Relative entropy and local observables` (`main.tex:882-885`): `integral_coord_microProb`,
  `integral_abs_coord_microProb`, `integral_sum_coord_microProb`,
  `integral_sum_abs_coord_microProb`.
- `sec:Infinite volume entropies and states` (`main.tex:1273-1278`):
  `halfConstrainedPartitionFn`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2310_02899

/-! ### Label Permutation Invariance and Coordinate Expectations -/

section PermAndExpectations

/-- Permutation equivariance of a single sign term `microSignTerm`. -/
theorem microSignTerm_map_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (σ : Fin n → Bool) (M N : ℝ) :
    (microSignTerm n σ M N).map (fun ϕ i ↦ ϕ (e i)) = microSignTerm n (σ ∘ e) M N := by
  have he_m : Measurable (fun (ϕ : Fin n → ℝ) i ↦ ϕ (e i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  have hmix_iff : ((∃ i, σ i = true) ∧ (∃ i, σ i = false)) ↔
      ((∃ i, (σ ∘ e) i = true) ∧ (∃ i, (σ ∘ e) i = false)) :=
    ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨⟨e.symm i, by simp [hi]⟩, ⟨e.symm j, by simp [hj]⟩⟩,
      fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨⟨e i, hi⟩, ⟨e j, hj⟩⟩⟩
  rw [microSignTerm_def, microSignTerm_def]
  by_cases hmix : (∃ i, σ i = true) ∧ (∃ i, σ i = false)
  · have hmix' : (∃ i, (σ ∘ e) i = true) ∧ (∃ i, (σ ∘ e) i = false) := hmix_iff.mp hmix
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmix hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hmix' hn)]
    let ePos : posSignIdx σ ≃ posSignIdx (σ ∘ e) :=
      { toFun := fun i ↦ ⟨e.symm i.1, by simp [i.2]⟩
        invFun := fun j ↦ ⟨e j.1, j.2⟩
        left_inv := fun i ↦ Subtype.ext (e.apply_symm_apply i.1)
        right_inv := fun j ↦ Subtype.ext (e.symm_apply_apply j.1) }
    let eNeg : negSignIdx σ ≃ negSignIdx (σ ∘ e) :=
      { toFun := fun i ↦ ⟨e.symm i.1, by simp [i.2]⟩
        invFun := fun j ↦ ⟨e j.1, j.2⟩
        left_inv := fun i ↦ Subtype.ext (e.apply_symm_apply i.1)
        right_inv := fun j ↦ Subtype.ext (e.symm_apply_apply j.1) }
    have hPos_m : Measurable (fun (x : posSignIdx σ → ℝ) j ↦ x (ePos.symm j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
    have hNeg_m : Measurable (fun (y : negSignIdx σ → ℝ) j ↦ y (eNeg.symm j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
    rw [Measure.map_map he_m (measurable_combineSign σ),
      ← simplexMeasure_map_equiv ePos ((N + M) / 2), ← simplexMeasure_map_equiv eNeg ((N - M) / 2),
      Measure.map_prod_map _ _ hPos_m hNeg_m,
      Measure.map_map (measurable_combineSign (σ ∘ e)) (hPos_m.prodMap hNeg_m)]
    congr 1; funext ⟨x, y⟩ i
    simp only [Function.comp_apply, Prod.map_apply, combineSign_apply]
    by_cases hi : σ (e i) = true <;> simp [hi, ePos, eNeg]
  · have hmix' : ¬ ((∃ i, (σ ∘ e) i = true) ∧ (∃ i, (σ ∘ e) i = false)) :=
      fun h ↦ hmix (hmix_iff.mpr h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmix),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hmix'), Measure.map_zero]

/-- Label permutation invariance of `microMeasureRaw n M N` (`main.tex:796`). -/
theorem microMeasureRaw_map_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (M N : ℝ) :
    (microMeasureRaw n M N).map (fun ϕ i ↦ ϕ (e i)) = microMeasureRaw n M N := by
  have he_m : Measurable (fun (ϕ : Fin n → ℝ) i ↦ ϕ (e i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  rw [microMeasureRaw_def]
  split_ifs with hA hpos hn1 hneg hn2
  · rw [Measure.map_smul (hf := he_m.aemeasurable)]
    congr 1
    have hsum_map : ∀ s : Finset (Fin n → Bool),
        (∑ σ ∈ s, microSignTerm n σ M N).map (fun ϕ i ↦ ϕ (e i)) =
          ∑ σ ∈ s, (microSignTerm n σ M N).map (fun ϕ i ↦ ϕ (e i)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ he_m, ih]
    rw [hsum_map Finset.univ]
    simp_rw [microSignTerm_map_perm e]
    exact Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool)).symm
      (fun σ : Fin n → Bool ↦ microSignTerm n σ M N)
  · exact simplexMeasure_map_perm e.symm N
  · simp
  · have hneg_m : Measurable (fun (x : Fin n → ℝ) i ↦ -x i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
    have hperm := simplexMeasure_map_perm e.symm N
    simp only [Equiv.symm_symm] at hperm
    rw [Measure.map_map he_m hneg_m,
      show (fun (ϕ : Fin n → ℝ) i ↦ ϕ (e i)) ∘ (fun (x : Fin n → ℝ) i ↦ -x i) =
        (fun (x : Fin n → ℝ) i ↦ -x i) ∘ (fun (x : Fin n → ℝ) i ↦ x (e i)) from rfl,
      ← Measure.map_map hneg_m he_m, hperm]
  · simp
  · simp

/-- Label permutation invariance of `microProb n m ρ` (`main.tex:796`). -/
theorem microProb_map_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (m ρ : ℝ) :
    (microProb n m ρ).map (fun ϕ i ↦ ϕ (e i)) = microProb n m ρ := by
  have he_m : Measurable (fun (ϕ : Fin n → ℝ) i ↦ ϕ (e i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  rw [microProb_def]
  split_ifs
  · rw [Measure.map_smul (hf := he_m.aemeasurable), microMeasureRaw_map_perm]
  · simp

/-- Integrability of a single spin coordinate `ϕ ↦ ϕ i` under `microProb n m ρ`. -/
theorem integrable_coord_microProb {n : ℕ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| ≤ ρ)
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) (i : Fin n) :
    Integrable (fun ϕ : Fin n → ℝ ↦ ϕ i) (microProb n m ρ) := by
  have : IsProbabilityMeasure (microProb n m ρ) := isProbabilityMeasure_microProb hρ hm hn
  refine Integrable.of_bound (continuous_apply i).aestronglyMeasurable (ρ * n) ?_
  filter_upwards [ae_microProb_macrostates hρ hm hn] with ϕ hϕ
  rw [Real.norm_eq_abs, ← hϕ.2, particleNumber_def]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (ϕ j)) (Finset.mem_univ i)

/-- Integrability of `ϕ ↦ |ϕ i|` under `microProb n m ρ`. -/
theorem integrable_abs_coord_microProb {n : ℕ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| ≤ ρ)
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) (i : Fin n) :
    Integrable (fun ϕ : Fin n → ℝ ↦ |ϕ i|) (microProb n m ρ) :=
  (integrable_coord_microProb hρ hm hn i).abs

/-- Expectation of total magnetization `M_n` under `microProb n m ρ`. -/
theorem integral_magnetization_microProb {n : ℕ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| ≤ ρ)
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) :
    ∫ ϕ, magnetization n ϕ ∂(microProb n m ρ) = m * n := by
  have : IsProbabilityMeasure (microProb n m ρ) := isProbabilityMeasure_microProb hρ hm hn
  rw [integral_congr_ae ((ae_microProb_macrostates hρ hm hn).mono fun _ h ↦ h.1),
    integral_const, probReal_univ, one_smul]

/-- Expectation of total particle number `N_n` under `microProb n m ρ`. -/
theorem integral_particleNumber_microProb {n : ℕ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| ≤ ρ)
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) :
    ∫ ϕ, particleNumber n ϕ ∂(microProb n m ρ) = ρ * n := by
  have : IsProbabilityMeasure (microProb n m ρ) := isProbabilityMeasure_microProb hρ hm hn
  rw [integral_congr_ae ((ae_microProb_macrostates hρ hm hn).mono fun _ h ↦ h.2),
    integral_const, probReal_univ, one_smul]

/-- Single-coordinate magnetization expectation `∫ ϕ, ϕ i ∂(microProb n m ρ) = m`
(`main.tex:884`). -/
theorem integral_coord_microProb {n : ℕ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| ≤ ρ)
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) (i : Fin n) :
    ∫ ϕ, ϕ i ∂(microProb n m ρ) = m := by
  have hsame : ∀ j : Fin n, ∫ ϕ, ϕ j ∂(microProb n m ρ) = ∫ ϕ, ϕ i ∂(microProb n m ρ) := fun j ↦ by
    have hsw : Measurable (fun (ϕ : Fin n → ℝ) k ↦ ϕ (Equiv.swap i j k)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
    conv_rhs => rw [← microProb_map_perm (Equiv.swap i j) m ρ]
    rw [integral_map hsw.aemeasurable (continuous_apply i).aestronglyMeasurable]
    simp
  have hsum : (n : ℝ) * ∫ ϕ, ϕ i ∂(microProb n m ρ) = m * n := by
    calc (n : ℝ) * ∫ ϕ, ϕ i ∂(microProb n m ρ)
        = ∑ _ : Fin n, ∫ ϕ, ϕ i ∂(microProb n m ρ) := by simp
      _ = ∑ j : Fin n, ∫ ϕ, ϕ j ∂(microProb n m ρ) := Finset.sum_congr rfl fun j _ ↦ (hsame j).symm
      _ = ∫ ϕ, ∑ j : Fin n, ϕ j ∂(microProb n m ρ) :=
          (integral_finsetSum Finset.univ fun j _ ↦ integrable_coord_microProb hρ hm hn j).symm
      _ = ∫ ϕ, magnetization n ϕ ∂(microProb n m ρ) := by simp_rw [← magnetization_def]
      _ = m * n := integral_magnetization_microProb hρ hm hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.2; omega)
  exact mul_left_cancel₀ hn_ne (hsum.trans (mul_comm m n))

/-- Single-coordinate particle-number expectation `∫ ϕ, |ϕ i| ∂(microProb n m ρ) = ρ`
(`main.tex:884`). -/
theorem integral_abs_coord_microProb {n : ℕ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| ≤ ρ)
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) (i : Fin n) :
    ∫ ϕ, |ϕ i| ∂(microProb n m ρ) = ρ := by
  have hsame : ∀ j : Fin n, ∫ ϕ, |ϕ j| ∂(microProb n m ρ) = ∫ ϕ, |ϕ i| ∂(microProb n m ρ) :=
    fun j ↦ by
      have hsw : Measurable (fun (ϕ : Fin n → ℝ) k ↦ ϕ (Equiv.swap i j k)) :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
      conv_rhs => rw [← microProb_map_perm (Equiv.swap i j) m ρ]
      rw [integral_map hsw.aemeasurable
        (f := fun ϕ : Fin n → ℝ ↦ |ϕ i|)
        (continuous_abs.comp (continuous_apply i)).aestronglyMeasurable]
      simp
  have hsum : (n : ℝ) * ∫ ϕ, |ϕ i| ∂(microProb n m ρ) = ρ * n := by
    calc (n : ℝ) * ∫ ϕ, |ϕ i| ∂(microProb n m ρ)
        = ∑ _ : Fin n, ∫ ϕ, |ϕ i| ∂(microProb n m ρ) := by simp
      _ = ∑ j : Fin n, ∫ ϕ, |ϕ j| ∂(microProb n m ρ) :=
          Finset.sum_congr rfl fun j _ ↦ (hsame j).symm
      _ = ∫ ϕ, ∑ j : Fin n, |ϕ j| ∂(microProb n m ρ) :=
          (integral_finsetSum Finset.univ fun j _ ↦ integrable_abs_coord_microProb hρ hm hn j).symm
      _ = ∫ ϕ, particleNumber n ϕ ∂(microProb n m ρ) := by simp_rw [← particleNumber_def]
      _ = ρ * n := integral_particleNumber_microProb hρ hm hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.2; omega)
  exact mul_left_cancel₀ hn_ne (hsum.trans (mul_comm ρ n))

/-- Expectation of subset magnetization `∑ i ∈ I, ϕ i` under `microProb n m ρ`. -/
theorem integral_sum_coord_microProb {n : ℕ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| ≤ ρ)
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) (I : Finset (Fin n)) :
    ∫ ϕ, (∑ i ∈ I, ϕ i) ∂(microProb n m ρ) = (I.card : ℝ) * m := by
  rw [integral_finsetSum I fun i _ ↦ integrable_coord_microProb hρ hm hn i]
  simp [integral_coord_microProb hρ hm hn]

/-- Expectation of subset particle number `∑ i ∈ I, |ϕ i|` under `microProb n m ρ`. -/
theorem integral_sum_abs_coord_microProb {n : ℕ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| ≤ ρ)
    (hn : 2 ≤ n ∨ (1 ≤ n ∧ |m| = ρ)) (I : Finset (Fin n)) :
    ∫ ϕ, (∑ i ∈ I, |ϕ i|) ∂(microProb n m ρ) = (I.card : ℝ) * ρ := by
  rw [integral_finsetSum I fun i _ ↦ integrable_abs_coord_microProb hρ hm hn i]
  simp [integral_abs_coord_microProb hρ hm hn]

end PermAndExpectations

/-! ### Kernel Measurability and Finite-Volume Gibbs Mixture -/

section GibbsMixture

/-- Measurability of `r ↦ simplexMeasure I r` as a measure-valued kernel. -/
theorem measurable_simplexMeasure (I : Type*) [Fintype I] :
    Measurable (fun r : ℝ ↦ simplexMeasure I r) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun r : ℝ ↦ simplexMeasure I r s) =
      fun r : ℝ ↦ if 0 < r then ENNReal.ofReal (r ^ (Fintype.card I - 1)) *
        ∫⁻ x, s.indicator 1 (r • x) ∂(simplexMeasure I 1) else 0 := by
    funext r
    by_cases hr : 0 < r
    · have hsc := simplexMeasure_scale I hr 1; rw [mul_one] at hsc
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h), hsc, smul_apply, smul_eq_mul,
        Measure.map_apply (measurable_const_smul r) hs,
        ← lintegral_indicator_one (hs.preimage (measurable_const_smul r))]
      rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
        simplexMeasure_eq_zero_of_nonpos I (not_lt.mp hr)]
      simp
  rw [heq]
  have h1 : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (Fintype.card I - 1)) *
      ∫⁻ x, s.indicator 1 (r • x) ∂(simplexMeasure I 1)) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((measurable_one.indicator hs).comp continuous_smul.measurable).lintegral_prod_right'
  exact h1.ite measurableSet_Ioi measurable_const

/-- Measurability of `(M, N) ↦ microSignTerm n σ M N` as a measure-valued kernel. -/
theorem measurable_microSignTerm (n : ℕ) (σ : Fin n → Bool) :
    Measurable (fun p : ℝ × ℝ ↦ microSignTerm n σ p.1 p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  by_cases hmix : (∃ i, σ i = true) ∧ (∃ i, σ i = false)
  · let r₁ : ℝ × ℝ → ℝ := fun p ↦ (p.2 + p.1) / 2
    let r₂ : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) / 2
    have hr₁_m : Measurable r₁ := (measurable_snd.add measurable_fst).div_const 2
    have hr₂_m : Measurable r₂ := (measurable_snd.sub measurable_fst).div_const 2
    let μ₁ := simplexMeasure (posSignIdx σ) 1
    let μ₂ := simplexMeasure (negSignIdx σ) 1
    have heq : (fun p : ℝ × ℝ ↦ microSignTerm n σ p.1 p.2 s) = fun p ↦
        if 0 < r₁ p ∧ 0 < r₂ p then
          ENNReal.ofReal (r₁ p ^ (Fintype.card (posSignIdx σ) - 1)) *
            ENNReal.ofReal (r₂ p ^ (Fintype.card (negSignIdx σ) - 1)) *
            ∫⁻ q, s.indicator 1 (combineSign σ (r₁ p • q.1, r₂ p • q.2)) ∂(μ₁.prod μ₂)
        else 0 := by
      funext p; rw [microSignTerm_def, ite_eq_left_iff.mpr (fun h ↦ absurd hmix h)]
      by_cases hp : 0 < r₁ p ∧ 0 < r₂ p
      · have h1 := simplexMeasure_scale (posSignIdx σ) hp.1 1; rw [mul_one] at h1
        have h2 := simplexMeasure_scale (negSignIdx σ) hp.2 1; rw [mul_one] at h2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
          Measure.map_apply (measurable_combineSign σ) hs]
        change ((simplexMeasure (posSignIdx σ) (r₁ p)).prod
            (simplexMeasure (negSignIdx σ) (r₂ p))) (combineSign σ ⁻¹' s) = _
        rw [h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, smul_apply,
          smul_eq_mul, Measure.map_prod_map μ₁ μ₂ (measurable_const_smul (r₁ p))
            (measurable_const_smul (r₂ p)),
          Measure.map_apply ((measurable_const_smul (r₁ p)).prodMap (measurable_const_smul (r₂ p)))
            (hs.preimage (measurable_combineSign σ)),
          ← lintegral_indicator_one (((hs.preimage (measurable_combineSign σ)).preimage
            ((measurable_const_smul (r₁ p)).prodMap (measurable_const_smul (r₂ p)))))]
        rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        rw [not_and_or, not_lt, not_lt] at hp
        rcases hp with h1 | h2
        · change ((simplexMeasure (posSignIdx σ) (r₁ p)).prod
            (simplexMeasure (negSignIdx σ) (r₂ p))).map _ s = 0
          rw [simplexMeasure_eq_zero_of_nonpos _ h1, Measure.zero_prod, Measure.map_zero]; simp
        · change ((simplexMeasure (posSignIdx σ) (r₁ p)).prod
            (simplexMeasure (negSignIdx σ) (r₂ p))).map _ s = 0
          rw [simplexMeasure_eq_zero_of_nonpos _ h2, Measure.prod_zero, Measure.map_zero]; simp
    rw [heq]
    have hsm : Measurable (fun pq : (ℝ × ℝ) × ((posSignIdx σ → ℝ) × (negSignIdx σ → ℝ)) ↦
        (r₁ pq.1 • pq.2.1, r₂ pq.1 • pq.2.2)) :=
      (continuous_smul.measurable.comp ((hr₁_m.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).prodMk
        (continuous_smul.measurable.comp ((hr₂_m.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)))
    have h1 : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (r₁ p ^ (Fintype.card (posSignIdx σ) - 1)) *
          ENNReal.ofReal (r₂ p ^ (Fintype.card (negSignIdx σ) - 1)) *
          ∫⁻ q, s.indicator 1 (combineSign σ (r₁ p • q.1, r₂ p • q.2)) ∂(μ₁.prod μ₂)) :=
      ((ENNReal.measurable_ofReal.comp (hr₁_m.pow_const _)).mul
        (ENNReal.measurable_ofReal.comp (hr₂_m.pow_const _))).mul
        (((measurable_one.indicator hs).comp
          ((measurable_combineSign σ).comp hsm)).lintegral_prod_right')
    exact h1.ite ((measurableSet_Ioi.preimage hr₁_m).inter (measurableSet_Ioi.preimage hr₂_m))
      measurable_const
  · have hzero : (fun p : ℝ × ℝ ↦ microSignTerm n σ p.1 p.2 s) = fun _ ↦ 0 := by
      funext p; simp [microSignTerm_def, hmix]
    rw [hzero]; exact measurable_const

/-- Measurability of `(M, N) ↦ microMeasureRaw n M N` as a measure-valued kernel. -/
theorem measurable_microMeasureRaw (n : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ microMeasureRaw n p.1 p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hneg_m : Measurable (fun (x : Fin n → ℝ) i ↦ -x i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  have hA : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ |p.1| < p.2} := by
    rw [← domainA_def]; exact isOpen_domainA.measurableSet
  have hpos : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.1 = p.2} :=
    (measurableSet_Ioi.preimage measurable_snd).inter
      (measurableSet_eq_fun measurable_fst measurable_snd)
  have hneg : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.1 = -p.2} :=
    (measurableSet_Ioi.preimage measurable_snd).inter
      (measurableSet_eq_fun measurable_fst measurable_snd.neg)
  have heq : (fun p : ℝ × ℝ ↦ microMeasureRaw n p.1 p.2 s) = fun p ↦
      if 0 < p.2 ∧ |p.1| < p.2 then
        (1 / 2 : ℝ≥0∞) * ∑ σ : Fin n → Bool, microSignTerm n σ p.1 p.2 s
      else if 0 < p.2 ∧ p.1 = p.2 then
        if 0 < n then simplexMeasure (Fin n) p.2 s else 0
      else if 0 < p.2 ∧ p.1 = -p.2 then
        if 0 < n then (simplexMeasure (Fin n) p.2).map (fun x i ↦ -x i) s else 0
      else 0 := by
    funext p; rw [microMeasureRaw_def]; split_ifs
    · rw [smul_apply, smul_eq_mul]
      have hsum : ∀ t : Finset (Fin n → Bool),
          (∑ σ ∈ t, microSignTerm n σ p.1 p.2) s =
            ∑ σ ∈ t, microSignTerm n σ p.1 p.2 s := fun t ↦ by
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
      rw [hsum Finset.univ]
    · rfl
    · simp
    · rfl
    · simp
    · simp
  rw [heq]
  refine (measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦
    (Measure.measurable_coe hs).comp (measurable_microSignTerm n σ))).ite hA ?_
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceIte]
    exact ((Measure.measurable_coe hs).comp
      ((measurable_simplexMeasure (Fin n)).comp measurable_snd)).ite hpos
      (((Measure.measurable_coe hs).comp ((Measure.measurable_map _ hneg_m).comp
        ((measurable_simplexMeasure (Fin n)).comp measurable_snd))).ite hneg measurable_const)
  · simp only [hn, ↓reduceIte]
    exact measurable_const.ite hpos (measurable_const.ite hneg measurable_const)

/-- Measurability of `(M, N) ↦ microPartitionFn n M N`. -/
theorem measurable_microPartitionFn (n : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ microPartitionFn n p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ microPartitionFn n p.1 p.2) =
      fun p ↦ (microMeasureRaw n p.1 p.2 Set.univ).toReal from
    funext fun _ ↦ microPartitionFn_def _ _ _]
  exact ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_microMeasureRaw n))

/-- Measurability of `(m, ρ) ↦ microProb n m ρ` as a measure-valued kernel. -/
theorem measurable_microProb (n : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ microProb n p.1 p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let scale : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 * n, p.2 * n)
  have hscale : Measurable scale :=
    (measurable_fst.mul_const (n : ℝ)).prodMk (measurable_snd.mul_const (n : ℝ))
  have hf1 : Measurable (fun p : ℝ × ℝ ↦ |p.1|) := continuous_abs.measurable.comp measurable_fst
  have hf2 : Measurable (fun p : ℝ × ℝ ↦ p.2) := measurable_snd
  have hcond : MeasurableSet
      {p : ℝ × ℝ | 0 < p.2 ∧ |p.1| ≤ p.2 ∧ (2 ≤ n ∨ (1 ≤ n ∧ |p.1| = p.2))} := by
    have h3 : MeasurableSet {p : ℝ × ℝ | 2 ≤ n ∨ (1 ≤ n ∧ |p.1| = p.2)} := by
      by_cases h2 : 2 ≤ n
      · simp [h2]
      · by_cases h1 : 1 ≤ n
        · simp only [h2, h1, true_and, false_or]; exact measurableSet_eq_fun hf1 hf2
        · simp [h2, h1]
    exact ((measurableSet_Ioi (a := (0 : ℝ))).preimage hf2).inter
      ((measurableSet_le hf1 hf2).inter h3)
  have heq : (fun p : ℝ × ℝ ↦ microProb n p.1 p.2 s) = fun p ↦
      if 0 < p.2 ∧ |p.1| ≤ p.2 ∧ (2 ≤ n ∨ (1 ≤ n ∧ |p.1| = p.2)) then
        (microMeasureRaw n (scale p).1 (scale p).2 Set.univ)⁻¹ *
          microMeasureRaw n (scale p).1 (scale p).2 s
      else 0 := by
    funext p; rw [microProb_def]; split_ifs <;> simp [scale]
  rw [heq]
  exact (((Measure.measurable_coe MeasurableSet.univ).comp
      ((measurable_microMeasureRaw n).comp hscale)).inv.mul
    ((Measure.measurable_coe hs).comp ((measurable_microMeasureRaw n).comp hscale))).ite
    hcond measurable_const

/-- Measurability of `m ↦ microProb n m ρ` for fixed `ρ`. -/
theorem measurable_microProb_left (n : ℕ) (ρ : ℝ) :
    Measurable (fun m : ℝ ↦ microProb n m ρ) :=
  (measurable_microProb n).comp (measurable_id.prodMk measurable_const)

private lemma isFiniteMeasure_microProb (n : ℕ) (m ρ : ℝ) :
    IsFiniteMeasure (microProb n m ρ) := by
  rw [microProb_def]; split_ifs with h
  · have hprob := isProbabilityMeasure_microProb h.1 h.2.1 h.2.2
    rw [microProb_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)] at hprob
    exact inferInstance
  · infer_instance

/-- Measurability of `(m, ρ) ↦ ∫ ϕ, f ϕ ∂(microProb n m ρ)` for bounded measurable `f`. -/
theorem measurable_integral_microProb (n : ℕ) {f : (Fin n → ℝ) → ℝ} (hf_m : Measurable f)
    (hf_b : ∃ M : ℝ, ∀ ϕ, |f ϕ| ≤ M) :
    Measurable (fun p : ℝ × ℝ ↦ ∫ ϕ, f ϕ ∂(microProb n p.1 p.2)) := by
  rcases hf_b with ⟨M, hM⟩
  have heq : (fun p : ℝ × ℝ ↦ ∫ ϕ, f ϕ ∂(microProb n p.1 p.2)) = fun p ↦
      (∫⁻ ϕ, ENNReal.ofReal (f ϕ) ∂(microProb n p.1 p.2)).toReal -
        (∫⁻ ϕ, ENNReal.ofReal (-f ϕ) ∂(microProb n p.1 p.2)).toReal := by
    funext p
    have := isFiniteMeasure_microProb n p.1 p.2
    have hint : Integrable f (microProb n p.1 p.2) :=
      Integrable.of_bound hf_m.aestronglyMeasurable (max M 0)
        (Eventually.of_forall fun ϕ ↦ by
          rw [Real.norm_eq_abs]; exact (hM ϕ).trans (le_max_left M 0))
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
  rw [heq]
  exact (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral
    (ENNReal.measurable_ofReal.comp hf_m)).comp (measurable_microProb n))).sub
    (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp hf_m.neg)).comp (measurable_microProb n)))

/-- Measurability of `m ↦ ∫ ϕ, f ϕ ∂(microProb n m ρ)` for bounded measurable `f`. -/
theorem measurable_integral_microProb_left (n : ℕ) (ρ : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf_m : Measurable f) (hf_b : ∃ M : ℝ, ∀ ϕ, |f ϕ| ≤ M) :
    Measurable (fun m : ℝ ↦ ∫ ϕ, f ϕ ∂(microProb n m ρ)) :=
  (measurable_integral_microProb n hf_m hf_b).comp (measurable_id.prodMk measurable_const)

private lemma continuous_microPartitionPoly (n : ℕ) (ρ : ℝ) :
    Continuous (fun m : ℝ ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1),
      (Nat.choose n k : ℝ) *
        (((ρ * n + m * n) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        (((ρ * n - m * n) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ))) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
    (continuous_const.mul
      ((((continuous_const.add (continuous_id.mul continuous_const)).div_const 2).pow _).div_const
        _)).mul
      ((((continuous_const.sub (continuous_id.mul continuous_const)).div_const 2).pow _).div_const
        _))

/-- Continuity of `m ↦ microPartitionFn n (m * n) (ρ * n)` on `Ioo (-ρ) ρ` for `2 ≤ n` and
`0 < ρ`. -/
theorem continuousOn_microPartitionFn_Ioo {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (fun m : ℝ ↦ microPartitionFn n (m * n) (ρ * n)) (Ioo (-ρ) ρ) :=
  (continuous_microPartitionPoly n ρ).continuousOn.congr fun _ hm ↦
    microPartitionFn_eq_sum_of_mem_domainA hn (mem_domainA_iff.mpr ⟨hρ, abs_lt.mpr hm⟩)

/-- Integrability of the finite-volume Gibbs mixture density on `Icc (-ρ) ρ`. -/
theorem integrableOn_gibbsDensity {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-ρ) ρ)) :
    IntegrableOn (fun m : ℝ ↦ (n : ℝ) * Real.exp ((n : ℝ) * g m) *
        microPartitionFn n (m * n) (ρ * n)) (Icc (-ρ) ρ) volume := by
  by_cases hn2 : 2 ≤ n
  · have hIntP : IntegrableOn (fun m : ℝ ↦ (n : ℝ) * Real.exp ((n : ℝ) * g m) *
        ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n k : ℝ) *
            (((ρ * n + m * n) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            (((ρ * n - m * n) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ))))
        (Icc (-ρ) ρ) volume :=
      ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hg))).mul (continuous_microPartitionPoly n ρ).continuousOn
      ).integrableOn_Icc
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine (hIntP.mono_set Ioo_subset_Icc_self).congr_fun (fun m hm ↦ ?_) measurableSet_Ioo
    rw [microPartitionFn_eq_sum_of_mem_domainA hn2 (mem_domainA_iff.mpr ⟨hρ, abs_lt.mpr hm⟩)]
  · rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioo (-ρ) ρ) volume).congr_fun
      (fun m hm ↦ ?_) measurableSet_Ioo
    have hzero : microPartitionFn n (m * n) (ρ * n) = 0 := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · simp [microPartitionFn_def, microMeasureRaw_def]
      · have hA : (m * (1 : ℕ), ρ * (1 : ℕ)) ∈ domainA := by
          simpa using mem_domainA_iff.mpr ⟨hρ, abs_lt.mpr hm⟩
        rw [microPartitionFn_def, microMeasureRaw_of_mem_domainA hA]
        have htriv : ∀ σ : Fin 1 → Bool, microSignTerm 1 σ m ρ = 0 := fun σ ↦ by
          rw [microSignTerm_def, ite_eq_right_iff]; rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          have : i = j := Subsingleton.elim i j; subst this; simp_all
        simp [htriv]
    simp [hzero]

/-- Unnormalized finite-volume Gibbs mixture measure on `ℝ` supported on `[-1, 1]`
(`main.tex:286, 290`). -/
noncomputable def gibbsMixtureMeasureRaw (n : ℕ) (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
    (fun m ↦ ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n)) +
  ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * g 1) * microPartitionFn n n n) •
    Measure.dirac (1 : ℝ) +
  ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * g (-1)) * microPartitionFn n (-n) n) •
    Measure.dirac (-1 : ℝ)

theorem gibbsMixtureMeasureRaw_def (n : ℕ) (g : ℝ → ℝ) :
    gibbsMixtureMeasureRaw n g =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
        (fun m ↦ ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * g m) *
          microPartitionFn n (m * n) n)) +
      ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * g 1) * microPartitionFn n n n) •
        Measure.dirac (1 : ℝ) +
      ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * g (-1)) * microPartitionFn n (-n) n) •
        Measure.dirac (-1 : ℝ) := by rfl

/-- `gibbsMixtureMeasureRaw n g` is supported on `[-1, 1]`. -/
theorem gibbsMixtureMeasureRaw_compl_Icc_eq_zero (n : ℕ) (g : ℝ → ℝ) :
    gibbsMixtureMeasureRaw n g (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [gibbsMixtureMeasureRaw_def, add_apply, add_apply,
    withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Icc.compl,
    Measure.dirac_apply' _ measurableSet_Icc.compl]
  have h1 : (1 : ℝ) ∉ (Icc (-1 : ℝ) 1)ᶜ := by simp
  have h2 : (-1 : ℝ) ∉ (Icc (-1 : ℝ) 1)ᶜ := by simp
  simp [h1, h2]

/-- Finiteness of `gibbsMixtureMeasureRaw n g` when `g` is continuous on `[-1, 1]`. -/
theorem isFiniteMeasure_gibbsMixtureMeasureRaw (n : ℕ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IsFiniteMeasure (gibbsMixtureMeasureRaw n g) := by
  refine ⟨?_⟩
  have hint := integrableOn_gibbsDensity (n := n) (ρ := 1) zero_lt_one hg
  simp only [one_mul] at hint
  rw [gibbsMixtureMeasureRaw_def, add_apply, add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun m ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (Real.exp_pos _).le) (microPartitionFn_nonneg n (m * n) n)),
    smul_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩

/-- Finite-volume Gibbs partition function `Q_n(g)` (`main.tex:290`). -/
noncomputable def gibbsPartitionFn (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  (gibbsMixtureMeasureRaw n g Set.univ).toReal

theorem gibbsPartitionFn_def (n : ℕ) (g : ℝ → ℝ) :
    gibbsPartitionFn n g = (gibbsMixtureMeasureRaw n g Set.univ).toReal := by rfl

theorem gibbsPartitionFn_nonneg (n : ℕ) (g : ℝ → ℝ) : 0 ≤ gibbsPartitionFn n g :=
  ENNReal.toReal_nonneg

/-- Explicit formula for `gibbsPartitionFn n g` matching `main.tex:290`. -/
theorem gibbsPartitionFn_eq (n : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    gibbsPartitionFn n g =
      (∫ m in Icc (-1 : ℝ) 1, (n : ℝ) * Real.exp ((n : ℝ) * g m) *
          microPartitionFn n (m * n) n) +
        (n : ℝ) * Real.exp ((n : ℝ) * g 1) * microPartitionFn n n n +
        (n : ℝ) * Real.exp ((n : ℝ) * g (-1)) * microPartitionFn n (-n) n := by
  have hint := integrableOn_gibbsDensity (n := n) (ρ := 1) zero_lt_one hg
  simp only [one_mul] at hint
  have hnn : ∀ m : ℝ, 0 ≤ (n : ℝ) * Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n :=
    fun m ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)
      (microPartitionFn_nonneg n (m * n) n)
  rw [gibbsPartitionFn_def, gibbsMixtureMeasureRaw_def, add_apply, add_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
    smul_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun m _ ↦ hnn m),
    ENNReal.toReal_ofReal (by simpa using hnn 1), ENNReal.toReal_ofReal (by simpa using hnn (-1))]

/-- Strict positivity of `gibbsPartitionFn n g` for `1 ≤ n` and `ContinuousOn g (Icc (-1) 1)`. -/
theorem gibbsPartitionFn_pos {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    0 < gibbsPartitionFn n g := by
  rw [gibbsPartitionFn_eq n hg]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hI : 0 ≤ ∫ m in Icc (-1 : ℝ) 1,
      (n : ℝ) * Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n :=
    setIntegral_nonneg measurableSet_Icc fun m _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)
        (microPartitionFn_nonneg n (m * n) n)
  have hZ1 : 0 < microPartitionFn n n n := by
    have hb := microPartitionFn_boundary hn zero_lt_one (m := 1) (by simp)
    simp only [one_mul] at hb; rw [hb]
    exact div_pos (pow_pos hn_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have h1 : 0 < (n : ℝ) * Real.exp ((n : ℝ) * g 1) * microPartitionFn n n n :=
    mul_pos (mul_pos hn_pos (Real.exp_pos _)) hZ1
  have h2 : 0 ≤ (n : ℝ) * Real.exp ((n : ℝ) * g (-1)) * microPartitionFn n (-n) n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)
      (microPartitionFn_nonneg n (-n) n)
  linarith

/-- Finite-volume Gibbs mixture probability measure `κ_n^g` on `ℝ` (`main.tex:286`). -/
noncomputable def gibbsMixtureProb (n : ℕ) (g : ℝ → ℝ) : Measure ℝ :=
  (gibbsMixtureMeasureRaw n g Set.univ)⁻¹ • gibbsMixtureMeasureRaw n g

theorem gibbsMixtureProb_def (n : ℕ) (g : ℝ → ℝ) :
    gibbsMixtureProb n g = (gibbsMixtureMeasureRaw n g Set.univ)⁻¹ • gibbsMixtureMeasureRaw n g :=
  by rfl

/-- `gibbsMixtureProb n g` is supported on `[-1, 1]`. -/
theorem gibbsMixtureProb_compl_Icc_eq_zero (n : ℕ) (g : ℝ → ℝ) :
    gibbsMixtureProb n g (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [gibbsMixtureProb_def, smul_apply, gibbsMixtureMeasureRaw_compl_Icc_eq_zero, smul_zero]

/-- `gibbsMixtureProb n g` is a probability measure for `1 ≤ n` and continuous `g` on `[-1, 1]`. -/
theorem isProbabilityMeasure_gibbsMixtureProb {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IsProbabilityMeasure (gibbsMixtureProb n g) := by
  have := isFiniteMeasure_gibbsMixtureMeasureRaw n hg
  have hpos := gibbsPartitionFn_pos hn hg
  have hne0 : gibbsMixtureMeasureRaw n g Set.univ ≠ 0 := fun h0 ↦ by
    rw [gibbsPartitionFn_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨?_⟩
  rw [gibbsMixtureProb_def, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _)]

/-- Explicit integral formula for `gibbsMixtureProb n g` against any bounded measurable `f`
(`main.tex:286`). -/
theorem integral_gibbsMixtureProb {n : ℕ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_b : ∃ M : ℝ, ∀ m, |f m| ≤ M) :
    ∫ m, f m ∂(gibbsMixtureProb n g) = (gibbsPartitionFn n g)⁻¹ *
      ((∫ m in Icc (-1 : ℝ) 1, (n : ℝ) * Real.exp ((n : ℝ) * g m) *
          microPartitionFn n (m * n) n * f m) +
        (n : ℝ) * Real.exp ((n : ℝ) * g 1) * microPartitionFn n n n * f 1 +
        (n : ℝ) * Real.exp ((n : ℝ) * g (-1)) * microPartitionFn n (-n) n * f (-1)) := by
  rcases hf_b with ⟨M, hM⟩
  have := isFiniteMeasure_gibbsMixtureMeasureRaw n hg
  let d : ℝ → ℝ := fun m ↦ (n : ℝ) * Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n
  have hd_nn : ∀ m, 0 ≤ d m := fun m ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)
      (microPartitionFn_nonneg n (m * n) n)
  have hd_int : IntegrableOn d (Icc (-1 : ℝ) 1) volume := by
    simpa [d] using integrableOn_gibbsDensity (n := n) (ρ := 1) zero_lt_one hg
  have hμ₁_fin : IsFiniteMeasure
      ((volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun m ↦ ENNReal.ofReal (d m))) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hd_int (Eventually.of_forall hd_nn)]
      exact ENNReal.ofReal_lt_top⟩
  have hμ₂_fin : IsFiniteMeasure
      (ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * g 1) * microPartitionFn n n n) •
        Measure.dirac (1 : ℝ)) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hμ₃_fin : IsFiniteMeasure
      (ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * g (-1)) * microPartitionFn n (-n) n) •
        Measure.dirac (-1 : ℝ)) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hf_int : ∀ μ : Measure ℝ, [IsFiniteMeasure μ] → Integrable f μ := fun μ _ ↦
    Integrable.of_bound hf_m.aestronglyMeasurable (max M 0)
      (Eventually.of_forall fun m ↦ by rw [Real.norm_eq_abs]; exact (hM m).trans (le_max_left M 0))
  have h1 : ∫ m, f m ∂((volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun m ↦ ENNReal.ofReal (d m))) = ∫ m in Icc (-1 : ℝ) 1, d m * f m := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (f := fun m ↦ ENNReal.ofReal (d m))
      (ENNReal.measurable_ofReal.comp_aemeasurable hd_int.aestronglyMeasurable.aemeasurable)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Icc fun m _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hd_nn m), smul_eq_mul]
  rw [gibbsMixtureProb_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← gibbsPartitionFn_def]
  congr 1
  rw [gibbsMixtureMeasureRaw_def,
    integral_add_measure (Integrable.add_measure (hf_int _) (hf_int _)) (hf_int _),
    integral_add_measure (hf_int _) (hf_int _), h1,
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hf_m.stronglyMeasurable,
    integral_dirac' _ _ hf_m.stronglyMeasurable, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (by simpa [d] using hd_nn 1),
    ENNReal.toReal_ofReal (by simpa [d] using hd_nn (-1))]

/-- Explicit integral formula for `gibbsMixtureProb n g` against `f : ℝ →ᵇ ℝ` (`main.tex:286`). -/
theorem integral_gibbsMixtureProb_bcf {n : ℕ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (f : ℝ →ᵇ ℝ) :
    ∫ m, f m ∂(gibbsMixtureProb n g) = (gibbsPartitionFn n g)⁻¹ *
      ((∫ m in Icc (-1 : ℝ) 1, (n : ℝ) * Real.exp ((n : ℝ) * g m) *
          microPartitionFn n (m * n) n * f m) +
        (n : ℝ) * Real.exp ((n : ℝ) * g 1) * microPartitionFn n n n * f 1 +
        (n : ℝ) * Real.exp ((n : ℝ) * g (-1)) * microPartitionFn n (-n) n * f (-1)) :=
  integral_gibbsMixtureProb hg f.continuous.measurable
    ⟨‖f‖, fun m ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm m⟩

/-- Finite-volume Gibbs probability measure `μ_n^g = ∫ m, ν_n(m, 1) dκ_n^g(m)` (`main.tex:282`). -/
noncomputable def gibbsMeasure (n : ℕ) (g : ℝ → ℝ) : Measure (Fin n → ℝ) :=
  (gibbsMixtureProb n g).bind (fun m ↦ microProb n m 1)

theorem gibbsMeasure_def (n : ℕ) (g : ℝ → ℝ) :
    gibbsMeasure n g = (gibbsMixtureProb n g).bind (fun m ↦ microProb n m 1) := by rfl

/-- `gibbsMeasure n g` is a probability measure for `2 ≤ n` and continuous `g` on `[-1, 1]`. -/
theorem isProbabilityMeasure_gibbsMeasure {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IsProbabilityMeasure (gibbsMeasure n g) := by
  have := isProbabilityMeasure_gibbsMixtureProb (by omega : 1 ≤ n) hg
  refine ⟨?_⟩
  rw [gibbsMeasure_def, Measure.bind_apply MeasurableSet.univ
    (measurable_microProb_left n 1).aemeasurable]
  have hae : ∀ᵐ m ∂(gibbsMixtureProb n g), microProb n m 1 Set.univ = 1 := by
    filter_upwards [ae_iff.mpr (gibbsMixtureProb_compl_Icc_eq_zero n g)] with m hm
    have := isProbabilityMeasure_microProb (n := n) (m := m) (ρ := 1) zero_lt_one
      (abs_le.mpr hm) (Or.inl hn)
    exact measure_univ
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]

/-- Disintegration formula for `gibbsMeasure n g` against bounded measurable `f`
(`main.tex:282`). -/
theorem integral_gibbsMeasure {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) {f : (Fin n → ℝ) → ℝ} (hf_m : Measurable f)
    (hf_b : ∃ M : ℝ, ∀ ϕ, |f ϕ| ≤ M) :
    ∫ ϕ, f ϕ ∂(gibbsMeasure n g) =
      ∫ m, (∫ ϕ, f ϕ ∂(microProb n m 1)) ∂(gibbsMixtureProb n g) := by
  rcases hf_b with ⟨M, hM⟩
  have := isProbabilityMeasure_gibbsMixtureProb (by omega : 1 ≤ n) hg
  have := isProbabilityMeasure_gibbsMeasure hn hg
  let M' : ℝ := max M 0
  have hM' : ∀ ϕ, |f ϕ| ≤ M' := fun ϕ ↦ (hM ϕ).trans (le_max_left M 0)
  have hpart : ∀ (s : ℝ), |s| = 1 →
      Integrable (fun m : ℝ ↦ (∫⁻ ϕ, ENNReal.ofReal (s * f ϕ) ∂(microProb n m 1)).toReal)
        (gibbsMixtureProb n g) ∧
      (∫⁻ ϕ, ENNReal.ofReal (s * f ϕ) ∂(gibbsMeasure n g)).toReal =
        ∫ m, (∫⁻ ϕ, ENNReal.ofReal (s * f ϕ) ∂(microProb n m 1)).toReal
          ∂(gibbsMixtureProb n g) := fun s hs ↦ by
    have hsf_m : Measurable (fun ϕ ↦ ENNReal.ofReal (s * f ϕ)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul hf_m)
    have hbd_m : ∀ᵐ m ∂(gibbsMixtureProb n g),
        ∫⁻ ϕ, ENNReal.ofReal (s * f ϕ) ∂(microProb n m 1) ≤ ENNReal.ofReal M' := by
      filter_upwards [ae_iff.mpr (gibbsMixtureProb_compl_Icc_eq_zero n g)] with m hm
      have := isProbabilityMeasure_microProb (n := n) (m := m) (ρ := 1) zero_lt_one
        (abs_le.mpr hm) (Or.inl hn)
      calc ∫⁻ ϕ, ENNReal.ofReal (s * f ϕ) ∂(microProb n m 1)
          ≤ ∫⁻ _, ENNReal.ofReal M' ∂(microProb n m 1) :=
            lintegral_mono fun ϕ ↦ ENNReal.ofReal_le_ofReal (by
              calc s * f ϕ ≤ |s * f ϕ| := le_abs_self _
                _ = |f ϕ| := by rw [abs_mul, hs, one_mul]
                _ ≤ M' := hM' ϕ)
        _ = ENNReal.ofReal M' := by simp
    have hmeas_int : Measurable (fun m : ℝ ↦
        (∫⁻ ϕ, ENNReal.ofReal (s * f ϕ) ∂(microProb n m 1)).toReal) :=
      ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hsf_m).comp
        (measurable_microProb_left n 1))
    have hint : Integrable (fun m : ℝ ↦
        (∫⁻ ϕ, ENNReal.ofReal (s * f ϕ) ∂(microProb n m 1)).toReal) (gibbsMixtureProb n g) :=
      Integrable.of_bound hmeas_int.aestronglyMeasurable M' (hbd_m.mono fun m hm ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
          (ENNReal.toReal_ofReal (le_max_right M 0)))
    refine ⟨hint, ?_⟩
    rw [gibbsMeasure_def, Measure.lintegral_bind (measurable_microProb_left n 1).aemeasurable
      hsf_m.aemeasurable, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hint.1]
    congr 1
    exact lintegral_congr_ae (hbd_m.mono fun m hm ↦
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)).symm)
  obtain ⟨hpos_int, hpos_eq⟩ := hpart 1 (by simp)
  obtain ⟨hneg_int, hneg_eq⟩ := hpart (-1) (by simp)
  simp_rw [one_mul] at hpos_int hpos_eq
  simp_rw [neg_one_mul] at hneg_int hneg_eq
  have hf_int_G : Integrable f (gibbsMeasure n g) :=
    Integrable.of_bound hf_m.aestronglyMeasurable M'
      (Eventually.of_forall fun ϕ ↦ by rw [Real.norm_eq_abs]; exact hM' ϕ)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int_G, hpos_eq, hneg_eq,
    ← integral_sub hpos_int hneg_int]
  refine integral_congr_ae (Eventually.of_forall fun m ↦ ?_)
  have := isFiniteMeasure_microProb n m 1
  have hf_int_m : Integrable f (microProb n m 1) :=
    Integrable.of_bound hf_m.aestronglyMeasurable M'
      (Eventually.of_forall fun ϕ ↦ by rw [Real.norm_eq_abs]; exact hM' ϕ)
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int_m).symm

/-- Disintegration formula for `gibbsMeasure n g` against `f : (Fin n → ℝ) →ᵇ ℝ`. -/
theorem integral_gibbsMeasure_bcf {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (f : (Fin n → ℝ) →ᵇ ℝ) :
    ∫ ϕ, f ϕ ∂(gibbsMeasure n g) =
      ∫ m, (∫ ϕ, f ϕ ∂(microProb n m 1)) ∂(gibbsMixtureProb n g) :=
  integral_gibbsMeasure hn hg f.continuous.measurable
    ⟨‖f‖, fun ϕ ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ϕ⟩

/-- Label permutation invariance of `gibbsMeasure n g`. -/
theorem gibbsMeasure_map_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (g : ℝ → ℝ) :
    (gibbsMeasure n g).map (fun ϕ i ↦ ϕ (e i)) = gibbsMeasure n g := by
  have he_m : Measurable (fun (ϕ : Fin n → ℝ) i ↦ ϕ (e i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  rw [gibbsMeasure_def,
    Measure.map_bind (measurable_microProb_left n 1).aemeasurable he_m.aemeasurable]
  congr 1; funext m; exact microProb_map_perm e m 1

/-- Half-constrained partition function `Q_n(g^β, ρ)` (`main.tex:1277`). -/
noncomputable def halfConstrainedPartitionFn (n : ℕ) (β ρ : ℝ) : ℝ :=
  Real.exp (-β * ρ * n) * microPartitionFn n (ρ * n) (ρ * n) +
    Real.exp (β * ρ * n) * microPartitionFn n (-ρ * n) (ρ * n) +
    ∫ m in Ioo (-ρ) ρ, (n : ℝ) * Real.exp (-β * m * n) * microPartitionFn n (m * n) (ρ * n)

theorem halfConstrainedPartitionFn_def (n : ℕ) (β ρ : ℝ) :
    halfConstrainedPartitionFn n β ρ =
      Real.exp (-β * ρ * n) * microPartitionFn n (ρ * n) (ρ * n) +
        Real.exp (β * ρ * n) * microPartitionFn n (-ρ * n) (ρ * n) +
        ∫ m in Ioo (-ρ) ρ, (n : ℝ) * Real.exp (-β * m * n) *
          microPartitionFn n (m * n) (ρ * n) := by rfl

/-- Strict positivity of `halfConstrainedPartitionFn n β ρ` for `1 ≤ n` and `0 < ρ`. -/
theorem halfConstrainedPartitionFn_pos {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < halfConstrainedPartitionFn n β ρ := by
  rw [halfConstrainedPartitionFn_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hZpos : 0 < microPartitionFn n (ρ * n) (ρ * n) := by
    rw [microPartitionFn_boundary hn hρ (abs_of_pos hρ)]
    exact div_pos (pow_pos (mul_pos hρ hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have h1 : 0 < Real.exp (-β * ρ * n) * microPartitionFn n (ρ * n) (ρ * n) :=
    mul_pos (Real.exp_pos _) hZpos
  have h2 : 0 ≤ Real.exp (β * ρ * n) * microPartitionFn n (-ρ * n) (ρ * n) :=
    mul_nonneg (Real.exp_pos _).le (microPartitionFn_nonneg n (-ρ * n) (ρ * n))
  have h3 : 0 ≤ ∫ m in Ioo (-ρ) ρ,
      (n : ℝ) * Real.exp (-β * m * n) * microPartitionFn n (m * n) (ρ * n) :=
    setIntegral_nonneg measurableSet_Ioo fun m _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)
        (microPartitionFn_nonneg n (m * n) (ρ * n))
  linarith

/-- Exact relation between `gibbsPartitionFn n (fun m ↦ -β * m)` (`main.tex:290`, factor `n` on
boundary terms) and `halfConstrainedPartitionFn n β 1` (`main.tex:1277`, factor `1` on boundary
terms). -/
theorem gibbsPartitionFn_linear_eq_halfConstrainedPartitionFn (n : ℕ) (β : ℝ) :
    gibbsPartitionFn n (fun m ↦ -β * m) =
      halfConstrainedPartitionFn n β 1 +
        ((n : ℝ) - 1) * (Real.exp (-β * n) * microPartitionFn n n n +
          Real.exp (β * n) * microPartitionFn n (-n) n) := by
  have hg : ContinuousOn (fun m : ℝ ↦ -β * m) (Icc (-1 : ℝ) 1) :=
    (continuous_const.mul continuous_id).continuousOn
  rw [gibbsPartitionFn_eq n hg, halfConstrainedPartitionFn_def,
    ← setIntegral_congr_set Ioo_ae_eq_Icc]
  have hint_eq : ∫ m in Ioo (-1 : ℝ) 1,
        (n : ℝ) * Real.exp ((n : ℝ) * (-β * m)) * microPartitionFn n (m * n) n =
      ∫ m in Ioo (-1 : ℝ) 1,
        (n : ℝ) * Real.exp (-β * m * n) * microPartitionFn n (m * n) (1 * n) :=
    setIntegral_congr_fun measurableSet_Ioo fun m _ ↦ by rw [one_mul]; congr 2; ring
  rw [hint_eq]
  have h1 : (n : ℝ) * (-β * 1) = -β * n := by ring
  have h2 : (n : ℝ) * (-β * -1) = β * n := by ring
  have h3 : -β * (1 : ℝ) * n = -β * n := by ring
  have h4 : β * (1 : ℝ) * n = β * n := by ring
  rw [h1, h2, h3, h4, one_mul, neg_one_mul]
  ring

/-- Lower comparison `Q_n(g^β, 1) ≤ Q_n(g^β)` for `1 ≤ n`. -/
theorem halfConstrainedPartitionFn_le_gibbsPartitionFn {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    halfConstrainedPartitionFn n β 1 ≤ gibbsPartitionFn n (fun m ↦ -β * m) := by
  rw [gibbsPartitionFn_linear_eq_halfConstrainedPartitionFn]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
  have hnn : 0 ≤ Real.exp (-β * n) * microPartitionFn n n n +
      Real.exp (β * n) * microPartitionFn n (-n) n :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (microPartitionFn_nonneg _ _ _))
      (mul_nonneg (Real.exp_pos _).le (microPartitionFn_nonneg _ _ _))
  linarith [mul_nonneg hn1 hnn]

/-- Upper comparison `Q_n(g^β) ≤ n * Q_n(g^β, 1)` for `1 ≤ n`. -/
theorem gibbsPartitionFn_le_mul_halfConstrainedPartitionFn {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    gibbsPartitionFn n (fun m ↦ -β * m) ≤ (n : ℝ) * halfConstrainedPartitionFn n β 1 := by
  rw [gibbsPartitionFn_linear_eq_halfConstrainedPartitionFn, halfConstrainedPartitionFn_def]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h3 : 0 ≤ ∫ m in Ioo (-1 : ℝ) 1,
      (n : ℝ) * Real.exp (-β * m * n) * microPartitionFn n (m * n) n :=
    setIntegral_nonneg measurableSet_Ioo fun m _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)
        (microPartitionFn_nonneg _ _ _)
  have he1 : -β * (1 : ℝ) * n = -β * n := by ring
  have he2 : β * (1 : ℝ) * n = β * n := by ring
  rw [he1, he2, one_mul, neg_one_mul]
  nlinarith

end GibbsMixture

end Papers.arxiv_2310_02899
