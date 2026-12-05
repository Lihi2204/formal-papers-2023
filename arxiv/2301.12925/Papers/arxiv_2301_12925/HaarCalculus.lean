module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2301_12925.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Unitary Haar Measure, Weingarten Moments, and Lemmas 3.4–3.5 (`arXiv:2301.12925`)

This module constructs the normalized Haar probability measure `unitaryHaar d` on the unitary
group `Matrix.unitaryGroup (Fin d) ℂ` (without declaring any orphan instances on Mathlib types)
and proves, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Exact Haar second and fourth moments**:
   - `haar_entry_mul_conj`: `∫ U, U i j * star (U k l) = δ_{ik} δ_{jl} / d`.
   - `haar_entry_mul`: `∫ U, U i j * U k l = 0`.
   - `haar_col_fourth_moment`: `∫ U, U i r * star (U j r) * U k r * star (U l r) =
     (δ_{ij} δ_{kl} + δ_{il} δ_{kj}) / (d (d + 1))`.
   - `haar_distinct_col_fourth_moment`: for `r ≠ s`,
     `∫ U, U i r * star (U j r) * U k s * star (U l s) =
     (d δ_{ij} δ_{kl} - δ_{il} δ_{kj}) / (d (d² - 1))`.
   - `haar_conj_sq_entry`: exact second-moment formula for `U A Uᴴ` for Hermitian `A`.
2. **Lemma 3.4 (`lem: exJ`, `main.tex:655-690`)** (`choiState_eq_haar_expectation`):
   `choiState N = (din + 1) • E_φ[|φ⟩⟨φ|ᵀ ⊗ N(|φ⟩⟨φ|)] - I ⊗ N(I / din)`.
3. **Lemma 3.5 (`lem: ex`, `main.tex:692-712`)** (`haar_measurement_unbiased`):
   `E_{U, x ~ p_{U, ρ}}[(d + 1) U |x⟩⟨x| Uᴴ - I] = ρ`.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Cslib.Quantum
open scoped ComplexOrder Matrix.Norms.L2Operator Kronecker BigOperators ENNReal

section UnitaryHaarDef

private theorem cont_sum {ι α M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem int_sum {ι Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_conjTranspose_mat (d : ℕ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ Mᴴ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))

private theorem continuous_mul_mat (d : ℕ) :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦ p.1 * p.2) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    cont_sum univ _ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply j).comp ((continuous_apply k).comp continuous_snd))

private theorem isCompact_unitaryGroup_set (d : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    have heq : (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) =
        {U | Uᴴ * U = 1} ∩ {U | U * Uᴴ = 1} := by
      ext U
      simp only [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff', Set.mem_inter_iff,
        Set.mem_ofPred_eq, Matrix.star_eq_conjTranspose]
      exact ⟨fun h ↦ ⟨h, by
        have h' := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr
          (by simpa [Matrix.star_eq_conjTranspose] using h))
        simpa [Matrix.star_eq_conjTranspose] using h'⟩, fun h ↦ h.1⟩
    rw [heq]
    exact (isClosed_eq ((continuous_mul_mat d).comp
      ((continuous_conjTranspose_mat d).prodMk continuous_id)) continuous_const).inter
      (isClosed_eq ((continuous_mul_mat d).comp
        (continuous_id.prodMk (continuous_conjTranspose_mat d))) continuous_const)
  have hsub : (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) ⊆
      Set.pi Set.univ fun _ : Fin d ↦ Set.pi Set.univ fun _ : Fin d ↦
        Metric.closedBall (0 : ℂ) 1 := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hrow : ∑ k : Fin d, ‖U i k‖ ^ 2 = 1 := by
      have h1 : (U * Uᴴ) i i = 1 := by
        rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_apply_eq]
      have hre := congrArg Complex.re h1
      rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
      refine Eq.trans ?_ hre
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsq : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hrow]
      exact Finset.single_le_sum (f := fun k ↦ ‖U i k‖ ^ 2) (fun k _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    nlinarith [norm_nonneg (U i j)]
  have hcpct_box : IsCompact
      (Set.pi Set.univ fun _ : Fin d ↦ Set.pi Set.univ fun _ : Fin d ↦
        Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  exact hcpct_box.of_isClosed_subset hclosed hsub

private theorem unitaryGroup_compactSpace (d : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup_set d)

private theorem unitaryGroup_isTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (Matrix.unitaryGroup (Fin d) ℂ) := by
  have hmul : ContinuousMul (Matrix.unitaryGroup (Fin d) ℂ) :=
    ⟨Continuous.subtype_mk ((continuous_mul_mat d).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _⟩
  have hinv : ContinuousInv (Matrix.unitaryGroup (Fin d) ℂ) :=
    ⟨Continuous.subtype_mk ((continuous_conjTranspose_mat d).comp continuous_subtype_val) _⟩
  exact ⟨⟩

/-- Normalized Haar probability measure on `Matrix.unitaryGroup (Fin d) ℂ`. -/
noncomputable def unitaryHaar (d : ℕ) : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
  let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_compactSpace d
  let _ : IsTopologicalGroup (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_isTopologicalGroup d
  ((Measure.haar : Measure (Matrix.unitaryGroup (Fin d) ℂ)) Set.univ)⁻¹ • Measure.haar

/-- `unitaryHaar d` is a probability measure. -/
instance isProbabilityMeasure_unitaryHaar (d : ℕ) : IsProbabilityMeasure (unitaryHaar d) := by
  let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_compactSpace d
  let _ : IsTopologicalGroup (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_isTopologicalGroup d
  rw [unitaryHaar]
  infer_instance

private theorem isMulLeftInvariant_eq_of_univ_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ' μ : Measure G) [μ'.IsMulLeftInvariant] [μ.IsHaarMeasure] [IsFiniteMeasure μ]
    (h : μ' Set.univ = μ Set.univ) : μ' = μ := by
  have _ : IsFiniteMeasure μ' := ⟨h ▸ measure_lt_top μ Set.univ⟩
  obtain ⟨c, rfl⟩ : ∃ c : NNReal, μ' = c • μ :=
    ⟨_, Measure.isMulInvariant_eq_smul_of_compactSpace μ' μ⟩
  have hc : (c : ℝ≥0∞) * μ Set.univ = 1 * μ Set.univ := by simpa using h
  rw [ENNReal.mul_left_inj (NeZero.ne _) (measure_ne_top _ _), ENNReal.coe_eq_one] at hc
  rw [hc, one_smul]

private theorem isHaarMeasure_unitaryHaar (d : ℕ) : (unitaryHaar d).IsHaarMeasure := by
  let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_compactSpace d
  let _ : IsTopologicalGroup (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_isTopologicalGroup d
  rw [unitaryHaar]
  exact Measure.IsHaarMeasure.smul Measure.haar
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (NeZero.ne _))

private theorem isMulRightInvariant_unitaryHaar (d : ℕ) :
    (unitaryHaar d).IsMulRightInvariant := by
  let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_compactSpace d
  let _ : IsTopologicalGroup (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_isTopologicalGroup d
  have _ : (unitaryHaar d).IsHaarMeasure := isHaarMeasure_unitaryHaar d
  refine ⟨fun g ↦ ?_⟩
  have _ : (Measure.map (· * g) (unitaryHaar d)).IsHaarMeasure :=
    Measure.isHaarMeasure_map_mul_right (unitaryHaar d) g
  refine isMulLeftInvariant_eq_of_univ_eq _ _ ?_
  rw [Measure.map_apply (measurable_mul_const g) .univ, Set.preimage_univ]

/-- Left-invariance of `unitaryHaar d` on integrals. -/
theorem integral_unitaryHaar_mul_left {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : Matrix.unitaryGroup (Fin d) ℂ)
    (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    (∫ U, f (V * U) ∂unitaryHaar d) = ∫ U, f U ∂unitaryHaar d := by
  have _ : (unitaryHaar d).IsHaarMeasure := isHaarMeasure_unitaryHaar d
  exact MeasureTheory.integral_mul_left_eq_self f V

/-- Right-invariance of `unitaryHaar d` on integrals. -/
theorem integral_unitaryHaar_mul_right {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : Matrix.unitaryGroup (Fin d) ℂ)
    (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    (∫ U, f (U * V) ∂unitaryHaar d) = ∫ U, f U ∂unitaryHaar d := by
  have _ : (unitaryHaar d).IsMulRightInvariant := isMulRightInvariant_unitaryHaar d
  exact MeasureTheory.integral_mul_right_eq_self f V

/-- Inversion-invariance of `unitaryHaar d` on integrals. -/
theorem integral_unitaryHaar_inv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    (∫ U, f U⁻¹ ∂unitaryHaar d) = ∫ U, f U ∂unitaryHaar d := by
  let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_compactSpace d
  let _ : IsTopologicalGroup (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_isTopologicalGroup d
  have _ : (unitaryHaar d).IsHaarMeasure := isHaarMeasure_unitaryHaar d
  have _ : (unitaryHaar d).IsMulRightInvariant := isMulRightInvariant_unitaryHaar d
  have _ : (unitaryHaar d).IsInvInvariant :=
    ⟨isMulLeftInvariant_eq_of_univ_eq _ _ (by simp [Measure.inv_apply])⟩
  exact MeasureTheory.integral_inv_eq_self f (unitaryHaar d)

/-- Every continuous function on `Matrix.unitaryGroup (Fin d) ℂ` is integrable under
`unitaryHaar d`. -/
theorem integrable_of_continuous_unitaryHaar {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Matrix.unitaryGroup (Fin d) ℂ → E} (hf : Continuous f) :
    Integrable f (unitaryHaar d) := by
  let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := unitaryGroup_compactSpace d
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

end UnitaryHaarDef

section ElementaryUnitaries

private def phaseDiag {d : ℕ} (θ : Fin d → ℂ) (hθ : ∀ i, star (θ i) * θ i = 1) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.diagonal θ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact hθ i⟩

private def permUnitary {d : ℕ} (σ : Equiv.Perm (Fin d)) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.of fun i j ↦ if σ i = j then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, ite_true, star_one, one_mul]
    · intro k _ hk
      have hne : σ k ≠ i := fun h ↦ hk (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim⟩

private theorem permUnitary_mul_apply {d : ℕ} (σ : Equiv.Perm (Fin d))
    (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ((permUnitary σ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j =
      (U : Matrix (Fin d) (Fin d) ℂ) (σ i) j := by
  change (Matrix.of (fun r c ↦ if σ r = c then (1 : ℂ) else 0) * U.1) i j = U.1 (σ i) j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_permUnitary_apply {d : ℕ} (σ : Equiv.Perm (Fin d))
    (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ((U * permUnitary σ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j =
      (U : Matrix (Fin d) (Fin d) ℂ) i (σ.symm j) := by
  change (U.1 * Matrix.of (fun r c ↦ if σ r = c then (1 : ℂ) else 0)) i j = U.1 i (σ.symm j)
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro k _ hk
    have hne : σ k ≠ j := fun h ↦ hk (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem phaseDiag_mul_apply {d : ℕ} (θ : Fin d → ℂ) (hθ : ∀ i, star (θ i) * θ i = 1)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ((phaseDiag θ hθ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j =
      θ i * (U : Matrix (Fin d) (Fin d) ℂ) i j := by
  change (Matrix.diagonal θ * U.1) i j = θ i * U.1 i j
  rw [Matrix.diagonal_mul]

private theorem mul_phaseDiag_apply {d : ℕ} (θ : Fin d → ℂ) (hθ : ∀ i, star (θ i) * θ i = 1)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ((U * phaseDiag θ hθ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j =
      (U : Matrix (Fin d) (Fin d) ℂ) i j * θ j := by
  change (U.1 * Matrix.diagonal θ) i j = U.1 i j * θ j
  rw [Matrix.mul_diagonal]

private noncomputable def hadamardMat {d : ℕ} (a b : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  Matrix.of fun i j ↦
    if i = a ∧ j = a then s
    else if i = a ∧ j = b then s
    else if i = b ∧ j = a then s
    else if i = b ∧ j = b then -s
    else if i = j then 1 else 0

private theorem sum_two_terms {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (a b : ι) (hab : a ≠ b) (f : ι → M) (hzero : ∀ k : ι, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : ι, f k = f a + f b := by
  classical
  rw [← Finset.add_sum_erase univ f (Finset.mem_univ a)]
  have hb : b ∈ univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase (univ.erase a) f hb]
  have hrest : ∑ k ∈ (univ.erase a).erase b, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 := Finset.mem_erase.mp hk
    have hk2 := Finset.mem_erase.mp hk1.2
    exact hzero k hk2.1 hk1.1
  rw [hrest, add_zero]

private noncomputable def hadamardUnitary {d : ℕ} (a b : Fin d) (hab : a ≠ b) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨hadamardMat a b, by
    have hs_real : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp
    have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Complex.ofReal_ofNat]
    have hH_herm : (hadamardMat a b)ᴴ = hadamardMat a b := by
      ext i j
      simp only [Matrix.conjTranspose_apply, hadamardMat, Matrix.of_apply]
      by_cases hia : i = a <;> by_cases hib : i = b <;>
        by_cases hja : j = a <;> by_cases hjb : j = b
      all_goals
        try (exfalso; exact hab (hia.symm.trans hib))
        try (exfalso; exact hab (hja.symm.trans hjb))
      · simp [hia, hja, hs_real]
      · simp [hia, hjb, hab, hs_real]
      · simp [hia, hja, hjb, Ne.symm hja]
      · simp [hib, hja, hab, hs_real]
      · simp [hib, hjb, hab.symm, hs_real]
      · simp [hib, hja, hjb, hab.symm, Ne.symm hjb]
      · simp [hia, hib, hja, Ne.symm hia]
      · simp [hia, hib, hjb, Ne.symm hib]
      · by_cases hij : i = j
        · subst hij; simp [hia, hib]
        · simp [hia, hib, hja, hjb, hij, Ne.symm hij]
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hH_herm]
    ext i j
    rw [Matrix.mul_apply]
    by_cases hia : i = a
    · rw [sum_two_terms a b hab _ fun k hka hkb ↦ by
        simp [hadamardMat, hia, hka, hkb, hab, hka.symm]]
      simp only [hadamardMat, Matrix.of_apply, hia, true_and, hab, hab.symm, false_and, ite_true,
        ite_false, Matrix.one_apply]
      by_cases hja : j = a
      · subst hja; simp [hs2]; ring
      · by_cases hjb : j = b
        · subst hjb; simp [hab, hab.symm]
        · simp [hja, hjb, Ne.symm hja, Ne.symm hjb]
    · by_cases hib : i = b
      · rw [sum_two_terms a b hab _ fun k hka hkb ↦ by
          simp [hadamardMat, hib, hka, hkb, hab.symm, hkb.symm]]
        simp only [hadamardMat, Matrix.of_apply, hib, true_and, hab, hab.symm, false_and, ite_true,
          ite_false, Matrix.one_apply]
        by_cases hja : j = a
        · subst hja; simp [hab.symm]
        · by_cases hjb : j = b
          · subst hjb; simp [hab.symm, hs2]; ring
          · simp [hja, hjb, Ne.symm hja, Ne.symm hjb]
      · rw [Finset.sum_eq_single i]
        · simp only [hadamardMat, Matrix.of_apply, hia, hib, false_and, ite_false, ite_true,
            one_mul, Matrix.one_apply]
        · intro k _ hki
          simp [hadamardMat, hia, hib, Ne.symm hki]
        · intro h; exact (h (Finset.mem_univ _)).elim⟩

private theorem hadamardUnitary_mul_apply_left {d : ℕ} {a b : Fin d} (hab : a ≠ b)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    ((hadamardUnitary a b hab * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
      a j = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (U.1 a j + U.1 b j) := by
  change (hadamardMat a b * U.1) a j = _
  rw [Matrix.mul_apply, sum_two_terms a b hab _ fun k hka hkb ↦ by
    simp [hadamardMat, hka, hkb, hab, hka.symm]]
  simp [hadamardMat, mul_add]

end ElementaryUnitaries

section HaarMoments

/-- Continuity of the `(i, j)` matrix-entry coordinate map on `Matrix.unitaryGroup (Fin d) ℂ`. -/
theorem continuous_unitary_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
  ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

private theorem eq_zero_of_neg_eq {z : ℂ} (h : -z = z) : z = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.neg_re, Complex.neg_im] at hre him
  exact Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith)

/-- Exact second moment of Haar unitary entries: `∫ U, U i j * star (U k l) = δ_{ik} δ_{jl} / d`. -/
theorem haar_entry_mul_conj {d : ℕ} (i j k l : Fin d) :
    (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) i j * star ((U : Matrix (Fin d) (Fin d) ℂ) k l)
      ∂unitaryHaar d) = if i = k ∧ j = l then ((d : ℂ)⁻¹) else 0 := by
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl
      simp only [and_self, ite_true]
      have hsame : ∀ a b : Fin d,
          (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) a b *
              star ((U : Matrix (Fin d) (Fin d) ℂ) a b) ∂unitaryHaar d) =
          (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) i j *
              star ((U : Matrix (Fin d) (Fin d) ℂ) i j) ∂unitaryHaar d) := fun a b ↦ by
        let σ := Equiv.swap a i
        let τ := Equiv.swap b j
        have h1 := integral_unitaryHaar_mul_left (permUnitary σ)
          (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ U.1 a b * star (U.1 a b))
        have h2 := integral_unitaryHaar_mul_right (permUnitary τ)
          (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ U.1 i b * star (U.1 i b))
        have heq1 : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
            ((permUnitary σ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) a b =
              U.1 i b := fun U ↦ by rw [permUnitary_mul_apply]; simp [σ]
        have heq2 : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
            ((U * permUnitary τ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i b =
              U.1 i j := fun U ↦ by rw [mul_permUnitary_apply]; simp [τ]
        simp_rw [heq1] at h1
        simp_rw [heq2] at h2
        rw [← h1, ← h2]
      have hsum : ∑ a : Fin d,
          (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) a j *
            star ((U : Matrix (Fin d) (Fin d) ℂ) a j) ∂unitaryHaar d) = 1 := by
        rw [← integral_finsetSum]
        · have hone : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
              ∑ a : Fin d, U.1 a j * star (U.1 a j) = 1 := fun U ↦ by
            have h1 : (U.1ᴴ * U.1) j j = 1 := by
              rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2,
                Matrix.one_apply_eq]
            rw [Matrix.mul_apply] at h1
            rw [← h1]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Matrix.conjTranspose_apply, mul_comm]
          simp_rw [hone]
          rw [integral_const, probReal_univ, one_smul]
        · intro a _
          exact integrable_of_continuous_unitaryHaar
            ((continuous_unitary_entry a j).mul
              (continuous_star.comp (continuous_unitary_entry a j)))
      have hsum_eq : ∑ a : Fin d,
          (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) a j *
            star ((U : Matrix (Fin d) (Fin d) ℂ) a j) ∂unitaryHaar d) =
          (d : ℂ) * (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) i j *
            star ((U : Matrix (Fin d) (Fin d) ℂ) i j) ∂unitaryHaar d) := by
        calc ∑ a : Fin d,
              (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) a j *
                star ((U : Matrix (Fin d) (Fin d) ℂ) a j) ∂unitaryHaar d)
            = ∑ _a : Fin d,
              (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) i j *
                star ((U : Matrix (Fin d) (Fin d) ℂ) i j) ∂unitaryHaar d) :=
              Finset.sum_congr rfl fun a _ ↦ hsame a j
          _ = (d : ℂ) * _ := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq] at hsum
      exact eq_inv_of_mul_eq_one_right hsum
    · simp only [hjl, and_false, ite_false]
      let θ : Fin d → ℂ := fun m ↦ if m = j then -1 else 1
      have hθ : ∀ m, star (θ m) * θ m = 1 := fun m ↦ by
        by_cases hm : m = j <;> simp [θ, hm]
      have hinv := integral_unitaryHaar_mul_right (phaseDiag θ hθ)
        (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ U.1 i j * star (U.1 i l))
      have heq : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((U * phaseDiag θ hθ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j *
            star (((U * phaseDiag θ hθ : Matrix.unitaryGroup (Fin d) ℂ) :
              Matrix (Fin d) (Fin d) ℂ) i l) =
          -(U.1 i j * star (U.1 i l)) := fun U ↦ by
        rw [mul_phaseDiag_apply, mul_phaseDiag_apply]
        simp [θ, Ne.symm hjl]
      simp_rw [heq, integral_neg] at hinv
      exact eq_zero_of_neg_eq hinv
  · simp only [hik, false_and, ite_false]
    let θ : Fin d → ℂ := fun m ↦ if m = i then -1 else 1
    have hθ : ∀ m, star (θ m) * θ m = 1 := fun m ↦ by
      by_cases hm : m = i <;> simp [θ, hm]
    have hinv := integral_unitaryHaar_mul_left (phaseDiag θ hθ)
      (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ U.1 i j * star (U.1 k l))
    have heq : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((phaseDiag θ hθ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j *
          star (((phaseDiag θ hθ * U : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) k l) =
        -(U.1 i j * star (U.1 k l)) := fun U ↦ by
      rw [phaseDiag_mul_apply, phaseDiag_mul_apply]
      simp [θ, Ne.symm hik]
    simp_rw [heq, integral_neg] at hinv
    exact eq_zero_of_neg_eq hinv

/-- Unconjugated second moment of Haar unitary entries vanishes: `∫ U, U i j * U k l = 0`. -/
theorem haar_entry_mul {d : ℕ} (i j k l : Fin d) :
    (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) i j * (U : Matrix (Fin d) (Fin d) ℂ) k l
      ∂unitaryHaar d) = 0 := by
  let θ : Fin d → ℂ := fun _ ↦ Complex.I
  have hθ : ∀ m, star (θ m) * θ m = 1 := fun _ ↦ by simp [θ]
  have hinv := integral_unitaryHaar_mul_left (phaseDiag θ hθ)
    (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ U.1 i j * U.1 k l)
  have heq : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      ((phaseDiag θ hθ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j *
        ((phaseDiag θ hθ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) k l =
      -(U.1 i j * U.1 k l) := fun U ↦ by
    rw [phaseDiag_mul_apply, phaseDiag_mul_apply]
    simp only [θ]
    ring_nf
    simp [Complex.I_sq]
  simp_rw [heq, integral_neg] at hinv
  exact eq_zero_of_neg_eq hinv

private theorem haar_col_phase_zero {d : ℕ} {i j k l r : Fin d}
    (hne : ¬ ((i = j ∧ k = l) ∨ (i = l ∧ k = j))) :
    (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) i r * star ((U : Matrix (Fin d) (Fin d) ℂ) j r) *
        (U : Matrix (Fin d) (Fin d) ℂ) k r * star ((U : Matrix (Fin d) (Fin d) ℂ) l r)
      ∂unitaryHaar d) = 0 := by
  have hex : ∃ m : Fin d,
      ((if i = m then (1 : ℤ) else 0) + (if k = m then 1 else 0)) ≠
      ((if j = m then (1 : ℤ) else 0) + (if l = m then 1 else 0)) := by
    by_contra hall
    push Not at hall
    have hi := hall i
    have hk := hall k
    by_cases hik : i = k
    · subst hik
      by_cases hij : i = j <;> by_cases hil : i = l
      · exact hne (Or.inl ⟨hij, hil⟩)
      · subst hij; simp [Ne.symm hil] at hi
      · subst hil; simp [Ne.symm hij] at hi
      · simp [Ne.symm hij, Ne.symm hil] at hi
    · by_cases hij : i = j
      · subst hij
        by_cases hkl : k = l
        · exact hne (Or.inl ⟨rfl, hkl⟩)
        · by_cases hil : i = l
          · subst hil; simp [Ne.symm hik] at hi
          · simp [hik, Ne.symm hkl] at hk
      · by_cases hil : i = l
        · subst hil
          by_cases hkj : k = j
          · exact hne (Or.inr ⟨rfl, hkj⟩)
          · simp [hik, Ne.symm hkj] at hk
        · simp [Ne.symm hij, Ne.symm hil, Ne.symm hik] at hi
  obtain ⟨m, hm⟩ := hex
  let p : ℤ := (if i = m then (1 : ℤ) else 0) + (if k = m then 1 else 0) -
      ((if j = m then (1 : ℤ) else 0) + (if l = m then 1 else 0))
  have hp_range : p = 1 ∨ p = -1 ∨ p = 2 ∨ p = -2 := by
    have hp_ne : p ≠ 0 := sub_ne_zero.mpr hm
    have h1 : (if i = m then (1 : ℤ) else 0) = 0 ∨ (if i = m then (1 : ℤ) else 0) = 1 := by
      split_ifs <;> simp
    have h2 : (if k = m then (1 : ℤ) else 0) = 0 ∨ (if k = m then (1 : ℤ) else 0) = 1 := by
      split_ifs <;> simp
    have h3 : (if j = m then (1 : ℤ) else 0) = 0 ∨ (if j = m then (1 : ℤ) else 0) = 1 := by
      split_ifs <;> simp
    have h4 : (if l = m then (1 : ℤ) else 0) = 0 ∨ (if l = m then (1 : ℤ) else 0) = 1 := by
      split_ifs <;> simp
    omega
  let θ : Fin d → ℂ := fun t ↦ if t = m then Complex.I else 1
  have hθ : ∀ t, star (θ t) * θ t = 1 := fun t ↦ by
    by_cases ht : t = m <;> simp [θ, ht]
  have hinv := integral_unitaryHaar_mul_left (phaseDiag θ hθ)
    (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      U.1 i r * star (U.1 j r) * U.1 k r * star (U.1 l r))
  have hI_inv : star Complex.I = Complex.I⁻¹ := by
    have h1 : star Complex.I * Complex.I = 1 := by simp
    exact eq_inv_of_mul_eq_one_left h1
  have hθ_zpow : ∀ t : Fin d, θ t = Complex.I ^ (if t = m then (1 : ℤ) else 0) := fun t ↦ by
    by_cases ht : t = m <;> simp [θ, ht]
  have hθ_star_zpow : ∀ t : Fin d, star (θ t) = Complex.I ^ (-(if t = m then (1 : ℤ) else 0)) :=
    fun t ↦ by by_cases ht : t = m <;> simp [θ, ht, hI_inv]
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have heq : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      ((phaseDiag θ hθ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i r *
        star (((phaseDiag θ hθ * U : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) j r) *
        ((phaseDiag θ hθ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) k r *
        star (((phaseDiag θ hθ * U : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) l r) =
      Complex.I ^ p * (U.1 i r * star (U.1 j r) * U.1 k r * star (U.1 l r)) := fun U ↦ by
    rw [phaseDiag_mul_apply, phaseDiag_mul_apply, phaseDiag_mul_apply, phaseDiag_mul_apply,
      star_mul, star_mul, hθ_zpow i, hθ_zpow k, hθ_star_zpow j, hθ_star_zpow l]
    have hmul_zpow : Complex.I ^ (if i = m then (1 : ℤ) else 0) *
        Complex.I ^ (-(if j = m then (1 : ℤ) else 0)) *
        Complex.I ^ (if k = m then (1 : ℤ) else 0) *
        Complex.I ^ (-(if l = m then (1 : ℤ) else 0)) = Complex.I ^ p := by
      rw [← zpow_add₀ hI_ne, ← zpow_add₀ hI_ne, ← zpow_add₀ hI_ne]
      congr 1; simp only [p]; ring
    rw [← hmul_zpow]; ring
  simp_rw [heq, integral_const_mul] at hinv
  have hne1 : Complex.I ^ p ≠ 1 := by
    rcases hp_range with hp | hp | hp | hp
    · rw [hp]; intro h; have := congrArg Complex.re h; simp at this
    · rw [hp]; intro h; have := congrArg Complex.re h; simp at this
    · rw [hp]; norm_num [Complex.I_sq]
    · rw [hp]; norm_num [Complex.I_sq]
  have hsub : (Complex.I ^ p - 1) *
      (∫ U, U.1 i r * star (U.1 j r) * U.1 k r * star (U.1 l r) ∂unitaryHaar d) = 0 := by
    rw [sub_mul, one_mul, hinv, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

/-- **Exact fourth moment of a single Haar column (complex projective 2-design)**:
for `0 < d` and any `i j k l r : Fin d`,
`∫ U, U i r * star (U j r) * U k r * star (U l r) = (δ_{ij} δ_{kl} + δ_{il} δ_{kj}) / (d(d+1))`. -/
theorem haar_col_fourth_moment {d : ℕ} (hd : 0 < d) (i j k l r : Fin d) :
    (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) i r * star ((U : Matrix (Fin d) (Fin d) ℂ) j r) *
        (U : Matrix (Fin d) (Fin d) ℂ) k r * star ((U : Matrix (Fin d) (Fin d) ℂ) l r)
      ∂unitaryHaar d) =
      ((if i = j ∧ k = l then (1 : ℂ) else 0) + (if i = l ∧ k = j then (1 : ℂ) else 0)) /
        ((d : ℂ) * ((d : ℂ) + 1)) := by
  by_cases hcase : (i = j ∧ k = l) ∨ (i = l ∧ k = j)
  swap
  · rw [haar_col_phase_zero hcase]
    have h1 : ¬ (i = j ∧ k = l) := fun h ↦ hcase (Or.inl h)
    have h2 : ¬ (i = l ∧ k = j) := fun h ↦ hcase (Or.inr h)
    simp [h1, h2]
  let i0 : Fin d := ⟨0, hd⟩
  let a : ℂ := ∫ U, U.1 i0 r * star (U.1 i0 r) * U.1 i0 r * star (U.1 i0 r) ∂unitaryHaar d
  have hdiag_eq : ∀ p : Fin d,
      (∫ U, U.1 p r * star (U.1 p r) * U.1 p r * star (U.1 p r) ∂unitaryHaar d) = a := fun p ↦ by
    let σ := Equiv.swap p i0
    have hinv := integral_unitaryHaar_mul_left (permUnitary σ)
      (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ U.1 p r * star (U.1 p r) * U.1 p r * star (U.1 p r))
    have heq : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((permUnitary σ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) p r =
          U.1 i0 r := fun U ↦ by rw [permUnitary_mul_apply]; simp [σ]
    simp_rw [heq] at hinv
    exact hinv.symm
  by_cases hd1 : d = 1
  · subst hd1
    have hi0 : i = 0 := Fin.eq_zero i
    have hj0 : j = 0 := Fin.eq_zero j
    have hk0 : k = 0 := Fin.eq_zero k
    have hl0 : l = 0 := Fin.eq_zero l
    have hr0 : r = 0 := Fin.eq_zero r
    subst hi0 hj0 hk0 hl0 hr0
    have hone : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ,
        U.1 0 0 * star (U.1 0 0) * U.1 0 0 * star (U.1 0 0) = 1 := fun U ↦ by
      have h1 : (U.1ᴴ * U.1) 0 0 = 1 := by
        rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2,
          Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.conjTranspose_apply, mul_comm] at h1
      calc U.1 0 0 * star (U.1 0 0) * U.1 0 0 * star (U.1 0 0)
          = (U.1 0 0 * star (U.1 0 0)) * (U.1 0 0 * star (U.1 0 0)) := by ring
        _ = 1 * 1 := by rw [h1]
        _ = 1 := one_mul 1
    simp_rw [hone]
    rw [integral_const, probReal_univ, one_smul]
    norm_num
  have hd2 : 2 ≤ d := by omega
  let i1 : Fin d := ⟨1, hd2⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let b : ℂ := ∫ U, U.1 i0 r * star (U.1 i0 r) * U.1 i1 r * star (U.1 i1 r) ∂unitaryHaar d
  have hoff_eq : ∀ p q : Fin d, p ≠ q →
      (∫ U, U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r) ∂unitaryHaar d) = b :=
    fun p q hpq ↦ by
      let σ₁ := Equiv.swap p i0
      let σ₂ := Equiv.swap (σ₁ q) i1
      let σ := σ₂ * σ₁
      have hσp : σ p = i0 := by
        have hq' : σ₁ q ≠ i0 := by
          intro h
          have : q = p := σ₁.injective (by simpa [σ₁] using h)
          exact hpq this.symm
        simp only [σ, Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hq') h01
      have hσq : σ q = i1 := by
        simp only [σ, Equiv.Perm.mul_apply, σ₂, Equiv.swap_apply_left]
      have hinv := integral_unitaryHaar_mul_left (permUnitary σ)
        (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
          U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r))
      have heqp : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((permUnitary σ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) p r =
            U.1 i0 r := fun U ↦ by rw [permUnitary_mul_apply, hσp]
      have heqq : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((permUnitary σ * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) q r =
            U.1 i1 r := fun U ↦ by rw [permUnitary_mul_apply, hσq]
      simp_rw [heqp, heqq] at hinv
      exact hinv.symm
  -- Step 1: Hadamard invariance on (i0, i1) gives `a = 2 * b`.
  have ha_eq_2b : a = 2 * b := by
    have hinv := integral_unitaryHaar_mul_left (hadamardUnitary i0 i1 h01)
      (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
        U.1 i0 r * star (U.1 i0 r) * U.1 i0 r * star (U.1 i0 r))
    have hs4 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by
      have hsr : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
      rw [hsr]
      have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Complex.ofReal_ofNat]
      calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
          = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
            ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by ring
        _ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by rw [h2]
        _ = (4 : ℂ)⁻¹ := by norm_num
    let T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Matrix.unitaryGroup (Fin d) ℂ → ℂ :=
      fun p1 p2 p3 p4 U ↦
        let idx : Fin 2 → Fin d := fun t ↦ if t = 0 then i0 else i1
        U.1 (idx p1) r * star (U.1 (idx p2) r) * U.1 (idx p3) r * star (U.1 (idx p4) r)
    have hexpand : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((hadamardUnitary i0 i1 h01 * U : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) i0 r *
          star (((hadamardUnitary i0 i1 h01 * U : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) i0 r) *
          ((hadamardUnitary i0 i1 h01 * U : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) i0 r *
          star (((hadamardUnitary i0 i1 h01 * U : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) i0 r) =
        (4 : ℂ)⁻¹ * ∑ p : Fin 2 × Fin 2 × Fin 2 × Fin 2, T p.1 p.2.1 p.2.2.1 p.2.2.2 U := by
      intro U
      rw [hadamardUnitary_mul_apply_left h01 U r, star_mul, star_add]
      have hfactor : ∀ x y : ℂ,
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (x + y)) *
            ((star x + star y) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (x + y)) *
            ((star x + star y) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) =
          (4 : ℂ)⁻¹ * ((x + y) * (star x + star y) * (x + y) * (star x + star y)) := by
        intro x y; rw [← hs4]; ring
      rw [hfactor]
      congr 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, T, ite_true, ite_false, h10]
      ring
    have hint_T : ∀ p : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        Integrable (T p.1 p.2.1 p.2.2.1 p.2.2.2) (unitaryHaar d) := fun p ↦
      integrable_of_continuous_unitaryHaar <|
        (((continuous_unitary_entry _ r).mul
            (continuous_star.comp (continuous_unitary_entry _ r))).mul
          (continuous_unitary_entry _ r)).mul (continuous_star.comp (continuous_unitary_entry _ r))
    simp_rw [hexpand] at hinv
    rw [integral_const_mul, integral_finsetSum _ (fun p _ ↦ hint_T p)] at hinv
    have hb_swap : (∫ U, U.1 i0 r * star (U.1 i1 r) * U.1 i1 r * star (U.1 i0 r)
        ∂unitaryHaar d) = b :=
      integral_congr_ae (ae_of_all _ fun U ↦ by ring)
    have hb_swap2 : (∫ U, U.1 i1 r * star (U.1 i0 r) * U.1 i0 r * star (U.1 i1 r)
        ∂unitaryHaar d) = b :=
      integral_congr_ae (ae_of_all _ fun U ↦ by ring)
    have hidx_inj : Function.Injective (fun t : Fin 2 ↦ if t = 0 then i0 else i1) := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [h01.symm]
    have heval_T : ∀ p1 p2 p3 p4 : Fin 2,
        (∫ U, T p1 p2 p3 p4 U ∂unitaryHaar d) =
          if p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 = 0 then a
          else if p1 = 1 ∧ p2 = 1 ∧ p3 = 1 ∧ p4 = 1 then a
          else if (p1 = p2 ∧ p3 = p4) ∨ (p1 = p4 ∧ p3 = p2) then b
          else 0 := by
      intro p1 p2 p3 p4
      by_cases h1 : p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 = 0
      · rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
      · by_cases h2 : p1 = 1 ∧ p2 = 1 ∧ p3 = 1 ∧ p4 = 1
        · rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
          simp only [T, h1, ite_false]; exact hdiag_eq i1
        · by_cases h3 : (p1 = p2 ∧ p3 = p4) ∨ (p1 = p4 ∧ p3 = p2)
          · simp only [h1, h2, h3, ite_false, ite_true]
            fin_cases p1 <;> fin_cases p2 <;> fin_cases p3 <;> fin_cases p4
            all_goals try (exfalso; simp at h1 h2 h3; done)
            · rfl
            · exact hb_swap
            · exact hb_swap2
            · exact hoff_eq i1 i0 h01.symm
          · simp only [h1, h2, h3, ite_false]
            exact haar_col_phase_zero (fun h ↦ h3 <|
              h.imp (fun ⟨u, v⟩ ↦ ⟨hidx_inj u, hidx_inj v⟩) (fun ⟨u, v⟩ ↦ ⟨hidx_inj u, hidx_inj v⟩))
    have hsum16 : ∑ p : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        (∫ U, T p.1 p.2.1 p.2.2.1 p.2.2.2 U ∂unitaryHaar d) = 2 * a + 4 * b := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, heval_T]
      norm_num
      ring
    rw [hsum16] at hinv
    change (4 : ℂ)⁻¹ * (2 * a + 4 * b) = a at hinv
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have hmul := congrArg (4 * ·) hinv
    simp only [← mul_assoc, mul_inv_cancel₀ h4, one_mul] at hmul
    linear_combination -hmul / 2
  -- Step 2: Normalization `(∑_p |U_{p,r}|^2)^2 = 1` gives `d * a + d * (d - 1) * b = 1`.
  have hnorm_eq : (d : ℂ) * a + (d : ℂ) * ((d : ℂ) - 1) * b = 1 := by
    have hone : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ∑ p : Fin d, ∑ q : Fin d, U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r) = 1 := by
      intro U
      have h1 : ∑ p : Fin d, U.1 p r * star (U.1 p r) = 1 := by
        have h : (U.1ᴴ * U.1) r r = 1 := by
          rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2,
            Matrix.one_apply_eq]
        rw [Matrix.mul_apply] at h
        rw [← h]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.conjTranspose_apply, mul_comm]
      calc ∑ p : Fin d, ∑ q : Fin d, U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r)
          = ∑ p : Fin d, (U.1 p r * star (U.1 p r)) *
              ∑ q : Fin d, U.1 q r * star (U.1 q r) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
        _ = (∑ p : Fin d, U.1 p r * star (U.1 p r)) * 1 := by rw [← Finset.sum_mul, h1, one_mul]
        _ = 1 := by rw [h1, one_mul]
    have hint2 : ∀ p q : Fin d, Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
        U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r)) (unitaryHaar d) := fun p q ↦
      integrable_of_continuous_unitaryHaar <|
        (((continuous_unitary_entry p r).mul
            (continuous_star.comp (continuous_unitary_entry p r))).mul
          (continuous_unitary_entry q r)).mul (continuous_star.comp (continuous_unitary_entry q r))
    have hsum_int : ∑ p : Fin d, ∑ q : Fin d,
        (∫ U, U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r) ∂unitaryHaar d) = 1 := by
      have hinner : ∀ p : Fin d,
          ∑ q : Fin d, (∫ U, U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r) ∂unitaryHaar d) =
          ∫ U, ∑ q : Fin d, U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r) ∂unitaryHaar d :=
        fun p ↦ (integral_finsetSum univ fun q _ ↦ hint2 p q).symm
      simp_rw [hinner]
      rw [← integral_finsetSum univ fun p _ ↦ int_sum univ _ fun q _ ↦ hint2 p q]
      simp_rw [hone]
      rw [integral_const, probReal_univ, one_smul]
    have hsplit : ∑ p : Fin d, ∑ q : Fin d,
        (∫ U, U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r) ∂unitaryHaar d) =
        (d : ℂ) * a + (d : ℂ) * ((d : ℂ) - 1) * b := by
      have hrow : ∀ p : Fin d, ∑ q : Fin d,
          (∫ U, U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r) ∂unitaryHaar d) =
          a + ((d : ℂ) - 1) * b := fun p ↦ by
        rw [← Finset.add_sum_erase univ _ (Finset.mem_univ p), hdiag_eq p]
        congr 1
        have hsum_er : ∑ q ∈ univ.erase p,
            (∫ U, U.1 p r * star (U.1 p r) * U.1 q r * star (U.1 q r) ∂unitaryHaar d) =
            ∑ _q ∈ univ.erase p, b :=
          Finset.sum_congr rfl fun q hq ↦ hoff_eq p q (Finset.ne_of_mem_erase hq).symm
        rw [hsum_er, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ p),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub hd, Nat.cast_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [← hsplit, hsum_int]
  have hb_val : b = ((d : ℂ) * ((d : ℂ) + 1))⁻¹ := by
    have hmul : (d : ℂ) * ((d : ℂ) + 1) * b = 1 := by
      linear_combination hnorm_eq - (d : ℂ) * ha_eq_2b
    exact eq_inv_of_mul_eq_one_right hmul
  have ha_val : a = 2 / ((d : ℂ) * ((d : ℂ) + 1)) := by
    rw [ha_eq_2b, hb_val, div_eq_mul_inv]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hik : i = k
    · subst hik
      simp only [and_self, ite_true]
      rw [hdiag_eq i, ha_val]; ring
    · rw [hoff_eq i k hik, hb_val]
      simp [hik, one_div]
  · by_cases hik : i = k
    · subst hik
      simp only [and_self, ite_true]
      rw [hdiag_eq i, ha_val]; ring
    · have hcomm : (∫ U, U.1 i r * star (U.1 k r) * U.1 k r * star (U.1 i r) ∂unitaryHaar d) =
          ∫ U, U.1 i r * star (U.1 i r) * U.1 k r * star (U.1 k r) ∂unitaryHaar d :=
        integral_congr_ae (ae_of_all _ fun U ↦ by ring)
      rw [hcomm, hoff_eq i k hik, hb_val]
      simp [hik, one_div]

/-- **Exact fourth moment across two distinct Haar columns (`r ≠ s`)**:
for `2 ≤ d` and `r ≠ s`,
`∫ U, U i r * star (U j r) * U k s * star (U l s) =
  (d * δ_{ij} δ_{kl} - δ_{il} δ_{kj}) / (d * (d² - 1))`. -/
theorem haar_distinct_col_fourth_moment {d : ℕ} (hd : 2 ≤ d) (i j k l r s : Fin d) (hrs : r ≠ s) :
    (∫ U, (U : Matrix (Fin d) (Fin d) ℂ) i r * star ((U : Matrix (Fin d) (Fin d) ℂ) j r) *
        (U : Matrix (Fin d) (Fin d) ℂ) k s * star ((U : Matrix (Fin d) (Fin d) ℂ) l s)
      ∂unitaryHaar d) =
      ((d : ℂ) * (if i = j ∧ k = l then (1 : ℂ) else 0) -
        (if i = l ∧ k = j then (1 : ℂ) else 0)) /
        ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by
  have hd_pos : 0 < d := by omega
  have hsame : ∀ s' : Fin d, r ≠ s' →
      (∫ U, U.1 i r * star (U.1 j r) * U.1 k s' * star (U.1 l s') ∂unitaryHaar d) =
      (∫ U, U.1 i r * star (U.1 j r) * U.1 k s * star (U.1 l s) ∂unitaryHaar d) :=
    fun s' hrs' ↦ by
      let σ := Equiv.swap s' s
      have hinv := integral_unitaryHaar_mul_right (permUnitary σ)
        (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
          U.1 i r * star (U.1 j r) * U.1 k s' * star (U.1 l s'))
      have hσr : σ.symm r = r := by
        simp only [σ, Equiv.symm_swap]
        exact Equiv.swap_apply_of_ne_of_ne hrs' hrs
      have hσs : σ.symm s' = s := by simp [σ]
      have heqr : ∀ (p : Fin d) (U : Matrix.unitaryGroup (Fin d) ℂ),
          ((U * permUnitary σ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) p r =
            U.1 p r := fun p U ↦ by rw [mul_permUnitary_apply, hσr]
      have heqs : ∀ (p : Fin d) (U : Matrix.unitaryGroup (Fin d) ℂ),
          ((U * permUnitary σ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) p s' =
            U.1 p s := fun p U ↦ by rw [mul_permUnitary_apply, hσs]
      simp_rw [heqr, heqs] at hinv
      exact hinv.symm
  have hsum_all : ∑ t : Fin d,
      (∫ U, U.1 i r * star (U.1 j r) * U.1 k t * star (U.1 l t) ∂unitaryHaar d) =
      (if k = l then (1 : ℂ) else 0) * (if i = j then ((d : ℂ)⁻¹) else 0) := by
    rw [← integral_finsetSum]
    · have hrow : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          ∑ t : Fin d, U.1 i r * star (U.1 j r) * U.1 k t * star (U.1 l t) =
            (if k = l then (1 : ℂ) else 0) * (U.1 i r * star (U.1 j r)) := fun U ↦ by
        have h1 : ∑ t : Fin d, U.1 k t * star (U.1 l t) = if k = l then 1 else 0 := by
          have hu : (U.1 * U.1ᴴ) k l = if k = l then 1 else 0 := by
            rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2,
              Matrix.one_apply]
          rw [Matrix.mul_apply] at hu
          simpa only [Matrix.conjTranspose_apply] using hu
        calc ∑ t : Fin d, U.1 i r * star (U.1 j r) * U.1 k t * star (U.1 l t)
            = (U.1 i r * star (U.1 j r)) * ∑ t : Fin d, U.1 k t * star (U.1 l t) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
          _ = (if k = l then (1 : ℂ) else 0) * (U.1 i r * star (U.1 j r)) := by
              rw [h1, mul_comm]
      simp_rw [hrow, integral_const_mul]
      rw [haar_entry_mul_conj i r j r]
      simp
    · intro t _
      exact integrable_of_continuous_unitaryHaar <|
        (((continuous_unitary_entry i r).mul
            (continuous_star.comp (continuous_unitary_entry j r))).mul
          (continuous_unitary_entry k t)).mul (continuous_star.comp (continuous_unitary_entry l t))
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ r)] at hsum_all
  have hsum_er : ∑ t ∈ univ.erase r,
      (∫ U, U.1 i r * star (U.1 j r) * U.1 k t * star (U.1 l t) ∂unitaryHaar d) =
      ((d : ℂ) - 1) *
        (∫ U, U.1 i r * star (U.1 j r) * U.1 k s * star (U.1 l s) ∂unitaryHaar d) := by
    have heq : ∑ t ∈ univ.erase r,
        (∫ U, U.1 i r * star (U.1 j r) * U.1 k t * star (U.1 l t) ∂unitaryHaar d) =
        ∑ _t ∈ univ.erase r,
          (∫ U, U.1 i r * star (U.1 j r) * U.1 k s * star (U.1 l s) ∂unitaryHaar d) :=
      Finset.sum_congr rfl fun t ht ↦ hsame t (Finset.ne_of_mem_erase ht).symm
    rw [heq, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hd_pos, Nat.cast_one]
  rw [hsum_er, haar_col_fourth_moment hd_pos i j k l r] at hsum_all
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd1_ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  have hdm1_ne : (d : ℂ) - 1 ≠ 0 := by
    intro h
    have h1 : (d : ℂ) = 1 := sub_eq_zero.mp h
    have : d = 1 := by exact_mod_cast h1
    omega
  have hdiff : ((d : ℂ) - 1) *
      (∫ U, U.1 i r * star (U.1 j r) * U.1 k s * star (U.1 l s) ∂unitaryHaar d) =
      ((d : ℂ) * (if i = j ∧ k = l then (1 : ℂ) else 0) -
        (if i = l ∧ k = j then (1 : ℂ) else 0)) / ((d : ℂ) * ((d : ℂ) + 1)) := by
    have hkl : (if k = l then (1 : ℂ) else 0) * (if i = j then ((d : ℂ)⁻¹) else 0) =
        (if i = j ∧ k = l then (1 : ℂ) else 0) / (d : ℂ) := by
      by_cases hij : i = j <;> by_cases hkl' : k = l <;> simp [hij, hkl', div_eq_mul_inv]
    rw [hkl] at hsum_all
    have hsub : ((d : ℂ) - 1) *
        (∫ U, U.1 i r * star (U.1 j r) * U.1 k s * star (U.1 l s) ∂unitaryHaar d) =
        (if i = j ∧ k = l then (1 : ℂ) else 0) / (d : ℂ) -
        ((if i = j ∧ k = l then (1 : ℂ) else 0) + (if i = l ∧ k = j then (1 : ℂ) else 0)) /
          ((d : ℂ) * ((d : ℂ) + 1)) := eq_sub_of_add_eq' hsum_all
    rw [hsub]
    field_simp [hd_ne, hd1_ne]
    ring
  have hden : (d : ℂ) * ((d : ℂ) ^ 2 - 1) = (d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) - 1) := by ring
  rw [hden]
  apply mul_left_cancel₀ hdm1_ne
  rw [hdiff]
  field_simp [hd_ne, hd1_ne, hdm1_ne]

/-- **Exact Haar conjugation second moment for a Hermitian matrix `A`**:
for `2 ≤ d`, Hermitian `A : Matrix (Fin d) (Fin d) ℂ`, and any `a b c e : Fin d`,
`∫ U, (U A Uᴴ) a b * (U A Uᴴ) c e =
  ((d (Tr A)² - Tr(A²)) δ_{ab} δ_{ce} + (d Tr(A²) - (Tr A)²) δ_{ae} δ_{cb}) / (d (d² - 1))`. -/
theorem haar_conj_sq_entry {d : ℕ} (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (a b c e : Fin d) :
    (∫ U, (U.1 * A * U.1ᴴ) a b * (U.1 * A * U.1ᴴ) c e ∂unitaryHaar d) =
      (((d : ℂ) * A.trace ^ 2 - (A * A).trace) * (if a = b ∧ c = e then (1 : ℂ) else 0) +
        ((d : ℂ) * (A * A).trace - A.trace ^ 2) * (if a = e ∧ c = b then (1 : ℂ) else 0)) /
        ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by
  have hd_pos : 0 < d := by omega
  let W : Matrix.unitaryGroup (Fin d) ℂ := hA.eigenvectorUnitary
  let lam : Fin d → ℂ := fun r ↦ (hA.eigenvalues r : ℂ)
  have hspec : A = W.1 * Matrix.diagonal lam * W.1ᴴ := by
    have hs := hA.spectral_theorem
    simpa only [W, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose, RCLike.ofReal_eq_complex_ofReal] using hs
  have htr : A.trace = ∑ r : Fin d, lam r := by
    rw [hA.trace_eq_sum_eigenvalues]
    simp only [lam, RCLike.ofReal_eq_complex_ofReal]
  have htr2 : (A * A).trace = ∑ r : Fin d, lam r ^ 2 := by
    rw [hspec]
    have hWW : W.1ᴴ * W.1 = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp W.2]
    have hmul : (W.1 * Matrix.diagonal lam * W.1ᴴ) * (W.1 * Matrix.diagonal lam * W.1ᴴ) =
        W.1 * Matrix.diagonal (fun r ↦ lam r ^ 2) * W.1ᴴ := by
      calc (W.1 * Matrix.diagonal lam * W.1ᴴ) * (W.1 * Matrix.diagonal lam * W.1ᴴ)
          = W.1 * Matrix.diagonal lam * (W.1ᴴ * W.1) * Matrix.diagonal lam * W.1ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = W.1 * (Matrix.diagonal lam * Matrix.diagonal lam) * W.1ᴴ := by
            rw [hWW, Matrix.mul_one, Matrix.mul_assoc W.1]
        _ = W.1 * Matrix.diagonal (fun r ↦ lam r ^ 2) * W.1ᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hsq : (fun i ↦ lam i * lam i) = fun r ↦ lam r ^ 2 := funext fun r ↦ (sq _).symm
            rw [hsq]
    rw [hmul, Matrix.trace_mul_cycle, hWW, Matrix.one_mul, Matrix.trace_diagonal]
  have hred : (∫ U, (U.1 * A * U.1ᴴ) a b * (U.1 * A * U.1ᴴ) c e ∂unitaryHaar d) =
      ∫ U, (U.1 * Matrix.diagonal lam * U.1ᴴ) a b *
        (U.1 * Matrix.diagonal lam * U.1ᴴ) c e ∂unitaryHaar d := by
    have hinv := integral_unitaryHaar_mul_right W
      (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
        (U.1 * Matrix.diagonal lam * U.1ᴴ) a b * (U.1 * Matrix.diagonal lam * U.1ᴴ) c e)
    rw [← hinv]
    refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    have hconj : ((U * W : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal lam *
        ((U * W : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)ᴴ = U.1 * A * U.1ᴴ := by
      change (U.1 * W.1) * Matrix.diagonal lam * (U.1 * W.1)ᴴ = U.1 * A * U.1ᴴ
      rw [Matrix.conjTranspose_mul, hspec]
      simp only [Matrix.mul_assoc]
    dsimp only
    rw [hconj]
  rw [hred]
  have hentry : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (p q : Fin d),
      (U.1 * Matrix.diagonal lam * U.1ᴴ) p q = ∑ r : Fin d, lam r * (U.1 p r * star (U.1 q r)) := by
    intro U p q
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    ring
  have hprod : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (U.1 * Matrix.diagonal lam * U.1ᴴ) a b * (U.1 * Matrix.diagonal lam * U.1ᴴ) c e =
      ∑ r : Fin d, ∑ s : Fin d,
        (lam r * lam s) * (U.1 a r * star (U.1 b r) * U.1 c s * star (U.1 e s)) := fun U ↦ by
    rw [hentry U a b, hentry U c e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hprod]
  have hint : ∀ r s : Fin d, Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      (lam r * lam s) * (U.1 a r * star (U.1 b r) * U.1 c s * star (U.1 e s)))
      (unitaryHaar d) := fun r s ↦
    integrable_of_continuous_unitaryHaar <| continuous_const.mul <|
      (((continuous_unitary_entry a r).mul
          (continuous_star.comp (continuous_unitary_entry b r))).mul
        (continuous_unitary_entry c s)).mul (continuous_star.comp (continuous_unitary_entry e s))
  rw [integral_finsetSum univ fun r _ ↦ int_sum univ _ fun s _ ↦ hint r s]
  have hinner : ∀ r : Fin d,
      (∫ U, ∑ s : Fin d, (lam r * lam s) *
        (U.1 a r * star (U.1 b r) * U.1 c s * star (U.1 e s)) ∂unitaryHaar d) =
      ∑ s : Fin d, (lam r * lam s) *
        (∫ U, U.1 a r * star (U.1 b r) * U.1 c s * star (U.1 e s) ∂unitaryHaar d) := fun r ↦ by
    rw [integral_finsetSum univ fun s _ ↦ hint r s]
    exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  simp_rw [hinner]
  let C1 : ℂ := ((if a = b ∧ c = e then (1 : ℂ) else 0) + (if a = e ∧ c = b then (1 : ℂ) else 0)) /
      ((d : ℂ) * ((d : ℂ) + 1))
  let C2 : ℂ := ((d : ℂ) * (if a = b ∧ c = e then (1 : ℂ) else 0) -
      (if a = e ∧ c = b then (1 : ℂ) else 0)) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))
  have heval : ∀ r s : Fin d,
      (∫ U, U.1 a r * star (U.1 b r) * U.1 c s * star (U.1 e s) ∂unitaryHaar d) =
        if r = s then C1 else C2 := fun r s ↦ by
    by_cases hrs : r = s
    · subst hrs; simp only [ite_true]; exact haar_col_fourth_moment hd_pos a b c e r
    · simp only [hrs, ite_false]; exact haar_distinct_col_fourth_moment hd a b c e r s hrs
  simp_rw [heval]
  have hsum_split : ∑ r : Fin d, ∑ s : Fin d, (lam r * lam s) * (if r = s then C1 else C2) =
      (∑ r : Fin d, lam r ^ 2) * C1 + ((∑ r : Fin d, lam r) ^ 2 - ∑ r : Fin d, lam r ^ 2) * C2 := by
    have hrow : ∀ r : Fin d,
        ∑ s : Fin d, (lam r * lam s) * (if r = s then C1 else C2) =
        lam r ^ 2 * C1 + (lam r * (∑ s : Fin d, lam s) - lam r ^ 2) * C2 := fun r ↦ by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ r)]
      simp only [ite_true, sq]
      congr 1
      have her : ∑ s ∈ univ.erase r, (lam r * lam s) * (if r = s then C1 else C2) =
          (lam r * ∑ s ∈ univ.erase r, lam s) * C2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp [(Finset.ne_of_mem_erase hs).symm]
      rw [her]
      congr 1
      have htot : lam r + ∑ s ∈ univ.erase r, lam s = ∑ s : Fin d, lam s :=
        Finset.add_sum_erase univ lam (Finset.mem_univ r)
      linear_combination lam r * htot
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 2
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  rw [hsum_split, ← htr, ← htr2]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd1_ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  have hdm1_ne : (d : ℂ) - 1 ≠ 0 := by
    intro h; have h1 : (d : ℂ) = 1 := sub_eq_zero.mp h
    have : d = 1 := by exact_mod_cast h1
    omega
  have hd2_ne : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℂ) ^ 2 - 1 = ((d : ℂ) + 1) * ((d : ℂ) - 1) := by ring
    rw [this]; exact mul_ne_zero hd1_ne hdm1_ne
  simp only [C1, C2]
  field_simp [hd_ne, hd1_ne, hd2_ne]
  ring

end HaarMoments

section PaperLemmas34_35

/-- The Haar-random unit vector `|φ⟩ = U |0⟩` (first column of a unitary `U`). -/
noncomputable def haarPureVec (d : ℕ) (hd : 0 < d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ) i ⟨0, hd⟩)

/-- `haarPureVec d hd U` has unit Euclidean norm. -/
theorem norm_haarPureVec {d : ℕ} (hd : 0 < d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ‖haarPureVec d hd U‖ = 1 := by
  have hsq : ‖haarPureVec d hd U‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (U.1ᴴ * U.1) ⟨0, hd⟩ ⟨0, hd⟩ = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.one_apply_eq]
    have hre := congrArg Complex.re h1
    rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [haarPureVec, WithLp.ofLp_toLp, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  nlinarith [norm_nonneg (haarPureVec d hd U)]

/-- The Haar-random rank-1 pure state `|φ⟩⟨φ|`. -/
noncomputable def haarPureState (d : ℕ) (hd : 0 < d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Cslib.Quantum.pureState (haarPureVec d hd U)

/-- Entry formula for `haarPureState`. -/
theorem haarPureState_apply {d : ℕ} (hd : 0 < d) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin d) :
    haarPureState d hd U i j =
      (U : Matrix (Fin d) (Fin d) ℂ) i ⟨0, hd⟩ *
        star ((U : Matrix (Fin d) (Fin d) ℂ) j ⟨0, hd⟩) := by
  rw [haarPureState, Cslib.Quantum.pureState_apply]
  simp [haarPureVec]

/-- `haarPureState d hd U` is a valid density matrix. -/
theorem isDensityMatrix_haarPureState {d : ℕ} (hd : 0 < d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    IsDensityMatrix (haarPureState d hd U) :=
  Cslib.Quantum.isDensityMatrix_pureState (norm_haarPureVec hd U)

/-- Continuity of `U ↦ haarPureState d hd U`. -/
theorem continuous_haarPureState {d : ℕ} (hd : 0 < d) :
    Continuous (haarPureState d hd) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ haarPureState d hd U i j) =
      fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ (U : Matrix (Fin d) (Fin d) ℂ) i ⟨0, hd⟩ *
        star ((U : Matrix (Fin d) (Fin d) ℂ) j ⟨0, hd⟩) :=
    funext fun U ↦ haarPureState_apply hd U i j
  rw [heq]
  exact (continuous_unitary_entry i ⟨0, hd⟩).mul
    (continuous_star.comp (continuous_unitary_entry j ⟨0, hd⟩))

/-- **Lemma 3.4 (`lem: exJ`, `main.tex:655-690`)**:
for any quantum channel `N : QuantumChannel din dout` with `0 < din`, the Choi state satisfies
`choiState N = (din + 1) • E_{U ~ Haar}[|φ⟩⟨φ|ᵀ ⊗ N(|φ⟩⟨φ|)] - I ⊗ N(I / din)`. -/
theorem choiState_eq_haar_expectation {din dout : ℕ} (hd : 0 < din)
    (N : QuantumChannel din dout) :
    choiState N =
      ((din + 1 : ℝ) •
        ∫ U, ((haarPureState din hd U)ᵀ ⊗ₖ N (haarPureState din hd U)) ∂unitaryHaar din) -
      (1 : Matrix (Fin din) (Fin din) ℂ) ⊗ₖ N (((din : ℂ)⁻¹) • 1) := by
  have hcont_N : Continuous (fun X : Matrix (Fin din) (Fin din) ℂ ↦ N X) :=
    N.toLinearMap.continuous_of_finiteDimensional
  have hcont_int : Continuous (fun U : Matrix.unitaryGroup (Fin din) ℂ ↦
      (haarPureState din hd U)ᵀ ⊗ₖ N (haarPureState din hd U)) := by
    refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
    have heq : (fun U : Matrix.unitaryGroup (Fin din) ℂ ↦
          ((haarPureState din hd U)ᵀ ⊗ₖ N (haarPureState din hd U)) p q) =
        fun U : Matrix.unitaryGroup (Fin din) ℂ ↦
          haarPureState din hd U q.1 p.1 * N (haarPureState din hd U) p.2 q.2 :=
      funext fun U ↦ by simp [Matrix.kroneckerMap_apply]
    rw [heq]
    exact (((continuous_apply p.1).comp ((continuous_apply q.1).comp
      (continuous_haarPureState hd))).mul
      ((continuous_apply q.2).comp ((continuous_apply p.2).comp
        (hcont_N.comp (continuous_haarPureState hd)))))
  have hint : Integrable (fun U : Matrix.unitaryGroup (Fin din) ℂ ↦
      (haarPureState din hd U)ᵀ ⊗ₖ N (haarPureState din hd U)) (unitaryHaar din) :=
    integrable_of_continuous_unitaryHaar hcont_int
  ext ⟨a, b⟩ ⟨c, e⟩
  have heval : (∫ U, ((haarPureState din hd U)ᵀ ⊗ₖ N (haarPureState din hd U))
      ∂unitaryHaar din) (a, b) (c, e) =
      ∫ U, ((haarPureState din hd U)ᵀ ⊗ₖ N (haarPureState din hd U)) (a, b) (c, e)
        ∂unitaryHaar din :=
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      { toFun := fun M : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦ M (a, b) (c, e)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }).integral_comp_comm hint).symm
  have hN_expand : ∀ X : Matrix (Fin din) (Fin din) ℂ,
      N X b e = ∑ r : Fin din, ∑ s : Fin din, X r s * N (Matrix.single r s (1 : ℂ)) b e := by
    intro X
    have hsingle : ∀ r s : Fin din,
        Matrix.single r s (X r s) = X r s • Matrix.single r s (1 : ℂ) :=
      fun r s ↦ by ext i j; simp [Matrix.single_apply]
    change N.toLinearMap X b e = _
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp_rw [hsingle, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hint_rs : ∀ r s : Fin din, Integrable (fun U : Matrix.unitaryGroup (Fin din) ℂ ↦
      (U.1 c ⟨0, hd⟩ * star (U.1 a ⟨0, hd⟩) * U.1 r ⟨0, hd⟩ * star (U.1 s ⟨0, hd⟩)) *
        N (Matrix.single r s (1 : ℂ)) b e) (unitaryHaar din) := fun r s ↦
    integrable_of_continuous_unitaryHaar <|
      ((((continuous_unitary_entry c ⟨0, hd⟩).mul
          (continuous_star.comp (continuous_unitary_entry a ⟨0, hd⟩))).mul
        (continuous_unitary_entry r ⟨0, hd⟩)).mul
        (continuous_star.comp (continuous_unitary_entry s ⟨0, hd⟩))).mul continuous_const
  have hI_eval : (∫ U, ((haarPureState din hd U)ᵀ ⊗ₖ N (haarPureState din hd U)) (a, b) (c, e)
      ∂unitaryHaar din) =
      (((din : ℂ) * ((din : ℂ) + 1))⁻¹) *
        ((if a = c then (1 : ℂ) else 0) * N 1 b e + N (Matrix.single a c (1 : ℂ)) b e) := by
    have hrew : ∀ U : Matrix.unitaryGroup (Fin din) ℂ,
        ((haarPureState din hd U)ᵀ ⊗ₖ N (haarPureState din hd U)) (a, b) (c, e) =
        ∑ r : Fin din, ∑ s : Fin din,
          (U.1 c ⟨0, hd⟩ * star (U.1 a ⟨0, hd⟩) * U.1 r ⟨0, hd⟩ * star (U.1 s ⟨0, hd⟩)) *
            N (Matrix.single r s (1 : ℂ)) b e := fun U ↦ by
      rw [Matrix.kroneckerMap_apply, Matrix.transpose_apply, hN_expand (haarPureState din hd U),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [haarPureState_apply, haarPureState_apply]
      ring
    simp_rw [hrew]
    rw [integral_finsetSum univ fun r _ ↦ int_sum univ _ fun s _ ↦ hint_rs r s]
    have hstep : ∑ r : Fin din,
        (∫ U, ∑ s : Fin din,
          (U.1 c ⟨0, hd⟩ * star (U.1 a ⟨0, hd⟩) * U.1 r ⟨0, hd⟩ * star (U.1 s ⟨0, hd⟩)) *
            N (Matrix.single r s (1 : ℂ)) b e ∂unitaryHaar din) =
        ∑ r : Fin din, ∑ s : Fin din,
          (((if c = a ∧ r = s then (1 : ℂ) else 0) + (if c = s ∧ r = a then (1 : ℂ) else 0)) /
            ((din : ℂ) * ((din : ℂ) + 1))) * N (Matrix.single r s (1 : ℂ)) b e := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finsetSum univ fun s _ ↦ hint_rs r s]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_mul_const, haar_col_fourth_moment hd c a r s ⟨0, hd⟩]
    rw [hstep]
    have h1_eq : (1 : Matrix (Fin din) (Fin din) ℂ) = ∑ r : Fin din, Matrix.single r r (1 : ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro r _ hri; simp [hri]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hN1 : N 1 b e = ∑ r : Fin din, N (Matrix.single r r (1 : ℂ)) b e := by
      change N.toLinearMap 1 b e = _
      conv_lhs => rw [h1_eq]
      rw [map_sum]; simp [Matrix.sum_apply]
    rw [hN1]
    have hsum_comb :
        ∑ r : Fin din, ∑ s : Fin din,
          (((if c = a ∧ r = s then (1 : ℂ) else 0) + (if c = s ∧ r = a then (1 : ℂ) else 0)) /
            ((din : ℂ) * ((din : ℂ) + 1))) * N (Matrix.single r s (1 : ℂ)) b e =
        (((din : ℂ) * ((din : ℂ) + 1))⁻¹) *
          ((if a = c then (1 : ℂ) else 0) * ∑ r : Fin din, N (Matrix.single r r (1 : ℂ)) b e +
            N (Matrix.single a c (1 : ℂ)) b e) := by
      have hsplit : ∀ r s : Fin din,
          (((if c = a ∧ r = s then (1 : ℂ) else 0) + (if c = s ∧ r = a then (1 : ℂ) else 0)) /
            ((din : ℂ) * ((din : ℂ) + 1))) * N (Matrix.single r s (1 : ℂ)) b e =
          (((din : ℂ) * ((din : ℂ) + 1))⁻¹) *
            ((if c = a ∧ r = s then N (Matrix.single r s (1 : ℂ)) b e else 0) +
             (if c = s ∧ r = a then N (Matrix.single r s (1 : ℂ)) b e else 0)) := fun r s ↦ by
        split_ifs <;> ring
      simp_rw [hsplit, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · by_cases hac : a = c <;> simp [hac, eq_comm]
        · intro s _ hsr; simp [Ne.symm hsr]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro s _ hsc; simp [Ne.symm hsc]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r _ hra
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          simp [hra]
        · intro h; exact (h (Finset.mem_univ _)).elim
    exact hsum_comb
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Complex.real_smul]
  rw [heval, hI_eval]
  have hN_smul : N (((din : ℂ)⁻¹) • (1 : Matrix (Fin din) (Fin din) ℂ)) b e =
      (din : ℂ)⁻¹ * N 1 b e := by
    change N.toLinearMap (((din : ℂ)⁻¹) • 1) b e = _
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]; rfl
  have hchoi : choiState N (a, b) (c, e) = ((din : ℂ)⁻¹) * N (Matrix.single a c (1 : ℂ)) b e := by
    rw [choiState_eq_choiMatrix, choiMatrix_apply]; rfl
  rw [hN_smul, hchoi]
  have hd_ne : (din : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd1_ne : (din : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero din)
  push_cast
  field_simp [hd_ne, hd1_ne]
  ring

/-- **Lemma 3.5 (`lem: ex`, `main.tex:692-712`)** (matrix form):
for `0 < d` and any matrix `ρ : Matrix (Fin d) (Fin d) ℂ` of trace `1`,
`E_{U ~ Haar}[∑ x, ⟨x|Uᴴ ρ U|x⟩ ((d + 1) U |x⟩⟨x| Uᴴ - I)] = ρ`. -/
theorem haar_measurement_unbiased {d : ℕ} (hd : 0 < d) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (htr : ρ.trace = 1) :
    (∫ U, (∑ x : Fin d, ((U.1ᴴ * ρ * U.1) x x) •
        (((d + 1 : ℝ) • (U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ)) - 1)) ∂unitaryHaar d) = ρ := by
  have hterm_kl : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (x k l : Fin d),
      (U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ) k l = U.1 k x * star (U.1 l x) := fun U x k l ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · simp [Matrix.conjTranspose_apply]
      · intro r _ hrx; simp [hrx.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hrx
      rw [Matrix.mul_apply]
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun s _ ↦ ?_) _
      simp [Ne.symm hrx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcont_term : ∀ x : Fin d, Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      ((U.1ᴴ * ρ * U.1) x x) • (((d + 1 : ℝ) • (U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ)) - 1)) := by
    intro x
    have hcoeff : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ (U.1ᴴ * ρ * U.1) x x) := by
      have heq : (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ (U.1ᴴ * ρ * U.1) x x) =
          fun U ↦ ∑ a : Fin d, ∑ b : Fin d, star (U.1 a x) * ρ a b * U.1 b x := by
        funext U
        simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
      rw [heq]
      exact cont_sum univ _ fun a _ ↦ cont_sum univ _ fun b _ ↦
        ((continuous_star.comp (continuous_unitary_entry a x)).mul continuous_const).mul
          (continuous_unitary_entry b x)
    have hmat : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
        ((d + 1 : ℝ) • (U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ)) - 1) := by
      have hproj : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
          U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ) := by
        refine continuous_pi fun k ↦ continuous_pi fun l ↦ ?_
        have heq : (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
            (U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ) k l) =
            fun U ↦ U.1 k x * star (U.1 l x) := funext fun U ↦ hterm_kl U x k l
        rw [heq]
        exact (continuous_unitary_entry k x).mul
          (continuous_star.comp (continuous_unitary_entry l x))
      exact (hproj.const_smul (d + 1 : ℝ)).sub continuous_const
    exact hcoeff.smul hmat
  have hint : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      ∑ x : Fin d, ((U.1ᴴ * ρ * U.1) x x) •
        (((d + 1 : ℝ) • (U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ)) - 1)) (unitaryHaar d) :=
    int_sum univ _ fun x _ ↦ integrable_of_continuous_unitaryHaar (hcont_term x)
  ext k l
  have heval : (∫ U, (∑ x : Fin d, ((U.1ᴴ * ρ * U.1) x x) •
      (((d + 1 : ℝ) • (U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ)) - 1)) ∂unitaryHaar d) k l =
      ∫ U, (∑ x : Fin d, ((U.1ᴴ * ρ * U.1) x x) •
        (((d + 1 : ℝ) • (U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ)) - 1)) k l ∂unitaryHaar d :=
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      { toFun := fun M : Matrix (Fin d) (Fin d) ℂ ↦ M k l
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }).integral_comp_comm hint).symm
  rw [heval]
  have htr_U : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∑ x : Fin d, (U.1ᴴ * ρ * U.1) x x = 1 := by
    intro U
    have h1 : (U.1ᴴ * ρ * U.1).trace = ρ.trace := by
      rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.one_mul]
    rw [← htr, ← h1]; rfl
  have hcoeff_eq : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d),
      (U.1ᴴ * ρ * U.1) x x = ∑ a : Fin d, ∑ b : Fin d, ρ a b * (U.1 b x * star (U.1 a x)) := by
    intro U x
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hintegrand : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∑ x : Fin d, ((U.1ᴴ * ρ * U.1) x x) •
        (((d + 1 : ℝ) • (U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ)) - 1)) k l =
      ((d : ℂ) + 1) * (∑ x : Fin d, ∑ a : Fin d, ∑ b : Fin d,
          ρ a b * (U.1 k x * star (U.1 l x) * U.1 b x * star (U.1 a x))) -
        (if k = l then (1 : ℂ) else 0) := fun U ↦ by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul, Complex.real_smul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hterm_kl U x k l, hcoeff_eq U x, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    · rw [← Finset.sum_mul, htr_U U, one_mul]
  simp_rw [hintegrand]
  have hint_xab : ∀ x a b : Fin d, Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      ρ a b * (U.1 k x * star (U.1 l x) * U.1 b x * star (U.1 a x))) (unitaryHaar d) :=
    fun x a b ↦ integrable_of_continuous_unitaryHaar <| continuous_const.mul <|
      (((continuous_unitary_entry k x).mul
          (continuous_star.comp (continuous_unitary_entry l x))).mul
        (continuous_unitary_entry b x)).mul (continuous_star.comp (continuous_unitary_entry a x))
  have hint_sum : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      ((d : ℂ) + 1) * (∑ x : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        ρ a b * (U.1 k x * star (U.1 l x) * U.1 b x * star (U.1 a x)))) (unitaryHaar d) :=
    (int_sum univ _ fun x _ ↦ int_sum univ _ fun a _ ↦
      int_sum univ _ fun b _ ↦ hint_xab x a b).const_mul _
  rw [integral_sub hint_sum (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  rw [integral_finsetSum univ fun x _ ↦ int_sum univ _ fun a _ ↦
    int_sum univ _ fun b _ ↦ hint_xab x a b]
  have hinner : ∀ x : Fin d,
      (∫ U, ∑ a : Fin d, ∑ b : Fin d,
        ρ a b * (U.1 k x * star (U.1 l x) * U.1 b x * star (U.1 a x)) ∂unitaryHaar d) =
      ((if k = l then (1 : ℂ) else 0) + ρ k l) / ((d : ℂ) * ((d : ℂ) + 1)) := fun x ↦ by
    rw [integral_finsetSum univ fun a _ ↦ int_sum univ _ fun b _ ↦ hint_xab x a b]
    have hstep : ∑ a : Fin d,
        (∫ U, ∑ b : Fin d,
          ρ a b * (U.1 k x * star (U.1 l x) * U.1 b x * star (U.1 a x)) ∂unitaryHaar d) =
        ∑ a : Fin d, ∑ b : Fin d,
          ρ a b * (((if k = l ∧ b = a then (1 : ℂ) else 0) +
            (if k = a ∧ b = l then (1 : ℂ) else 0)) / ((d : ℂ) * ((d : ℂ) + 1))) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum univ fun b _ ↦ hint_xab x a b]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul, haar_col_fourth_moment hd k l b a x]
    rw [hstep]
    have hsum_ab : ∑ a : Fin d, ∑ b : Fin d,
        ρ a b * (((if k = l ∧ b = a then (1 : ℂ) else 0) +
          (if k = a ∧ b = l then (1 : ℂ) else 0)) / ((d : ℂ) * ((d : ℂ) + 1))) =
        ((if k = l then (1 : ℂ) else 0) * ρ.trace + ρ k l) / ((d : ℂ) * ((d : ℂ) + 1)) := by
      have hfactor : ∀ a b : Fin d,
          ρ a b * (((if k = l ∧ b = a then (1 : ℂ) else 0) +
            (if k = a ∧ b = l then (1 : ℂ) else 0)) / ((d : ℂ) * ((d : ℂ) + 1))) =
          ((if k = l ∧ b = a then ρ a b else 0) + (if k = a ∧ b = l then ρ a b else 0)) /
            ((d : ℂ) * ((d : ℂ) + 1)) := fun a b ↦ by split_ifs <;> ring
      simp_rw [hfactor, ← Finset.sum_div]
      congr 1
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · change ∑ a : Fin d, ∑ b : Fin d, (if k = l ∧ b = a then ρ a b else 0) =
            (if k = l then (1 : ℂ) else 0) * ∑ a : Fin d, ρ a a
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · by_cases hkl : k = l <;> simp [hkl]
        · intro b _ hba; simp [hba]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single l]
          · simp
          · intro b _ hbl; simp [hbl]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a _ hak
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [Ne.symm hak]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_ab, htr, mul_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd1_ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  field_simp [hd_ne, hd1_ne]
  ring

/-- The Haar-rotated computational-basis POVM `{U |x⟩⟨x| Uᴴ}_{x ∈ Fin d}`. -/
noncomputable def rotatedBasisPOVM {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    POVM (Fin d) (Fin d) :=
  (POVM.basis (ι := Fin d)).comap U.1ᴴ (by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem U.2)

/-- Born probability formula for `rotatedBasisPOVM U`: `Re ((Uᴴ ρ U)_{x,x})`. -/
theorem densityProb_rotatedBasisPOVM {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (x : Fin d) :
    POVM.densityProb (rotatedBasisPOVM U) ρ x = ((U.1ᴴ * ρ * U.1) x x).re := by
  rw [rotatedBasisPOVM, POVM.densityProb_comap, POVM.densityProb_basis,
    Cslib.Quantum.densityConj_apply, Matrix.conjTranspose_conjTranspose]

/-- **Lemma 3.5 (`lem: ex`, `main.tex:692-712`)** (POVM probability form):
for a density matrix `ρ`, the Haar-rotated computational basis estimator is unbiased for `ρ`. -/
theorem haar_povm_measurement_unbiased {d : ℕ} (hd : 0 < d) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) :
    (∫ U, (∑ x : Fin d,
        (POVM.densityProb (rotatedBasisPOVM U) ρ x : ℂ) •
          (((d + 1 : ℝ) • (U.1 * Matrix.single x x (1 : ℂ) * U.1ᴴ)) - 1)) ∂unitaryHaar d) = ρ := by
  have hprob_eq : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d),
      (POVM.densityProb (rotatedBasisPOVM U) ρ x : ℂ) = (U.1ᴴ * ρ * U.1) x x := by
    intro U x
    have hreal : (U.1ᴴ * ρ * U.1) x x = (((U.1ᴴ * ρ * U.1) x x).re : ℂ) := by
      have hH : (U.1ᴴ * ρ * U.1).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hρ.1.isHermitian.eq, Matrix.mul_assoc]
      have him : ((U.1ᴴ * ρ * U.1) x x).im = 0 := by
        have hdiag := congrFun (congrFun hH.eq x) x
        rw [Matrix.conjTranspose_apply, Complex.star_def] at hdiag
        have := congrArg Complex.im hdiag
        simp only [Complex.conj_im] at this
        linarith
      exact Complex.ext rfl (by simp [him])
    rw [hreal, densityProb_rotatedBasisPOVM]
  simp_rw [hprob_eq]
  exact haar_measurement_unbiased hd hρ.2

end PaperLemmas34_35

end Papers.arxiv_2301_12925
