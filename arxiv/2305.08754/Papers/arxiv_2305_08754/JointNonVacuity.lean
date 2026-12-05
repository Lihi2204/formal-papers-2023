module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Qua Nguyen, Taejoon Kim, "On the
   Stability of Approximate Message Passing with Independent Measurement Ensembles",
   arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_08754.AMPAlgorithm
public import Papers.arxiv_2305_08754.ControlledFunctions
public import Papers.arxiv_2305_08754.EmpiricalStatistics
public import Papers.arxiv_2305_08754.MeasurementMatrix
public import Papers.arxiv_2305_08754.SingleMatrixSE
public import Papers.arxiv_2305_08754.Theorem1Refutations
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Joint Non-Vacuity Witness for Standing Hypotheses

This module proves `exists_standing_hypotheses_joint_inhabited`, a public non-vacuity `theorem`
showing that all Sections I–III standing hypotheses of Dang Qua Nguyen and Taejoon Kim, *"On the
Stability of Approximate Message Passing with Independent Measurement Ensembles"*
(`arXiv:2305.08754v4`), are simultaneously satisfied under standard Lean axioms on genuine canonical
carriers for both an orthogonally invariant ensemble $\mathbf{A}_G \in \mathcal{I} \cap
\mathcal{R}$ (scaled i.i.d. Gaussian) and a non-invariant ensemble $\mathbf{A}_R \in \mathcal{I}
\setminus \mathcal{R}$ (scaled i.i.d. Rademacher), including mutual independence across
$(\mathbf{A}_G, \mathbf{A}_R, \mathbf{x}_0, \mathbf{w})$, strictly positive limiting norm
$\sigma_0 > 0$, and strictly positive state-evolution sequences $\sigma_t > 0$ and $\tau_t > 0$ for
every `t : ℕ`.
-/

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure rademacherMeasure_singleton
  integral_rademacherMeasure integrable_rademacherMeasure integral_id_rademacherMeasure
  integral_sq_gaussianReal)
open scoped ENNReal Matrix NNReal Topology

public section

private lemma isOrthogonallyInvariantMatrix_pullback
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀}
    {n N : ℕ} {B : Ω₀ → Matrix (Fin n) (Fin N) ℝ}
    (hB : IsOrthogonallyInvariantMatrix P₀ B) (hBm : Measurable B)
    {proj : Ω → Ω₀} (hmp : MeasurePreserving proj P P₀) :
    IsOrthogonallyInvariantMatrix P (fun ω ↦ B (proj ω)) := fun U V ↦ by
  let f : Matrix (Fin n) (Fin N) ℝ → Matrix (Fin n) (Fin N) ℝ := fun M ↦
    (U : Matrix (Fin n) (Fin n) ℝ) * M * (V : Matrix (Fin N) (Fin N) ℝ)
  have hf : Measurable f :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  refine ⟨(hf.comp (hBm.comp hmp.measurable)).aemeasurable,
    (hBm.comp hmp.measurable).aemeasurable, ?_⟩
  rw [show (fun ω ↦ f (B (proj ω))) = (f ∘ B) ∘ proj from rfl,
    ← Measure.map_map (hf.comp hBm) hmp.measurable, hmp.map_eq,
    show (fun ω ↦ B (proj ω)) = B ∘ proj from rfl,
    ← Measure.map_map hBm hmp.measurable, hmp.map_eq]
  exact (hB U V).map_eq

private noncomputable def blockRot45 (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i.val < 2 ∧ j.val < 2 then
      if i.val = 0 ∧ j.val = 0 then (Real.sqrt 2)⁻¹
      else if i.val = 0 ∧ j.val = 1 then (Real.sqrt 2)⁻¹
      else if i.val = 1 ∧ j.val = 0 then -(Real.sqrt 2)⁻¹
      else (Real.sqrt 2)⁻¹
    else if i = j then 1 else 0

private lemma blockRot45_eq_zero_of_lt_of_ge {n : ℕ} {i j : Fin (n + 2)}
    (hi : i.val < 2) (hj : ¬ j.val < 2) : blockRot45 n i j = 0 := by
  have hij : i ≠ j := fun h ↦ by subst h; exact hj hi
  simp only [blockRot45, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

private lemma blockRot45_eq_zero_of_ge_of_lt {n : ℕ} {i j : Fin (n + 2)}
    (hi : ¬ i.val < 2) (hj : j.val < 2) : blockRot45 n i j = 0 := by
  have hij : i ≠ j := fun h ↦ by subst h; exact hi hj
  simp only [blockRot45, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

private lemma blockRot45_eq_of_ge {n : ℕ} {i j : Fin (n + 2)} (hi : ¬ i.val < 2) :
    blockRot45 n i j = if i = j then 1 else 0 := by
  simp only [blockRot45, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi)]

private lemma blockRot45_f0_f0 (n : ℕ) :
    blockRot45 n ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ = (Real.sqrt 2)⁻¹ := by
  simp [blockRot45]

private lemma blockRot45_f0_f1 (n : ℕ) :
    blockRot45 n ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ = (Real.sqrt 2)⁻¹ := by
  simp [blockRot45]

private lemma blockRot45_f1_f0 (n : ℕ) :
    blockRot45 n ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ ⟨0, Nat.succ_pos _⟩ =
      -(Real.sqrt 2)⁻¹ := by
  simp [blockRot45]

private lemma blockRot45_f1_f1 (n : ℕ) :
    blockRot45 n ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
      ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ = (Real.sqrt 2)⁻¹ := by
  simp [blockRot45]

private lemma blockRot45_mem_orthogonalGroup (n : ℕ) :
    blockRot45 n ∈ Matrix.orthogonalGroup (Fin (n + 2)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  let f0 : Fin (n + 2) := ⟨0, Nat.succ_pos _⟩
  let f1 : Fin (n + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
  have hfilter : Finset.univ.filter (fun l : Fin (n + 2) ↦ l.val < 2) = {f0, f1} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, f0, f1]
    omega
  have hsplit_lt (g : Fin (n + 2) → ℝ) (hg : ∀ l : Fin (n + 2), ¬ l.val < 2 → g l = 0) :
      ∑ l : Fin (n + 2), g l = g f0 + g f1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin (n + 2) ↦ l.val < 2),
      hfilter, Finset.sum_pair (by intro h; simp [f0, f1] at h),
      Finset.sum_eq_zero (fun l hl ↦ hg l (Finset.mem_filter.mp hl).2), add_zero]
  have hf0_lt : f0.val < 2 := Nat.zero_lt_two
  have hf1_lt : f1.val < 2 := Nat.one_lt_two
  have hdiag (k : Fin (n + 2)) (hk : k.val < 2) :
      ∑ l : Fin (n + 2), blockRot45 n l k * blockRot45 n l k = 1 := by
    rw [hsplit_lt _ (fun l hl ↦ by rw [blockRot45_eq_zero_of_ge_of_lt hl hk, zero_mul])]
    have hk01 : k = f0 ∨ k = f1 := by
      rcases (by omega : k.val = 0 ∨ k.val = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases hk01 with rfl | rfl
    · rw [blockRot45_f0_f0, blockRot45_f1_f0, neg_mul_neg, hs2]; norm_num
    · rw [blockRot45_f0_f1, blockRot45_f1_f1, hs2]; norm_num
  have h01_sum : ∑ l : Fin (n + 2), blockRot45 n l f0 * blockRot45 n l f1 = 0 := by
    rw [hsplit_lt _ (fun l hl ↦ by
      rw [blockRot45_eq_zero_of_ge_of_lt hl hf0_lt, zero_mul])]
    rw [blockRot45_f0_f0, blockRot45_f0_f1, blockRot45_f1_f0, blockRot45_f1_f1]
    ring
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
  · have hi01 : i = f0 ∨ i = f1 := by
      rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    have hj01 : j = f0 ∨ j = f1 := by
      rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
    · simpa using hdiag f0 hf0_lt
    · simp only [Fin.ext_iff, f0, f1, zero_ne_one, ↓reduceIte]
      exact h01_sum
    · simp only [Fin.ext_iff, f0, f1, one_ne_zero, ↓reduceIte]
      simpa only [mul_comm] using h01_sum
    · simpa using hdiag f1 hf1_lt
  · have hij : i ≠ j := fun h ↦ by subst h; exact hj hi
    simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l.val < 2
    · rw [blockRot45_eq_zero_of_lt_of_ge hl hj, mul_zero]
    · rw [blockRot45_eq_zero_of_ge_of_lt hl hi, zero_mul]
  · have hij : i ≠ j := fun h ↦ by subst h; exact hi hj
    simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l.val < 2
    · rw [blockRot45_eq_zero_of_lt_of_ge hl hi, zero_mul]
    · rw [blockRot45_eq_zero_of_ge_of_lt hl hj, mul_zero]
  · by_cases hij : i = j
    · subst hij
      have hterm (l : Fin (n + 2)) :
          blockRot45 n l i * blockRot45 n l i = if l = i then 1 else 0 := by
        by_cases hl : l.val < 2
        · have hli : l ≠ i := fun h ↦ by subst h; exact hi hl
          simp [blockRot45_eq_zero_of_lt_of_ge hl hi, hli]
        · rw [blockRot45_eq_of_ge hl]
          split_ifs <;> norm_num
      simp_rw [hterm]
      simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : l.val < 2
      · rw [blockRot45_eq_zero_of_lt_of_ge hl hi, zero_mul]
      · rw [blockRot45_eq_of_ge hl, blockRot45_eq_of_ge hl]
        by_cases hli : l = i
        · subst hli; simp [hij]
        · simp [hli]

/-- Joint non-vacuity witness showing that all Sections I–III standing hypotheses of
`arXiv:2305.08754v4` are simultaneously inhabited on genuine canonical carriers for both an
orthogonally invariant ensemble `A_G ∈ I ∩ R` and a non-invariant ensemble `A_R ∈ I \ R`, mutual
independence across `(A_G N, A_R N, x₀ N, w N)`, `0 < σ₀`, and strictly positive state-evolution
sequences `seSigma` and `seTau` at every step `t : ℕ`. -/
theorem exists_standing_hypotheses_joint_inhabited :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n N_dim : ℕ → ℕ) (ρ α M_G M_R σ₀ C_q : ℝ)
      (A_G A_R : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
      (q₀ : (N : ℕ) → Fin (N_dim N) → ℝ)
      (x₀ : (N : ℕ) → Ω → Fin (N_dim N) → ℝ)
      (w : (N : ℕ) → Ω → Fin (n N) → ℝ)
      (f g : ℕ → ℝ → ℝ → ℝ) (μ_X0 μ_W : Measure ℝ),
      0 < ρ ∧ 1 < α ∧ 0 < σ₀ ∧ Tendsto n atTop atTop ∧ Tendsto N_dim atTop atTop ∧
      (∀ N, 0 < n N ∧ 0 < N_dim N ∧ (n N : ℝ) / (N_dim N : ℝ) = ρ) ∧
      (∀ N, IsIndependentMeasurementMatrix P α M_G (A_G N) ∧
        IsOrthogonallyInvariantMatrix P (A_G N)) ∧
      (∀ N, IsIndependentMeasurementMatrix P α M_R (A_R N) ∧
        ¬ IsOrthogonallyInvariantMatrix P (A_R N)) ∧
      Tendsto (fun N ↦ vecSecondMoment (q₀ N) / ρ) atTop (𝓝 (σ₀ ^ 2)) ∧
      (∀ N, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q) ∧
      IsProbabilityMeasure μ_X0 ∧ IsProbabilityMeasure μ_W ∧
      measureMean μ_X0 = 0 ∧ measureVariance μ_X0 = 1 ∧
      measureMean μ_W = 0 ∧ measureVariance μ_W = 1 ∧
      (∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
        Integrable (fun x ↦ ψ ![x]) μ_X0 ∧ Integrable (fun y ↦ ψ ![y]) μ_W) ∧
      (∀ N, iIndepFun (fun j ω ↦ x₀ N ω j) P ∧
        ∀ j, HasLaw (fun ω ↦ x₀ N ω j) μ_X0 P) ∧
      (∀ N, iIndepFun (fun i ω ↦ w N ω i) P ∧
        ∀ i, HasLaw (fun ω ↦ w N ω i) μ_W P) ∧
      (∀ N, IndepFun (fun ω ↦ (A_G N ω, A_R N ω)) (fun ω ↦ (x₀ N ω, w N ω)) P ∧
        IndepFun (A_G N) (fun ω ↦ (A_R N ω, x₀ N ω, w N ω)) P ∧
        IndepFun (A_R N) (fun ω ↦ (A_G N ω, x₀ N ω, w N ω)) P ∧
        IndepFun (A_G N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧
        IndepFun (A_R N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧
        IndepFun (A_G N) (A_R N) P ∧
        IndepFun (x₀ N) (w N) P) ∧
      (∀ᵐ ω ∂P,
        (∀ ψ : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (x₀ N ω))
            atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_X0))) ∧
        (∀ ψ : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (w N ω))
            atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_W)))) ∧
      (∀ t : ℕ, (∀ y, Differentiable ℝ (fun z ↦ f t z y)) ∧
        (∀ y, Differentiable ℝ (fun z ↦ g t z y)) ∧
        IsControlledFunction (fun p : Fin 2 → ℝ ↦ f t (p 0) (p 1)) ∧
        IsControlledFunction (fun p : Fin 2 → ℝ ↦ g t (p 0) (p 1))) ∧
      (∀ t : ℕ, 0 < seSigma σ₀ ρ μ_X0 μ_W f g t ∧ 0 < seTau σ₀ ρ μ_X0 μ_W f g t) := by
  classical
  have : IsProbabilityMeasure radXWP := isProbabilityMeasure_radXWP
  let P_G_mat (N : ℕ) : Measure (Fin (N + 2) × Fin (N + 2) → ℝ) :=
    Measure.pi fun _ : Fin (N + 2) × Fin (N + 2) ↦ gaussianReal 0 1
  let P_R_mat (N : ℕ) : Measure (Fin (N + 2) × Fin (N + 2) → ℝ) :=
    Measure.pi fun _ : Fin (N + 2) × Fin (N + 2) ↦ rademacherMeasure
  let Ω_M : Type := (N : ℕ) → (Fin (N + 2) × Fin (N + 2) → ℝ)
  let P_G : Measure Ω_M := Measure.infinitePi P_G_mat
  let P_R : Measure Ω_M := Measure.infinitePi P_R_mat
  let Ω : Type := (Ω_M × Ω_M) × RadXWOmega
  let P : Measure Ω := (P_G.prod P_R).prod radXWP
  let M_G : ℝ := ∫ x : ℝ, |x| ^ (2 + 2 * (2 : ℝ)) ∂gaussianReal 0 1
  let A_G (N : ℕ) (ω : Ω) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
    fun i j ↦ (Real.sqrt ((N + 2 : ℕ) : ℝ))⁻¹ * ω.1.1 N (i, j)
  let A_R (N : ℕ) (ω : Ω) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
    fun i j ↦ (Real.sqrt ((N + 2 : ℕ) : ℝ))⁻¹ * ω.1.2 N (i, j)
  let q₀ (N : ℕ) : Fin (N + 2) → ℝ := fun _ ↦ 1
  let x₀ (N : ℕ) (ω : Ω) : Fin (N + 2) → ℝ := (ω.2 (N + 1)).1
  let w (N : ℕ) (ω : Ω) : Fin (N + 2) → ℝ := (ω.2 (N + 1)).2
  let f (_ : ℕ) (h x : ℝ) : ℝ := h + x
  let g (_ : ℕ) (b y : ℝ) : ℝ := b + y
  have hA_G (N : ℕ) :
      IsIndependentMeasurementMatrix P 2 M_G (A_G N) ∧ IsOrthogonallyInvariantMatrix P (A_G N) := by
    have hmp : MeasurePreserving (fun ω : Ω ↦ ω.1.1 N) P (P_G_mat N) :=
      (measurePreserving_eval_infinitePi P_G_mat N).comp
        (measurePreserving_fst.comp measurePreserving_fst)
    have hbase := isOrthogonallyInvariantMatrix_gaussian (n := N + 2) (N := N + 2)
      (Nat.succ_pos _) zero_lt_two
    let B : (Fin (N + 2) × Fin (N + 2) → ℝ) → Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
      fun x i j ↦ (Real.sqrt ((N + 2 : ℕ) : ℝ))⁻¹ * x (i, j)
    have hBm : Continuous B := continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_const.mul (continuous_apply (i, j))
    refine ⟨isIndependentMeasurementMatrix_comp_measurePreserving hbase.1
        (fun i j ↦ measurable_const.mul (measurable_pi_apply (i, j))) hmp,
      isOrthogonallyInvariantMatrix_pullback hbase.2 hBm.measurable hmp⟩
  have hA_R (N : ℕ) :
      IsIndependentMeasurementMatrix P 2 1 (A_R N) ∧ ¬ IsOrthogonallyInvariantMatrix P (A_R N) := by
    have hmp : MeasurePreserving (fun ω : Ω ↦ ω.1.2 N) P (P_R_mat N) :=
      (measurePreserving_eval_infinitePi P_R_mat N).comp
        (measurePreserving_snd.comp measurePreserving_fst)
    have hbase := isIndependentMeasurementMatrix_rademacher (n := N + 2) (N := N + 2)
      (Nat.succ_pos _) 2
    refine ⟨isIndependentMeasurementMatrix_comp_measurePreserving hbase
        (fun i j ↦ measurable_const.mul (measurable_pi_apply (i, j))) hmp, fun hinv ↦ ?_⟩
    let U : Matrix.orthogonalGroup (Fin (N + 2)) ℝ :=
      ⟨blockRot45 N, blockRot45_mem_orthogonalGroup N⟩
    have hid := (isOrthogonallyInvariantMatrix_def P (A_R N) ▸ hinv) U 1
    have hA_m (i j : Fin (N + 2)) : Measurable (fun ω : Ω ↦ A_R N ω i j) :=
      measurable_const.mul ((measurable_pi_apply (i, j)).comp hmp.measurable)
    have hA_mat_m : Measurable (A_R N) := measurable_pi_iff.mpr fun i ↦
      measurable_pi_iff.mpr fun j ↦ hA_m i j
    have hT_m : Measurable (fun ω : Ω ↦
        ((U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) * A_R N ω *
          (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) 0 0) :=
      ((continuous_apply 0).comp ((continuous_apply 0).comp
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))).measurable.comp
        hA_mat_m
    have hmap_eq := (hid.comp (show Continuous (fun B : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ ↦
        B 0 0) from (continuous_apply 0).comp (continuous_apply 0)).measurable).map_eq
    let mat₀ : Fin (N + 2) × Fin (N + 2) → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
    have hmat₀_zero : ((U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) *
        (Matrix.of fun i j ↦ (Real.sqrt ((N + 2 : ℕ) : ℝ))⁻¹ * mat₀ (i, j)) *
        (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) 0 0 = 0 := by
      rw [Matrix.mul_one, Matrix.mul_apply]
      let f0 : Fin (N + 2) := ⟨0, Nat.succ_pos _⟩
      let f1 : Fin (N + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
      have hfilter : Finset.univ.filter (fun l : Fin (N + 2) ↦ l.val < 2) = {f0, f1} := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, f0, f1]
        omega
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin (N + 2) ↦ l.val < 2),
        hfilter, Finset.sum_pair (by intro h; simp [f0, f1] at h),
        Finset.sum_eq_zero (fun l hl ↦ by
          have hl2 : ¬ l.val < 2 := (Finset.mem_filter.mp hl).2
          rw [show (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) 0 l = 0 from
            blockRot45_eq_zero_of_lt_of_ge Nat.zero_lt_two hl2, zero_mul]),
        add_zero]
      have h00 : (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) 0 f0 = (Real.sqrt 2)⁻¹ :=
        blockRot45_f0_f0 N
      have h01 : (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) 0 f1 = (Real.sqrt 2)⁻¹ :=
        blockRot45_f0_f1 N
      have hm0 : mat₀ (f0, 0) = 1 := by simp [mat₀, f0]
      have hm1 : mat₀ (f1, 0) = -1 := by
        dsimp only [mat₀, f1]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.mk.inj h) one_ne_zero
      simp only [Matrix.of_apply, h00, h01, hm0, hm1]
      ring
    let S_mat : Set Ω := (fun ω : Ω ↦ ω.1.2 N) ⁻¹' {mat₀}
    have hS_pos : 0 < P S_mat := by
      have heq : P S_mat = P_R_mat N {mat₀} :=
        hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet
      rw [heq, pos_iff_ne_zero]
      dsimp only [P_R_mat]
      rw [Measure.pi_singleton]
      exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ by
        dsimp only [mat₀]
        split_ifs <;> rw [rademacherMeasure_singleton] <;> norm_num
    have hS_sub : S_mat ⊆ (fun ω : Ω ↦
        ((U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) * A_R N ω *
          (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) 0 0) ⁻¹' {0} := by
      intro ω hω
      have h1 : ω.1.2 N = mat₀ := hω
      have hA_eq : A_R N ω =
          Matrix.of fun i j ↦ (Real.sqrt ((N + 2 : ℕ) : ℝ))⁻¹ * mat₀ (i, j) := by
        ext i j; simp [A_R, h1]
      change ((U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) * A_R N ω *
        (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) 0 0 = 0
      rw [hA_eq, hmat₀_zero]
    have hlhs_pos : 0 < (P.map (fun ω : Ω ↦
        ((U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) * A_R N ω *
          (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) 0 0)) {0} := by
      rw [Measure.map_apply hT_m (MeasurableSet.singleton 0)]
      exact hS_pos.trans_le (measure_mono hS_sub)
    have hrhs_zero : (P.map (fun ω : Ω ↦ A_R N ω 0 0)) {0} = 0 := by
      have hsq : (Real.sqrt ((N + 2 : ℕ) : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
      have hpre : (fun ω : Ω ↦ A_R N ω 0 0) ⁻¹' {0} =
          (fun ω : Ω ↦ (ω.1.2 N) (0, 0)) ⁻¹' {0} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, A_R, mul_eq_zero, hsq, false_or]
      have hmp00 : MeasurePreserving (fun ω : Ω ↦ (ω.1.2 N) (0, 0)) P rademacherMeasure :=
        (measurePreserving_eval _ (0, 0)).comp hmp
      rw [Measure.map_apply (hA_m 0 0) (MeasurableSet.singleton 0), hpre,
        hmp00.measure_preimage (MeasurableSet.singleton 0).nullMeasurableSet,
        rademacherMeasure_singleton]
      norm_num
    change P.map (fun ω : Ω ↦ ((U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) * A_R N ω *
      (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) 0 0) = P.map (fun ω ↦ A_R N ω 0 0) at hmap_eq
    rw [hmap_eq, hrhs_zero] at hlhs_pos
    exact lt_irrefl 0 hlhs_pos
  have hxw := prod_radXW_props (P₀ := P_G.prod P_R)
  have hind_mut (N : ℕ) :
      IndepFun (fun ω ↦ (A_G N ω, A_R N ω)) (fun ω ↦ (x₀ N ω, w N ω)) P ∧
      IndepFun (A_G N) (fun ω ↦ (A_R N ω, x₀ N ω, w N ω)) P ∧
      IndepFun (A_R N) (fun ω ↦ (A_G N ω, x₀ N ω, w N ω)) P ∧
      IndepFun (A_G N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧
      IndepFun (A_R N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧
      IndepFun (A_G N) (A_R N) P ∧
      IndepFun (x₀ N) (w N) P := by
    let B (z : Ω_M) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
      fun i j ↦ (Real.sqrt ((N + 2 : ℕ) : ℝ))⁻¹ * z N (i, j)
    have hBm : Measurable B := measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply N))
    have hpair := prod_radXW_indepFun (P₀ := P_G.prod P_R) (N + 1)
      ((hBm.comp measurable_fst).prodMk (hBm.comp measurable_snd))
    have hgm : Measurable (fun p : Ω_M × RadXWOmega ↦
        (B p.1, (p.2 (N + 1)).1, (p.2 (N + 1)).2)) :=
      (hBm.comp measurable_fst).prodMk
        ((measurable_fst.comp ((measurable_pi_apply (N + 1)).comp measurable_snd)).prodMk
          (measurable_snd.comp ((measurable_pi_apply (N + 1)).comp measurable_snd)))
    have hG_Rxw : IndepFun (A_G N) (fun ω ↦ (A_R N ω, x₀ N ω, w N ω)) P :=
      (indepFun_comp_measurePreserving (indepFun_prod_fst_snd P_G (P_R.prod radXWP))
        measurable_fst measurable_snd
        (MeasureTheory.measurePreserving_prodAssoc P_G P_R radXWP)).comp hBm hgm
    have hR_Gxw : IndepFun (A_R N) (fun ω ↦ (A_G N ω, x₀ N ω, w N ω)) P := by
      have hmp_e : MeasurePreserving (fun ω : Ω ↦ (ω.1.2, (ω.1.1, ω.2)))
          P (P_R.prod (P_G.prod radXWP)) :=
        (MeasureTheory.measurePreserving_prodAssoc P_R P_G radXWP).comp
          ((Measure.measurePreserving_swap (μ := P_G) (ν := P_R)).prod
            (MeasurePreserving.id radXWP))
      exact (indepFun_comp_measurePreserving (indepFun_prod_fst_snd P_R (P_G.prod radXWP))
        measurable_fst measurable_snd hmp_e).comp hBm hgm
    have hGR : IndepFun (A_G N) (A_R N) P :=
      (indepFun_comp_measurePreserving (indepFun_prod_fst_snd P_G P_R)
        measurable_fst measurable_snd
        (measurePreserving_fst (μ := P_G.prod P_R) (ν := radXWP))).comp hBm hBm
    exact ⟨hpair.1, hG_Rxw, hR_Gxw, hpair.1.comp measurable_fst measurable_id,
      hpair.1.comp measurable_snd measurable_id, hGR, hpair.2⟩
  have hn_top : Tendsto (fun N : ℕ ↦ N + 2) atTop atTop := tendsto_add_atTop_nat 2
  have hvar_rad : measureVariance rademacherMeasure = 1 := by
    rw [measureVariance_def, measureMean_def, integral_id_rademacherMeasure]
    simp only [sub_zero, integral_rademacherMeasure]; norm_num
  have hf_ctrl : IsControlledFunction (fun p : Fin 2 → ℝ ↦ f 0 (p 0) (p 1)) :=
    (isControlledFunction_apply 0).add (isControlledFunction_apply 1)
  have hse_pos : ∀ t : ℕ, 0 < seSigma 1 1 rademacherMeasure rademacherMeasure f g t ∧
      0 < seTau 1 1 rademacherMeasure rademacherMeasure f g t := by
    intro t
    induction t with
    | zero =>
      have hs0 : seSigma 1 1 rademacherMeasure rademacherMeasure f g 0 = 1 := seSigma_zero ..
      have ht0 : seTauSq 1 1 rademacherMeasure rademacherMeasure f g 0 = 1 ^ 2 + 1 := by
        rw [seTauSq_def, hs0]
        exact integral_sq_add_rademacher 1
      refine ⟨by rw [hs0]; exact one_pos, ?_⟩
      rw [seTau_def, ht0]
      exact Real.sqrt_pos.mpr (by norm_num)
    | succ t _ =>
      have hs_sq : 1 ≤ seSigmaSq 1 1 rademacherMeasure rademacherMeasure f g (t + 1) := by
        rw [seSigmaSq_succ, div_one,
          integral_sq_add_rademacher (seTau 1 1 rademacherMeasure rademacherMeasure f g t)]
        linarith [sq_nonneg (seTau 1 1 rademacherMeasure rademacherMeasure f g t)]
      have hs_pos : 0 < seSigma 1 1 rademacherMeasure rademacherMeasure f g (t + 1) := by
        rw [seSigma_succ]; exact Real.sqrt_pos.mpr (by linarith)
      have ht_sq : 1 ≤ seTauSq 1 1 rademacherMeasure rademacherMeasure f g (t + 1) := by
        rw [seTauSq_def,
          integral_sq_add_rademacher (seSigma 1 1 rademacherMeasure rademacherMeasure f g (t + 1))]
        linarith [sq_nonneg (seSigma 1 1 rademacherMeasure rademacherMeasure f g (t + 1))]
      refine ⟨hs_pos, ?_⟩
      rw [seTau_def]; exact Real.sqrt_pos.mpr (by linarith)
  refine ⟨Ω, inferInstance, P, inferInstance, fun N ↦ N + 2, fun N ↦ N + 2, 1, 2, M_G, 1, 1, 1,
    A_G, A_R, q₀, x₀, w, f, g, rademacherMeasure, rademacherMeasure, one_pos, by norm_num, one_pos,
    hn_top, hn_top, fun N ↦ ⟨Nat.succ_pos _, Nat.succ_pos _, div_self (by positivity)⟩, hA_G,
    hA_R, ?_, ?_, inferInstance, inferInstance, integral_id_rademacherMeasure, hvar_rad,
    integral_id_rademacherMeasure, hvar_rad,
    fun ψ _ _ ↦ ⟨integrable_rademacherMeasure _, integrable_rademacherMeasure _⟩,
    fun N ↦ ⟨hxw.1 (N + 1), hxw.2.1 (N + 1)⟩,
    fun N ↦ ⟨hxw.2.2.1 (N + 1), hxw.2.2.2.1 (N + 1)⟩, hind_mut, ?_,
    fun _ ↦ ⟨fun y ↦ differentiable_id.add_const y, fun y ↦ differentiable_id.add_const y,
      hf_ctrl, hf_ctrl⟩,
    hse_pos⟩
  · refine tendsto_const_nhds.congr fun N ↦ ?_
    have hNp : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [q₀, vecSecondMoment_def, div_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ hNp).symm
  · intro N
    have hNp : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [q₀, vecLpSum_def, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ hNp).le
  · filter_upwards [hxw.2.2.2.2] with ω ⟨_, _, _, hedx, hedw⟩
    exact ⟨fun ψ ↦ (hedx ψ).comp (tendsto_add_atTop_nat 1),
      fun ψ ↦ (hedw ψ).comp (tendsto_add_atTop_nat 1)⟩

end

end Papers.arxiv_2305_08754
