module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisca Vasconcelos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Panayotis Mertikopoulos, Georgios Piliouras, Michael I. Jordan, "A
   Quadratic Speedup in Finding Nash Equilibria of Quantum Zero-Sum Games", arXiv:2311.10859
   (v2), https://arxiv.org/abs/2311.10859, DOI: https://doi.org/10.22331/q-2025-05-06-1737.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10859.BregmanMaps

/-!
# Algorithms for Quantum Zero-Sum Games (`arXiv:2311.10859v2`)

This module formalizes Section 3 and the algorithmic definitions and conjecture of
Vasconcelos–Vlatakis-Gkaragkounis–Mertikopoulos–Piliouras–Jordan (*A Quadratic Speedup in Finding
Nash Equilibria of Quantum Zero-Sum Games*, `arXiv:2311.10859v2`):

- Average iterates `avgIterate` and `avgIterateZero`, convexity membership in `jointSpectraplex`,
  and linearity under `jointInner`;
- Matrix Dual Averaging (`MDASequence`), its concrete instantiations PMDA (`pmdaState`, `pmdaDual`)
  and Jain–Watrous MMWU (`mmwuState`, `mmwuDual`), and the abstract `O_d(1/ε²)` MDA convergence
  rate (`thm:mdarate`);
- Matrix Mirror Prox (`MMPSequence`) and its concrete instantiations Matrix Extra-Gradient (EG) and
  MMWU with Advice;
- Optimistic Matrix Mirror Prox (`OMMPSequence`) and its concrete instantiations Optimistic Matrix
  Extra-Gradient (`omegState`, `omegMom`, `omegSequence`) and Optimistic Matrix Multiplicative
  Weights Update (`ommwState`, `ommwMom`, `ommwSequence`);
- The open lower-bound conjecture `OMMPLowerBoundConjecture` (`conj:mainconj`).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_10859

open Matrix Set
open scoped ComplexOrder Matrix.Norms.L2Operator

/-! ### Section 0: Initial-State Regularizer Optimality -/

section RegularizerAccessors

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- The initial joint state lies in the gradient domain of `frobRegularizer`. -/
theorem initJointState_mem_frobRegularizer_domGrad [Nonempty ιA] [Nonempty ιB] :
    initJointState ιA ιB ∈ (frobRegularizer ιA ιB).domGrad := by
  rw [frobRegularizer_domGrad]
  exact initJointState_mem_jointSpectraplex ιA ιB

/-- The initial joint state lies in the gradient domain of `vnRegularizer`. -/
theorem initJointState_mem_vnRegularizer_domGrad [Nonempty ιA] [Nonempty ιB] :
    initJointState ιA ιB ∈ (vnRegularizer ιA ιB).domGrad := by
  rw [vnRegularizer_domGrad]
  exact ⟨initJointState_mem_jointSpectraplex ιA ιB,
    by rw [initJointState_fst]; exact posDef_maximallyMixed ιA,
    by rw [initJointState_snd]; exact posDef_maximallyMixed ιB⟩

private lemma re_trace_real_smul_one_mul_sub_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Complex.re ((c • (1 : Matrix ι ι ℂ))ᴴ * (ρ - σ)).trace = 0 := by
  rw [conjTranspose_smul, star_trivial, conjTranspose_one, smul_mul_assoc, one_mul,
    trace_smul, trace_sub, hρ.trace, hσ.trace, sub_self, smul_zero, Complex.zero_re]

/-- First-order stationarity of `initJointState` for `frobRegularizer`:
`⟨∇h(Φ₀), Z - Φ₀⟩ = 0` for every `Z ∈ jointSpectraplex`. -/
theorem frobRegularizer_init_firstOrder [Nonempty ιA] [Nonempty ιB]
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB) :
    jointInner ((frobRegularizer ιA ιB).gradH (initJointState ιA ιB))
      (Z - initJointState ιA ιB) = 0 := by
  have hZ' := mem_jointSpectraplex_iff.mp hZ
  have hA : (maximallyMixed ιA).IsDensityMatrix :=
    mem_spectraplex_iff.mp (maximallyMixed_mem_spectraplex ιA)
  have hB : (maximallyMixed ιB).IsDensityMatrix :=
    mem_spectraplex_iff.mp (maximallyMixed_mem_spectraplex ιB)
  rw [frobRegularizer_gradH, frobGradH_apply, jointInner_def]
  simp only [Prod.fst_sub, Prod.snd_sub, initJointState_fst, initJointState_snd]
  have h1 : Complex.re ((maximallyMixed ιA)ᴴ * (Z.1 - maximallyMixed ιA)).trace = 0 := by
    rw [maximallyMixed_def]
    exact re_trace_real_smul_one_mul_sub_eq_zero _ hZ'.1 (by rw [← maximallyMixed_def]; exact hA)
  have h2 : Complex.re ((maximallyMixed ιB)ᴴ * (Z.2 - maximallyMixed ιB)).trace = 0 := by
    rw [maximallyMixed_def]
    exact re_trace_real_smul_one_mul_sub_eq_zero _ hZ'.2 (by rw [← maximallyMixed_def]; exact hB)
  rw [h1, h2, add_zero]

private lemma one_add_cfc_log_maximallyMixed {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℂ) + cfc Real.log (maximallyMixed ι) =
      (1 + Real.log ((Fintype.card ι : ℝ)⁻¹)) • (1 : Matrix ι ι ℂ) := by
  have halg : maximallyMixed ι = algebraMap ℝ (Matrix ι ι ℂ) ((Fintype.card ι : ℝ)⁻¹) := by
    rw [maximallyMixed_def, Algebra.algebraMap_eq_smul_one]
  rw [halg, cfc_algebraMap, Algebra.algebraMap_eq_smul_one, add_smul, one_smul]

/-- First-order stationarity of `initJointState` for `vnRegularizer`:
`⟨∇h(Φ₀), Z - Φ₀⟩ = 0` for every `Z ∈ jointSpectraplex`. -/
theorem vnRegularizer_init_firstOrder [Nonempty ιA] [Nonempty ιB]
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB) :
    jointInner ((vnRegularizer ιA ιB).gradH (initJointState ιA ιB))
      (Z - initJointState ιA ιB) = 0 := by
  have hZ' := mem_jointSpectraplex_iff.mp hZ
  have hA : (maximallyMixed ιA).IsDensityMatrix :=
    mem_spectraplex_iff.mp (maximallyMixed_mem_spectraplex ιA)
  have hB : (maximallyMixed ιB).IsDensityMatrix :=
    mem_spectraplex_iff.mp (maximallyMixed_mem_spectraplex ιB)
  rw [vnRegularizer_gradH, vnGradH_apply, jointInner_def]
  simp only [Prod.fst_sub, Prod.snd_sub, initJointState_fst, initJointState_snd]
  rw [one_add_cfc_log_maximallyMixed, one_add_cfc_log_maximallyMixed,
    re_trace_real_smul_one_mul_sub_eq_zero _ hZ'.1 hA,
    re_trace_real_smul_one_mul_sub_eq_zero _ hZ'.2 hB, add_zero]

end RegularizerAccessors

/-! ### Section 1: Average Iterates -/

section AverageIterates

variable {ιA ιB : Type*}

/-- One-indexed average iterate `(1 / T) ∑_{t=1}^T Ψ_t` used in the OMMP convergence analysis. -/
def avgIterate (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (T : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, X (t + 1)

/-- Definition lemma for `avgIterate`. -/
theorem avgIterate_def (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (T : ℕ) :
    avgIterate X T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, X (t + 1) := by rfl

/-- Zero-indexed average iterate `(1 / N) ∑_{t=0}^{N-1} Ψ_t` returned by `alg:mda` and
`alg:SCMMP`. -/
def avgIterateZero (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (N : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, X t

/-- Definition lemma for `avgIterateZero`. -/
theorem avgIterateZero_def (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (N : ℕ) :
    avgIterateZero X N = (N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, X t := by rfl

/-- `avgIterate X T` equals `avgIterateZero` applied to the shifted sequence `t ↦ X (t + 1)`. -/
theorem avgIterate_eq_avgIterateZero_shift (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (T : ℕ) :
    avgIterate X T = avgIterateZero (fun t ↦ X (t + 1)) T := by rfl

/-- First coordinate of `avgIterateZero`. -/
@[simp]
theorem avgIterateZero_fst (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (N : ℕ) :
    (avgIterateZero X N).1 = (N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, (X t).1 := by
  rw [avgIterateZero_def, Prod.smul_fst, Prod.fst_sum]

/-- Second coordinate of `avgIterateZero`. -/
@[simp]
theorem avgIterateZero_snd (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (N : ℕ) :
    (avgIterateZero X N).2 = (N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, (X t).2 := by
  rw [avgIterateZero_def, Prod.smul_snd, Prod.snd_sum]

/-- First coordinate of `avgIterate`. -/
@[simp]
theorem avgIterate_fst (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (T : ℕ) :
    (avgIterate X T).1 = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (X (t + 1)).1 := by
  rw [avgIterate_eq_avgIterateZero_shift, avgIterateZero_fst]

/-- Second coordinate of `avgIterate`. -/
@[simp]
theorem avgIterate_snd (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (T : ℕ) :
    (avgIterate X T).2 = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (X (t + 1)).2 := by
  rw [avgIterate_eq_avgIterateZero_shift, avgIterateZero_snd]

/-- Left additivity of `jointInner` over finite sums. -/
theorem jointInner_sum_left [Fintype ιA] [Fintype ιB] {α : Type*} (s : Finset α)
    (f : α → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (∑ i ∈ s, f i) Y = ∑ i ∈ s, jointInner (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, jointInner_add_left, ih, Finset.sum_insert ha]

/-- Right additivity of `jointInner` over finite sums. -/
theorem jointInner_sum_right [Fintype ιA] [Fintype ιB] {α : Type*} (s : Finset α)
    (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) (f : α → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X (∑ i ∈ s, f i) = ∑ i ∈ s, jointInner X (f i) := by
  rw [jointInner_comm, jointInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ jointInner_comm (f i) X

/-- The zero-indexed average of feasible iterates lies in `jointSpectraplex`. -/
theorem avgIterateZero_mem_jointSpectraplex [Fintype ιA] [Fintype ιB]
    {X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} {N : ℕ}
    (hN : 0 < N) (hX : ∀ t < N, X t ∈ jointSpectraplex ιA ιB) :
    avgIterateZero X N ∈ jointSpectraplex ιA ιB := by
  rw [avgIterateZero_def, Finset.smul_sum]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine (convex_jointSpectraplex ιA ιB).sum_mem (fun _ _ ↦ by positivity) ?_ fun t ht ↦
    hX t (Finset.mem_range.mp ht)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]

/-- The one-indexed average of feasible iterates lies in `jointSpectraplex`. -/
theorem avgIterate_mem_jointSpectraplex [Fintype ιA] [Fintype ιB]
    {X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} {T : ℕ}
    (hT : 0 < T) (hX : ∀ t < T, X (t + 1) ∈ jointSpectraplex ιA ιB) :
    avgIterate X T ∈ jointSpectraplex ιA ιB :=
  avgIterateZero_mem_jointSpectraplex hT hX

/-- Linearity of `jointInner (Z - avgIterateZero X N) W` as an average over `t ∈ range N`. -/
theorem jointInner_avgIterateZero_sub_eq_avg [Fintype ιA] [Fintype ιB]
    (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) {N : ℕ} (hN : 0 < N)
    (Z W : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (Z - avgIterateZero X N) W =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, jointInner (Z - X t) W := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [jointInner_sub_left, avgIterateZero_def, jointInner_smul_left, jointInner_sum_left,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN_ne]

/-- Linearity of `jointInner (avgIterateZero X N - Z) W` as an average over `t ∈ range N`. -/
theorem jointInner_avgIterateZero_sub_pt_eq_avg [Fintype ιA] [Fintype ιB]
    (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) {N : ℕ} (hN : 0 < N)
    (Z W : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (avgIterateZero X N - Z) W =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, jointInner (X t - Z) W := by
  have h := jointInner_avgIterateZero_sub_eq_avg X hN Z W
  have hneg : ∀ A : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ,
      jointInner (A - Z) W = -jointInner (Z - A) W := fun A ↦ by
    rw [← neg_sub Z A, jointInner_neg_left]
  rw [hneg (avgIterateZero X N), h, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ (hneg (X t)).symm

/-- Linearity of `jointInner (Z - avgIterate X T) W` as an average over `t ∈ range T`. -/
theorem jointInner_avgIterate_sub_eq_avg [Fintype ιA] [Fintype ιB]
    (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) {T : ℕ} (hT : 0 < T)
    (Z W : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (Z - avgIterate X T) W =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, jointInner (Z - X (t + 1)) W :=
  jointInner_avgIterateZero_sub_eq_avg (fun t ↦ X (t + 1)) hT Z W

/-- Linearity of `jointInner (avgIterate X T - Z) W` as an average over `t ∈ range T`. -/
theorem jointInner_avgIterate_sub_pt_eq_avg [Fintype ιA] [Fintype ιB]
    (X : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) {T : ℕ} (hT : 0 < T)
    (Z W : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (avgIterate X T - Z) W =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, jointInner (X (t + 1) - Z) W :=
  jointInner_avgIterateZero_sub_pt_eq_avg (fun t ↦ X (t + 1)) hT Z W

end AverageIterates

/-! ### Section 2: Matrix Dual Averaging (`alg:mda`, `thm:mdarate`) -/

section MatrixDualAveraging

variable {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype Ω]

/-- An execution sequence of the Matrix Dual Averaging (MDA) method (`alg:mda`) with regularizer
`R` and constant step size `η`. -/
structure MDASequence (G : QuantumZeroSumGame ιA ιB Ω) (R : BregmanRegularizer ιA ιB)
    (η : ℝ) where
  /-- Primal state sequence `Ψ_t`. -/
  state : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ
  /-- Cumulative dual feedback sequence `Φ_t`. -/
  dual : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ
  /-- Initial state `Ψ_0 = Φ_0 = (I_A / |ιA|, I_B / |ιB|)`. -/
  init_state : state 0 = initJointState ιA ιB
  /-- Initial dual accumulator `Φ_0 = 0`. -/
  init_dual : dual 0 = 0
  /-- Cumulative dual feedback update `Φ_{t+1} = Φ_t + F(Ψ_t)`. -/
  dual_step : ∀ t, dual (t + 1) = dual t + G.jointGrad (state t)
  /-- Every iterate stays in the gradient domain `R.domGrad`. -/
  state_mem_dom : ∀ t, state t ∈ R.domGrad
  /-- Mirror map step `Ψ_{t+1} = MirΠ_C^h(η Φ_{t+1})`. -/
  state_step : ∀ t, IsMirrorMapPoint R.h (η • dual (t + 1)) (state (t + 1))
  /-- First-order optimality of each mirror step `Ψ_{t+1}`. -/
  state_firstOrder : ∀ t, ∀ Z ∈ jointSpectraplex ιA ιB,
    0 ≤ jointInner (-(η • dual (t + 1)) + R.gradH (state (t + 1))) (Z - state (t + 1))

/-- Every state iterate of an `MDASequence` belongs to `jointSpectraplex`. -/
theorem MDASequence.state_mem_jointSpectraplex {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : MDASequence G R η) (t : ℕ) :
    S.state t ∈ jointSpectraplex ιA ιB :=
  R.domGrad_subset (S.state_mem_dom t)

/-- The cumulative dual iterate equals the partial sum of feedback gradients:
`Φ_t = ∑_{i=0}^{t-1} F(Ψ_i)`. -/
theorem MDASequence.dual_eq_sum {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : MDASequence G R η) (t : ℕ) :
    S.dual t = ∑ i ∈ Finset.range t, G.jointGrad (S.state i) := by
  induction t with
  | zero => simp [S.init_dual]
  | succ k ih => rw [S.dual_step k, ih, Finset.sum_range_succ]

/-- Coupled `(state, dual)` recurrence for Projected Matrix Dual Averaging (PMDA), i.e., MDA
instantiated with the squared Frobenius norm regularizer. -/
def pmdaPair [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    ℕ → (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) × (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
  | 0 => (initJointState ιA ιB, 0)
  | t + 1 =>
    let p := pmdaPair G η t
    let Φ' := p.2 + G.jointGrad p.1
    (orthProj (η • Φ'), Φ')

/-- Primal state sequence `Ψ_t` of Projected Matrix Dual Averaging (PMDA). -/
def pmdaState [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (pmdaPair G η t).1

/-- Definition lemma for `pmdaState`. -/
theorem pmdaState_def [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) : pmdaState G η t = (pmdaPair G η t).1 := by rfl

/-- Cumulative dual feedback sequence `Φ_t` of Projected Matrix Dual Averaging (PMDA). -/
def pmdaDual [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (pmdaPair G η t).2

/-- Definition lemma for `pmdaDual`. -/
theorem pmdaDual_def [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) : pmdaDual G η t = (pmdaPair G η t).2 := by rfl

/-- Initial state of PMDA. -/
@[simp]
theorem pmdaState_zero [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    pmdaState G η 0 = initJointState ιA ιB := by rfl

/-- Initial dual accumulator of PMDA. -/
@[simp]
theorem pmdaDual_zero [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    pmdaDual G η 0 = 0 := by rfl

/-- Dual accumulator recurrence for PMDA. -/
@[simp]
theorem pmdaDual_succ [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) : pmdaDual G η (t + 1) = pmdaDual G η t + G.jointGrad (pmdaState G η t) := by rfl

/-- Primal state recurrence for PMDA: `Ψ_{t+1} = orthProj (η • Φ_{t+1})`. -/
@[simp]
theorem pmdaState_succ [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) : pmdaState G η (t + 1) = orthProj (η • pmdaDual G η (t + 1)) := by rfl

/-- PMDA defines a valid `MDASequence` for `frobRegularizer`. -/
def pmda_isMDASequence [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    MDASequence G (frobRegularizer ιA ιB) η where
  state := pmdaState G η
  dual := pmdaDual G η
  init_state := rfl
  init_dual := rfl
  dual_step := pmdaDual_succ G η
  state_mem_dom := fun t ↦ by
    rw [frobRegularizer_domGrad]
    cases t with
    | zero => exact initJointState_mem_jointSpectraplex ιA ιB
    | succ k => exact orthProj_mem _
  state_step := fun t ↦ by
    rw [frobRegularizer_h, frobReg_mirrorMap_iff_eq_orthProj, pmdaState_succ]
  state_firstOrder := fun t Z hZ ↦ by
    rw [frobRegularizer_gradH, frobGradH_apply, pmdaState_succ]
    have hv := orthProj_variational (η • pmdaDual G η (t + 1)) Z hZ
    have heq : -(η • pmdaDual G η (t + 1)) + orthProj (η • pmdaDual G η (t + 1)) =
        -(η • pmdaDual G η (t + 1) - orthProj (η • pmdaDual G η (t + 1))) := by abel
    rw [heq, jointInner_neg_left]
    linarith

/-- State sequence of `pmda_isMDASequence`. -/
@[simp]
theorem pmda_isMDASequence_state [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω)
    (η : ℝ) (t : ℕ) : (pmda_isMDASequence G η).state t = pmdaState G η t := by rfl

/-- Dual sequence of `pmda_isMDASequence`. -/
@[simp]
theorem pmda_isMDASequence_dual [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω)
    (η : ℝ) (t : ℕ) : (pmda_isMDASequence G η).dual t = pmdaDual G η t := by rfl

/-- Coupled `(state, dual)` recurrence for Matrix Multiplicative Weights Update (MMWU), i.e., MDA
instantiated with the negative von Neumann entropy regularizer. -/
def mmwuPair (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    ℕ → (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) × (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
  | 0 => (initJointState ιA ιB, 0)
  | t + 1 =>
    let p := mmwuPair G η t
    let Φ' := p.2 + G.jointGrad p.1
    (logitMap (η • Φ'), Φ')

/-- Primal state sequence `Ψ_t` of Matrix Multiplicative Weights Update (MMWU). -/
def mmwuState (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (mmwuPair G η t).1

/-- Definition lemma for `mmwuState`. -/
theorem mmwuState_def (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    mmwuState G η t = (mmwuPair G η t).1 := by rfl

/-- Cumulative dual feedback sequence `Φ_t` of Matrix Multiplicative Weights Update (MMWU). -/
def mmwuDual (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (mmwuPair G η t).2

/-- Definition lemma for `mmwuDual`. -/
theorem mmwuDual_def (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    mmwuDual G η t = (mmwuPair G η t).2 := by rfl

/-- Initial state of MMWU. -/
@[simp]
theorem mmwuState_zero (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    mmwuState G η 0 = initJointState ιA ιB := by rfl

/-- Initial dual accumulator of MMWU. -/
@[simp]
theorem mmwuDual_zero (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    mmwuDual G η 0 = 0 := by rfl

/-- Dual accumulator recurrence for MMWU. -/
@[simp]
theorem mmwuDual_succ (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    mmwuDual G η (t + 1) = mmwuDual G η t + G.jointGrad (mmwuState G η t) := by rfl

/-- Primal state recurrence for MMWU: `Ψ_{t+1} = logitMap (η • Φ_{t+1})`. -/
@[simp]
theorem mmwuState_succ (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    mmwuState G η (t + 1) = logitMap (η • mmwuDual G η (t + 1)) := by rfl

private lemma mmwu_inv [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X)) (t : ℕ) :
    mmwuState G η t ∈ (vnRegularizer ιA ιB).domGrad ∧ IsJointHermitian (mmwuDual G η t) := by
  induction t with
  | zero =>
    exact ⟨initJointState_mem_vnRegularizer_domGrad,
      isJointHermitian_iff.mpr ⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩⟩
  | succ k ih =>
    have hΦ' : IsJointHermitian (mmwuDual G η (k + 1)) := by
      rw [mmwuDual_succ]
      exact isJointHermitian_add ih.2 (hgrad _ ((vnRegularizer ιA ιB).domGrad_subset ih.1))
    have hηΦ' : IsJointHermitian (η • mmwuDual G η (k + 1)) := isJointHermitian_smul hΦ'
    refine ⟨?_, hΦ'⟩
    rw [vnRegularizer_domGrad, mmwuState_succ]
    exact ⟨logitMap_mem_jointSpectraplex hηΦ', posDef_logitMap hηΦ'⟩

/-- MMWU defines a valid `MDASequence` for `vnRegularizer` whenever `G.jointGrad` preserves
Hermitianness on `jointSpectraplex`. -/
def mmwu_isMDASequence [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X)) :
    MDASequence G (vnRegularizer ιA ιB) η where
  state := mmwuState G η
  dual := mmwuDual G η
  init_state := rfl
  init_dual := rfl
  dual_step := mmwuDual_succ G η
  state_mem_dom := fun t ↦ (mmwu_inv G η hgrad t).1
  state_step := fun t ↦ by
    have hηΦ' : IsJointHermitian (η • mmwuDual G η (t + 1)) :=
      isJointHermitian_smul (mmwu_inv G η hgrad (t + 1)).2
    rw [vnRegularizer_h, vnReg_mirrorMap_iff_eq_logitMap hηΦ', mmwuState_succ]
  state_firstOrder := fun t Z hZ ↦ by
    have hηΦ' : IsJointHermitian (η • mmwuDual G η (t + 1)) :=
      isJointHermitian_smul (mmwu_inv G η hgrad (t + 1)).2
    rw [vnRegularizer_gradH, mmwuState_succ]
    have hfo := vnReg_mirrorMap_firstOrder hηΦ' hZ
    have heq : -(η • mmwuDual G η (t + 1)) + vnGradH (logitMap (η • mmwuDual G η (t + 1))) =
        -(η • mmwuDual G η (t + 1) - vnGradH (logitMap (η • mmwuDual G η (t + 1)))) := by abel
    rw [heq, jointInner_neg_left, hfo, neg_zero]

/-- State sequence of `mmwu_isMDASequence`. -/
@[simp]
theorem mmwu_isMDASequence_state [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω)
    (η : ℝ) (hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X)) (t : ℕ) :
    (mmwu_isMDASequence G η hgrad).state t = mmwuState G η t := by rfl

/-- Dual sequence of `mmwu_isMDASequence`. -/
@[simp]
theorem mmwu_isMDASequence_dual [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω)
    (η : ℝ) (hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X)) (t : ℕ) :
    (mmwu_isMDASequence G η hgrad).dual t = mmwuDual G η t := by rfl

private lemma sum_range_sub_succ (g : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (g t - g (t + 1)) = g 0 - g N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma mda_ftrl_potential_diff_ge {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : MDASequence G R η)
    (hinit : ∀ Z ∈ jointSpectraplex ιA ιB,
      0 ≤ jointInner (R.gradH (S.state 0)) (Z - S.state 0))
    (t : ℕ) {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB) :
    (R.μ / 2) * R.primalNorm (Z - S.state t) ^ 2 ≤
      (-jointInner (η • S.dual t) Z + R.h Z) -
        (-jointInner (η • S.dual t) (S.state t) + R.h (S.state t)) := by
  have hfo : 0 ≤ jointInner (-(η • S.dual t) + R.gradH (S.state t)) (Z - S.state t) := by
    cases t with
    | zero =>
      rw [S.init_dual, smul_zero, neg_zero, zero_add]
      exact hinit Z hZ
    | succ k => exact S.state_firstOrder k Z hZ
  have hsc := R.strongConvex Z hZ (S.state t) (S.state_mem_dom t)
  rw [bregDiv_def] at hsc
  rw [jointInner_add_left, jointInner_neg_left, jointInner_sub_right] at hfo
  linarith

/-- **Abstract MDA average-regret bound (`thm:mdarate`)**:
for an `MDASequence` with step size `η > 0`, first-order optimality at `Ψ_0`, Hermitian feedback
gradients bounded in dual norm by `G_bound`, and any `Z ∈ jointSpectraplex`,
`(1 / N) ∑_{t=0}^{N-1} ⟨F(Ψ_t), Z - Ψ_t⟩ ≤ (h(Z) - h(Ψ_0)) / (η N) + (η / (2 μ)) G_bound²`. -/
theorem MDASequence.avg_regret_le {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η G_bound : ℝ} (S : MDASequence G R η)
    (hη : 0 < η) {N : ℕ} (hN : 0 < N)
    (hinit : ∀ Z ∈ jointSpectraplex ιA ιB,
      0 ≤ jointInner (R.gradH (S.state 0)) (Z - S.state 0))
    (hgrad : ∀ t < N, IsJointHermitian (G.jointGrad (S.state t)))
    (hbound : ∀ t < N, R.dualNorm (G.jointGrad (S.state t)) ≤ G_bound)
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB) :
    (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, jointInner (G.jointGrad (S.state t)) (Z - S.state t) ≤
      (R.h Z - R.h (S.state 0)) / (η * (N : ℝ)) + (η / (2 * R.μ)) * G_bound ^ 2 := by
  let f : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ :=
    fun t X ↦ -jointInner (η • S.dual t) X + R.h X
  have hstep : ∀ t ∈ Finset.range N,
      f t (S.state t) - f (t + 1) (S.state (t + 1)) ≤
        η * jointInner (G.jointGrad (S.state t)) (S.state t) +
          (η ^ 2 / (2 * R.μ)) * G_bound ^ 2 := by
    intro t ht
    have htN : t < N := Finset.mem_range.mp ht
    have hpot := mda_ftrl_potential_diff_ge S hinit t (S.state_mem_jointSpectraplex (t + 1))
    have hfdiff : f (t + 1) (S.state (t + 1)) - f t (S.state (t + 1)) =
        -η * jointInner (G.jointGrad (S.state t)) (S.state (t + 1)) := by
      simp only [f, S.dual_step t, jointInner_add_left, jointInner_smul_left]; ring
    have hsplit : η * jointInner (G.jointGrad (S.state t)) (S.state (t + 1)) =
        η * jointInner (G.jointGrad (S.state t)) (S.state t) +
          η * jointInner (S.state (t + 1) - S.state t) (G.jointGrad (S.state t)) := by
      rw [jointInner_comm (S.state (t + 1) - S.state t), jointInner_sub_right]; ring
    have hdiff_herm : IsJointHermitian (S.state (t + 1) - S.state t) :=
      isJointHermitian_sub (isJointHermitian_of_mem_jointSpectraplex
        (S.state_mem_jointSpectraplex (t + 1)))
        (isJointHermitian_of_mem_jointSpectraplex (S.state_mem_jointSpectraplex t))
    have hhold := R.holder (S.state (t + 1) - S.state t) (G.jointGrad (S.state t))
      hdiff_herm (hgrad t htN)
    have hGb : R.dualNorm (G.jointGrad (S.state t)) ≤ G_bound := hbound t htN
    have hnn_p : 0 ≤ R.primalNorm (S.state (t + 1) - S.state t) := R.primalNorm_nonneg _
    have hpair : jointInner (S.state (t + 1) - S.state t) (G.jointGrad (S.state t)) ≤
        G_bound * R.primalNorm (S.state (t + 1) - S.state t) :=
      hhold.trans (mul_le_mul_of_nonneg_right hGb hnn_p)
    have hμ : 0 < R.μ := R.hμ
    have hsq : 0 ≤ (R.μ * R.primalNorm (S.state (t + 1) - S.state t) - η * G_bound) ^ 2 /
        (2 * R.μ) := by positivity
    have hamgm : η * (G_bound * R.primalNorm (S.state (t + 1) - S.state t)) -
        (R.μ / 2) * R.primalNorm (S.state (t + 1) - S.state t) ^ 2 ≤
        (η ^ 2 / (2 * R.μ)) * G_bound ^ 2 := by
      have hid : (η ^ 2 / (2 * R.μ)) * G_bound ^ 2 -
          (η * (G_bound * R.primalNorm (S.state (t + 1) - S.state t)) -
            (R.μ / 2) * R.primalNorm (S.state (t + 1) - S.state t) ^ 2) =
          (R.μ * R.primalNorm (S.state (t + 1) - S.state t) - η * G_bound) ^ 2 /
            (2 * R.μ) := by
        field_simp [hμ.ne']; ring
      linarith
    have hmul : η * jointInner (S.state (t + 1) - S.state t) (G.jointGrad (S.state t)) ≤
        η * (G_bound * R.primalNorm (S.state (t + 1) - S.state t)) :=
      mul_le_mul_of_nonneg_left hpair hη.le
    change f t (S.state t) - f (t + 1) (S.state (t + 1)) ≤ _
    have _hpot' : (R.μ / 2) * R.primalNorm (S.state (t + 1) - S.state t) ^ 2 ≤
        f t (S.state (t + 1)) - f t (S.state t) := hpot
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [sum_range_sub_succ (fun t ↦ f t (S.state t)) N, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hf0 : f 0 (S.state 0) = R.h (S.state 0) := by
    simp [f, S.init_dual]
  have hfN_le : f N (S.state N) ≤ f N Z := by
    have hpotN := mda_ftrl_potential_diff_ge S hinit N hZ
    have hnn : 0 ≤ (R.μ / 2) * R.primalNorm (Z - S.state N) ^ 2 := by
      have := R.hμ; positivity
    change _ ≤ _ at hpotN ⊢
    linarith
  have hfNZ : f N Z =
      -η * ∑ t ∈ Finset.range N, jointInner (G.jointGrad (S.state t)) Z + R.h Z := by
    simp only [f, S.dual_eq_sum N, jointInner_smul_left, jointInner_sum_left]; ring
  have hreg_sum :
      η * ∑ t ∈ Finset.range N, jointInner (G.jointGrad (S.state t)) (Z - S.state t) ≤
        (R.h Z - R.h (S.state 0)) + (N : ℝ) * ((η ^ 2 / (2 * R.μ)) * G_bound ^ 2) := by
    have hsub : ∑ t ∈ Finset.range N, jointInner (G.jointGrad (S.state t)) (Z - S.state t) =
        ∑ t ∈ Finset.range N, jointInner (G.jointGrad (S.state t)) Z -
          ∑ t ∈ Finset.range N, jointInner (G.jointGrad (S.state t)) (S.state t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ jointInner_sub_right _ _ _
    rw [hsub]
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hηN_pos : 0 < η * (N : ℝ) := mul_pos hη hN_pos
  have hdiv := (div_le_div_iff_of_pos_right hηN_pos).mpr hreg_sum
  have hlhs :
      (η * ∑ t ∈ Finset.range N, jointInner (G.jointGrad (S.state t)) (Z - S.state t)) /
          (η * (N : ℝ)) =
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, jointInner (G.jointGrad (S.state t)) (Z - S.state t) := by
    field_simp [hη.ne', hN_pos.ne']
  have hrhs :
      ((R.h Z - R.h (S.state 0)) + (N : ℝ) * ((η ^ 2 / (2 * R.μ)) * G_bound ^ 2)) /
          (η * (N : ℝ)) =
        (R.h Z - R.h (S.state 0)) / (η * (N : ℝ)) + (η / (2 * R.μ)) * G_bound ^ 2 := by
    have hμne : R.μ ≠ 0 := R.hμ.ne'
    field_simp [hη.ne', hN_pos.ne', hμne]
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- **MDA `O_d(1/ε²)` iteration complexity (`thm:mdarate`)**:
choosing step size `η = μ ε / G_bound²` and `N ≥ ⌈2 D G_bound² / (μ ε²)⌉` yields average regret
at most `ε`. -/
theorem MDASequence.avg_regret_le_eps_of_steps {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η G_bound D ε : ℝ} (S : MDASequence G R η)
    (hG : 0 < G_bound) (hε : 0 < ε) (hη_eq : η = R.μ * ε / G_bound ^ 2)
    {N : ℕ} (hN_pos : 0 < N) (hN : Nat.ceil (2 * D * G_bound ^ 2 / (R.μ * ε ^ 2)) ≤ N)
    (hinit : ∀ Z ∈ jointSpectraplex ιA ιB,
      0 ≤ jointInner (R.gradH (S.state 0)) (Z - S.state 0))
    (hgrad : ∀ t < N, IsJointHermitian (G.jointGrad (S.state t)))
    (hbound : ∀ t < N, R.dualNorm (G.jointGrad (S.state t)) ≤ G_bound)
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB)
    (hD : R.h Z - R.h (S.state 0) ≤ D) :
    (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, jointInner (G.jointGrad (S.state t)) (Z - S.state t) ≤
      ε := by
  have hμ : 0 < R.μ := R.hμ
  have hη : 0 < η := by rw [hη_eq]; positivity
  have hbase := S.avg_regret_le hη hN_pos hinit hgrad hbound hZ
  have hN_real : 2 * D * G_bound ^ 2 / (R.μ * ε ^ 2) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hterm2 : (η / (2 * R.μ)) * G_bound ^ 2 = ε / 2 := by
    rw [hη_eq]
    field_simp [hμ.ne', hG.ne']
  have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hηN_pos : 0 < η * (N : ℝ) := mul_pos hη hN_cast
  have hterm1 : (R.h Z - R.h (S.state 0)) / (η * (N : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ hηN_pos]
    have hmul := mul_le_mul_of_nonneg_left hN_real (by positivity : 0 ≤ (ε / 2) * η)
    have hlhs : (ε / 2) * η * (2 * D * G_bound ^ 2 / (R.μ * ε ^ 2)) = D := by
      rw [hη_eq]
      field_simp [hμ.ne', hG.ne', hε.ne']
    linarith
  linarith

end MatrixDualAveraging

/-! ### Section 3: Matrix Mirror Prox (`MMPSequence`, EG, and MMWU with Advice) -/

section MatrixMirrorProx

variable {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype Ω]

/-- An execution sequence of the Matrix Mirror Prox (MMP) method with regularizer `R` and step
size `η`. -/
structure MMPSequence (G : QuantumZeroSumGame ιA ιB Ω) (R : BregmanRegularizer ιA ιB)
    (η : ℝ) where
  /-- Primary state sequence `Ψ_t`. -/
  state : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ
  /-- Intermediate prediction sequence `Φ_t`. -/
  mid : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ
  /-- Initial state `Ψ_0 = (I_A / |ιA|, I_B / |ιB|)`. -/
  init_state : state 0 = initJointState ιA ιB
  /-- Intermediate proximal step `Φ_{t+1} = ProxΠ_C^{h,η}(Ψ_t, F(Ψ_t))`. -/
  mid_step : ∀ t, IsProxMapPoint R.h R.gradH η (state t) (G.jointGrad (state t)) (mid (t + 1))
  /-- State proximal step `Ψ_{t+1} = ProxΠ_C^{h,η}(Ψ_t, F(Φ_{t+1}))`. -/
  state_step : ∀ t,
    IsProxMapPoint R.h R.gradH η (state t) (G.jointGrad (mid (t + 1))) (state (t + 1))

/-- One step of Matrix Extra-Gradient (EG), returning `(Ψ_{t+1}, Φ_{t+1})`. -/
def egStep [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) × (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :=
  let Φ' := orthProj (Ψ + η • G.jointGrad Ψ)
  (orthProj (Ψ + η • G.jointGrad Φ'), Φ')

/-- Definition lemma for `egStep`. -/
theorem egStep_def [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    egStep G η Ψ =
      (orthProj (Ψ + η • G.jointGrad (orthProj (Ψ + η • G.jointGrad Ψ))),
        orthProj (Ψ + η • G.jointGrad Ψ)) := by rfl

/-- Coupled `(state, mid)` sequence for Matrix Extra-Gradient (EG). -/
def egPair [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    ℕ → (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) × (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
  | 0 => (initJointState ιA ιB, initJointState ιA ιB)
  | t + 1 => egStep G η (egPair G η t).1

/-- Primary state sequence `Ψ_t` of Matrix Extra-Gradient (EG). -/
def egState [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (egPair G η t).1

/-- Definition lemma for `egState`. -/
theorem egState_def [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) : egState G η t = (egPair G η t).1 := by rfl

/-- Intermediate prediction sequence `Φ_t` of Matrix Extra-Gradient (EG). -/
def egMid [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (egPair G η t).2

/-- Definition lemma for `egMid`. -/
theorem egMid_def [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) : egMid G η t = (egPair G η t).2 := by rfl

/-- Initial state of EG. -/
@[simp]
theorem egState_zero [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    egState G η 0 = initJointState ιA ιB := by rfl

/-- Intermediate step recurrence of EG. -/
@[simp]
theorem egMid_succ [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    egMid G η (t + 1) = orthProj (egState G η t + η • G.jointGrad (egState G η t)) := by rfl

/-- State step recurrence of EG. -/
@[simp]
theorem egState_succ [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) :
    egState G η (t + 1) = orthProj (egState G η t + η • G.jointGrad (egMid G η (t + 1))) := by rfl

/-- Matrix Extra-Gradient defines a valid `MMPSequence` for `frobRegularizer` when `η > 0`. -/
def eg_isMMPSequence [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) {η : ℝ}
    (hη : 0 < η) : MMPSequence G (frobRegularizer ιA ιB) η where
  state := egState G η
  mid := egMid G η
  init_state := rfl
  mid_step := fun t ↦ by
    rw [frobRegularizer_h, frobRegularizer_gradH, frobReg_proxMap_iff_eq_orthProj hη, egMid_succ]
  state_step := fun t ↦ by
    rw [frobRegularizer_h, frobRegularizer_gradH, frobReg_proxMap_iff_eq_orthProj hη, egState_succ]

/-- One step of MMWU with Advice (MMP instantiated with the negative von Neumann entropy
regularizer), returning `(Ψ_{t+1}, Φ_{t+1})`. -/
def mmwuAdviceStep (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) × (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :=
  let Φ' := logitMap (cfc Real.log Ψ.1 + η • (G.jointGrad Ψ).1,
    cfc Real.log Ψ.2 + η • (G.jointGrad Ψ).2)
  (logitMap (cfc Real.log Ψ.1 + η • (G.jointGrad Φ').1,
    cfc Real.log Ψ.2 + η • (G.jointGrad Φ').2), Φ')

/-- Definition lemma for `mmwuAdviceStep`. -/
theorem mmwuAdviceStep_def (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    mmwuAdviceStep G η Ψ =
      let Φ' := logitMap (cfc Real.log Ψ.1 + η • (G.jointGrad Ψ).1,
        cfc Real.log Ψ.2 + η • (G.jointGrad Ψ).2)
      (logitMap (cfc Real.log Ψ.1 + η • (G.jointGrad Φ').1,
        cfc Real.log Ψ.2 + η • (G.jointGrad Φ').2), Φ') := by rfl

/-- Coupled `(state, mid)` sequence for MMWU with Advice. -/
def mmwuAdvicePair (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    ℕ → (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) × (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
  | 0 => (initJointState ιA ιB, initJointState ιA ιB)
  | t + 1 => mmwuAdviceStep G η (mmwuAdvicePair G η t).1

/-- Primary state sequence `Ψ_t` of MMWU with Advice. -/
def mmwuAdviceState (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (mmwuAdvicePair G η t).1

/-- Definition lemma for `mmwuAdviceState`. -/
theorem mmwuAdviceState_def (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    mmwuAdviceState G η t = (mmwuAdvicePair G η t).1 := by rfl

/-- Intermediate prediction sequence `Φ_t` of MMWU with Advice. -/
def mmwuAdviceMid (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (mmwuAdvicePair G η t).2

/-- Definition lemma for `mmwuAdviceMid`. -/
theorem mmwuAdviceMid_def (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    mmwuAdviceMid G η t = (mmwuAdvicePair G η t).2 := by rfl

/-- Initial state of MMWU with Advice. -/
@[simp]
theorem mmwuAdviceState_zero (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    mmwuAdviceState G η 0 = initJointState ιA ιB := by rfl

/-- Intermediate step recurrence of MMWU with Advice. -/
@[simp]
theorem mmwuAdviceMid_succ (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    mmwuAdviceMid G η (t + 1) =
      logitMap
        (cfc Real.log (mmwuAdviceState G η t).1 +
            η • (G.jointGrad (mmwuAdviceState G η t)).1,
          cfc Real.log (mmwuAdviceState G η t).2 +
            η • (G.jointGrad (mmwuAdviceState G η t)).2) := by
  rfl

/-- State step recurrence of MMWU with Advice. -/
@[simp]
theorem mmwuAdviceState_succ (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    mmwuAdviceState G η (t + 1) =
      logitMap
        (cfc Real.log (mmwuAdviceState G η t).1 +
            η • (G.jointGrad (mmwuAdviceMid G η (t + 1))).1,
          cfc Real.log (mmwuAdviceState G η t).2 +
            η • (G.jointGrad (mmwuAdviceMid G η (t + 1))).2) := by
  rfl

private lemma isHermitian_cfc_log_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : (cfc Real.log A).IsHermitian := by
  rw [Matrix.IsHermitian, ← star_eq_conjTranspose, ← cfc_star]; rfl

private lemma isJointHermitian_cfc_log_add_smul {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} {η : ℝ}
    (hY : IsJointHermitian Y) :
    IsJointHermitian (cfc Real.log X.1 + η • Y.1, cfc Real.log X.2 + η • Y.2) := by
  rw [isJointHermitian_iff] at hY ⊢
  exact ⟨(isHermitian_cfc_log_mat X.1).add (hY.1.smul (IsSelfAdjoint.all η)),
    (isHermitian_cfc_log_mat X.2).add (hY.2.smul (IsSelfAdjoint.all η))⟩

private lemma mmwuAdvice_mem [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X)) (t : ℕ) :
    mmwuAdviceState G η t ∈ jointSpectraplex ιA ιB ∧
      mmwuAdviceMid G η t ∈ jointSpectraplex ιA ιB := by
  induction t with
  | zero => exact ⟨initJointState_mem_jointSpectraplex ιA ιB,
      initJointState_mem_jointSpectraplex ιA ιB⟩
  | succ k ih =>
    have hmid : mmwuAdviceMid G η (k + 1) ∈ jointSpectraplex ιA ιB := by
      rw [mmwuAdviceMid_succ]
      exact logitMap_mem_jointSpectraplex
        (isJointHermitian_cfc_log_add_smul (hgrad _ ih.1))
    have hst : mmwuAdviceState G η (k + 1) ∈ jointSpectraplex ιA ιB := by
      rw [mmwuAdviceState_succ]
      exact logitMap_mem_jointSpectraplex
        (isJointHermitian_cfc_log_add_smul (hgrad _ hmid))
    exact ⟨hst, hmid⟩

/-- MMWU with Advice defines a valid `MMPSequence` for `vnRegularizer` when `η > 0` and
`G.jointGrad` preserves Hermitianness on `jointSpectraplex`. -/
def mmwuAdvice_isMMPSequence [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) {η : ℝ}
    (hη : 0 < η) (hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X)) :
    MMPSequence G (vnRegularizer ιA ιB) η where
  state := mmwuAdviceState G η
  mid := mmwuAdviceMid G η
  init_state := rfl
  mid_step := fun t ↦ by
    have hH := hgrad _ (mmwuAdvice_mem G η hgrad t).1
    rw [vnRegularizer_h, vnRegularizer_gradH, vnReg_proxMap_iff_eq_logitMap hη hH,
      mmwuAdviceMid_succ]
  state_step := fun t ↦ by
    have hH := hgrad _ (mmwuAdvice_mem G η hgrad (t + 1)).2
    rw [vnRegularizer_h, vnRegularizer_gradH, vnReg_proxMap_iff_eq_logitMap hη hH,
      mmwuAdviceState_succ]

end MatrixMirrorProx

/-! ### Section 4: Optimistic Matrix Mirror Prox (`alg:SCMMP`, OMEG, and `alg:OMMWU`) -/

section OptimisticMatrixMirrorProx

variable {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype Ω]

/-- An execution sequence of the Optimistic Matrix Mirror Prox (OMMP) method (`alg:SCMMP`,
`eqn:state_peg`, `eqn:mom_peg`) with regularizer `R` and step size `η`. -/
structure OMMPSequence (G : QuantumZeroSumGame ιA ιB Ω) (R : BregmanRegularizer ιA ιB)
    (η : ℝ) where
  /-- State iterates `Ψ_t`. -/
  state : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ
  /-- Optimistic momentum iterates `Φ_t`. -/
  mom : ℕ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ
  /-- Initial state `Ψ_0 = (I_A / |ιA|, I_B / |ιB|)`. -/
  init_state : state 0 = initJointState ιA ιB
  /-- Initial momentum `Φ_0 = (I_A / |ιA|, I_B / |ιB|)`. -/
  init_mom : mom 0 = initJointState ιA ιB
  /-- Every state iterate lies in `R.domGrad`. -/
  state_mem_dom : ∀ t, state t ∈ R.domGrad
  /-- Every momentum iterate lies in `R.domGrad`. -/
  mom_mem_dom : ∀ t, mom t ∈ R.domGrad
  /-- State proximal update `Ψ_{t+1} = ProxΠ_C^{h,η}(Φ_t, F(Ψ_t))` (`eqn:state_peg`). -/
  state_step : ∀ t, IsProxMapPoint R.h R.gradH η (mom t) (G.jointGrad (state t)) (state (t + 1))
  /-- Momentum proximal update `Φ_{t+1} = ProxΠ_C^{h,η}(Φ_t, F(Ψ_{t+1}))` (`eqn:mom_peg`). -/
  mom_step : ∀ t, IsProxMapPoint R.h R.gradH η (mom t) (G.jointGrad (state (t + 1))) (mom (t + 1))
  /-- First-order optimality of the state update (`eqn:state_peg`). -/
  state_firstOrder : ∀ t, ∀ Z ∈ jointSpectraplex ιA ιB,
    0 ≤ jointInner (-G.jointGrad (state t) + η⁻¹ • (R.gradH (state (t + 1)) - R.gradH (mom t)))
      (Z - state (t + 1))
  /-- First-order optimality of the momentum update (`eqn:mom_peg`). -/
  mom_firstOrder : ∀ t, ∀ Z ∈ jointSpectraplex ιA ιB,
    0 ≤ jointInner (-G.jointGrad (state (t + 1)) + η⁻¹ • (R.gradH (mom (t + 1)) - R.gradH (mom t)))
      (Z - mom (t + 1))

/-- Every state iterate of an `OMMPSequence` belongs to `jointSpectraplex`. -/
theorem OMMPSequence.state_mem_jointSpectraplex {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (t : ℕ) :
    S.state t ∈ jointSpectraplex ιA ιB :=
  R.domGrad_subset (S.state_mem_dom t)

/-- Every momentum iterate of an `OMMPSequence` belongs to `jointSpectraplex`. -/
theorem OMMPSequence.mom_mem_jointSpectraplex {G : QuantumZeroSumGame ιA ιB Ω}
    {R : BregmanRegularizer ιA ιB} {η : ℝ} (S : OMMPSequence G R η) (t : ℕ) :
    S.mom t ∈ jointSpectraplex ιA ιB :=
  R.domGrad_subset (S.mom_mem_dom t)

/-- Coupled `(state, mom)` recurrence for Optimistic Matrix Extra-Gradient (OMEG), i.e., OMMP
instantiated with the squared Frobenius norm regularizer. -/
def omegPair [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    ℕ → (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) × (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
  | 0 => (initJointState ιA ιB, initJointState ιA ιB)
  | t + 1 =>
    let p := omegPair G η t
    let Ψ' := orthProj (p.2 + η • G.jointGrad p.1)
    (Ψ', orthProj (p.2 + η • G.jointGrad Ψ'))

/-- State sequence `Ψ_t` of Optimistic Matrix Extra-Gradient (OMEG). -/
def omegState [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (omegPair G η t).1

/-- Definition lemma for `omegState`. -/
theorem omegState_def [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) : omegState G η t = (omegPair G η t).1 := by rfl

/-- Momentum sequence `Φ_t` of Optimistic Matrix Extra-Gradient (OMEG). -/
def omegMom [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (omegPair G η t).2

/-- Definition lemma for `omegMom`. -/
theorem omegMom_def [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) : omegMom G η t = (omegPair G η t).2 := by rfl

/-- Initial state of OMEG. -/
@[simp]
theorem omegState_zero [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    omegState G η 0 = initJointState ιA ιB := by rfl

/-- Initial momentum of OMEG. -/
@[simp]
theorem omegMom_zero [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    omegMom G η 0 = initJointState ιA ιB := by rfl

/-- State update recurrence of OMEG: `Ψ_{t+1} = orthProj (Φ_t + η • F(Ψ_t))`. -/
@[simp]
theorem omegState_succ [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) :
    omegState G η (t + 1) = orthProj (omegMom G η t + η • G.jointGrad (omegState G η t)) := by rfl

/-- Momentum update recurrence of OMEG: `Φ_{t+1} = orthProj (Φ_t + η • F(Ψ_{t+1}))`. -/
@[simp]
theorem omegMom_succ [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (t : ℕ) :
    omegMom G η (t + 1) = orthProj (omegMom G η t + η • G.jointGrad (omegState G η (t + 1))) := by
  rfl

/-- OMEG constructs a valid `OMMPSequence` for `frobRegularizer` whenever `η > 0`. -/
def omegSequence [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) {η : ℝ}
    (hη : 0 < η) : OMMPSequence G (frobRegularizer ιA ιB) η where
  state := omegState G η
  mom := omegMom G η
  init_state := rfl
  init_mom := rfl
  state_mem_dom := fun t ↦ by
    rw [frobRegularizer_domGrad]
    cases t with
    | zero => exact initJointState_mem_jointSpectraplex ιA ιB
    | succ k => exact orthProj_mem _
  mom_mem_dom := fun t ↦ by
    rw [frobRegularizer_domGrad]
    cases t with
    | zero => exact initJointState_mem_jointSpectraplex ιA ιB
    | succ k => exact orthProj_mem _
  state_step := fun t ↦ by
    rw [frobRegularizer_h, frobRegularizer_gradH, frobReg_proxMap_iff_eq_orthProj hη,
      omegState_succ]
  mom_step := fun t ↦ by
    rw [frobRegularizer_h, frobRegularizer_gradH, frobReg_proxMap_iff_eq_orthProj hη, omegMom_succ]
  state_firstOrder := fun t Z hZ ↦ by
    rw [frobRegularizer_gradH, omegState_succ]
    exact frobReg_proxMap_firstOrder hη (omegMom G η t) (G.jointGrad (omegState G η t)) Z hZ
  mom_firstOrder := fun t Z hZ ↦ by
    rw [frobRegularizer_gradH, omegMom_succ]
    exact frobReg_proxMap_firstOrder hη (omegMom G η t) (G.jointGrad (omegState G η (t + 1))) Z hZ

/-- State sequence of `omegSequence`. -/
@[simp]
theorem omegSequence_state [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) {η : ℝ}
    (hη : 0 < η) (t : ℕ) : (omegSequence G hη).state t = omegState G η t := by rfl

/-- Momentum sequence of `omegSequence`. -/
@[simp]
theorem omegSequence_mom [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) {η : ℝ}
    (hη : 0 < η) (t : ℕ) : (omegSequence G hη).mom t = omegMom G η t := by rfl

/-- Coupled `(state, mom)` recurrence for Optimistic Matrix Multiplicative Weights Update
(OMMWU, `alg:OMMWU`), i.e., OMMP instantiated with the negative von Neumann entropy regularizer. -/
def ommwPair (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    ℕ → (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) × (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
  | 0 => (initJointState ιA ιB, initJointState ιA ιB)
  | t + 1 =>
    let p := ommwPair G η t
    let Ψ' := logitMap (cfc Real.log p.2.1 + η • (G.jointGrad p.1).1,
      cfc Real.log p.2.2 + η • (G.jointGrad p.1).2)
    (Ψ', logitMap (cfc Real.log p.2.1 + η • (G.jointGrad Ψ').1,
      cfc Real.log p.2.2 + η • (G.jointGrad Ψ').2))

/-- State sequence `Ψ_t` of Optimistic Matrix Multiplicative Weights Update (OMMWU). -/
def ommwState (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (ommwPair G η t).1

/-- Definition lemma for `ommwState`. -/
theorem ommwState_def (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    ommwState G η t = (ommwPair G η t).1 := by rfl

/-- Momentum sequence `Φ_t` of Optimistic Matrix Multiplicative Weights Update (OMMWU). -/
def ommwMom (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (ommwPair G η t).2

/-- Definition lemma for `ommwMom`. -/
theorem ommwMom_def (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    ommwMom G η t = (ommwPair G η t).2 := by rfl

/-- Initial state of OMMWU. -/
@[simp]
theorem ommwState_zero (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    ommwState G η 0 = initJointState ιA ιB := by rfl

/-- Initial momentum of OMMWU. -/
@[simp]
theorem ommwMom_zero (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) :
    ommwMom G η 0 = initJointState ιA ιB := by rfl

/-- State update recurrence of OMMWU (`alg:OMMWU`). -/
@[simp]
theorem ommwState_succ (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    ommwState G η (t + 1) =
      logitMap (cfc Real.log (ommwMom G η t).1 + η • (G.jointGrad (ommwState G η t)).1,
        cfc Real.log (ommwMom G η t).2 + η • (G.jointGrad (ommwState G η t)).2) := by rfl

/-- Momentum update recurrence of OMMWU (`alg:OMMWU`). -/
@[simp]
theorem ommwMom_succ (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ) (t : ℕ) :
    ommwMom G η (t + 1) =
      logitMap (cfc Real.log (ommwMom G η t).1 + η • (G.jointGrad (ommwState G η (t + 1))).1,
        cfc Real.log (ommwMom G η t).2 + η • (G.jointGrad (ommwState G η (t + 1))).2) := by rfl

private lemma ommw_mem_dom [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) (η : ℝ)
    (hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X)) (t : ℕ) :
    ommwState G η t ∈ (vnRegularizer ιA ιB).domGrad ∧
      ommwMom G η t ∈ (vnRegularizer ιA ιB).domGrad := by
  induction t with
  | zero =>
    exact ⟨initJointState_mem_vnRegularizer_domGrad, initJointState_mem_vnRegularizer_domGrad⟩
  | succ k ih =>
    have hW1 : IsJointHermitian
        (cfc Real.log (ommwMom G η k).1 + η • (G.jointGrad (ommwState G η k)).1,
          cfc Real.log (ommwMom G η k).2 + η • (G.jointGrad (ommwState G η k)).2) :=
      isJointHermitian_cfc_log_add_smul
        (hgrad _ ((vnRegularizer ιA ιB).domGrad_subset ih.1))
    have hst : ommwState G η (k + 1) ∈ (vnRegularizer ιA ιB).domGrad := by
      rw [vnRegularizer_domGrad, ommwState_succ]
      exact ⟨logitMap_mem_jointSpectraplex hW1, posDef_logitMap hW1⟩
    have hW2 : IsJointHermitian
        (cfc Real.log (ommwMom G η k).1 + η • (G.jointGrad (ommwState G η (k + 1))).1,
          cfc Real.log (ommwMom G η k).2 + η • (G.jointGrad (ommwState G η (k + 1))).2) :=
      isJointHermitian_cfc_log_add_smul
        (hgrad _ ((vnRegularizer ιA ιB).domGrad_subset hst))
    have hmom : ommwMom G η (k + 1) ∈ (vnRegularizer ιA ιB).domGrad := by
      rw [vnRegularizer_domGrad, ommwMom_succ]
      exact ⟨logitMap_mem_jointSpectraplex hW2, posDef_logitMap hW2⟩
    exact ⟨hst, hmom⟩

/-- OMMWU constructs a valid `OMMPSequence` for `vnRegularizer` whenever `η > 0` and
`G.jointGrad` preserves Hermitianness on `jointSpectraplex`. -/
def ommwSequence [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) {η : ℝ}
    (hη : 0 < η) (hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X)) :
    OMMPSequence G (vnRegularizer ιA ιB) η where
  state := ommwState G η
  mom := ommwMom G η
  init_state := rfl
  init_mom := rfl
  state_mem_dom := fun t ↦ (ommw_mem_dom G η hgrad t).1
  mom_mem_dom := fun t ↦ (ommw_mem_dom G η hgrad t).2
  state_step := fun t ↦ by
    have hH := hgrad _ ((vnRegularizer ιA ιB).domGrad_subset (ommw_mem_dom G η hgrad t).1)
    rw [vnRegularizer_h, vnRegularizer_gradH, vnReg_proxMap_iff_eq_logitMap hη hH, ommwState_succ]
  mom_step := fun t ↦ by
    have hH := hgrad _ ((vnRegularizer ιA ιB).domGrad_subset (ommw_mem_dom G η hgrad (t + 1)).1)
    rw [vnRegularizer_h, vnRegularizer_gradH, vnReg_proxMap_iff_eq_logitMap hη hH, ommwMom_succ]
  state_firstOrder := fun t Z hZ ↦ by
    have hH := hgrad _ ((vnRegularizer ιA ιB).domGrad_subset (ommw_mem_dom G η hgrad t).1)
    rw [vnRegularizer_gradH, ommwState_succ]
    exact (vnReg_proxMap_firstOrder (X := ommwMom G η t) hη hH hZ).ge
  mom_firstOrder := fun t Z hZ ↦ by
    have hH := hgrad _ ((vnRegularizer ιA ιB).domGrad_subset (ommw_mem_dom G η hgrad (t + 1)).1)
    rw [vnRegularizer_gradH, ommwMom_succ]
    exact (vnReg_proxMap_firstOrder (X := ommwMom G η t) hη hH hZ).ge

/-- State sequence of `ommwSequence`. -/
@[simp]
theorem ommwSequence_state [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) {η : ℝ}
    (hη : 0 < η) (hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X))
    (t : ℕ) : (ommwSequence G hη hgrad).state t = ommwState G η t := by rfl

/-- Momentum sequence of `ommwSequence`. -/
@[simp]
theorem ommwSequence_mom [Nonempty ιA] [Nonempty ιB] (G : QuantumZeroSumGame ιA ιB Ω) {η : ℝ}
    (hη : 0 < η) (hgrad : ∀ X ∈ jointSpectraplex ιA ιB, IsJointHermitian (G.jointGrad X))
    (t : ℕ) : (ommwSequence G hη hgrad).mom t = ommwMom G η t := by rfl

end OptimisticMatrixMirrorProx

/-! ### Section 5: Open Lower-Bound Conjecture (`conj:mainconj`) -/

section OpenConjecture

/-- **Tightness / lower-bound conjecture for OMMP (`conj:mainconj`, `introduction.tex:148-151`)**:
there exist nontrivial multi-qubit dimensions `n, m ≥ 1` (`2^n, 2^m ≥ 2`), a finite-valued quantum
zero-sum game `G` on `QubitIdx n × QubitIdx m`, and constants `c > 0`, `ε₀ > 0` such that for
both OMMP instantiations studied in the paper — OMEG (`frobRegularizer`) and OMMWU
(`vnRegularizer`), both having `initJointState ∈ R.domGrad` and inhabited `OMMPSequence`s — at
every convergent step size `0 < η ≤ R.μ / (2 * γ)` (where `γ > 0` is a Lipschitz constant of
`G.jointGrad` with respect to `(R.primalNorm, R.dualNorm)`), every `OMMPSequence G R η` requires
at least `c / ε` iterations (`Ω_d(1 / ε)`) to achieve an additive `ε`-Nash equilibrium for
`ε ∈ (0, ε₀)`. -/
def OMMPLowerBoundConjecture : Prop :=
  ∃ (n m k : ℕ), 1 ≤ n ∧ 1 ≤ m ∧
    ∃ (G : QuantumZeroSumGame (QubitIdx n) (QubitIdx m) (Fin k)) (c ε₀ : ℝ),
      0 < c ∧ 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        (∀ η > 0,
          (∃ γ > 0,
            (∀ X ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
              ∀ Y ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
                (frobRegularizer (QubitIdx n) (QubitIdx m)).dualNorm
                  (G.jointGrad X - G.jointGrad Y) ≤
                γ * (frobRegularizer (QubitIdx n) (QubitIdx m)).primalNorm (X - Y)) ∧
            2 * γ * η ≤ (frobRegularizer (QubitIdx n) (QubitIdx m)).μ) →
          ∀ S : OMMPSequence G (frobRegularizer (QubitIdx n) (QubitIdx m)) η,
          ∀ T : ℕ, 0 < T → G.IsAdditiveEpsNash ε (avgIterate S.state T) → c / ε ≤ (T : ℝ)) ∧
        (∀ η > 0,
          (∃ γ > 0,
            (∀ X ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
              ∀ Y ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
                (vnRegularizer (QubitIdx n) (QubitIdx m)).dualNorm
                  (G.jointGrad X - G.jointGrad Y) ≤
                γ * (vnRegularizer (QubitIdx n) (QubitIdx m)).primalNorm (X - Y)) ∧
            2 * γ * η ≤ (vnRegularizer (QubitIdx n) (QubitIdx m)).μ) →
          ∀ S : OMMPSequence G (vnRegularizer (QubitIdx n) (QubitIdx m)) η,
          ∀ T : ℕ, 0 < T → G.IsAdditiveEpsNash ε (avgIterate S.state T) → c / ε ≤ (T : ℝ))

/-- Definition lemma for `OMMPLowerBoundConjecture`. -/
theorem ommpLowerBoundConjecture_def :
    OMMPLowerBoundConjecture =
      (∃ (n m k : ℕ), 1 ≤ n ∧ 1 ≤ m ∧
        ∃ (G : QuantumZeroSumGame (QubitIdx n) (QubitIdx m) (Fin k)) (c ε₀ : ℝ),
          0 < c ∧ 0 < ε₀ ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
            (∀ η > 0,
              (∃ γ > 0,
                (∀ X ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
                  ∀ Y ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
                    (frobRegularizer (QubitIdx n) (QubitIdx m)).dualNorm
                      (G.jointGrad X - G.jointGrad Y) ≤
                    γ * (frobRegularizer (QubitIdx n) (QubitIdx m)).primalNorm (X - Y)) ∧
                2 * γ * η ≤ (frobRegularizer (QubitIdx n) (QubitIdx m)).μ) →
              ∀ S : OMMPSequence G (frobRegularizer (QubitIdx n) (QubitIdx m)) η,
              ∀ T : ℕ, 0 < T → G.IsAdditiveEpsNash ε (avgIterate S.state T) → c / ε ≤ (T : ℝ)) ∧
            (∀ η > 0,
              (∃ γ > 0,
                (∀ X ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
                  ∀ Y ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
                    (vnRegularizer (QubitIdx n) (QubitIdx m)).dualNorm
                      (G.jointGrad X - G.jointGrad Y) ≤
                    γ * (vnRegularizer (QubitIdx n) (QubitIdx m)).primalNorm (X - Y)) ∧
                2 * γ * η ≤ (vnRegularizer (QubitIdx n) (QubitIdx m)).μ) →
              ∀ S : OMMPSequence G (vnRegularizer (QubitIdx n) (QubitIdx m)) η,
              ∀ T : ℕ, 0 < T → G.IsAdditiveEpsNash ε (avgIterate S.state T) →
                c / ε ≤ (T : ℝ))) := by
  rfl

/-- Equivalence characterization of `OMMPLowerBoundConjecture`. -/
theorem ommpLowerBoundConjecture_iff :
    OMMPLowerBoundConjecture ↔
      ∃ (n m k : ℕ), 1 ≤ n ∧ 1 ≤ m ∧
        ∃ (G : QuantumZeroSumGame (QubitIdx n) (QubitIdx m) (Fin k)) (c ε₀ : ℝ),
          0 < c ∧ 0 < ε₀ ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
            (∀ η > 0,
              (∃ γ > 0,
                (∀ X ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
                  ∀ Y ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
                    (frobRegularizer (QubitIdx n) (QubitIdx m)).dualNorm
                      (G.jointGrad X - G.jointGrad Y) ≤
                    γ * (frobRegularizer (QubitIdx n) (QubitIdx m)).primalNorm (X - Y)) ∧
                2 * γ * η ≤ (frobRegularizer (QubitIdx n) (QubitIdx m)).μ) →
              ∀ S : OMMPSequence G (frobRegularizer (QubitIdx n) (QubitIdx m)) η,
              ∀ T : ℕ, 0 < T → G.IsAdditiveEpsNash ε (avgIterate S.state T) → c / ε ≤ (T : ℝ)) ∧
            (∀ η > 0,
              (∃ γ > 0,
                (∀ X ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
                  ∀ Y ∈ jointSpectraplex (QubitIdx n) (QubitIdx m),
                    (vnRegularizer (QubitIdx n) (QubitIdx m)).dualNorm
                      (G.jointGrad X - G.jointGrad Y) ≤
                    γ * (vnRegularizer (QubitIdx n) (QubitIdx m)).primalNorm (X - Y)) ∧
                2 * γ * η ≤ (vnRegularizer (QubitIdx n) (QubitIdx m)).μ) →
              ∀ S : OMMPSequence G (vnRegularizer (QubitIdx n) (QubitIdx m)) η,
              ∀ T : ℕ, 0 < T → G.IsAdditiveEpsNash ε (avgIterate S.state T) → c / ε ≤ (T : ℝ)) := by
  rfl

end OpenConjecture

end Papers.arxiv_2311_10859

end
