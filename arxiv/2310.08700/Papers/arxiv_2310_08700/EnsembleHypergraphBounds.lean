module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Algebraic Connectivity
   Characterization of Ensemble Random Hypergraphs", arXiv:2310.08700,
   https://arxiv.org/abs/2310.08700. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08700.HypergraphLaplacian
public import Papers.arxiv_2310_08700.TensorCourantFischer
public import Papers.arxiv_2310_08700.TensorLiebConcentration

import PaperLib.Probability.Concentration.MatrixChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Algebraic Connectivity Concentration Bounds for Ensemble Random Hypergraphs

This module formalizes Section 5 (`\label{sec: Algebraic Connectivity of Ensemble Hypergraphs}`)
of Shih-Yu Chang, *Algebraic Connectivity Characterization of Ensemble Random Hypergraphs*
(`TenConHypergraph_v2.tex`, `arXiv:2310.08700`), together with
formal counterexample witnesses for the source discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

- **Chernoff bounds for algebraic connectivity (`\label{thm:Chernoff Bounds}`,
  Equations (56)–(58))**:
  `ensemble_hypergraph_chernoff_upper`, `ensemble_hypergraph_chernoff_lower`.
- **Bennett bound for algebraic connectivity (`\label{thm:Bennett Bounds}`, Equations (63)–(64))**:
  `ensemble_hypergraph_bennett_upper`.
- **Bernstein bound for algebraic connectivity (`\label{thm:Bernstein Bounds}`,
  Equations (68)–(70))**:
  `ensemble_hypergraph_bernstein_upper`.
- **Errata verification witnesses**:
  `erratum_degreeTensor_offDiagonal_nonzero`,
  `erratum_chernoff_requires_upper_bound`,
  `erratum_bernstein_requires_dominating_square`.

## Source correspondence

All references are to `TenConHypergraph_v2.tex`:
- Section 5.1 (`\label{subsec: Chernoff Bounds for Algebraic Connectivity of Ensemble Hypergraphs}`,
  Theorem 4 `\label{thm:Chernoff Bounds}`, Equations (56)–(62)):
  `ensemble_hypergraph_chernoff_upper`, `ensemble_hypergraph_chernoff_lower`.
- Section 5.2 (`\label{subsec: Bennett Bounds for Algebraic Connectivity of Ensemble Hypergraphs}`,
  Theorem 5 `\label{thm:Bennett Bounds}`, Equations (63)–(67)):
  `ensemble_hypergraph_bennett_upper`.
- Section 5.3
  (`\label{subsec: Bernstein Bounds for Algebraic Connectivity of Ensemble Hypergraphs}`,
  Theorem 6 `\label{thm:Bernstein Bounds}`, Equations (63)–(67)):
  `ensemble_hypergraph_bernstein_upper`.

See `README.md#formalization-notes` for formalization notes on Theorems 4 and 6.
-/

public section

noncomputable section

open Filter MeasureTheory Module NormedSpace ProbabilityTheory Set Topology
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_08700

/-! ### 1. Shared Master Compression Bound and Analytic Helpers -/

section Helpers

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma two_le_card_injective_eb {M m : ℕ} (hM : 1 ≤ M) (hMm : M < m) :
    2 ≤ Nat.factorial m / Nat.factorial (m - M) := by
  rw [← card_injective_uniformIndex hMm.le, Fintype.card_subtype]
  let f₀ : Fin M → Fin m := fun r ↦ ⟨r.1, by omega⟩
  let f₁ : Fin M → Fin m := fun r ↦ if r.1 = 0 then ⟨M, hMm⟩ else ⟨r.1, by omega⟩
  have hf₀ : Function.Injective f₀ := fun a b hab ↦ Fin.ext (Fin.mk.inj hab)
  have hf₁ : Function.Injective f₁ := by
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [f₁, ha, ↓reduceIte, hb, Fin.mk.injEq] at hab; omega
    · simp only [f₁, ha, ↓reduceIte, hb, Fin.mk.injEq] at hab; omega
    · simp only [f₁, ha, ↓reduceIte, hb, Fin.mk.injEq] at hab; exact Fin.ext hab
  have hne : f₀ ≠ f₁ := fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [f₀, f₁, ↓reduceIte, Fin.mk.injEq] at h0
    omega
  have hsub : ({f₀, f₁} : Finset (Fin M → Fin m)) ⊆
      Finset.univ.filter Function.Injective := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hf₀, hf₁]
  calc 2 = ({f₀, f₁} : Finset (Fin M → Fin m)).card := (Finset.card_pair hne).symm
    _ ≤ (Finset.univ.filter Function.Injective).card := Finset.card_le_card hsub

private lemma card_injective_le_pow_eb {M m : ℕ} (hMm : M ≤ m) :
    Nat.factorial m / Nat.factorial (m - M) ≤ m ^ M := by
  rw [← card_injective_uniformIndex hMm]
  calc Fintype.card {f : Fin M → Fin m // Function.Injective f}
      ≤ Fintype.card (Fin M → Fin m) := Fintype.card_subtype_le _
    _ = m ^ M := by simp [Fintype.card_pi, Fintype.card_fin]

private lemma codim_injective_uniformIndex_eb {M m : ℕ} (hM : 1 ≤ M) (hMm : M < m) :
    Fintype.card (Fin M → Fin m) - (Nat.factorial m / Nat.factorial (m - M) - 1) + 1 =
      m ^ M - Nat.factorial m / Nat.factorial (m - M) + 2 := by
  have hcard : Fintype.card (Fin M → Fin m) = m ^ M := by
    simp [Fintype.card_pi, Fintype.card_fin]
  have h2 : 2 ≤ Nat.factorial m / Nat.factorial (m - M) := two_le_card_injective_eb hM hMm
  have hle : Nat.factorial m / Nat.factorial (m - M) ≤ m ^ M := card_injective_le_pow_eb hMm.le
  rw [hcard]
  generalize hc : Nat.factorial m / Nat.factorial (m - M) = c at h2 hle ⊢
  generalize hp : m ^ M = p at hle ⊢
  omega

omit [IsProbabilityMeasure μ] in
private lemma isSymm_integral_eb {X : Ω → Matrix d d ℝ}
    (hXint : Integrable X μ) (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) :
    (∫ ω, X ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul }
  have hT : Matrix.transpose (∫ ω, X ω ∂μ) = ∫ ω, Matrix.transpose (X ω) ∂μ :=
    (T.integral_comp_comm hXint).symm
  change Matrix.transpose (∫ ω, X ω ∂μ) = ∫ ω, X ω ∂μ
  rw [hT]; exact integral_congr_ae hXs

private lemma isSymm_tensorExpVal_eb {X : Ω → Matrix d d ℝ}
    (hXm : AEMeasurable X μ) (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    (tensorExpVal μ X).IsSymm := by
  rw [tensorExpVal_def]
  exact isSymm_integral_eb (Integrable.of_bound hXm.aestronglyMeasurable b hXb) hXs

private lemma trace_exp_smul_le_card_mul_exp {r : Type*} [Fintype r] [DecidableEq r]
    {S : Matrix r r ℝ} (hS : S.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    (NormedSpace.exp (c • S)).trace ≤ (Fintype.card r : ℝ) * Real.exp (c * kthEigenvalue S 1) := by
  by_cases hr : Nonempty r
  · have hcS : (c • S).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hS.eq]
    have htr : (NormedSpace.exp (c • S)).trace = ∑ i : r, Real.exp (c * hS.eigenvalues i) := by
      let _ : NormedAlgebra ℝ (Matrix r r ℝ) := Matrix.l2OpNormedAlgebraReal
      rw [← CFC.real_exp_eq_normedSpace_exp hcS.isSelfAdjoint,
        ← cfc_comp_smul c Real.exp S Real.continuous_exp.continuousOn hS.isSelfAdjoint,
        hS.trace_cfc]
      rfl
    rw [htr, kthEigenvalue_one_eq_lambdaMax hS]
    calc ∑ i : r, Real.exp (c * hS.eigenvalues i)
        ≤ ∑ _ : r, Real.exp (c * S.lambdaMax) :=
          Finset.sum_le_sum fun i _ ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS.le_lambdaMax_eigenvalues i) hc)
      _ = (Fintype.card r : ℝ) * Real.exp (c * S.lambdaMax) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  · rw [not_nonempty_iff] at hr
    simp

omit [Fintype d] [DecidableEq d] in
private lemma isSymm_sum_eb {ι : Type*} (s : Finset ι) (f : ι → Matrix d d ℝ)
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ hf i hi

omit [Fintype d] [DecidableEq d] in
private lemma continuous_normedSpace_exp_matrix {m : Type*} [Fintype m] [DecidableEq m] :
    Continuous (fun A : Matrix m m ℝ ↦ NormedSpace.exp A) := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [continuous_iff_continuousAt]
  intro A₀
  have hball : ∀ A ∈ Metric.ball A₀ 1, ‖A‖ ≤ ‖A₀‖ + 1 := fun A hA ↦ by
    have hd : dist A A₀ < 1 := Metric.mem_ball.mp hA
    rw [dist_eq_norm] at hd
    calc ‖A‖ = ‖(A - A₀) + A₀‖ := by simp
      _ ≤ ‖A - A₀‖ + ‖A₀‖ := norm_add_le _ _
      _ ≤ ‖A₀‖ + 1 := by linarith
  have heq : (fun A : Matrix m m ℝ ↦ NormedSpace.exp A) =
      fun A ↦ ∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ • A ^ n := by
    funext A; exact congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) A
  rw [heq]
  refine (continuousOn_tsum (f := fun n (A : Matrix m m ℝ) ↦ (Nat.factorial n : ℝ)⁻¹ • A ^ n)
    (u := fun n : ℕ ↦ (‖A₀‖ + 1) ^ n / (Nat.factorial n : ℝ))
    (fun n ↦ (((continuous_const (y := (Nat.factorial n : ℝ)⁻¹)).smul
      (continuous_pow n))).continuousOn)
    (Real.summable_pow_div_factorial (‖A₀‖ + 1))
    (fun n A hA ↦ ?_)).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [pow_zero]
    by_cases hm : Nonempty m
    · simp
    · have : IsEmpty m := not_nonempty_iff.mp hm
      rw [Subsingleton.elim (1 : Matrix m m ℝ) 0, norm_zero]
      exact zero_le_one
  · exact (norm_pow_le' A (Nat.pos_of_ne_zero hn)).trans
      (pow_le_pow_left₀ (norm_nonneg A) (hball A hA) n)

omit [Fintype d] [DecidableEq d] in
private lemma isSymm_normedSpace_exp_of_isSymm {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsSymm) : (NormedSpace.exp A).IsSymm := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
  have hst := cfc_star Real.exp A
  simp only [star_trivial] at hst
  exact hst.symm

private lemma prob_kthEigenvalue_sum_ge_le_exp {N : ℕ} {X : Fin N → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {b : ℝ} (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b)
    {A : Fin N → Matrix d d ℝ} (hA_symm : ∀ i, (A i).IsSymm)
    {c t : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (hmgf : ∀ i : Fin N, ∫ ω, NormedSpace.exp (t • X i ω) ∂μ ≤ NormedSpace.exp (c • A i))
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ Fintype.card d) (θ : ℝ) :
    μ.real {ω | θ ≤ kthEigenvalue (∑ i : Fin N, X i ω) r} ≤
      ((Fintype.card d - r + 1 : ℕ) : ℝ) *
        Real.exp (c * kthEigenvalue (∑ i : Fin N, A i) r - t * θ) := by
  have hsumA_herm : (∑ i : Fin N, A i).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_sum_eb Finset.univ A fun i _ ↦ hA_symm i)
  obtain ⟨V, hV, hV_eig⟩ := exists_isometry_kthEigenvalue_one_eq hsumA_herm hr1 hr2
  have hVT : Vᵀ * V = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i : Fin N, X i ω) μ := by
    have hcont : Continuous (fun f : Fin N → Matrix d d ℝ ↦ ∑ i : Fin N, f i) := by
      fun_prop
    exact hcont.measurable.comp_aemeasurable (AEMeasurable.of_eval hX_meas)
  have hsum_symm : ∀ᵐ ω ∂μ, (∑ i : Fin N, X i ω).IsSymm := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin N, (X i ω).IsSymm := ae_all_iff.mpr hX_symm
    filter_upwards [hall] with ω hω
    exact isSymm_sum_eb Finset.univ (fun i ↦ X i ω) fun i _ ↦ hω i
  have hsum_bdd : ∀ᵐ ω ∂μ, ‖∑ i : Fin N, X i ω‖ ≤ (N : ℝ) * b := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin N, ‖X i ω‖ ≤ b := ae_all_iff.mpr hX_bdd
    filter_upwards [hall] with ω hω
    calc ‖∑ i : Fin N, X i ω‖ ≤ ∑ i : Fin N, ‖X i ω‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin N, b := Finset.sum_le_sum fun i _ ↦ hω i
      _ = (N : ℝ) * b := by simp [Finset.sum_const, nsmul_eq_mul]
  have h1 := prob_kthEigenvalue_ge_le hsum_meas hsum_symm hsum_bdd hr1 hr2 θ ht hVT
  have hW_ind : iIndepFun (fun i ω ↦ t • X i ω) μ :=
    hX_ind.comp (fun _ M ↦ t • M) fun _ ↦ measurable_const_smul t
  have h2 := integral_trace_exp_sum_conjTranspose_le (s := Finset.univ)
    hW_ind (fun i ↦ (hX_meas i).const_smul t)
    (fun i _ ↦ by filter_upwards [hX_symm i] with ω hω; exact hω.smul t)
    (b := t * b)
    (fun i _ ↦ by
      filter_upwards [hX_bdd i] with ω hb
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left hb ht.le)
    (A := fun i ↦ c • A i) (fun i _ ↦ (hA_symm i).smul c)
    (fun i _ ↦ hmgf i) V hVT
  have h1' : μ.real {ω | θ ≤ kthEigenvalue (∑ i : Fin N, X i ω) r} ≤
      Real.exp (-t * θ) *
        ∫ ω, (NormedSpace.exp (∑ i ∈ Finset.univ, Vᵀ * (t • X i ω) * V)).trace ∂μ := by
    refine h1.trans_eq ?_
    congr 2
    ext ω
    rw [tensorExp_def]
    congr 2
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  have hsumA : (∑ i ∈ Finset.univ, Vᵀ * (c • A i) * V) = c • (Vᵀ * (∑ i : Fin N, A i) * V) := by
    simp only [Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  rw [hsumA] at h2
  have hVAV_herm : (Vᵀ * (∑ i : Fin N, A i) * V).IsHermitian := by
    have hsumA_tr : (∑ i : Fin N, A i)ᵀ = ∑ i : Fin N, A i := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hsumA_herm.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hsumA_tr, Matrix.mul_assoc]
  have h3 := trace_exp_smul_le_card_mul_exp hVAV_herm hc
  have hV_eig' : kthEigenvalue (Vᵀ * (∑ i : Fin N, A i) * V) 1 =
      kthEigenvalue (∑ i : Fin N, A i) r := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV_eig
  rw [Fintype.card_fin, hV_eig'] at h3
  calc μ.real {ω | θ ≤ kthEigenvalue (∑ i : Fin N, X i ω) r}
      ≤ Real.exp (-t * θ) *
          (NormedSpace.exp (c • (Vᵀ * (∑ i : Fin N, A i) * V))).trace :=
          h1'.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    _ ≤ Real.exp (-t * θ) *
          (((Fintype.card d - r + 1 : ℕ) : ℝ) *
            Real.exp (c * kthEigenvalue (∑ i : Fin N, A i) r)) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = ((Fintype.card d - r + 1 : ℕ) : ℝ) *
          Real.exp (c * kthEigenvalue (∑ i : Fin N, A i) r - t * θ) := by
          rw [← mul_assoc, mul_comm (Real.exp (-t * θ)), mul_assoc, ← Real.exp_add]
          ring_nf

private lemma integral_exp_le_exp_of_ae_le_one_add
    {X Y : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ) (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b)
    (hYint : Integrable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    (hpt : ∀ᵐ ω ∂μ, NormedSpace.exp (X ω) ≤ 1 + Y ω)
    {M : Matrix d d ℝ} (hMs : M.IsSymm) (hYM : ∫ ω, Y ω ∂μ ≤ M) :
    ∫ ω, NormedSpace.exp (X ω) ∂μ ≤ NormedSpace.exp M := by
  have hexp_int : Integrable (fun ω ↦ NormedSpace.exp (X ω)) μ := by
    let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
    refine Integrable.of_bound
      (continuous_normedSpace_exp_matrix.measurable.comp_aemeasurable hXm).aestronglyMeasurable
      (Real.exp b) ?_
    filter_upwards [hXs, hXb] with ω hs hb
    have hH : (X ω).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hs
    rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
    refine norm_cfc_le (Real.exp_nonneg b) fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
      rw [hH.l2_opNorm_eq_norm_eigenvalues]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖X ω‖).trans hb))
  have hrhs_int : Integrable (fun ω ↦ (1 : Matrix d d ℝ) + Y ω) μ :=
    (integrable_const _).add hYint
  have hint_le : ∫ ω, NormedSpace.exp (X ω) ∂μ ≤ 1 + ∫ ω, Y ω ∂μ := by
    have hone : ∫ _ : Ω, (1 : Matrix d d ℝ) ∂μ = 1 := by simp [integral_const, probReal_univ]
    rw [← hone, ← integral_add (integrable_const _) hYint, Matrix.le_iff,
      ← integral_sub hrhs_int hexp_int]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_integral_eb (hrhs_int.sub hexp_int) (by
        filter_upwards [hYs, hXs] with ω hy hx
        exact (Matrix.isSymm_one.add hy).sub (isSymm_normedSpace_exp_of_isSymm hx))))
      fun v ↦ ?_
    let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ star v ⬝ᵥ A *ᵥ v
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    have hL : star v ⬝ᵥ (∫ ω, ((1 + Y ω) - NormedSpace.exp (X ω)) ∂μ) *ᵥ v =
        ∫ ω, (star v ⬝ᵥ ((1 + Y ω) - NormedSpace.exp (X ω)) *ᵥ v) ∂μ :=
      (L.integral_comp_comm (hrhs_int.sub hexp_int)).symm
    rw [hL]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpt] with ω hω
    exact (Matrix.le_iff.mp hω).re_dotProduct_nonneg v
  exact (hint_le.trans (add_le_add_right hYM 1)).trans
    (Matrix.one_add_le_exp_of_isHermitian (Matrix.isHermitian_iff_isSymm.mpr hMs))

omit [IsProbabilityMeasure μ] in
private lemma algebraicConnectivity_eq_ae {N M m : ℕ} (hM : 1 ≤ M) (hMm : M < m)
    {L : Fin N → Ω → UniformTensor M m ℝ}
    (hL_psd : ∀ i, ∀ᵐ ω ∂μ, (L i ω).PosSemidef)
    (hL_ker : ∀ i, ∀ᵐ ω ∂μ,
      ∀ v ∈ zeroEigenSubspace M m, Matrix.mulVec (L i ω) v.ofLp = 0) :
    ∀ᵐ ω ∂μ, algebraicConnectivity (ensembleLaplacian fun i ↦ L i ω) =
      kthEigenvalue (∑ i : Fin N, L i ω) (Nat.factorial m / Nat.factorial (m - M) - 1) := by
  have hall_psd : ∀ᵐ ω ∂μ, ∀ i : Fin N, (L i ω).PosSemidef := ae_all_iff.mpr hL_psd
  have hall_ker : ∀ᵐ ω ∂μ, ∀ i : Fin N,
      ∀ v ∈ zeroEigenSubspace M m, Matrix.mulVec (L i ω) v.ofLp = 0 := ae_all_iff.mpr hL_ker
  filter_upwards [hall_psd, hall_ker] with ω hpsd hker
  have hsum_psd : (∑ i : Fin N, L i ω).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_sum_eb Finset.univ (fun i ↦ L i ω) fun i _ ↦
          Matrix.isHermitian_iff_isSymm.mp (hpsd i).isHermitian))
      fun x ↦ ?_
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_nonneg fun i _ ↦ (hpsd i).re_dotProduct_nonneg x
  have hsum_ker : ∀ v ∈ zeroEigenSubspace M m,
      Matrix.mulVec (∑ i : Fin N, L i ω) v.ofLp = 0 := by
    intro v hv
    simp only [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ ↦ hker i v hv
  rw [ensembleLaplacian_def]
  exact algebraicConnectivity_eq_kthEigenvalue hM hMm hsum_psd hsum_ker

private lemma rpow_chernoff_upper_eq {θ ν : ℝ} (hθ : 0 < θ) :
    (Real.exp θ / (1 + θ) ^ (1 + θ)) ^ ν =
      Real.exp ((θ - (1 + θ) * Real.log (1 + θ)) * ν) := by
  have h1θ : 0 < 1 + θ := by linarith
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos θ) (Real.rpow_pos_of_pos h1θ _)),
    Real.log_div (Real.exp_pos θ).ne' (Real.rpow_pos_of_pos h1θ _).ne',
    Real.log_exp, Real.log_rpow h1θ]

private lemma rpow_chernoff_lower_eq {θ ν : ℝ} (hθ1 : θ < 1) :
    (Real.exp (-θ) / (1 - θ) ^ (1 - θ)) ^ ν =
      Real.exp ((-θ - (1 - θ) * Real.log (1 - θ)) * ν) := by
  have h1θ : 0 < 1 - θ := by linarith
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos (-θ)) (Real.rpow_pos_of_pos h1θ _)),
    Real.log_div (Real.exp_pos (-θ)).ne' (Real.rpow_pos_of_pos h1θ _).ne',
    Real.log_exp, Real.log_rpow h1θ]

private lemma injective_uniformIndex_rank_bounds {M m : ℕ} (hM : 1 ≤ M) (hMm : M < m) :
    1 ≤ Nat.factorial m / Nat.factorial (m - M) - 1 ∧
      Nat.factorial m / Nat.factorial (m - M) - 1 ≤ Fintype.card (Fin M → Fin m) := by
  have h2 : 2 ≤ Nat.factorial m / Nat.factorial (m - M) := two_le_card_injective_eb hM hMm
  have hle : Nat.factorial m / Nat.factorial (m - M) ≤ m ^ M := by
    rw [← card_injective_uniformIndex hMm.le, ← card_uniformIndex]
    exact Fintype.card_subtype_le _
  have hcard : Fintype.card (Fin M → Fin m) = m ^ M := by
    simp [Fintype.card_pi, Fintype.card_fin]
  exact ⟨by omega, by omega⟩

end Helpers

/-! ### 2. Chernoff Bounds for Ensemble Random Hypergraphs (Theorem 4) -/

section Chernoff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4, Upper Tail (`\label{thm:Chernoff Bounds}`, Equation (57))**:
for `N` independent random `2M`-uniform hypergraph Laplacians `ℒ_i` satisfying `0 ⪯ ℒ_i` and
`‖ℒ_i‖ ≤ 1` (`λ_{\max}(ℒ_i) ≤ 1`) a.s. and annihilating `zeroEigenSubspace M m`, with
`ν = λ_{m!/(m-M)! - 1}(∑_{i=1}^N 𝔼 ℒ_i)`, for every `θ > 0`,
`Pr(α(\overline{𝒢}) ≥ (1 + θ) ν) ≤ (m^M - m!/(m-M)! + 2) [e^θ / (1 + θ)^{1+θ}]^ν`. -/
theorem ensemble_hypergraph_chernoff_upper {N M m : ℕ} (hM : 1 ≤ M) (hMm : M < m)
    {L : Fin N → Ω → UniformTensor M m ℝ}
    (hL_ind : iIndepFun L μ) (hL_meas : ∀ i, AEMeasurable (L i) μ)
    (hL_psd : ∀ i, ∀ᵐ ω ∂μ, (L i ω).PosSemidef)
    (hL_norm : ∀ i, ∀ᵐ ω ∂μ, ‖L i ω‖ ≤ 1)
    (hL_ker : ∀ i, ∀ᵐ ω ∂μ,
      ∀ v ∈ zeroEigenSubspace M m, Matrix.mulVec (L i ω) v.ofLp = 0)
    {θ : ℝ} (hθ : 0 < θ) :
    let ν : ℝ := kthEigenvalue (∑ i : Fin N, tensorExpVal μ (L i))
      (Nat.factorial m / Nat.factorial (m - M) - 1)
    μ.real {ω | (1 + θ) * ν ≤ algebraicConnectivity (ensembleLaplacian fun i ↦ L i ω)} ≤
      ((m ^ M - Nat.factorial m / Nat.factorial (m - M) + 2 : ℕ) : ℝ) *
        (Real.exp θ / (1 + θ) ^ (1 + θ)) ^ ν := by
  intro ν
  set r : ℕ := Nat.factorial m / Nat.factorial (m - M) - 1
  obtain ⟨hr1, hr2⟩ := injective_uniformIndex_rank_bounds hM hMm
  have hL_symm : ∀ i, ∀ᵐ ω ∂μ, (L i ω).IsSymm := fun i ↦ by
    filter_upwards [hL_psd i] with ω hω
    exact Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
  have hE_symm : ∀ i : Fin N, (tensorExpVal μ (L i)).IsSymm := fun i ↦
    isSymm_tensorExpVal_eb (hL_meas i) (hL_symm i) (hL_norm i)
  set t : ℝ := Real.log (1 + θ)
  have ht : 0 < t := Real.log_pos (by linarith)
  have hexpt : Real.exp t = 1 + θ := Real.exp_log (by linarith)
  have hmgf : ∀ i : Fin N,
      ∫ ω, NormedSpace.exp (t • L i ω) ∂μ ≤
        NormedSpace.exp ((Real.exp t - 1) • tensorExpVal μ (L i)) := by
    intro i
    have hXi : Integrable (L i) μ :=
      Integrable.of_bound (hL_meas i).aestronglyMeasurable 1 (hL_norm i)
    refine integral_exp_le_exp_of_ae_le_one_add ((hL_meas i).const_smul t)
      (by filter_upwards [hL_symm i] with ω hs; exact hs.smul t)
      (b := t * 1)
      (by
        filter_upwards [hL_norm i] with ω hb
        dsimp only [Pi.smul_apply]
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        exact mul_le_mul_of_nonneg_left hb ht.le)
      (hXi.smul (Real.exp t - 1))
      (by
        filter_upwards [hL_symm i] with ω hs
        dsimp only [Pi.smul_apply]
        exact hs.smul _)
      (by
        filter_upwards [hL_psd i, hL_norm i] with ω hpsd hb
        dsimp only [Pi.smul_apply]
        simpa only [mul_one, div_one] using hpsd.exp_smul_le_one_add zero_lt_one hb t)
      ((hE_symm i).smul (Real.exp t - 1)) ?_
    simp only [Pi.smul_apply, tensorExpVal_def, integral_smul]
    exact le_rfl
  have hconc := prob_kthEigenvalue_sum_ge_le_exp hL_ind hL_meas hL_symm hL_norm
    hE_symm ht (by linarith [Real.add_one_le_exp t]) hmgf hr1 hr2 ((1 + θ) * ν)
  have hae := algebraicConnectivity_eq_ae hM hMm hL_psd hL_ker
  have hprob_eq :
      μ.real {ω | (1 + θ) * ν ≤ algebraicConnectivity (ensembleLaplacian fun i ↦ L i ω)} =
        μ.real {ω | (1 + θ) * ν ≤ kthEigenvalue (∑ i : Fin N, L i ω) r} := by
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  have hdim : Fintype.card (Fin M → Fin m) - r + 1 =
      m ^ M - Nat.factorial m / Nat.factorial (m - M) + 2 :=
    codim_injective_uniformIndex_eb hM hMm
  rw [hprob_eq]
  refine hconc.trans_eq ?_
  rw [hdim, rpow_chernoff_upper_eq hθ, hexpt]
  congr 2
  change (1 + θ - 1) * ν - Real.log (1 + θ) * ((1 + θ) * ν) =
    (θ - (1 + θ) * Real.log (1 + θ)) * ν
  ring

/-- **Theorem 4, Lower Tail (`\label{thm:Chernoff Bounds}`, Equation (58))**:
for `N` independent random `2M`-uniform hypergraph Laplacians `ℒ_i` satisfying `0 ⪯ ℒ_i` and
`‖ℒ_i‖ ≤ 1` (`λ_{\max}(ℒ_i) ≤ 1`) a.s. and annihilating `zeroEigenSubspace M m`, with
`ν = λ_{m!/(m-M)! - 1}(∑_{i=1}^N 𝔼 ℒ_i)`, for every `0 ≤ θ < 1`,
`Pr(α(\overline{𝒢}) ≤ (1 - θ) ν) ≤ (m!/(m-M)! - 1) [e^{-θ} / (1 - θ)^{1-θ}]^ν`. -/
theorem ensemble_hypergraph_chernoff_lower {N M m : ℕ} (hM : 1 ≤ M) (hMm : M < m)
    {L : Fin N → Ω → UniformTensor M m ℝ}
    (hL_ind : iIndepFun L μ) (hL_meas : ∀ i, AEMeasurable (L i) μ)
    (hL_psd : ∀ i, ∀ᵐ ω ∂μ, (L i ω).PosSemidef)
    (hL_norm : ∀ i, ∀ᵐ ω ∂μ, ‖L i ω‖ ≤ 1)
    (hL_ker : ∀ i, ∀ᵐ ω ∂μ,
      ∀ v ∈ zeroEigenSubspace M m, Matrix.mulVec (L i ω) v.ofLp = 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    let ν : ℝ := kthEigenvalue (∑ i : Fin N, tensorExpVal μ (L i))
      (Nat.factorial m / Nat.factorial (m - M) - 1)
    μ.real {ω | algebraicConnectivity (ensembleLaplacian fun i ↦ L i ω) ≤ (1 - θ) * ν} ≤
      ((Nat.factorial m / Nat.factorial (m - M) - 1 : ℕ) : ℝ) *
        (Real.exp (-θ) / (1 - θ) ^ (1 - θ)) ^ ν := by
  intro ν
  set r : ℕ := Nat.factorial m / Nat.factorial (m - M) - 1
  obtain ⟨hr1, hr2⟩ := injective_uniformIndex_rank_bounds hM hMm
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp only [neg_zero, Real.exp_zero, sub_zero, Real.rpow_one, div_one, Real.one_rpow, mul_one]
    have h1r : (1 : ℝ) ≤ ((Nat.factorial m / Nat.factorial (m - M) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Nat.factorial m / Nat.factorial (m - M) - 1)
    exact measureReal_le_one.trans h1r
  · set r' : ℕ := Fintype.card (Fin M → Fin m) - r + 1
    have hr'1 : 1 ≤ r' := by omega
    have hr'2 : r' ≤ Fintype.card (Fin M → Fin m) := by omega
    have hL_symm : ∀ i, ∀ᵐ ω ∂μ, (L i ω).IsSymm := fun i ↦ by
      filter_upwards [hL_psd i] with ω hω
      exact Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
    have hE_symm : ∀ i : Fin N, (tensorExpVal μ (L i)).IsSymm := fun i ↦
      isSymm_tensorExpVal_eb (hL_meas i) (hL_symm i) (hL_norm i)
    have ht : 0 < -Real.log (1 - θ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    have hexpt : Real.exp (-(-Real.log (1 - θ))) = 1 - θ := by
      rw [neg_neg, Real.exp_log (by linarith)]
    generalize ht_eq : -Real.log (1 - θ) = t at ht hexpt ⊢
    have hmgf : ∀ i : Fin N,
        ∫ ω, NormedSpace.exp (t • (-L i ω)) ∂μ ≤
          NormedSpace.exp ((1 - Real.exp (-t)) • (-tensorExpVal μ (L i))) := by
      intro i
      have hXi : Integrable (L i) μ :=
        Integrable.of_bound (hL_meas i).aestronglyMeasurable 1 (hL_norm i)
      refine integral_exp_le_exp_of_ae_le_one_add ((hL_meas i).neg.const_smul t)
        (by filter_upwards [hL_symm i] with ω hs; exact hs.neg.smul t)
        (b := t * 1)
        (by
          filter_upwards [hL_norm i] with ω hb
          dsimp only [Pi.smul_apply, Pi.neg_apply]
          rw [norm_smul, Real.norm_of_nonneg ht.le, norm_neg]
          exact mul_le_mul_of_nonneg_left hb ht.le)
        (hXi.neg.smul (1 - Real.exp (-t)))
        (by
          filter_upwards [hL_symm i] with ω hs
          dsimp only [Pi.smul_apply, Pi.neg_apply]
          exact hs.neg.smul _)
        (by
          filter_upwards [hL_psd i, hL_norm i] with ω hpsd hb
          dsimp only [Pi.smul_apply, Pi.neg_apply]
          have hch := hpsd.exp_smul_le_one_add zero_lt_one hb (-t)
          simp only [mul_one, div_one] at hch
          have h1 : t • -L i ω = (-t) • L i ω := by rw [smul_neg, neg_smul]
          have h2 : (1 - Real.exp (-t)) • -L i ω = (Real.exp (-t) - 1) • L i ω := by
            rw [smul_neg, ← neg_smul, neg_sub]
          rwa [h1, h2])
        ((hE_symm i).neg.smul (1 - Real.exp (-t))) ?_
      simp only [Pi.smul_apply, Pi.neg_apply, tensorExpVal_def, integral_neg, integral_smul]
      exact le_rfl
    have hconc := prob_kthEigenvalue_sum_ge_le_exp
      (hL_ind.comp (fun _ M ↦ -M) fun _ ↦ measurable_neg)
      (fun i ↦ (hL_meas i).neg)
      (fun i ↦ by filter_upwards [hL_symm i] with ω hs; exact hs.neg)
      (b := 1)
      (fun i ↦ by filter_upwards [hL_norm i] with ω hb; simpa using hb)
      (fun i ↦ (hE_symm i).neg)
      ht (by linarith [Real.exp_pos (-t), hexpt]) hmgf hr'1 hr'2 (-(1 - θ) * ν)
    have hae := algebraicConnectivity_eq_ae hM hMm hL_psd hL_ker
    have hall_symm : ∀ᵐ ω ∂μ, ∀ i : Fin N, (L i ω).IsSymm := ae_all_iff.mpr hL_symm
    have hdim : Fintype.card (Fin M → Fin m) - r' + 1 =
        Nat.factorial m / Nat.factorial (m - M) - 1 := by
      dsimp only [r', r]; omega
    have hprob_le :
        μ.real {ω | algebraicConnectivity (ensembleLaplacian fun i ↦ L i ω) ≤ (1 - θ) * ν} ≤
          μ.real {ω | -(1 - θ) * ν ≤ kthEigenvalue (∑ i : Fin N, -L i ω) r'} := by
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
      filter_upwards [hae, hall_symm] with ω hω hsym hle_ω
      rw [hω] at hle_ω
      have hsumH : (∑ i : Fin N, L i ω).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_sum_eb Finset.univ (fun i ↦ L i ω) fun i _ ↦ hsym i)
      have hneg := IsHermitian.kthEigenvalue_neg hsumH hr'1 hr'2
      rw [Finset.sum_neg_distrib]
      change -(1 - θ) * ν ≤ kthEigenvalue (-(∑ i : Fin N, L i ω)) r'
      rw [hneg, hdim]
      linarith
    have hneg_ν : kthEigenvalue (∑ i : Fin N, -tensorExpVal μ (L i)) r' = -ν := by
      have hsumEH : (∑ i : Fin N, tensorExpVal μ (L i)).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_sum_eb Finset.univ (fun i ↦ tensorExpVal μ (L i)) fun i _ ↦ hE_symm i)
      rw [Finset.sum_neg_distrib, IsHermitian.kthEigenvalue_neg hsumEH hr'1 hr'2, hdim]
    refine hprob_le.trans (hconc.trans_eq ?_)
    rw [hdim, hneg_ν, rpow_chernoff_lower_eq hθ1, hexpt, ← ht_eq]
    congr 2
    ring

end Chernoff

/-! ### 3. Bennett Bound for Ensemble Random Hypergraphs (Theorem 5) -/

section Bennett

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma exp_smul_le_bennett_of_lambdaMax_le_one {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) (hmax : A.lambdaMax ≤ 1) {t : ℝ} (ht : 0 < t) :
    NormedSpace.exp (t • A) ≤
      1 + t • A + ProbabilityTheory.bennettPhi t • (A ^ 2) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have htH : (t • A).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA.smul t)
  have hfin := A.finite_real_spectrum
  rw [← CFC.real_exp_eq_normedSpace_exp htH.isSelfAdjoint,
    ← cfc_comp_smul t Real.exp A Real.continuous_exp.continuousOn hH.isSelfAdjoint,
    show (1 : Matrix d d ℝ) + t • A + ProbabilityTheory.bennettPhi t • (A ^ 2) =
      cfc (fun x : ℝ ↦ 1 + t * x + ProbabilityTheory.bennettPhi t * x ^ 2) A by
      rw [cfc_add A (fun x : ℝ ↦ 1 + t * x) (fun x : ℝ ↦ ProbabilityTheory.bennettPhi t * x ^ 2)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_add A (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ t * x)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_const (1 : ℝ) A, map_one,
        cfc_const_mul t _ A (hfin.continuousOn _),
        cfc_const_mul (ProbabilityTheory.bennettPhi t) _ A (hfin.continuousOn _),
        cfc_pow (fun x : ℝ ↦ x) 2 A (hfin.continuousOn _),
        cfc_id' ℝ A hH.isSelfAdjoint]]
  refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hxi : hH.eigenvalues i ≤ 1 := (hH.le_lambdaMax_eigenvalues i).trans hmax
  have hb := ProbabilityTheory.exp_mul_le_one_add_mul_add_bennettPhi zero_lt_one ht.le hxi
  simpa only [smul_eq_mul, mul_one, one_pow, div_one] using hb

/-- **Theorem 5 (`\label{thm:Bennett Bounds}`, Equation (64))**:
for `N` independent symmetric bounded random `2M`-uniform hypergraph Laplacians `ℒ_i` with
`𝔼 ℒ_i = 0` and `λ_{\max}(ℒ_i) ≤ 1` a.s., with
`σ² = λ_{m!/(m-M)! - 1}(∑_{i=1}^N 𝔼(ℒ_i²)) > 0`, for every `θ > 0`,
`Pr(α(\overline{𝒢}) ≥ θ) ≤ (m^M - m!/(m-M)! + 2) exp(θ) (1 + θ / σ²)^{-(θ + σ²)}`. -/
theorem ensemble_hypergraph_bennett_upper {N M m : ℕ} (hM : 1 ≤ M) (hMm : M < m)
    {L : Fin N → Ω → UniformTensor M m ℝ}
    (hL_ind : iIndepFun L μ) (hL_meas : ∀ i, AEMeasurable (L i) μ)
    (hL_symm : ∀ i, ∀ᵐ ω ∂μ, (L i ω).IsSymm)
    {B : ℝ} (hL_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖L i ω‖ ≤ B)
    (hL_max : ∀ i, ∀ᵐ ω ∂μ, (L i ω).lambdaMax ≤ 1)
    (hL_mean : ∀ i, tensorExpVal μ (L i) = 0)
    {θ : ℝ} (hθ : 0 < θ) :
    let σSq : ℝ := kthEigenvalue (∑ i : Fin N, tensorExpVal μ (fun ω ↦ L i ω ^ 2))
      (Nat.factorial m / Nat.factorial (m - M) - 1)
    0 < σSq →
      μ.real {ω | θ ≤ algebraicConnectivity (ensembleLaplacian fun i ↦ L i ω)} ≤
        ((m ^ M - Nat.factorial m / Nat.factorial (m - M) + 2 : ℕ) : ℝ) *
          Real.exp θ * (1 + θ / σSq) ^ (-(θ + σSq)) := by
  intro σSq hσ_pos
  set r : ℕ := Nat.factorial m / Nat.factorial (m - M) - 1
  obtain ⟨hr1, hr2⟩ := injective_uniformIndex_rank_bounds hM hMm
  have hB0 : 0 ≤ B := by
    have hN0 : 0 < N := by
      by_contra hN
      push Not at hN
      have hN0' : N = 0 := by omega
      subst hN0'
      have : Nonempty (Fin M → Fin m) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      have hzero : kthEigenvalue (∑ i : Fin 0, tensorExpVal μ (fun ω ↦ L i ω ^ 2)) r ≤ 0 := by
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        refine (IsHermitian.kthEigenvalue_antitone
          Matrix.isHermitian_zero (by omega) hr1 hr2).trans ?_
        rw [kthEigenvalue_one_eq_lambdaMax Matrix.isHermitian_zero,
          Matrix.isHermitian_zero.lambdaMax_le_iff_le_smul_one]
        simp
      dsimp only [σSq, r] at hσ_pos
      linarith
    obtain ⟨ω₀, hω₀⟩ := (hL_bdd ⟨0, hN0⟩).exists
    exact (norm_nonneg _).trans hω₀
  have hL2_symm : ∀ i, ∀ᵐ ω ∂μ, (L i ω ^ 2).IsSymm := fun i ↦ by
    filter_upwards [hL_symm i] with ω hs
    rw [Matrix.IsSymm, sq, Matrix.transpose_mul, hs.eq]
  have hL2_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖L i ω ^ 2‖ ≤ B ^ 2 := fun i ↦ by
    filter_upwards [hL_bdd i] with ω hb
    exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  have hE2_symm : ∀ i : Fin N, (tensorExpVal μ (fun ω ↦ L i ω ^ 2)).IsSymm := fun i ↦
    isSymm_tensorExpVal_eb ((hL_meas i).pow_const 2) (hL2_symm i) (hL2_bdd i)
  set t : ℝ := Real.log (1 + θ / σSq)
  have ht : 0 < t := Real.log_pos (by have : 0 < θ / σSq := div_pos hθ hσ_pos; linarith)
  have hexpt : Real.exp t = 1 + θ / σSq := Real.exp_log (by positivity)
  have hmgf : ∀ i : Fin N,
      ∫ ω, NormedSpace.exp (t • L i ω) ∂μ ≤
        NormedSpace.exp (ProbabilityTheory.bennettPhi t • tensorExpVal μ (fun ω ↦ L i ω ^ 2)) := by
    intro i
    have hXi : Integrable (L i) μ :=
      Integrable.of_bound (hL_meas i).aestronglyMeasurable B (hL_bdd i)
    have hX2i : Integrable (fun ω ↦ L i ω ^ 2) μ :=
      Integrable.of_bound ((hL_meas i).pow_const 2).aestronglyMeasurable (B ^ 2) (hL2_bdd i)
    refine integral_exp_le_exp_of_ae_le_one_add ((hL_meas i).const_smul t)
      (by filter_upwards [hL_symm i] with ω hs; exact hs.smul t)
      (b := t * B)
      (by
        filter_upwards [hL_bdd i] with ω hb
        dsimp only [Pi.smul_apply]
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        exact mul_le_mul_of_nonneg_left hb ht.le)
      ((hXi.smul t).add (hX2i.smul (ProbabilityTheory.bennettPhi t)))
      (by
        filter_upwards [hL_symm i, hL2_symm i] with ω hs hs2
        dsimp only [Pi.add_apply, Pi.smul_apply]
        exact (hs.smul t).add (hs2.smul _))
      (by
        filter_upwards [hL_symm i, hL_max i] with ω hs hmax
        dsimp only [Pi.add_apply, Pi.smul_apply]
        simpa only [add_assoc] using exp_smul_le_bennett_of_lambdaMax_le_one hs hmax ht)
      ((hE2_symm i).smul (ProbabilityTheory.bennettPhi t)) ?_
    simp only [Pi.add_apply]
    rw [integral_add (hXi.smul t) (hX2i.smul _)]
    simp only [Pi.smul_apply]
    rw [integral_smul, integral_smul, ← tensorExpVal_def, hL_mean i, smul_zero, zero_add,
      tensorExpVal_def]
  have hconc := prob_kthEigenvalue_sum_ge_le_exp hL_ind hL_meas hL_symm hL_bdd
    hE2_symm ht (ProbabilityTheory.bennettPhi_nonneg t) hmgf hr1 hr2 θ
  have hall_symm : ∀ᵐ ω ∂μ, ∀ i : Fin N, (L i ω).IsSymm := ae_all_iff.mpr hL_symm
  have hprob_le :
      μ.real {ω | θ ≤ algebraicConnectivity (ensembleLaplacian fun i ↦ L i ω)} ≤
        μ.real {ω | θ ≤ kthEigenvalue (∑ i : Fin N, L i ω) r} := by
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [hall_symm] with ω hsym hθ_ω
    have hsum_symm : (∑ i : Fin N, L i ω).IsSymm :=
      isSymm_sum_eb Finset.univ (fun i ↦ L i ω) fun i _ ↦ hsym i
    rw [ensembleLaplacian_def] at hθ_ω
    have hle_eig := algebraicConnectivity_le_kthEigenvalue hM hMm hsum_symm
    exact hθ_ω.trans hle_eig
  have hdim : Fintype.card (Fin M → Fin m) - r + 1 =
      m ^ M - Nat.factorial m / Nat.factorial (m - M) + 2 :=
    codim_injective_uniformIndex_eb hM hMm
  refine hprob_le.trans (hconc.trans_eq ?_)
  rw [hdim, Real.rpow_def_of_pos (by positivity : 0 < 1 + θ / σSq), mul_assoc, ← Real.exp_add]
  congr 2
  rw [ProbabilityTheory.bennettPhi_def, hexpt]
  have hdiv : (θ / σSq) * σSq = θ := div_mul_cancel₀ θ hσ_pos.ne'
  change (1 + θ / σSq - 1 - t) * σSq - t * θ = θ + Real.log (1 + θ / σSq) * -(θ + σSq)
  calc (1 + θ / σSq - 1 - t) * σSq - t * θ
      = (θ / σSq) * σSq - t * (θ + σSq) := by ring
    _ = θ + Real.log (1 + θ / σSq) * -(θ + σSq) := by rw [hdiv]; ring

end Bennett

/-! ### 4. Bernstein Bound for Ensemble Random Hypergraphs (Theorem 6) -/

section Bernstein

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integral_exp_le_exp_subexp {d : Type*} [Fintype d] [DecidableEq d]
    {X : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ) (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (hmean : tensorExpVal μ X = 0)
    {A2 : Matrix d d ℝ} (hA2_psd : A2.PosSemidef)
    (hsubexp : ∀ p : ℕ, 2 ≤ p → tensorExpVal μ (fun ω ↦ X ω ^ p) ≤ ((Nat.factorial p : ℝ) / 2) • A2)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ ω, NormedSpace.exp (t • X ω) ∂μ ≤ NormedSpace.exp ((t ^ 2 / (2 * (1 - t))) • A2) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hb0 : 0 ≤ b := by
    obtain ⟨ω₀, hω₀⟩ := hXb.exists
    exact (norm_nonneg _).trans hω₀
  have hA2_symm : A2.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA2_psd.isHermitian
  have hpow_norm : ∀ (A : Matrix d d ℝ) (p : ℕ), ‖A ^ p‖ ≤ ‖A‖ ^ p := by
    intro A p
    rcases eq_or_ne p 0 with rfl | hp
    · rw [pow_zero, pow_zero]
      by_cases hd : Nonempty d
      · exact norm_one.le
      · rw [not_nonempty_iff] at hd
        rw [Subsingleton.elim (1 : Matrix d d ℝ) 0, norm_zero]
        exact zero_le_one
    · exact norm_pow_le' A (Nat.pos_of_ne_zero hp)
  have hg_int (p : ℕ) : Integrable (fun ω ↦ (Nat.factorial p : ℝ)⁻¹ • ((t • X ω) ^ p)) μ := by
    refine Integrable.of_bound
      ((((hXm.const_smul t).pow_const p).const_smul (Nat.factorial p : ℝ)⁻¹).aestronglyMeasurable)
      ((t * b) ^ p / (Nat.factorial p : ℝ)) ?_
    filter_upwards [hXb] with ω hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((hpow_norm _ p).trans ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ p
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_of_nonneg_left hb ht0.le
  set S : ℕ → Ω → Matrix d d ℝ :=
    fun K ω ↦ ∑ p ∈ Finset.range K, (Nat.factorial p : ℝ)⁻¹ • ((t • X ω) ^ p)
  have hS_lim : ∀ᵐ ω ∂μ, Tendsto (fun K ↦ S K ω) atTop (𝓝 (NormedSpace.exp (t • X ω))) := by
    refine Eventually.of_forall fun ω ↦ ?_
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    simpa only [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℝ) (t • X ω)).tendsto_sum_tsum_nat
  have hS_bound : ∀ K : ℕ, ∀ᵐ ω ∂μ, ‖S K ω‖ ≤ Real.exp (t * b) := by
    intro K
    filter_upwards [hXb] with ω hb
    have htb : ‖t • X ω‖ ≤ t * b := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      exact mul_le_mul_of_nonneg_left hb ht0.le
    calc ‖S K ω‖ ≤ ∑ p ∈ Finset.range K, ‖(Nat.factorial p : ℝ)⁻¹ • ((t • X ω) ^ p)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ Finset.range K, (t * b) ^ p / (Nat.factorial p : ℝ) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
            div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            ((hpow_norm _ p).trans (pow_le_pow_left₀ (norm_nonneg _) htb p))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑' p : ℕ, (t * b) ^ p / (Nat.factorial p : ℝ) :=
          (Real.summable_pow_div_factorial (t * b)).sum_le_tsum (Finset.range K)
            (fun p _ ↦ div_nonneg (pow_nonneg (mul_nonneg ht0.le hb0) p) (Nat.cast_nonneg _))
      _ = Real.exp (t * b) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hlim_int : Tendsto (fun K ↦ ∫ ω, S K ω ∂μ) atTop (𝓝 (∫ ω, NormedSpace.exp (t • X ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (t * b))
      (fun K ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range K) fun p _ ↦
        (hg_int p).aestronglyMeasurable)
      (integrable_const _) hS_bound hS_lim
  have hint_sum (s : Finset ℕ) :
      Integrable (fun ω ↦ ∑ p ∈ s, (Nat.factorial p : ℝ)⁻¹ • ((t • X ω) ^ p)) μ ∧
        ∫ ω, (∑ p ∈ s, (Nat.factorial p : ℝ)⁻¹ • ((t • X ω) ^ p)) ∂μ =
          ∑ p ∈ s, ∫ ω, (Nat.factorial p : ℝ)⁻¹ • ((t • X ω) ^ p) ∂μ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨integrable_zero _ _ _, by simp⟩
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hg_int a).add ih.1, (integral_add (hg_int a) ih.1).trans (by rw [ih.2])⟩
  have hS_int_le : ∀ K : ℕ, 2 ≤ K → ∫ ω, S K ω ∂μ ≤ 1 + (t ^ 2 / (2 * (1 - t))) • A2 := by
    intro K hK
    have hsum_eq : ∫ ω, S K ω ∂μ =
        1 + ∑ p ∈ Finset.Ico 2 K, ((Nat.factorial p : ℝ)⁻¹ * t ^ p) •
          tensorExpVal μ (fun ω ↦ X ω ^ p) := by
      dsimp only [S]
      rw [(hint_sum (Finset.range K)).2]
      have hrange : Finset.range K = insert 0 (insert 1 (Finset.Ico 2 K)) := by
        ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : ∫ ω, (Nat.factorial 0 : ℝ)⁻¹ • ((t • X ω) ^ 0) ∂μ = 1 := by
        simp [integral_const]
      have h1 : ∫ ω, (Nat.factorial 1 : ℝ)⁻¹ • ((t • X ω) ^ 1) ∂μ = 0 := by
        simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one]
        rw [integral_smul, ← tensorExpVal_def, hmean, smul_zero]
      rw [h0, h1, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hpow : (fun ω ↦ (Nat.factorial p : ℝ)⁻¹ • ((t • X ω) ^ p)) =
          fun ω ↦ ((Nat.factorial p : ℝ)⁻¹ * t ^ p) • (X ω ^ p) := by
        ext ω; rw [smul_pow, smul_smul]
      rw [hpow, integral_smul, tensorExpVal_def]
    rw [hsum_eq]
    refine add_le_add_right ?_ 1
    have hterm_le : ∀ p ∈ Finset.Ico 2 K,
        ((Nat.factorial p : ℝ)⁻¹ * t ^ p) • tensorExpVal μ (fun ω ↦ X ω ^ p) ≤
          ((1 / 2 : ℝ) * t ^ p) • A2 := by
      intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Ico.mp hp).1
      have hfac_ne : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hcoeff_nn : 0 ≤ (Nat.factorial p : ℝ)⁻¹ * t ^ p :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg ht0.le p)
      have hsm := smul_le_smul_of_nonneg_left (hsubexp p hp2) hcoeff_nn
      rw [smul_smul] at hsm
      have hce : ((Nat.factorial p : ℝ)⁻¹ * t ^ p) * ((Nat.factorial p : ℝ) / 2) =
          (1 / 2 : ℝ) * t ^ p := by field_simp [hfac_ne]
      rwa [hce] at hsm
    have hsum_le : ∑ p ∈ Finset.Ico 2 K, ((Nat.factorial p : ℝ)⁻¹ * t ^ p) •
        tensorExpVal μ (fun ω ↦ X ω ^ p) ≤
        ((1 / 2 : ℝ) * ∑ p ∈ Finset.Ico 2 K, t ^ p) • A2 := by
      calc ∑ p ∈ Finset.Ico 2 K, ((Nat.factorial p : ℝ)⁻¹ * t ^ p) •
            tensorExpVal μ (fun ω ↦ X ω ^ p)
          ≤ ∑ p ∈ Finset.Ico 2 K, ((1 / 2 : ℝ) * t ^ p) • A2 :=
            Finset.sum_le_sum hterm_le
        _ = ((1 / 2 : ℝ) * ∑ p ∈ Finset.Ico 2 K, t ^ p) • A2 := by
            rw [← Finset.sum_smul, Finset.mul_sum]
    have hgeom : (1 / 2 : ℝ) * ∑ p ∈ Finset.Ico 2 K, t ^ p ≤ t ^ 2 / (2 * (1 - t)) := by
      have hsub : ∑ p ∈ Finset.Ico 2 K, t ^ p = ∑ j ∈ Finset.range (K - 2), t ^ (j + 2) := by
        refine Finset.sum_bij (fun p _ ↦ p - 2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
          (fun j hj ↦ ⟨j + 2, Finset.mem_Ico.mpr ⟨by omega, by
            have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun p hp ↦ by have := (Finset.mem_Ico.mp hp).1; congr 1; omega)
        · have := Finset.mem_Ico.mp hp; exact Finset.mem_range.mpr (by omega)
        · have := (Finset.mem_Ico.mp hp₁).1; have := (Finset.mem_Ico.mp hp₂).1; omega
      rw [hsub]
      simp_rw [pow_add, ← Finset.sum_mul]
      have hgeom_sum : ∑ j ∈ Finset.range (K - 2), t ^ j ≤ (1 - t)⁻¹ :=
        (summable_geometric_of_lt_one ht0.le ht1).sum_le_tsum (Finset.range (K - 2))
          (fun j _ ↦ pow_nonneg ht0.le j) |>.trans_eq (tsum_geometric_of_lt_one ht0.le ht1)
      have h1t_ne : 1 - t ≠ 0 := by linarith
      calc (1 / 2 : ℝ) * ((∑ j ∈ Finset.range (K - 2), t ^ j) * t ^ 2)
          ≤ (1 / 2 : ℝ) * ((1 - t)⁻¹ * t ^ 2) := by
            gcongr
        _ = t ^ 2 / (2 * (1 - t)) := by
            field_simp [h1t_ne]
    refine hsum_le.trans ?_
    rw [Matrix.le_iff]
    have hdiff_nn : 0 ≤ t ^ 2 / (2 * (1 - t)) - (1 / 2 : ℝ) * ∑ p ∈ Finset.Ico 2 K, t ^ p :=
      sub_nonneg.mpr hgeom
    have heq_sm : (t ^ 2 / (2 * (1 - t))) • A2 -
        ((1 / 2 : ℝ) * ∑ p ∈ Finset.Ico 2 K, t ^ p) • A2 =
        (t ^ 2 / (2 * (1 - t)) - (1 / 2 : ℝ) * ∑ p ∈ Finset.Ico 2 K, t ^ p) • A2 :=
      (sub_smul _ _ A2).symm
    rw [heq_sm]
    exact hA2_psd.smul hdiff_nn
  have hint_le : ∫ ω, NormedSpace.exp (t • X ω) ∂μ ≤ 1 + (t ^ 2 / (2 * (1 - t))) • A2 := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.add (hA2_symm.smul _)).sub
        (isSymm_integral_eb (Integrable.of_bound
          (continuous_normedSpace_exp_matrix.measurable.comp_aemeasurable
            (hXm.const_smul t)).aestronglyMeasurable
          (Real.exp (t * b)) (by
            filter_upwards [hXs, hXb] with ω hs hb
            have hH : (t • X ω).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hs.smul t)
            rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
            refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
            rw [hH.spectrum_real_eq_range_eigenvalues] at hx
            obtain ⟨i, rfl⟩ := hx
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
              rw [hH.l2_opNorm_eq_norm_eigenvalues]
              simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i :
                _ ≤ ‖t • X ω‖).trans (by
                  rw [norm_smul, Real.norm_of_nonneg ht0.le]
                  exact mul_le_mul_of_nonneg_left hb ht0.le)))))
          (by
            filter_upwards [hXs] with ω hs
            exact isSymm_normedSpace_exp_of_isSymm (hs.smul t)))))
      fun v ↦ ?_
    let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
        map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    have hcont_L : Continuous fun M : Matrix d d ℝ ↦
        star v ⬝ᵥ (1 + (t ^ 2 / (2 * (1 - t))) • A2 - M) *ᵥ v :=
      L.continuous.comp (continuous_const.sub continuous_id)
    have htend : Tendsto
        (fun K ↦ star v ⬝ᵥ (1 + (t ^ 2 / (2 * (1 - t))) • A2 - ∫ ω, S K ω ∂μ) *ᵥ v)
        atTop
        (𝓝 (star v ⬝ᵥ
          (1 + (t ^ 2 / (2 * (1 - t))) • A2 - ∫ ω, NormedSpace.exp (t • X ω) ∂μ) *ᵥ v)) :=
      (hcont_L.tendsto _).comp hlim_int
    exact ge_of_tendsto htend
      (Filter.eventually_atTop.mpr ⟨2, fun K hK ↦
        (Matrix.le_iff.mp (hS_int_le K hK)).re_dotProduct_nonneg v⟩)
  exact hint_le.trans (Matrix.one_add_le_exp_of_isHermitian
    (Matrix.isHermitian_iff_isSymm.mpr (hA2_symm.smul _)))

/-- **Theorem 6 (`\label{thm:Bernstein Bounds}`, Equation (70))**:
for `N` independent symmetric bounded random `2M`-uniform hypergraph Laplacians `ℒ_i` with
`𝔼 ℒ_i = 0` and subexponential moment growth `𝔼(ℒ_i^p) ⪯ (p! / 2) 𝒜_i²` (`p ≥ 2`) for positive
semidefinite tensors `𝒜_i²`, with
`σ² = λ_{m!/(m-M)! - 1}(∑_{i=1}^N 𝒜_i²) > 0`, for every `θ > 0`,
`Pr(α(\overline{𝒢}) ≥ θ) ≤ (m^M - m!/(m-M)! + 2) exp(- θ² / (2 (θ + σ²)))`. -/
theorem ensemble_hypergraph_bernstein_upper {N M m : ℕ} (hM : 1 ≤ M) (hMm : M < m)
    {L : Fin N → Ω → UniformTensor M m ℝ}
    (hL_ind : iIndepFun L μ) (hL_meas : ∀ i, AEMeasurable (L i) μ)
    (hL_symm : ∀ i, ∀ᵐ ω ∂μ, (L i ω).IsSymm)
    {B : ℝ} (hL_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖L i ω‖ ≤ B)
    (hL_mean : ∀ i, tensorExpVal μ (L i) = 0)
    {A : Fin N → UniformTensor M m ℝ}
    (hA_sq_psd : ∀ i, (A i ^ 2).PosSemidef)
    (hL_subexp : ∀ i : Fin N, ∀ p : ℕ, 2 ≤ p →
      tensorExpVal μ (fun ω ↦ L i ω ^ p) ≤ ((Nat.factorial p : ℝ) / 2) • (A i ^ 2))
    {θ : ℝ} (hθ : 0 < θ) :
    let σSq : ℝ := kthEigenvalue (∑ i : Fin N, A i ^ 2)
      (Nat.factorial m / Nat.factorial (m - M) - 1)
    0 < σSq →
      μ.real {ω | θ ≤ algebraicConnectivity (ensembleLaplacian fun i ↦ L i ω)} ≤
        ((m ^ M - Nat.factorial m / Nat.factorial (m - M) + 2 : ℕ) : ℝ) *
          Real.exp (-θ ^ 2 / (2 * (θ + σSq))) := by
  intro σSq hσ_pos
  set r : ℕ := Nat.factorial m / Nat.factorial (m - M) - 1
  obtain ⟨hr1, hr2⟩ := injective_uniformIndex_rank_bounds hM hMm
  have hA2_symm : ∀ i : Fin N, (A i ^ 2).IsSymm := fun i ↦
    Matrix.isHermitian_iff_isSymm.mp (hA_sq_psd i).isHermitian
  set t : ℝ := θ / (θ + σSq)
  have ht0 : 0 < t := div_pos hθ (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hc_nonneg : 0 ≤ t ^ 2 / (2 * (1 - t)) := by
    have : 0 < 1 - t := sub_pos.mpr ht1
    positivity
  have hmgf : ∀ i : Fin N,
      ∫ ω, NormedSpace.exp (t • L i ω) ∂μ ≤
        NormedSpace.exp ((t ^ 2 / (2 * (1 - t))) • (A i ^ 2)) := fun i ↦
    integral_exp_le_exp_subexp (hL_meas i) (hL_symm i) (hL_bdd i) (hL_mean i)
      (hA_sq_psd i) (hL_subexp i) ht0 ht1
  have hconc := prob_kthEigenvalue_sum_ge_le_exp hL_ind hL_meas hL_symm hL_bdd
    hA2_symm ht0 hc_nonneg hmgf hr1 hr2 θ
  have hall_symm : ∀ᵐ ω ∂μ, ∀ i : Fin N, (L i ω).IsSymm := ae_all_iff.mpr hL_symm
  have hprob_le :
      μ.real {ω | θ ≤ algebraicConnectivity (ensembleLaplacian fun i ↦ L i ω)} ≤
        μ.real {ω | θ ≤ kthEigenvalue (∑ i : Fin N, L i ω) r} := by
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [hall_symm] with ω hsym hθ_ω
    have hsum_symm : (∑ i : Fin N, L i ω).IsSymm :=
      isSymm_sum_eb Finset.univ (fun i ↦ L i ω) fun i _ ↦ hsym i
    rw [ensembleLaplacian_def] at hθ_ω
    exact hθ_ω.trans (algebraicConnectivity_le_kthEigenvalue hM hMm hsum_symm)
  have hdim : Fintype.card (Fin M → Fin m) - r + 1 =
      m ^ M - Nat.factorial m / Nat.factorial (m - M) + 2 :=
    codim_injective_uniformIndex_eb hM hMm
  refine hprob_le.trans (hconc.trans_eq ?_)
  rw [hdim]
  congr 2
  have hsum_ne : θ + σSq ≠ 0 := by linarith
  have h1t : 1 - t = σSq / (θ + σSq) := by
    dsimp only [t]; field_simp [hsum_ne]; ring
  dsimp only [t]
  rw [h1t]
  field_simp [hsum_ne, hσ_pos.ne']
  ring

end Bernstein

/-! ### 5. Formal Verification Witnesses for Source Discrepancies
(`README.md#formalization-notes`) -/

section ErrataWitnesses

/-- Two-vertex `2`-uniform (`M = 1, m = 2`) weighted hypergraph with edge weight `w`. -/
def twoVertexHypergraph (w : ℝ) : WeightedUniformHypergraph 1 2 where
  weight i j := if i = j then 0 else w
  weight_symm i j := by
    by_cases h : i = j
    · simp [h]
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  weight_eq_zero_of_not_injective_left i _ hi :=
    False.elim (hi fun a b _ ↦ Subsingleton.elim a b)
  weight_eq_zero_of_not_injective_right _ j hj :=
    False.elim (hj fun a b _ ↦ Subsingleton.elim a b)
  weight_eq_zero_of_overlap i j h := by
    rcases h with ⟨r, s, hrs⟩
    have hij : i = j := funext fun x ↦ by
      have hxr : i x = i r := congrArg i (Subsingleton.elim x r)
      have hxs : j x = j s := congrArg j (Subsingleton.elim x s)
      exact hxr.trans (hrs.trans hxs.symm)
    simp [hij]
  weight_perm i j σ τ := by
    rw [Subsingleton.elim σ 1, Subsingleton.elim τ 1]
    rfl

private lemma sum_fin1_fin2 {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Fin 2) → α) :
    (∑ i : Fin 1 → Fin 2, f i) = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) f
    (fun x ↦ f ((Equiv.funUnique (Fin 1) (Fin 2)).symm x))
    (fun i ↦ by congr 1; funext a; rw [Subsingleton.elim a 0]; rfl),
    Fin.sum_univ_two]
  rfl

private lemma twoVertexHypergraph_laplacian_psd {w : ℝ} (hw : 0 ≤ w) :
    (laplacianTensor (twoVertexHypergraph w)).PosSemidef :=
  posSemidef_laplacianTensor _ fun i j ↦ by
    dsimp only [twoVertexHypergraph]; split_ifs <;> linarith

private lemma twoVertexHypergraph_laplacian_ker (w : ℝ) :
    ∀ v ∈ zeroEigenSubspace 1 2,
      Matrix.mulVec (laplacianTensor (twoVertexHypergraph w)) v.ofLp = 0 :=
  fun _ hv ↦ laplacianTensor_mulVec_eq_zero_of_mem_zeroEigenSubspace _ hv

private lemma twoVertexHypergraph_laplacian_kthEigenvalue {w : ℝ} (hw : 0 ≤ w) :
    kthEigenvalue (laplacianTensor (twoVertexHypergraph w)) 1 = 2 * w := by
  let L := laplacianTensor (twoVertexHypergraph w)
  let i₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  let i₁ : Fin 1 → Fin 2 := fun _ ↦ 1
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have := congrFun h 0; simp [i₀, i₁] at this
  have hH : L.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_laplacianTensor _)
  rw [kthEigenvalue_one_eq_lambdaMax hH]
  refine le_antisymm ?_ ?_
  · rw [hH.lambdaMax_le_iff_le_smul_one]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        ((Matrix.isSymm_one.smul (2 * w)).sub (isSymm_laplacianTensor _))) fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_mulVec_laplacianTensor]
    have hsum_x : x ⬝ᵥ x = x i₀ ^ 2 + x i₁ ^ 2 := by
      rw [dotProduct, sum_fin1_fin2]
      dsimp only [i₀, i₁]
      ring
    have hsum_w : (∑ i : Fin 1 → Fin 2, ∑ j : Fin 1 → Fin 2,
        (twoVertexHypergraph w).weight i j * (x i - x j) ^ 2) =
        2 * w * (x i₀ - x i₁) ^ 2 := by
      rw [sum_fin1_fin2, sum_fin1_fin2, sum_fin1_fin2]
      dsimp only [twoVertexHypergraph]
      change (if i₀ = i₀ then 0 else w) * (x i₀ - x i₀) ^ 2 +
        (if i₀ = i₁ then 0 else w) * (x i₀ - x i₁) ^ 2 +
        ((if i₁ = i₀ then 0 else w) * (x i₁ - x i₀) ^ 2 +
          (if i₁ = i₁ then 0 else w) * (x i₁ - x i₁) ^ 2) = 2 * w * (x i₀ - x i₁) ^ 2
      simp only [↓reduceIte, hi₀₁, hi₀₁.symm]
      ring
    rw [hsum_x, hsum_w]
    nlinarith [sq_nonneg (x i₀ + x i₁)]
  · let u : EuclideanSpace ℝ (Fin 1 → Fin 2) :=
      WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 / Real.sqrt 2 : ℝ) else -(1 / Real.sqrt 2 : ℝ))
    have hnum : u.ofLp ⬝ᵥ L *ᵥ u.ofLp = 2 * w := by
      rw [dotProduct_mulVec_laplacianTensor, sum_fin1_fin2, sum_fin1_fin2, sum_fin1_fin2]
      dsimp only [twoVertexHypergraph, u, WithLp.ofLp_toLp]
      change (1 / 2 : ℝ) * ((if i₀ = i₀ then 0 else w) * _ + (if i₀ = i₁ then 0 else w) * _ +
        ((if i₁ = i₀ then 0 else w) * _ + (if i₁ = i₁ then 0 else w) * _)) = 2 * w
      simp only [↓reduceIte, hi₀₁, hi₀₁.symm]
      have hsq : ((1 / Real.sqrt 2 : ℝ) - -(1 / Real.sqrt 2 : ℝ)) ^ 2 = 2 := by
        have h2 : (1 / Real.sqrt 2 : ℝ) - -(1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 := by
          field_simp; norm_num [Real.sq_sqrt]
        rw [h2, Real.sq_sqrt (by norm_num)]
      have hsq' : (-(1 / Real.sqrt 2 : ℝ) - (1 / Real.sqrt 2 : ℝ)) ^ 2 = 2 := by
        have : (-(1 / Real.sqrt 2 : ℝ) - (1 / Real.sqrt 2 : ℝ)) =
            -((1 / Real.sqrt 2 : ℝ) - -(1 / Real.sqrt 2 : ℝ)) := by ring
        rw [this, neg_sq, hsq]
      change (1 / 2 : ℝ) * (0 * _ + w * ((1 / Real.sqrt 2 : ℝ) - -(1 / Real.sqrt 2 : ℝ)) ^ 2 +
        (w * (-(1 / Real.sqrt 2 : ℝ) - (1 / Real.sqrt 2 : ℝ)) ^ 2 + 0 * _)) = 2 * w
      rw [hsq, hsq']
      ring
    have hden : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      rw [dotProduct, sum_fin1_fin2]
      dsimp only [u, WithLp.ofLp_toLp]
      have h0 : ((fun _ : Fin 1 ↦ (0 : Fin 2)) = i₀) := rfl
      rw [ite_eq_left h0, ite_eq_right hi₀₁.symm]
      have hhalf : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
        rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hhalf' : -(1 / Real.sqrt 2 : ℝ) * -(1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
        rw [neg_mul_neg, hhalf]
      rw [hhalf, hhalf']
      norm_num
    by_contra hlt
    push Not at hlt
    have hle := (hH.lambdaMax_le_iff_le_smul_one L.lambdaMax).mp le_rfl
    have hquad := (Matrix.le_iff.mp hle).re_dotProduct_nonneg u.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnum, hden, mul_one, RCLike.re_to_real,
      sub_nonneg] at hquad
    linarith

private lemma twoVertexHypergraph_half_sq :
    (laplacianTensor (twoVertexHypergraph (1 / 2))) ^ 2 =
      laplacianTensor (twoVertexHypergraph (1 / 2)) := by
  let L₀ := laplacianTensor (twoVertexHypergraph (1 / 2))
  let i₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  let i₁ : Fin 1 → Fin 2 := fun _ ↦ 1
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have := congrFun h 0; simp [i₀, i₁] at this
  have h00 : L₀ i₀ i₀ = 1 / 2 := by
    dsimp only [L₀]
    rw [laplacianTensor_def, Matrix.sub_apply, degreeTensor_apply_eq, adjacencyTensor_apply,
      sum_fin1_fin2]
    dsimp only [twoVertexHypergraph]
    change ((if i₀ = i₀ then (0 : ℝ) else 1 / 2) + (if i₀ = i₁ then 0 else 1 / 2)) -
      (if i₀ = i₀ then 0 else 1 / 2) = 1 / 2
    simp only [↓reduceIte, hi₀₁]
    norm_num
  have h11 : L₀ i₁ i₁ = 1 / 2 := by
    dsimp only [L₀]
    rw [laplacianTensor_def, Matrix.sub_apply, degreeTensor_apply_eq, adjacencyTensor_apply,
      sum_fin1_fin2]
    dsimp only [twoVertexHypergraph]
    change ((if i₁ = i₀ then (0 : ℝ) else 1 / 2) + (if i₁ = i₁ then 0 else 1 / 2)) -
      (if i₁ = i₁ then 0 else 1 / 2) = 1 / 2
    simp only [↓reduceIte, hi₀₁.symm]
    norm_num
  have h01 : L₀ i₀ i₁ = -(1 / 2) := by
    dsimp only [L₀]
    rw [laplacianTensor_def, Matrix.sub_apply, degreeTensor_apply_ne _ hi₀₁, adjacencyTensor_apply]
    dsimp only [twoVertexHypergraph]
    simp only [hi₀₁, ↓reduceIte]
    norm_num
  have h10 : L₀ i₁ i₀ = -(1 / 2) := by
    dsimp only [L₀]
    rw [laplacianTensor_def, Matrix.sub_apply, degreeTensor_apply_ne _ hi₀₁.symm,
      adjacencyTensor_apply]
    dsimp only [twoVertexHypergraph]
    simp only [hi₀₁.symm, ↓reduceIte]
    norm_num
  have hpi : ∀ f : Fin 1 → Fin 2, f = i₀ ∨ f = i₁ := by
    intro f
    have h0 : f 0 = 0 ∨ f 0 = 1 := by
      rcases eq_or_ne (f 0) 0 with h | h
      · exact Or.inl h
      · right
        have hlt : (f 0).1 < 2 := (f 0).2
        have hne : (f 0).1 ≠ 0 := fun h0 ↦ h (Fin.ext h0)
        exact Fin.ext (by omega)
    rcases h0 with h0 | h0
    · left; funext x; rw [Subsingleton.elim x 0]; exact h0
    · right; funext x; rw [Subsingleton.elim x 0]; exact h0
  ext a b
  simp only [sq, Matrix.mul_apply, sum_fin1_fin2]
  change L₀ a i₀ * L₀ i₀ b + L₀ a i₁ * L₀ i₁ b = L₀ a b
  rcases hpi a with rfl | rfl <;> rcases hpi b with rfl | rfl <;>
    simp only [h00, h11, h01, h10] <;> norm_num

private lemma smul_twoVertexHypergraph_half_kthEigenvalue {c : ℝ} (hc : 0 < c) :
    kthEigenvalue (c • laplacianTensor (twoVertexHypergraph (1 / 2))) 1 = c := by
  let L₀ := laplacianTensor (twoVertexHypergraph (1 / 2))
  have heig0 : kthEigenvalue L₀ 1 = 1 := by
    dsimp only [L₀]
    simpa using twoVertexHypergraph_laplacian_kthEigenvalue (w := 1 / 2) (by norm_num)
  have hH0 : L₀.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_laplacianTensor _)
  have hH : (c • L₀).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_laplacianTensor _).smul c)
  change kthEigenvalue (c • L₀) 1 = c
  rw [kthEigenvalue_one_eq_lambdaMax hH]
  rw [kthEigenvalue_one_eq_lambdaMax hH0] at heig0
  have hscale : (c • L₀).lambdaMax = c * L₀.lambdaMax := by
    refine le_antisymm ?_ ?_
    · rw [hH.lambdaMax_le_iff_le_smul_one]
      have hle := (hH0.lambdaMax_le_iff_le_smul_one L₀.lambdaMax).mp le_rfl
      have hsm := smul_le_smul_of_nonneg_left hle hc.le
      rwa [smul_smul] at hsm
    · by_contra hlt
      push Not at hlt
      have hle := (hH.lambdaMax_le_iff_le_smul_one (c • L₀).lambdaMax).mp le_rfl
      have hle' : L₀.lambdaMax ≤ (c • L₀).lambdaMax / c := by
        rw [hH0.lambdaMax_le_iff_le_smul_one]
        have hsm := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
        rw [smul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hsm
        simpa [div_eq_inv_mul] using hsm
      have hlt' : (c • L₀).lambdaMax < L₀.lambdaMax * c := by
        linarith [mul_comm c L₀.lambdaMax]
      have hlt_div : (c • L₀).lambdaMax / c < L₀.lambdaMax := (div_lt_iff₀ hc).mpr hlt'
      linarith
  rw [hscale, heig0, mul_one]

/-- **Erratum 1 witness (Equation (25), `\label{def:Deg tensor}`)**: without the diagonal
Kronecker delta `δ_{(i₁,…,i_M),(j₁,…,j_M)}`, the off-diagonal `(i₀, j₀)` degree entry
`∑ j, G.weight i₀ j` equals `1 ≠ 0`, whereas `degreeTensor G i₀ j₀ = 0`. -/
theorem erratum_degreeTensor_offDiagonal_nonzero :
    let G := twoVertexHypergraph 1
    let i₀ : Fin 1 → Fin 2 := fun _ ↦ 0
    let j₀ : Fin 1 → Fin 2 := fun _ ↦ 1
    i₀ ≠ j₀ ∧ (∑ j : Fin 1 → Fin 2, G.weight i₀ j) = 1 ∧ degreeTensor G i₀ j₀ = 0 := by
  intro G i₀ j₀
  have hne : i₀ ≠ j₀ := fun h ↦ by
    have := congrFun h 0; simp [i₀, j₀] at this
  refine ⟨hne, ?_, degreeTensor_apply_ne G hne⟩
  rw [sum_fin1_fin2]
  dsimp only [G, twoVertexHypergraph]
  change (if i₀ = i₀ then 0 else (1 : ℝ)) + (if i₀ = j₀ then 0 else (1 : ℝ)) = 1
  simp [hne]

/-- **Erratum 2 witness (Theorem 4, Equation (57))**: without a uniform upper bound `‖ℒ_i‖ ≤ 1`
(e.g., for the random PSD hypergraph Laplacian `ℒ` equal to `10 • ℒ_{G_{1/2}}` with probability
`1 / 10` and `0` with probability `9 / 10`, where `𝔼 ℒ = ℒ_{G_{1/2}}`, `ν = λ₁(𝔼 ℒ) = 1`, and
`θ = 4 > 1`), the unnormalized Chernoff upper-tail probability `Pr(α(ℒ) ≥ (1 + 4) ν)` equals
`1 / 10 = 0.1`, strictly exceeding `2 (e^4 / 5^5)^1 < 0.06`. -/
theorem erratum_chernoff_requires_upper_bound :
    let L₀ := laplacianTensor (twoVertexHypergraph (1 / 2))
    let L : Bool → UniformTensor 1 2 ℝ := fun b ↦ if b then (10 : ℝ) • L₀ else 0
    let μ : Measure Bool :=
      ENNReal.ofReal (1 / 10) • Measure.dirac true +
        ENNReal.ofReal (9 / 10) • Measure.dirac false
    IsProbabilityMeasure μ ∧
      (∀ b, (L b).PosSemidef) ∧
      (∀ b, ∀ v ∈ zeroEigenSubspace 1 2, Matrix.mulVec (L b) v.ofLp = 0) ∧
      kthEigenvalue (tensorExpVal μ L) 1 = 1 ∧
      (2 : ℝ) * (Real.exp 4 / (1 + (4 : ℝ)) ^ (1 + (4 : ℝ))) ^ (1 : ℝ) <
        μ.real {b | (1 + (4 : ℝ)) * kthEigenvalue (tensorExpVal μ L) 1 ≤
          algebraicConnectivity (L b)} := by
  intro L₀ L μ
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hpsd0 : L₀.PosSemidef := twoVertexHypergraph_laplacian_psd (by norm_num)
  have hpsd : ∀ b, (L b).PosSemidef := fun b ↦ by
    dsimp only [L]
    by_cases hb : b
    · rw [ite_eq_left hb]; exact hpsd0.smul (by norm_num)
    · rw [ite_eq_right hb]; exact Matrix.PosSemidef.zero
  have hker : ∀ b, ∀ v ∈ zeroEigenSubspace 1 2, Matrix.mulVec (L b) v.ofLp = 0 := fun b v hv ↦ by
    dsimp only [L]
    by_cases hb : b
    · rw [ite_eq_left hb, Matrix.smul_mulVec,
        twoVertexHypergraph_laplacian_ker (1 / 2) v hv, smul_zero]
    · rw [ite_eq_right hb, Matrix.zero_mulVec]
  have hμ_true : μ.real {true} = 1 / 10 := by
    simp [μ, Measure.real]
  have hμ_false : μ.real {false} = 9 / 10 := by
    simp [μ, Measure.real]
    norm_num
  have hmean_mat : tensorExpVal μ L = L₀ := by
    rw [tensorExpVal_def, MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_bool,
      hμ_true, hμ_false]
    dsimp only [L]
    simp only [↓reduceIte, Bool.false_eq_true, smul_zero, add_zero, smul_smul]
    norm_num
  have hν : kthEigenvalue (tensorExpVal μ L) 1 = 1 := by
    rw [hmean_mat]
    dsimp only [L₀]
    simpa using twoVertexHypergraph_laplacian_kthEigenvalue (w := 1 / 2) (by norm_num)
  have halg_true : algebraicConnectivity (L true) = 10 := by
    have heig : kthEigenvalue (L true) 1 = 10 := by
      change kthEigenvalue ((10 : ℝ) • L₀) 1 = 10
      dsimp only [L₀]
      exact smul_twoVertexHypergraph_half_kthEigenvalue (by norm_num : (0 : ℝ) < 10)
    have heq := algebraicConnectivity_eq_kthEigenvalue (by omega : 1 ≤ 1) (by omega : 1 < 2)
      (hpsd true) (hker true)
    simpa [heig] using heq
  have htail_ge : (1 : ℝ) / 10 ≤
      μ.real {b | (1 + (4 : ℝ)) * kthEigenvalue (tensorExpVal μ L) 1 ≤
        algebraicConnectivity (L b)} := by
    have hsub : ({true} : Set Bool) ⊆
        {b | (1 + (4 : ℝ)) * kthEigenvalue (tensorExpVal μ L) 1 ≤ algebraicConnectivity (L b)} := by
      intro b hb
      simp only [Set.mem_singleton_iff] at hb
      subst hb
      change (1 + (4 : ℝ)) * kthEigenvalue (tensorExpVal μ L) 1 ≤ algebraicConnectivity (L true)
      linarith
    have hm := measureReal_mono hsub (μ := μ)
    rwa [hμ_true] at hm
  refine ⟨hprob, hpsd, hker, hν, ?_⟩
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp4 : Real.exp 4 < 81 := by
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 4 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by omega)
      _ = 81 := by norm_num
  have hrpow : (Real.exp 4 / (1 + (4 : ℝ)) ^ (1 + (4 : ℝ))) ^ (1 : ℝ) =
      Real.exp 4 / 3125 := by
    rw [Real.rpow_one]
    norm_num
  rw [hrpow]
  linarith

/-- **Erratum 3 witness (Theorem 6, Equation (69))**: defining `σ²_{\overline{𝒢}}` via `𝔼(ℒ_i²)`
instead of the dominating squares `𝒜_i²` from Equation (68) fails for the centered two-point
random Laplacian `ℒ = X • ℒ_{G_{1/2}}` with `Pr(X = 14) = 1 / 197` and `Pr(X = -1 / 14) = 196 / 197`
(`𝔼 ℒ = 0`, `σ² = λ₁(𝔼 ℒ²) = 1`), where `Pr(α(ℒ) ≥ 14) = 1 / 197` strictly exceeds
`2 exp(-14² / (2 (14 + 1))) < 2 / 403`. -/
theorem erratum_bernstein_requires_dominating_square :
    let L₀ := laplacianTensor (twoVertexHypergraph (1 / 2))
    let L : Bool → UniformTensor 1 2 ℝ :=
      fun b ↦ if b then (14 : ℝ) • L₀ else (-(1 / 14 : ℝ)) • L₀
    let μ : Measure Bool :=
      ENNReal.ofReal (1 / 197) • Measure.dirac true +
        ENNReal.ofReal (196 / 197) • Measure.dirac false
    IsProbabilityMeasure μ ∧
      (∀ b, ∀ v ∈ zeroEigenSubspace 1 2, Matrix.mulVec (L b) v.ofLp = 0) ∧
      tensorExpVal μ L = 0 ∧
      kthEigenvalue (tensorExpVal μ (fun b ↦ L b ^ 2)) 1 = 1 ∧
      (2 : ℝ) * Real.exp (-(14 : ℝ) ^ 2 / (2 * (14 + 1))) <
        μ.real {b | (14 : ℝ) ≤ algebraicConnectivity (L b)} := by
  intro L₀ L μ
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hker : ∀ b, ∀ v ∈ zeroEigenSubspace 1 2, Matrix.mulVec (L b) v.ofLp = 0 := by
    intro b v hv
    dsimp only [L]
    by_cases hb : b
    · rw [ite_eq_left hb, Matrix.smul_mulVec,
        twoVertexHypergraph_laplacian_ker (1 / 2) v hv, smul_zero]
    · rw [ite_eq_right hb, Matrix.smul_mulVec,
        twoVertexHypergraph_laplacian_ker (1 / 2) v hv, smul_zero]
  have hμ_true : μ.real {true} = 1 / 197 := by
    simp [μ, Measure.real]
  have hμ_false : μ.real {false} = 196 / 197 := by
    simp [μ, Measure.real]
    norm_num
  have hmean : tensorExpVal μ L = 0 := by
    rw [tensorExpVal_def, MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_bool,
      hμ_true, hμ_false]
    dsimp only [L]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [smul_smul, smul_smul, ← add_smul]
    norm_num
  have hvar_mat : tensorExpVal μ (fun b ↦ L b ^ 2) = L₀ := by
    rw [tensorExpVal_def, MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_bool,
      hμ_true, hμ_false]
    dsimp only [L]
    simp only [↓reduceIte, Bool.false_eq_true, smul_pow]
    have hL₀sq : L₀ ^ 2 = L₀ := twoVertexHypergraph_half_sq
    rw [hL₀sq, smul_smul, smul_smul, ← add_smul]
    norm_num
  have hσ : kthEigenvalue (tensorExpVal μ (fun b ↦ L b ^ 2)) 1 = 1 := by
    rw [hvar_mat]
    dsimp only [L₀]
    simpa using twoVertexHypergraph_laplacian_kthEigenvalue (w := 1 / 2) (by norm_num)
  have halg_true : algebraicConnectivity (L true) = 14 := by
    have hpsd : (L true).PosSemidef :=
      (twoVertexHypergraph_laplacian_psd (by norm_num)).smul (by norm_num)
    have heig : kthEigenvalue (L true) 1 = 14 := by
      change kthEigenvalue ((14 : ℝ) • L₀) 1 = 14
      dsimp only [L₀]
      exact smul_twoVertexHypergraph_half_kthEigenvalue (by norm_num : (0 : ℝ) < 14)
    have heq := algebraicConnectivity_eq_kthEigenvalue (by omega : 1 ≤ 1) (by omega : 1 < 2)
      hpsd (hker true)
    simpa [heig] using heq
  have htail_ge : (1 : ℝ) / 197 ≤ μ.real {b | (14 : ℝ) ≤ algebraicConnectivity (L b)} := by
    have hsub : ({true} : Set Bool) ⊆ {b | (14 : ℝ) ≤ algebraicConnectivity (L b)} := by
      intro b hb
      simp only [Set.mem_singleton_iff] at hb
      subst hb
      change (14 : ℝ) ≤ algebraicConnectivity (L true)
      linarith
    have hm := measureReal_mono hsub (μ := μ)
    linarith
  refine ⟨hprob, hker, hmean, hσ, ?_⟩
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp6 : (403 : ℝ) < Real.exp 6 := by
    calc (403 : ℝ) < (2.718 : ℝ) ^ 6 := by norm_num
      _ < Real.exp 1 ^ 6 := pow_lt_pow_left₀ hexp1 (by norm_num) (by omega)
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp_ge : Real.exp 6 < Real.exp ((14 : ℝ) ^ 2 / (2 * (14 + 1))) :=
    Real.exp_lt_exp.mpr (by norm_num)
  rw [neg_div, Real.exp_neg]
  have hpos : 0 < Real.exp ((14 : ℝ) ^ 2 / (2 * (14 + 1))) := Real.exp_pos _
  rw [mul_inv_lt_iff₀ hpos]
  calc (2 : ℝ) < (1 / 197 : ℝ) * 403 := by norm_num
    _ ≤ μ.real {b | (14 : ℝ) ≤ algebraicConnectivity (L b)} *
          Real.exp ((14 : ℝ) ^ 2 / (2 * (14 + 1))) := by
        gcongr
        linarith

end ErrataWitnesses

end Papers.arxiv_2310_08700

