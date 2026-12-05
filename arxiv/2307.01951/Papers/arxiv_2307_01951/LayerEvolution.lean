module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, Joan Bruna,
   "A Neural Collapse Perspective on Feature Evolution in Graph Neural Networks",
   arXiv:2307.01951 (v2), https://arxiv.org/abs/2307.01951. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01951.Defs
public import Papers.arxiv_2307_01951.GradientFlowDynamics
public import PaperLib.Analysis.Matrix.VonNeumannTrace
public import PaperLib.Analysis.Matrix.SubmatrixSingularValues
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Layer-Wise Feature Evolution, Ruhe Trace Sandwiches, and Empirical Disproof

Formalizes the weight-combination matrices `layerTB` and `layerTW` with their positive
semidefiniteness, Ruhe's two-sided eigenvalue trace-ratio sandwich inequalities, the sound
Appendix G mean-field covariance evolution theorem under `expSSBMNormAdj`, and standard-Lean-axioms
empirical path-graph disproofs of `thm:feat_transform_across_layers_F`.

All declarations live strictly inside `namespace Papers.«arxiv-2307.01951»`.
-/

public section

namespace Papers.arxiv_2307_01951

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Finset InnerProductSpace Matrix

/-! ### 1. Layer Evolution Coefficient Ratios and Quadratic Weight Matrices -/

/-- Class-separation coefficient `β₁ = (p - q) / (p + q)` (`camera_ready.tex:806`). -/
noncomputable def layerBeta1 (p q : ℝ) : ℝ := (p - q) / (p + q)

theorem layerBeta1_def (p q : ℝ) : layerBeta1 p q = (p - q) / (p + q) := by
  unfold layerBeta1; rfl

/-- Cross-term within-class coefficient `β₂ = p / (n * (p + q))` (`camera_ready.tex:806`). -/
noncomputable def layerBeta2 (n : ℕ) (p q : ℝ) : ℝ := p / ((n : ℝ) * (p + q))

theorem layerBeta2_def (n : ℕ) (p q : ℝ) : layerBeta2 n p q = p / ((n : ℝ) * (p + q)) := by
  unfold layerBeta2; rfl

/-- Quadratic aggregation coefficient `β₃ = (p^2 + q^2) / (n * (p + q)^2)`
(`camera_ready.tex:806`). -/
noncomputable def layerBeta3 (n : ℕ) (p q : ℝ) : ℝ :=
  (p ^ 2 + q ^ 2) / ((n : ℝ) * (p + q) ^ 2)

theorem layerBeta3_def (n : ℕ) (p q : ℝ) :
    layerBeta3 n p q = (p ^ 2 + q ^ 2) / ((n : ℝ) * (p + q) ^ 2) := by
  unfold layerBeta3; rfl

/-- Between-class weight Gram matrix `T_B = (W₁ + β₁ W₂)ᵀ (W₁ + β₁ W₂)`
(`camera_ready.tex:809`). -/
noncomputable def layerTB (p q : ℝ) {d d' : ℕ}
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (W1 + layerBeta1 p q • W2)ᵀ * (W1 + layerBeta1 p q • W2)

theorem layerTB_def (p q : ℝ) {d d' : ℕ} (W1 W2 : Matrix (Fin d') (Fin d) ℝ) :
    layerTB p q W1 W2 = (W1 + layerBeta1 p q • W2)ᵀ * (W1 + layerBeta1 p q • W2) := by
  unfold layerTB; rfl

/-- Within-class weight Gram matrix
`T_W = W₁ᵀ W₁ + β₂ (W₂ᵀ W₁ + W₁ᵀ W₂) + β₃ W₂ᵀ W₂` (`camera_ready.tex:808`). -/
noncomputable def layerTW (n : ℕ) (p q : ℝ) {d d' : ℕ}
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  W1ᵀ * W1 + layerBeta2 n p q • (W2ᵀ * W1 + W1ᵀ * W2) + layerBeta3 n p q • (W2ᵀ * W2)

theorem layerTW_def (n : ℕ) (p q : ℝ) {d d' : ℕ} (W1 W2 : Matrix (Fin d') (Fin d) ℝ) :
    layerTW n p q W1 W2 = W1ᵀ * W1 + layerBeta2 n p q • (W2ᵀ * W1 + W1ᵀ * W2) +
      layerBeta3 n p q • (W2ᵀ * W2) := by
  unfold layerTW; rfl

theorem layerTB_posSemidef (p q : ℝ) {d d' : ℕ} (W1 W2 : Matrix (Fin d') (Fin d) ℝ) :
    (layerTB p q W1 W2).PosSemidef := by
  rw [layerTB_def]; exact Matrix.posSemidef_transpose_mul_self _

theorem layerTW_posSemidef {n : ℕ} {p q : ℝ} (hn : 1 ≤ n) (hpq : 0 < p + q) {d d' : ℕ}
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) : (layerTW n p q W1 W2).PosSemidef := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_nn : 0 ≤ (((n : ℝ) - 1) * p ^ 2 + (n : ℝ) * q ^ 2) / ((n : ℝ) ^ 2 * (p + q) ^ 2) := by
    have : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn); positivity
  have hsq : (W1 + layerBeta2 n p q • W2)ᵀ * (W1 + layerBeta2 n p q • W2) = W1ᵀ * W1 +
      layerBeta2 n p q • (W2ᵀ * W1 + W1ᵀ * W2) + (layerBeta2 n p q ^ 2) • (W2ᵀ * W2) := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, pow_two]; abel
  have hdec : layerTW n p q W1 W2 =
      (W1 + layerBeta2 n p q • W2)ᵀ * (W1 + layerBeta2 n p q • W2) +
        ((((n : ℝ) - 1) * p ^ 2 + (n : ℝ) * q ^ 2) / ((n : ℝ) ^ 2 * (p + q) ^ 2)) •
          (W2ᵀ * W2) := by
    rw [layerTW_def, hsq, add_assoc (W1ᵀ * W1 + _)]; congr 1
    rw [← add_smul, layerBeta2_def, layerBeta3_def]; congr 1; field_simp [hn0, hpq.ne']; ring
  rw [hdec]
  exact (Matrix.posSemidef_transpose_mul_self _).add
    ((Matrix.posSemidef_transpose_mul_self W2).smul hc_nn)

/-! ### 2. Ruhe's Eigenvalue Trace Sandwich Inequalities -/

theorem posSemidef_trace_mul_le_sum_eigenvalues₀ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace ≤
      ∑ i : Fin (Fintype.card (Fin d)),
        hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i := by
  have hvn := Matrix.trace_transpose_mul_le_sum_mul_singularValues A B
  rw [show Aᵀ = A from by simpa using hA.isHermitian.eq] at hvn
  refine hvn.trans_eq (Fintype.sum_equiv (finCongr (min_self _)) _ _ fun i ↦ ?_)
  change (Matrix.toEuclideanLin A).singularValues ↑(finCongr (min_self _) i) *
      (Matrix.toEuclideanLin B).singularValues ↑(finCongr (min_self _) i) = _
  rw [hA.singularValues_eq_eigenvalues₀, hB.singularValues_eq_eigenvalues₀]

private lemma trace_eq_sum_eigenvalues₀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : A.trace = ∑ i : Fin (Fintype.card (Fin d)), hA.eigenvalues₀ i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  rw [hA.trace_eq_sum_eigenvalues, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.eigenvalues_apply_equivOfCardEq i

theorem sum_eigenvaluesInc_mul_eigenvalues₀_le_posSemidef_trace_mul {d : ℕ} (hd : 0 < d)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∑ i : Fin (Fintype.card (Fin d)),
        hA.isHermitian.eigenvaluesInc i * hB.isHermitian.eigenvalues₀ i ≤
      (A * B).trace := by
  have hcard : 0 < Fintype.card (Fin d) := by simpa using hd
  set M : ℝ := hB.isHermitian.eigenvalues₀ ⟨0, hcard⟩
  set C : Matrix (Fin d) (Fin d) ℝ := M • 1 - B
  have hC_herm : C.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, show Bᴴ = B from hB.isHermitian.eq]
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) :=
    finrank_euclideanSpace
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  set w := (hT.eigenvectorBasis hn).reindex Fin.revPerm
  set μ : Fin (Fintype.card (Fin d)) → ℝ := fun r ↦ M - hB.isHermitian.eigenvalues₀ r.rev
  have hwC r : C.toEuclideanLin (w r) = μ r • w r := by
    have hwB : B.toEuclideanLin (w r) = hB.isHermitian.eigenvalues₀ r.rev • w r := by
      simpa only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
        hT.apply_eigenvectorBasis hn r.rev
    simp only [C, map_sub, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hwB]
    rw [← sub_smul]
  have hC_eig : hC_herm.eigenvalues₀ = μ := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hC_herm) hn w (fun _ _ hrs ↦ sub_le_sub_left
      (hB.isHermitian.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hrs)) M) hwC
  have hC_psd : C.PosSemidef := by
    rw [hC_herm.posSemidef_iff_eigenvalues_nonneg]; intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    rw [← e.apply_symm_apply i, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, hC_eig]
    exact sub_nonneg.mpr (hB.isHermitian.eigenvalues₀_antitone (Nat.zero_le _))
  have hvn := posSemidef_trace_mul_le_sum_eigenvalues₀ hA hC_psd
  have htrC : (A * C).trace = M * A.trace - (A * B).trace := by
    simp [C, Matrix.mul_sub]
  have hsumC : ∑ i : Fin (Fintype.card (Fin d)),
      hA.isHermitian.eigenvalues₀ i * hC_psd.isHermitian.eigenvalues₀ i =
      M * A.trace - ∑ i : Fin (Fintype.card (Fin d)),
        hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i.rev := by
    rw [trace_eq_sum_eigenvalues₀ hA.isHermitian, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hC_eig i]; dsimp [μ]; ring
  have hrev : ∑ i : Fin (Fintype.card (Fin d)),
        hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i.rev =
      ∑ i : Fin (Fintype.card (Fin d)),
        hA.isHermitian.eigenvaluesInc i * hB.isHermitian.eigenvalues₀ i :=
    Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by simp [Matrix.IsHermitian.eigenvaluesInc_def]
  rw [htrC, hsumC] at hvn; linarith

theorem trace_mul_div_trace_sandwich {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∑ i : Fin (Fintype.card (Fin d)),
        hA.isHermitian.eigenvaluesInc i * hB.isHermitian.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin d)), hA.isHermitian.eigenvalues₀ i) ≤
      (A * B).trace / A.trace ∧
    (A * B).trace / A.trace ≤
      (∑ i : Fin (Fintype.card (Fin d)),
        hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin d)), hA.isHermitian.eigenvalues₀ i) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hAtr := trace_eq_sum_eigenvalues₀ hA.isHermitian
    have hnn : 0 ≤ A.trace := hAtr ▸ Finset.sum_nonneg fun i _ ↦ hA.eigenvalues₀_nonneg i
    rw [← hAtr]
    exact ⟨div_le_div_of_nonneg_right
        (sum_eigenvaluesInc_mul_eigenvalues₀_le_posSemidef_trace_mul hd hA hB) hnn,
      div_le_div_of_nonneg_right (posSemidef_trace_mul_le_sum_eigenvalues₀ hA hB) hnn⟩

/-! ### Diagonal Eigenvalue Helpers -/

private lemma fin_one_eigenvalues_eq (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.IsHermitian)
    (i : Fin (Fintype.card (Fin 1))) :
    hA.eigenvalues₀ i = A 0 0 ∧ hA.eigenvaluesInc i = A 0 0 := by
  have hAdiag : A = Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0) := by
    ext r s; fin_cases r; fin_cases s; simp
  have hD := Matrix.isHermitian_diagonal (fun _ : Fin 1 ↦ A 0 0)
  have hinc j : hD.eigenvaluesInc j = A 0 0 :=
    Matrix.IsHermitian.eigenvaluesInc_diagonal (fun _ _ _ ↦ le_rfl) hD j
  have hc := Matrix.IsHermitian.eigenvaluesInc_congr hAdiag hA hD
  exact ⟨(hA.eigenvaluesInc_rev_eq_eigenvalues₀ i).symm.trans (by rw [hc, hinc]), by rw [hc, hinc]⟩

private lemma fin_two_diag_anti_eigenvalues {a b : ℝ} (hba : b ≤ a)
    (hD : (Matrix.diagonal ![a, b]).IsHermitian) :
    hD.eigenvalues₀ 0 = a ∧ hD.eigenvalues₀ 1 = b ∧
      hD.eigenvaluesInc 0 = b ∧ hD.eigenvaluesInc 1 = a := by
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hre : (Matrix.diagonal ![a, b]).reindex e e = Matrix.diagonal ![b, a] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e]
  have hbaD : (Matrix.diagonal ![b, a]).IsHermitian := hre ▸ hD.reindex e
  have hmono : Monotone (![b, a] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hi (i : Fin 2) : hD.eigenvaluesInc i = ![b, a] i := by
    have hr := (hD.eigenvaluesInc_reindex e i).symm.trans
      (congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hre (hD.reindex e) hbaD) i)
    rw [show Fin.cast (Fintype.card_congr e).symm i = i from Fin.ext rfl] at hr
    simpa [show Fin.cast (Fintype.card_fin 2) i = i from Fin.ext rfl] using
      hr.trans (Matrix.IsHermitian.eigenvaluesInc_diagonal hmono hbaD i)
  exact ⟨(hD.eigenvaluesInc_rev_eq_eigenvalues₀ 0).symm.trans (by simpa using hi 1),
    (hD.eigenvaluesInc_rev_eq_eigenvalues₀ 1).symm.trans (by simpa using hi 0), hi 0, hi 1⟩

/-! ### 3. Population Covariances and Sound Appendix G Mean-Field Theorem -/

/-- Population expectation vector `𝔼[X]` of a random feature vector `X : Ω → Fin d → ℝ`. -/
noncomputable def popMeanVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Ω → Fin d → ℝ) : Fin d → ℝ := fun r ↦ ∫ ω, X ω r ∂P

@[simp]
theorem popMeanVec_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Ω → Fin d → ℝ) (r : Fin d) : popMeanVec P X r = ∫ ω, X ω r ∂P := by
  unfold popMeanVec; rfl

/-- Population covariance matrix `𝔼[(X - 𝔼[X]) (X - 𝔼[X])ᵀ]` of `X : Ω → Fin d → ℝ`. -/
noncomputable def popCovMat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Ω → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r s ↦ ∫ ω, (X ω r - popMeanVec P X r) * (X ω s - popMeanVec P X s) ∂P

@[simp]
theorem popCovMat_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Ω → Fin d → ℝ) (r s : Fin d) :
    popCovMat P X r s = ∫ ω, (X ω r - popMeanVec P X r) * (X ω s - popMeanVec P X s) ∂P := by
  unfold popCovMat; rfl

theorem popCovMat_isHermitian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Ω → Fin d → ℝ) : (popCovMat P X).IsHermitian := by
  ext r s; simp only [Matrix.conjTranspose_apply, star_trivial, popCovMat_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

theorem popCovMat_posSemidef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Ω → Fin d → ℝ)
    (hInt : ∀ r s, Integrable (fun ω ↦ (X ω r - popMeanVec P X r) *
      (X ω s - popMeanVec P X s)) P) : (popCovMat P X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨popCovMat_isHermitian P X, fun x ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  have hint r s : Integrable (fun ω ↦ (x r * (X ω r - popMeanVec P X r)) *
      (x s * (X ω s - popMeanVec P X s))) P :=
    ((hInt r s).const_mul (x r * x s)).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hterm r s : x r * (popCovMat P X r s * x s) =
      ∫ ω, (x r * (X ω r - popMeanVec P X r)) * (x s * (X ω s - popMeanVec P X s)) ∂P := by
    rw [popCovMat_apply, ← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  simp_rw [Finset.mul_sum, hterm, fun r ↦ (integral_finsetSum Finset.univ fun s _ ↦ hint r s).symm]
  rw [(integral_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun s _ ↦ hint r s).symm]
  exact integral_nonneg fun _ ↦ by dsimp only; rw [← Finset.sum_mul_sum]; exact mul_self_nonneg _

/-- Population class mean `μ_c = (1/n) ∑_i 𝔼[h_{c, i}]` (`camera_ready.tex:800, 2365`). -/
noncomputable def popClassMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) (c : Fin 2) : Fin d → ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, popMeanVec P (fun ω ↦ hCol (H ω) c i)

theorem popClassMean_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) (c : Fin 2) (r : Fin d) :
    popClassMean P H c r = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, H ω r (c, i) ∂P := by
  simp [popClassMean, Finset.sum_apply, hCol_apply]

/-- Population global mean `μ_G = (1/2) (μ_0 + μ_1)`. -/
noncomputable def popGlobalMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) : Fin d → ℝ :=
  (2 : ℝ)⁻¹ • (popClassMean P H 0 + popClassMean P H 1)

theorem popGlobalMean_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) (r : Fin d) :
    popGlobalMean P H r = (2 : ℝ)⁻¹ * (popClassMean P H 0 r + popClassMean P H 1 r) := by
  simp [popGlobalMean]

/-- Population between-class covariance `(1/2) ∑_c (μ_c - μ_G)(μ_c - μ_G)ᵀ`
(`camera_ready.tex:2494-2498`). -/
noncomputable def popSigmaB {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ)⁻¹ • ∑ c : Fin 2, Matrix.vecMulVec (popClassMean P H c - popGlobalMean P H)
    (popClassMean P H c - popGlobalMean P H)

theorem popSigmaB_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    popSigmaB P H = (2 : ℝ)⁻¹ • ∑ c : Fin 2,
      Matrix.vecMulVec (popClassMean P H c - popGlobalMean P H)
        (popClassMean P H c - popGlobalMean P H) := by
  unfold popSigmaB; rfl

theorem popSigmaB_eq_vecMulVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    popSigmaB P H = (4 : ℝ)⁻¹ •
      Matrix.vecMulVec (popClassMean P H 0 - popClassMean P H 1)
        (popClassMean P H 0 - popClassMean P H 1) := by
  rw [popSigmaB_def, Fin.sum_univ_two]; ext r s
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
    popGlobalMean_apply, smul_eq_mul]; ring

theorem popSigmaB_posSemidef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) : (popSigmaB P H).PosSemidef := by
  rw [popSigmaB_eq_vecMulVec]
  have h := Matrix.posSemidef_vecMulVec_self_star (popClassMean P H 0 - popClassMean P H 1)
  simp only [star_trivial] at h; exact h.smul (by norm_num)

theorem popSigmaB_isHermitian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) : (popSigmaB P H).IsHermitian :=
  (popSigmaB_posSemidef P H).isHermitian

/-- Population within-class covariance `(1/(2n)) ∑_{c, i} Cov(h_{c, i})`
(`camera_ready.tex:2528`). -/
noncomputable def popSigmaW {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((2 * n : ℕ) : ℝ)⁻¹ • ∑ c : Fin 2, ∑ i : Fin n, popCovMat P (fun ω ↦ hCol (H ω) c i)

theorem popSigmaW_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    popSigmaW P H = ((2 * n : ℕ) : ℝ)⁻¹ •
      ∑ c : Fin 2, ∑ i : Fin n, popCovMat P (fun ω ↦ hCol (H ω) c i) := by
  unfold popSigmaW; rfl

theorem popSigmaW_isHermitian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d n : ℕ}
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) : (popSigmaW P H).IsHermitian := by
  rw [popSigmaW_def]; refine Matrix.IsHermitian.smul ?_ (isSelfAdjoint_iff.mpr rfl)
  exact Finset.sum_induction _ _ (fun _ _ ↦ Matrix.IsHermitian.add) Matrix.isHermitian_zero
    fun _ _ ↦ Finset.sum_induction _ _ (fun _ _ ↦ Matrix.IsHermitian.add)
      Matrix.isHermitian_zero fun _ _ ↦ popCovMat_isHermitian P _

private lemma integrable_centered_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hfg : Integrable (fun ω ↦ f ω * g ω) P) (a b : ℝ) :
    Integrable (fun ω ↦ (f ω - a) * (g ω - b)) P := by
  rw [show (fun ω ↦ (f ω - a) * (g ω - b)) = fun ω ↦ f ω * g ω - b * f ω - a * g ω + a * b
    from funext fun _ ↦ by ring]
  exact ((hfg.sub (hf.const_mul b)).sub (hg.const_mul a)).add (integrable_const _)

theorem popSigmaW_posSemidef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d n : ℕ} (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ)
    (hInt1 : ∀ c i r, Integrable (fun ω ↦ H ω r (c, i)) P)
    (hInt2 : ∀ c i r s, Integrable (fun ω ↦ H ω r (c, i) * H ω s (c, i)) P) :
    (popSigmaW P H).PosSemidef := by
  rw [popSigmaW_def]; refine Matrix.PosSemidef.smul ?_ (by positivity)
  refine Finset.sum_induction _ _ (fun _ _ ↦ Matrix.PosSemidef.add) Matrix.PosSemidef.zero
    fun c _ ↦ Finset.sum_induction _ _ (fun _ _ ↦ Matrix.PosSemidef.add) Matrix.PosSemidef.zero
      fun i _ ↦ popCovMat_posSemidef P _ fun r s ↦ integrable_centered_mul P
        (by simpa [hCol_apply] using hInt1 c i r) (by simpa [hCol_apply] using hInt1 c i s)
        (by simpa [hCol_apply] using hInt2 c i r s) _ _

/-- Mean-field pre-activation layer `X_MF = W_1 H + W_2 H 𝔼[Â]` (`camera_ready.tex:2364-2366`). -/
noncomputable def meanFieldLayerFeature {d d' n : ℕ} (p q : ℝ)
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    Matrix (Fin d') (Fin 2 × Fin n) ℝ :=
  gnnPreActF W1 W2 H (expSSBMNormAdj n p q)

theorem meanFieldLayerFeature_def {d d' n : ℕ} (p q : ℝ) (W1 W2 : Matrix (Fin d') (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    meanFieldLayerFeature p q W1 W2 H = gnnPreActF W1 W2 H (expSSBMNormAdj n p q) := by
  unfold meanFieldLayerFeature; rfl

/-- Pair `(Σ_B(X_MF), Σ_W(X_MF))` of population covariances for the mean-field layer. -/
noncomputable def meanFieldLayerCovariances {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d d' n : ℕ} (p q : ℝ) (W1 W2 : Matrix (Fin d') (Fin d) ℝ)
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    Matrix (Fin d') (Fin d') ℝ × Matrix (Fin d') (Fin d') ℝ :=
  let X := fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω)
  (popSigmaB P X, popSigmaW P X)

theorem meanFieldLayerCovariances_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d d' n : ℕ} (p q : ℝ) (W1 W2 : Matrix (Fin d') (Fin d) ℝ)
    (H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    meanFieldLayerCovariances P p q W1 W2 H =
      (popSigmaB P (fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω)),
        popSigmaW P (fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω))) := by
  unfold meanFieldLayerCovariances; rfl

private noncomputable def mfCoeff {d d' n : ℕ} (p q : ℝ)
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) (c : Fin 2) (i : Fin n)
    (r : Fin d') (v : Fin 2 × Fin n) (k : Fin d) : ℝ :=
  (if v = (c, i) then W1 r k else 0) +
    ((n : ℝ) * (p + q))⁻¹ * (if v.1 = c then p else q) * W2 r k

private lemma meanField_entry_eq_sum {d d' n : ℕ} (p q : ℝ)
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ)
    (c : Fin 2) (i : Fin n) (r : Fin d') :
    meanFieldLayerFeature p q W1 W2 H r (c, i) =
      ∑ v : Fin 2 × Fin n, ∑ k : Fin d, mfCoeff p q W1 W2 c i r v k * H k v := by
  rw [meanFieldLayerFeature_def, gnnPreActF_def]
  simp only [Matrix.add_apply, Matrix.mul_apply]
  have h1 : (∑ j : Fin d, W1 r j * H j (c, i)) = ∑ v : Fin 2 × Fin n,
      ∑ k : Fin d, (if v = (c, i) then W1 r k else 0) * H k v := by
    rw [Fintype.sum_eq_single (c, i) fun v hv ↦ by simp [hv]]; simp
  have h2 : (∑ v : Fin 2 × Fin n, (∑ k : Fin d, W2 r k * H k v) *
      expSSBMNormAdj n p q v (c, i)) = ∑ v : Fin 2 × Fin n, ∑ k : Fin d,
        ((n : ℝ) * (p + q))⁻¹ * (if v.1 = c then p else q) * W2 r k * H k v :=
    Finset.sum_congr rfl fun ⟨c', j⟩ _ ↦ by
      rw [expSSBMNormAdj_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by unfold mfCoeff; ring

private lemma meanField_col_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d d' n : ℕ} (p q : ℝ) (W1 W2 : Matrix (Fin d') (Fin d) ℝ)
    {H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ}
    (hInt : ∀ c i r, Integrable (fun ω ↦ H ω r (c, i)) P) (c : Fin 2) (i : Fin n) (r : Fin d') :
    ∫ ω, meanFieldLayerFeature p q W1 W2 (H ω) r (c, i) ∂P =
      ∑ v : Fin 2 × Fin n, ∑ k : Fin d, mfCoeff p q W1 W2 c i r v k * ∫ ω, H ω k v ∂P := by
  simp_rw [meanField_entry_eq_sum]
  rw [integral_finsetSum _ fun v _ ↦ integrable_finsetSum _ fun k _ ↦
    (hInt v.1 v.2 k).const_mul _]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [integral_finsetSum _ fun k _ ↦ (hInt v.1 v.2 k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

private lemma meanField_popClassMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d d' n : ℕ} (hn : 0 < n) {p q : ℝ} (hpq : p + q ≠ 0)
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) {H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ}
    (hInt : ∀ c i r, Integrable (fun ω ↦ H ω r (c, i)) P) (c : Fin 2) (r : Fin d') :
    popClassMean P (fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω)) c r =
      ∑ k : Fin d, W1 r k * popClassMean P H c k +
        ∑ c' : Fin 2, (p + q)⁻¹ * (if c' = c then p else q) *
          ∑ k : Fin d, W2 r k * popClassMean P H c' k := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_v (i : Fin n) : (∑ v : Fin 2 × Fin n, ∑ k : Fin d,
        mfCoeff p q W1 W2 c i r v k * ∫ ω, H ω k v ∂P) =
      ∑ k : Fin d, W1 r k * ∫ ω, H ω k (c, i) ∂P +
        ∑ c' : Fin 2, ((n : ℝ) * (p + q))⁻¹ * (if c' = c then p else q) *
          ∑ k : Fin d, W2 r k * ∑ j : Fin n, ∫ ω, H ω k (c', j) ∂P := by
    simp_rw [mfCoeff, add_mul, Finset.sum_add_distrib]
    rw [Fintype.sum_eq_single (c, i) fun v hv ↦ by simp [hv], Fintype.sum_prod_type]
    simp only [↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [Finset.mul_sum, mul_assoc]
  have hs c' k : ∑ i : Fin n, ∫ ω, H ω k (c', i) ∂P = (n : ℝ) * popClassMean P H c' k := by
    rw [popClassMean_apply]; field_simp [hn0]
  rw [popClassMean_apply]
  simp_rw [meanField_col_integral P p q W1 W2 hInt, hsum_v, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  congr 1
  · rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, hs c k]; field_simp [hn0]
  · rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have hk : (∑ k : Fin d, W2 r k * ∑ j : Fin n, ∫ ω, H ω k (c', j) ∂P) =
        (n : ℝ) * ∑ k : Fin d, W2 r k * popClassMean P H c' k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hs c' k]; ring
    rw [hk]; field_simp [hn0, hpq]

/-- Exact Appendix G between-class covariance identity (`camera_ready.tex:2498-2501`). -/
theorem meanFieldLayer_sigmaB_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d d' n : ℕ} (hn : 0 < n) {p q : ℝ} (hpq : p + q ≠ 0)
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ)
    {H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ}
    (hInt : ∀ c i r, Integrable (fun ω ↦ H ω r (c, i)) P) :
    popSigmaB P (fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω)) =
      (W1 + layerBeta1 p q • W2) * popSigmaB P H * (W1 + layerBeta1 p q • W2)ᵀ := by
  let X := fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω)
  have hdiff (r : Fin d') : popClassMean P X 0 r - popClassMean P X 1 r =
      ∑ k : Fin d, (W1 + layerBeta1 p q • W2) r k *
        (popClassMean P H 0 k - popClassMean P H 1 k) := by
    dsimp only [X]
    rw [meanField_popClassMean P hn hpq W1 W2 hInt 0 r,
      meanField_popClassMean P hn hpq W1 W2 hInt 1 r]
    simp only [Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, reduceIte,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, layerBeta1_def]
    simp_rw [fun k ↦ show (W1 r k + (p - q) / (p + q) * W2 r k) *
        (popClassMean P H 0 k - popClassMean P H 1 k) = W1 r k * popClassMean P H 0 k -
          W1 r k * popClassMean P H 1 k + ((p + q)⁻¹ * p * (W2 r k * popClassMean P H 0 k) +
          (p + q)⁻¹ * q * (W2 r k * popClassMean P H 1 k) - ((p + q)⁻¹ * q *
          (W2 r k * popClassMean P H 0 k) + (p + q)⁻¹ * p * (W2 r k * popClassMean P H 1 k)))
      by field_simp [hpq]; ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]; ring
  rw [popSigmaB_eq_vecMulVec, popSigmaB_eq_vecMulVec]; ext r s
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul]
  change (4 : ℝ)⁻¹ * ((popClassMean P X 0 r - popClassMean P X 1 r) *
      (popClassMean P X 0 s - popClassMean P X 1 s)) = _
  rw [hdiff r, hdiff s, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma meanField_centered_coeff_expand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d d' n : ℕ} (p q : ℝ) (W1 W2 : Matrix (Fin d') (Fin d) ℝ)
    {H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ}
    (hInt1 : ∀ c i r, Integrable (fun ω ↦ H ω r (c, i)) P)
    (c : Fin 2) (i : Fin n) (r : Fin d') (ω : Ω) :
    hCol (meanFieldLayerFeature p q W1 W2 (H ω)) c i r -
        popMeanVec P (fun ω' ↦ hCol (meanFieldLayerFeature p q W1 W2 (H ω')) c i) r =
      ∑ v : Fin 2 × Fin n, ∑ k : Fin d, mfCoeff p q W1 W2 c i r v k *
        (hCol (H ω) v.1 v.2 k - popMeanVec P (fun ω' ↦ hCol (H ω') v.1 v.2) k) := by
  simp only [hCol_apply, popMeanVec_apply, meanField_col_integral P p q W1 W2 hInt1]
  rw [meanField_entry_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_sub]

private lemma meanField_cov_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d d' n : ℕ} (p q : ℝ) (W1 W2 : Matrix (Fin d') (Fin d) ℝ)
    {H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ}
    (hIndep : iIndepFun (fun (v : Fin 2 × Fin n) ω ↦ hCol (H ω) v.1 v.2) P)
    (hMeas : ∀ c i, Measurable (fun ω ↦ hCol (H ω) c i))
    (hInt1 : ∀ c i r, Integrable (fun ω ↦ H ω r (c, i)) P)
    (hInt2 : ∀ c i r s, Integrable (fun ω ↦ H ω r (c, i) * H ω s (c, i)) P)
    (c : Fin 2) (i : Fin n) (r s : Fin d') :
    popCovMat P (fun ω ↦ hCol (meanFieldLayerFeature p q W1 W2 (H ω)) c i) r s =
      ∑ v : Fin 2 × Fin n, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        mfCoeff p q W1 W2 c i r v k₁ * mfCoeff p q W1 W2 c i s v k₂ *
          popCovMat P (fun ω ↦ hCol (H ω) v.1 v.2) k₁ k₂ := by
  let g : (Fin 2 × Fin n) → Fin d → (Fin d → ℝ) → ℝ :=
    fun v k z ↦ z k - popMeanVec P (fun ω' ↦ hCol (H ω') v.1 v.2) k
  let y := fun (v : Fin 2 × Fin n) k ω' ↦ g v k (hCol (H ω') v.1 v.2)
  have hm_g v k : Measurable (g v k) := (continuous_apply k).measurable.sub measurable_const
  have hy_int v k : Integrable (y v k) P := by
    dsimp [y, g]; simp only [hCol_apply]; exact (hInt1 v.1 v.2 k).sub (integrable_const _)
  have hy_mean v k : ∫ ω, y v k ω ∂P = 0 := by
    dsimp [y, g]; simp only [hCol_apply, popMeanVec_apply]
    rw [integral_sub (hInt1 v.1 v.2 k) (integrable_const _), integral_const, smul_eq_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, sub_self]
  have hy_prod_int v₁ v₂ k₁ k₂ : Integrable (fun ω ↦ y v₁ k₁ ω * y v₂ k₂ ω) P := by
    by_cases hv : v₁ = v₂
    · subst hv; dsimp [y, g]
      exact integrable_centered_mul P (by simpa [hCol_apply] using hInt1 v₁.1 v₁.2 k₁)
        (by simpa [hCol_apply] using hInt1 v₁.1 v₁.2 k₂)
        (by simpa [hCol_apply] using hInt2 v₁.1 v₁.2 k₁ k₂) _ _
    · exact ((hIndep.indepFun hv).comp (hm_g v₁ k₁) (hm_g v₂ k₂)).integrable_mul
        (hy_int v₁ k₁) (hy_int v₂ k₂)
  have hy_prod_zero {v₁ v₂ : Fin 2 × Fin n} (hne : v₁ ≠ v₂) (k₁ k₂ : Fin d) :
      ∫ ω, y v₁ k₁ ω * y v₂ k₂ ω ∂P = 0 := by
    have hmul := ((hIndep.indepFun hne).comp (hm_g v₁ k₁) (hm_g v₂ k₂)).integral_mul_eq_mul_integral
      ((hm_g v₁ k₁).comp (hMeas v₁.1 v₁.2)).aestronglyMeasurable
      ((hm_g v₂ k₂).comp (hMeas v₂.1 v₂.2)).aestronglyMeasurable
    change ∫ ω, y v₁ k₁ ω * y v₂ k₂ ω ∂P = (∫ ω, y v₁ k₁ ω ∂P) * (∫ ω, y v₂ k₂ ω ∂P) at hmul
    rw [hmul, hy_mean v₁ k₁, zero_mul]
  have hprod_eq (ω : Ω) : (hCol (meanFieldLayerFeature p q W1 W2 (H ω)) c i r -
        popMeanVec P (fun ω' ↦ hCol (meanFieldLayerFeature p q W1 W2 (H ω')) c i) r) *
      (hCol (meanFieldLayerFeature p q W1 W2 (H ω)) c i s -
        popMeanVec P (fun ω' ↦ hCol (meanFieldLayerFeature p q W1 W2 (H ω')) c i) s) =
      ∑ v₁, ∑ k₁, ∑ v₂, ∑ k₂, (mfCoeff p q W1 W2 c i r v₁ k₁ *
        mfCoeff p q W1 W2 c i s v₂ k₂) * (y v₁ k₁ ω * y v₂ k₂ ω) := by
    rw [meanField_centered_coeff_expand P p q W1 W2 hInt1 c i r ω,
      meanField_centered_coeff_expand P p q W1 W2 hInt1 c i s ω, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [y, g]; ring
  have hint_t v₁ k₁ v₂ k₂ := (hy_prod_int v₁ v₂ k₁ k₂).const_mul
    (mfCoeff p q W1 W2 c i r v₁ k₁ * mfCoeff p q W1 W2 c i s v₂ k₂)
  rw [popCovMat_apply]; simp_rw [hprod_eq]
  rw [integral_finsetSum _ fun v₁ _ ↦ integrable_finsetSum _ fun k₁ _ ↦
    integrable_finsetSum _ fun v₂ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_t v₁ k₁ v₂ k₂]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  rw [integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun v₂ _ ↦
    integrable_finsetSum _ fun k₂ _ ↦ hint_t v₁ k₁ v₂ k₂]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [integral_finsetSum _ fun v₂ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_t v₁ k₁ v₂ k₂,
    Finset.sum_eq_single v₁]
  · rw [integral_finsetSum _ fun k₂ _ ↦ hint_t v₁ k₁ v₁ k₂]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by rw [integral_const_mul, popCovMat_apply]
  · intro v₂ _ hv₂; rw [integral_finsetSum _ fun k₂ _ ↦ hint_t v₁ k₁ v₂ k₂]
    exact Finset.sum_eq_zero fun k₂ _ ↦ by
      rw [integral_const_mul, hy_prod_zero hv₂.symm k₁ k₂, mul_zero]
  · intro hv₁; exact absurd (Finset.mem_univ v₁) hv₁

/-- Exact Appendix G within-class covariance identity (`camera_ready.tex:2528-2536`) under nodewise
independence of `h_{c, i}`. -/
theorem meanFieldLayer_sigmaW_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d d' n : ℕ} (hn : 0 < n) {p q : ℝ} (hpq : p + q ≠ 0)
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ)
    {H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ}
    (hIndep : iIndepFun (fun (v : Fin 2 × Fin n) ω ↦ hCol (H ω) v.1 v.2) P)
    (hMeas : ∀ c i, Measurable (fun ω ↦ hCol (H ω) c i))
    (hInt1 : ∀ c i r, Integrable (fun ω ↦ H ω r (c, i)) P)
    (hInt2 : ∀ c i r s, Integrable (fun ω ↦ H ω r (c, i) * H ω s (c, i)) P) :
    popSigmaW P (fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω)) =
      W1 * popSigmaW P H * W1ᵀ +
        layerBeta2 n p q • (W1 * popSigmaW P H * W2ᵀ + W2 * popSigmaW P H * W1ᵀ) +
        layerBeta3 n p q • (W2 * popSigmaW P H * W2ᵀ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext r s
  let A (c : Fin 2) (i : Fin n) (v : Fin 2 × Fin n) (k₁ k₂ : Fin d) : ℝ :=
    mfCoeff p q W1 W2 c i r v k₁ * mfCoeff p q W1 W2 c i s v k₂
  let B (v : Fin 2 × Fin n) (k₁ k₂ : Fin d) : ℝ := popCovMat P (fun ω ↦ hCol (H ω) v.1 v.2) k₁ k₂
  let coef (k₁ k₂ : Fin d) : ℝ := W1 r k₁ * W1 s k₂ +
    layerBeta2 n p q * (W1 r k₁ * W2 s k₂ + W2 r k₁ * W1 s k₂) +
    layerBeta3 n p q * (W2 r k₁ * W2 s k₂)
  have hcoef (c₀ : Fin 2) (j₀ : Fin n) (k₁ k₂ : Fin d) :
      (∑ c : Fin 2, ∑ i : Fin n, A c i (c₀, j₀) k₁ k₂) = coef k₁ k₂ := by
    let α : Fin 2 → ℝ := fun c ↦ ((n : ℝ) * (p + q))⁻¹ * (if c₀ = c then p else q)
    have ht (c : Fin 2) (i : Fin n) : A c i (c₀, j₀) k₁ k₂ =
        (if (c₀, j₀) = (c, i) then W1 r k₁ * W1 s k₂ +
          α c₀ * (W1 r k₁ * W2 s k₂ + W2 r k₁ * W1 s k₂) else 0) +
          α c ^ 2 * (W2 r k₁ * W2 s k₂) := by
      dsimp only [A, mfCoeff, α]
      by_cases hci : (c₀, j₀) = (c, i)
      · rcases Prod.ext_iff.mp hci with ⟨rfl, rfl⟩; simp; ring
      · by_cases hc : c₀ = c
        · have hj : j₀ ≠ i := fun hij ↦ hci (Prod.ext hc hij)
          simp [hc, hj]; ring
        · simp [hci, hc]; ring
    simp_rw [ht, Finset.sum_add_distrib]
    have hsingle : (∑ c : Fin 2, ∑ i : Fin n,
        if (c₀, j₀) = (c, i) then
          W1 r k₁ * W1 s k₂ + α c₀ * (W1 r k₁ * W2 s k₂ + W2 r k₁ * W1 s k₂)
        else 0) = W1 r k₁ * W1 s k₂ + α c₀ * (W1 r k₁ * W2 s k₂ + W2 r k₁ * W1 s k₂) := by
      rw [Finset.sum_eq_single c₀
        (fun c _ hc ↦ Finset.sum_eq_zero fun i _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h).symm hc)
        (fun h ↦ absurd (Finset.mem_univ c₀) h)]
      rw [Finset.sum_eq_single j₀
        (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.snd h).symm hi)
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp
    have htail : (∑ c : Fin 2, ∑ i : Fin n, α c ^ 2 * (W2 r k₁ * W2 s k₂)) =
        (n : ℝ) * (α 0 ^ 2 + α 1 ^ 2) * (W2 r k₁ * W2 s k₂) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Fin.sum_univ_two]; ring
    rw [hsingle, htail]
    simp only [coef, layerBeta2_def, layerBeta3_def]
    dsimp only [α]; fin_cases c₀
    · simp; field_simp [hn0, hpq]
    · simp; field_simp [hn0, hpq]; ring
  have hlhs : popSigmaW P (fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω)) r s =
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, coef k₁ k₂ * popSigmaW P H k₁ k₂ := by
    rw [popSigmaW_def]; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      meanField_cov_eq P p q W1 W2 hIndep hMeas hInt1 hInt2]
    have hreord : (∑ c : Fin 2, ∑ i : Fin n, ∑ v, ∑ k₁, ∑ k₂, A c i v k₁ k₂ * B v k₁ k₂) =
        ∑ k₁, ∑ k₂, coef k₁ k₂ * ∑ v, B v k₁ k₂ := by
      calc (∑ c : Fin 2, ∑ i : Fin n, ∑ v, ∑ k₁, ∑ k₂, A c i v k₁ k₂ * B v k₁ k₂)
          = ∑ c : Fin 2, ∑ i : Fin n, ∑ k₁, ∑ k₂, ∑ v, A c i v k₁ k₂ * B v k₁ k₂ := by
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k₁, ∑ c : Fin 2, ∑ i : Fin n, ∑ k₂, ∑ v, A c i v k₁ k₂ * B v k₁ k₂ := by
              conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
        _ = ∑ k₁, ∑ k₂, ∑ c : Fin 2, ∑ i : Fin n, ∑ v, A c i v k₁ k₂ * B v k₁ k₂ := by
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
        _ = ∑ k₁, ∑ k₂, ∑ v, (∑ c : Fin 2, ∑ i : Fin n, A c i v k₁ k₂) * B v k₁ k₂ := by
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
              conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              simp_rw [← Finset.sum_mul]
        _ = ∑ k₁, ∑ k₂, coef k₁ k₂ * ∑ v, B v k₁ k₂ := by
              refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
              simp_rw [fun v : Fin 2 × Fin n ↦ hcoef v.1 v.2 k₁ k₂, ← Finset.mul_sum]
    rw [hreord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [← mul_left_comm]; congr 1
      rw [popSigmaW_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fintype.sum_prod_type]
      simp only [Matrix.sum_apply, B]
  have hterm (U V : Matrix (Fin d') (Fin d) ℝ) : (U * popSigmaW P H * Vᵀ) r s =
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, (U r k₁ * V s k₂) * popSigmaW P H k₁ k₂ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hterm, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [coef]; ring

/-- Sound Appendix G mean-field layer covariance evolution theorem (`camera_ready.tex:813-814,
2515-2524, 2553-2554`): both `popSigmaB` and `popSigmaW` satisfy Ruhe's two-sided eigenvalue
trace-ratio sandwiches when `H` has independent node columns and graph aggregation uses
`expSSBMNormAdj`. -/
theorem sound_meanFieldLayer_evolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d d' n : ℕ} (hn : 0 < n) {p q : ℝ} (hpq : 0 < p + q)
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ)
    {H : Ω → Matrix (Fin d) (Fin 2 × Fin n) ℝ}
    (hIndep : iIndepFun (fun (v : Fin 2 × Fin n) ω ↦ hCol (H ω) v.1 v.2) P)
    (hMeas : ∀ c i, Measurable (fun ω ↦ hCol (H ω) c i))
    (hInt1 : ∀ c i r, Integrable (fun ω ↦ H ω r (c, i)) P)
    (hInt2 : ∀ c i r s, Integrable (fun ω ↦ H ω r (c, i) * H ω s (c, i)) P) :
    let X := fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω)
    let hB_herm := popSigmaB_isHermitian P H
    let hW_herm := popSigmaW_isHermitian P H
    let hTB_herm := (layerTB_posSemidef p q W1 W2).isHermitian
    let hTW_herm := (layerTW_posSemidef hn hpq W1 W2).isHermitian
    ((∑ i : Fin (Fintype.card (Fin d)), hB_herm.eigenvaluesInc i * hTB_herm.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin d)), hB_herm.eigenvalues₀ i) ≤
      (popSigmaB P X).trace / (popSigmaB P H).trace ∧
    (popSigmaB P X).trace / (popSigmaB P H).trace ≤
      (∑ i : Fin (Fintype.card (Fin d)), hB_herm.eigenvalues₀ i * hTB_herm.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin d)), hB_herm.eigenvalues₀ i)) ∧
    ((∑ i : Fin (Fintype.card (Fin d)), hW_herm.eigenvaluesInc i * hTW_herm.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin d)), hW_herm.eigenvalues₀ i) ≤
      (popSigmaW P X).trace / (popSigmaW P H).trace ∧
    (popSigmaW P X).trace / (popSigmaW P H).trace ≤
      (∑ i : Fin (Fintype.card (Fin d)), hW_herm.eigenvalues₀ i * hTW_herm.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin d)), hW_herm.eigenvalues₀ i)) := by
  dsimp only
  have hcyc (A B : Matrix (Fin d') (Fin d) ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
      (A * S * Bᵀ).trace = (S * (Bᵀ * A)).trace := by
    rw [Matrix.mul_assoc A S Bᵀ, Matrix.trace_mul_comm A, Matrix.mul_assoc]
  have htrB : (popSigmaB P (fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω))).trace =
      (popSigmaB P H * layerTB p q W1 W2).trace := by
    rw [meanFieldLayer_sigmaB_eq P hn hpq.ne' W1 W2 hInt1, layerTB_def, hcyc]
  have htrW : (popSigmaW P (fun ω ↦ meanFieldLayerFeature p q W1 W2 (H ω))).trace =
      (popSigmaW P H * layerTW n p q W1 W2).trace := by
    rw [meanFieldLayer_sigmaW_eq P hn hpq.ne' W1 W2 hIndep hMeas hInt1 hInt2, layerTW_def]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.mul_smul,
      hcyc]
  rw [htrB, htrW]
  exact ⟨trace_mul_div_trace_sandwich (popSigmaB_posSemidef P H) (layerTB_posSemidef p q W1 W2),
    trace_mul_div_trace_sandwich (popSigmaW_posSemidef P H hInt1 hInt2)
      (layerTW_posSemidef hn hpq W1 W2)⟩

/-! ### 4a. Empirical Path-Graph Disproof (`thm:feat_transform_across_layers_F`) -/

private noncomputable def p9_10 : unitInterval := ⟨9 / 10, by norm_num⟩
private noncomputable def q1_100 : unitInterval := ⟨1 / 100, by norm_num⟩

private lemma exactRecovery_nineTenths_oneHundredth :
    let a : ℝ := 4 * (9 / 10 : ℝ) / Real.log 4
    let b : ℝ := 4 * (1 / 100 : ℝ) / Real.log 4
    ExactRecoveryRegime 2 a b ∧
      (p9_10 : ℝ) = a * Real.log 4 / 4 ∧ (q1_100 : ℝ) = b * Real.log 4 / 4 := by
  intro a b
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := by linarith
  have ha_gt : (161 / 100 : ℝ) ^ 2 < a := by
    rw [show a = 9 / (5 * Real.log 2) by dsimp [a]; rw [hlog4]; ring, lt_div_iff₀ (by positivity)]
    nlinarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 694 / 1000)]
  have hb_lt : b < (17 / 100 : ℝ) ^ 2 := by
    rw [show b = 1 / (50 * Real.log 2) by dsimp [b]; rw [hlog4]; ring, div_lt_iff₀ (by positivity)]
    nlinarith [lt_trans (by norm_num : (693 / 1000 : ℝ) < 0.6931471803) Real.log_two_gt_d9]
  refine ⟨?_, by dsimp [a]; norm_num [p9_10], by dsimp [b]; norm_num [q1_100]⟩
  rw [exactRecoveryRegime_def]; refine ⟨by dsimp [a]; positivity, by dsimp [b]; positivity, ?_⟩
  have hsq2 : Real.sqrt ((2 : ℕ) : ℝ) < 144 / 100 := by
    simpa using (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact lt_of_lt_of_le (lt_trans hsq2 (by
    calc (144 / 100 : ℝ) = 161 / 100 - 17 / 100 := by norm_num
      _ < Real.sqrt a - Real.sqrt b :=
        sub_lt_sub (Real.lt_sqrt_of_sq_lt ha_gt) ((Real.sqrt_lt' (by norm_num)).mpr hb_lt)))
    (le_abs_self _)

private lemma sigmaW_trace_d1_eq (H : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) :
    (sigmaW H).trace =
      (8 : ℝ)⁻¹ * ((H 0 (0, 0) - H 0 (0, 1)) ^ 2 + (H 0 (1, 0) - H 0 (1, 1)) ^ 2) := by
  rw [sigmaW_def]; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.smul_apply,
    Matrix.add_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, Pi.sub_apply, hCol_apply,
    classMean_apply, smul_eq_mul]; norm_num; ring

private lemma sigmaB_trace_d1_eq (H : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) :
    (sigmaB H).trace =
      (16 : ℝ)⁻¹ * ((H 0 (0, 0) + H 0 (0, 1)) - (H 0 (1, 0) + H 0 (1, 1))) ^ 2 := by
  rw [sigmaB_def]; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.smul_apply,
    Matrix.add_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, Pi.sub_apply, globalMean_apply,
    classMean_apply, smul_eq_mul]; norm_num; ring

private def path4Idx (v : Fin 2 × Fin 2) : ℕ := 2 * v.1.1 + v.2.1

private def pathGraph4 : SimpleGraph (Fin 2 × Fin 2) where
  Adj u v := path4Idx u + 1 = path4Idx v ∨ path4Idx v + 1 = path4Idx u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private lemma pathGraph4_connected : pathGraph4.Connected := by
  have h01 : pathGraph4.Adj (0, 0) (0, 1) := Or.inl rfl
  have h12 : pathGraph4.Adj (0, 1) (1, 0) := Or.inl rfl
  have h23 : pathGraph4.Adj (1, 0) (1, 1) := Or.inl rfl
  have hr (v : Fin 2 × Fin 2) : pathGraph4.Reachable (0, 0) v := by
    rcases v with ⟨c, i⟩; fin_cases c <;> fin_cases i
    exacts [Reachable.refl _, h01.reachable, h01.reachable.trans h12.reachable,
      (h01.reachable.trans h12.reachable).trans h23.reachable]
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

private lemma pathGraph4_deg_pos [DecidableRel pathGraph4.Adj] (v : Fin 2 × Fin 2) :
    0 < pathGraph4.degree v := by
  rw [SimpleGraph.degree_pos_iff_exists_adj]; rcases v with ⟨c, i⟩; fin_cases c <;> fin_cases i
  exacts [⟨(0, 1), Or.inl rfl⟩, ⟨(0, 0), Or.inr rfl⟩, ⟨(1, 1), Or.inl rfl⟩, ⟨(1, 0), Or.inr rfl⟩]

private lemma pathGraph4_mul_col {d : ℕ} [DecidableRel pathGraph4.Adj]
    (H : Matrix (Fin d) (Fin 2 × Fin 2) ℝ) (r : Fin d) :
    (H * graphNormAdj pathGraph4) r (0, 0) = H r (0, 1) ∧
      (H * graphNormAdj pathGraph4) r (0, 1) = (H r (0, 0) + H r (1, 0)) / 2 ∧
      (H * graphNormAdj pathGraph4) r (1, 0) = (H r (0, 1) + H r (1, 1)) / 2 ∧
      (H * graphNormAdj pathGraph4) r (1, 1) = H r (1, 0) := by
  have hite u v : (if pathGraph4.Adj u v then (1 : ℝ) else 0) =
      if path4Idx u + 1 = path4Idx v ∨ path4Idx v + 1 = path4Idx u then 1 else 0 := by
    by_cases h : pathGraph4.Adj u v <;> simp [show pathGraph4.Adj u v ↔
      path4Idx u + 1 = path4Idx v ∨ path4Idx v + 1 = path4Idx u from Iff.rfl]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, graphNormAdj_apply,
    colDeg_def, SimpleGraph.adjMatrix_apply, hite, path4Idx]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

private lemma ruhe_bounds_d1 {A B : Matrix (Fin 1) (Fin 1) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hA0 : A 0 0 ≠ 0) :
    (∑ i : Fin (Fintype.card (Fin 1)), hA.eigenvaluesInc i * hB.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin 1)), hA.eigenvalues₀ i) = B 0 0 ∧
      (∑ i : Fin (Fintype.card (Fin 1)), hA.eigenvalues₀ i * hB.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin 1)), hA.eigenvalues₀ i) = B 0 0 := by
  let z : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
  obtain ⟨hA0', hAi0'⟩ := fin_one_eigenvalues_eq A hA z
  obtain ⟨hB0', _⟩ := fin_one_eigenvalues_eq B hB z
  have hs (f : Fin (Fintype.card (Fin 1)) → ℝ) : (∑ i, f i) = f z :=
    Fintype.sum_eq_single z fun i hi ↦
      absurd (Fin.ext (by have h := i.isLt; simp [z] at h ⊢; omega)) hi
  rw [hs, hs, hs, hA0', hAi0', hB0']; exact ⟨by field_simp [hA0], by field_simp [hA0]⟩

private lemma ruhe_lower_d2_diag {a₀ a₁ b : ℝ} (ha : a₁ ≤ a₀) (ha0 : a₀ + a₁ ≠ 0)
    (hA : (Matrix.diagonal ![a₀, a₁]).IsHermitian)
    (hB : (Matrix.diagonal ![b, b]).IsHermitian) :
    (∑ i : Fin (Fintype.card (Fin 2)), hA.eigenvaluesInc i * hB.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin 2)), hA.eigenvalues₀ i) = b := by
  obtain ⟨hA0, hA1, hAi0, hAi1⟩ := fin_two_diag_anti_eigenvalues ha hA
  obtain ⟨hB0, hB1, _, _⟩ := fin_two_diag_anti_eigenvalues (le_refl b) hB
  have hsum (f : Fin (Fintype.card (Fin 2)) → ℝ) : (∑ i, f i) = f 0 + f 1 := by
    have h0 : finCongr (Fintype.card_fin 2).symm 0 = 0 := Fin.ext (by simp)
    have h1 : finCongr (Fintype.card_fin 2).symm 1 = 1 := Fin.ext (by simp)
    calc (∑ i, f i)
        = ∑ j : Fin 2, f (finCongr (Fintype.card_fin 2).symm j) :=
          Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) f
            (fun j ↦ f (finCongr (Fintype.card_fin 2).symm j)) fun j ↦ by simp
      _ = f 0 + f 1 := by rw [Fin.sum_univ_two, h0, h1]
  rw [hsum, hsum, hA0, hA1, hAi0, hAi1, hB0, hB1]
  rw [show a₁ * b + a₀ * b = (a₀ + a₁) * b by ring, mul_div_cancel_left₀ _ ha0]

private lemma herm_eigenvalues_congr {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvaluesInc = hB.eigenvaluesInc ∧ hA.eigenvalues₀ = hB.eigenvalues₀ := by
  have hi := Matrix.IsHermitian.eigenvaluesInc_congr h hA hB
  exact ⟨hi, funext fun i ↦ by
    rw [← hA.eigenvaluesInc_rev_eq_eigenvalues₀ i, ← hB.eigenvaluesInc_rev_eq_eigenvalues₀ i, hi]⟩

private noncomputable def featH3 : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun r (c, i) ↦
    if r = 0 then (if c = 0 then (if i = 0 then 1 else 2) else (if i = 0 then -1 else -2))
    else (if i = 0 then 1 / 2 else -(1 / 2))

private lemma featH3_covariances [DecidableRel pathGraph4.Adj] :
    let X := gnnPreActF (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 featH3 (graphNormAdj pathGraph4)
    sigmaB featH3 = Matrix.diagonal ![9 / 4, 0] ∧ sigmaW featH3 = Matrix.diagonal ![1 / 4, 1 / 4] ∧
      (sigmaB featH3).trace = 9 / 4 ∧ (sigmaW featH3).trace = 1 / 2 ∧
      (sigmaB X).trace = 81 / 16 ∧ (sigmaW X).trace = 5 / 8 := by
  dsimp only; set X := gnnPreActF (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 featH3 (graphNormAdj pathGraph4)
  have hX r c i : X r (c, i) = featH3 r (c, i) + (featH3 * graphNormAdj pathGraph4) r (c, i) := by
    simp [X, gnnPreActF_def]
  have hr0 := pathGraph4_mul_col featH3 0; have hr1 := pathGraph4_mul_col featH3 1
  have hSB : sigmaB featH3 = Matrix.diagonal ![9 / 4, 0] := by
    rw [sigmaB_def]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [Fin.sum_univ_two, Matrix.vecMulVec_apply, globalMean_apply, classMean_apply, featH3]
    norm_num
  have hSW : sigmaW featH3 = Matrix.diagonal ![1 / 4, 1 / 4] := by
    rw [sigmaW_def]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [Fin.sum_univ_two, Matrix.vecMulVec_apply, classMean_apply, hCol_apply, featH3] <;>
      norm_num
  refine ⟨hSB, hSW, by rw [hSB]; simp [Matrix.trace, Fin.sum_univ_two],
    by rw [hSW]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num, ?_, ?_⟩ <;>
  · first | rw [sigmaB_def] | rw [sigmaW_def]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply, globalMean_apply, hCol_apply,
      classMean_apply, hX, smul_eq_mul, hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2, hr1.1, hr1.2.1,
      hr1.2.2.1, hr1.2.2.2]
    simp only [featH3, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
    norm_num

private lemma pathGraph4_d1_ruhe {p q : ℝ} (hpq : 0 < p + q) (w1 w2 a b c d : ℝ)
    (hB0 : a + b - (c + d) ≠ 0) (hW0 : a - b ≠ 0 ∨ c - d ≠ 0) :
    let W1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ w1
    let W2 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ w2
    let H := mkRow4 a b c d
    let X : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := by
      classical exact gnnPreActF W1 W2 H (graphNormAdj pathGraph4)
    let hB := (sigmaB_posSemidef H).isHermitian; let hW := (sigmaW_posSemidef H).isHermitian
    let hTB := (layerTB_posSemidef p q W1 W2).isHermitian
    let hTW := (layerTW_posSemidef (n := 2) (by decide) hpq W1 W2).isHermitian
    sigmaB H ≠ 0 ∧ sigmaW H ≠ 0 ∧
      (∑ i, hB.eigenvaluesInc i * hTB.eigenvalues₀ i) / (∑ i, hB.eigenvalues₀ i) =
        (w1 + layerBeta1 p q * w2) ^ 2 ∧
      (∑ i, hB.eigenvalues₀ i * hTB.eigenvalues₀ i) / (∑ i, hB.eigenvalues₀ i) =
        (w1 + layerBeta1 p q * w2) ^ 2 ∧
      (∑ i, hW.eigenvaluesInc i * hTW.eigenvalues₀ i) / (∑ i, hW.eigenvalues₀ i) =
        w1 ^ 2 + 2 * layerBeta2 2 p q * w1 * w2 + layerBeta3 2 p q * w2 ^ 2 ∧
      (∑ i, hW.eigenvalues₀ i * hTW.eigenvalues₀ i) / (∑ i, hW.eigenvalues₀ i) =
        w1 ^ 2 + 2 * layerBeta2 2 p q * w1 * w2 + layerBeta3 2 p q * w2 ^ 2 ∧
      (sigmaB X).trace / (sigmaB H).trace =
        ((w1 * (a + b) + w2 * (b + (a + c) / 2)) -
          (w1 * (c + d) + w2 * (c + (b + d) / 2))) ^ 2 / (a + b - (c + d)) ^ 2 ∧
      (sigmaW X).trace / (sigmaW H).trace =
        ((w1 * (a - b) + w2 * (b - (a + c) / 2)) ^ 2 +
          (w1 * (c - d) + w2 * ((b + d) / 2 - c)) ^ 2) / ((a - b) ^ 2 + (c - d) ^ 2) := by
  classical
  dsimp only
  set W1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ w1
  set W2 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ w2
  set H := mkRow4 a b c d
  have hX c' i : gnnPreActF W1 W2 H (graphNormAdj pathGraph4) 0 (c', i) =
      w1 * H 0 (c', i) + w2 * (H * graphNormAdj pathGraph4) 0 (c', i) := by
    simp [gnnPreActF_def, Matrix.mul_apply, W1, W2, mul_assoc, ← Finset.mul_sum]
  have hr := pathGraph4_mul_col H 0
  have htB : (sigmaB H).trace = (16 : ℝ)⁻¹ * (a + b - (c + d)) ^ 2 := by
    rw [sigmaB_trace_d1_eq]; simp [H]
  have htW : (sigmaW H).trace = (8 : ℝ)⁻¹ * ((a - b) ^ 2 + (c - d) ^ 2) := by
    rw [sigmaW_trace_d1_eq]; simp [H]
  have htBX : (sigmaB (gnnPreActF W1 W2 H (graphNormAdj pathGraph4))).trace =
      (16 : ℝ)⁻¹ * ((w1 * (a + b) + w2 * (b + (a + c) / 2)) -
        (w1 * (c + d) + w2 * (c + (b + d) / 2))) ^ 2 := by
    rw [sigmaB_trace_d1_eq, hX, hX, hX, hX, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]; simp [H]; ring
  have htWX : (sigmaW (gnnPreActF W1 W2 H (graphNormAdj pathGraph4))).trace =
      (8 : ℝ)⁻¹ * ((w1 * (a - b) + w2 * (b - (a + c) / 2)) ^ 2 +
        (w1 * (c - d) + w2 * ((b + d) / 2 - c)) ^ 2) := by
    rw [sigmaW_trace_d1_eq, hX, hX, hX, hX, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]; simp [H]; ring
  have hB_pos : (sigmaB H).trace ≠ 0 := by rw [htB]; positivity
  have hW_pos : (sigmaW H).trace ≠ 0 := by rw [htW]; rcases hW0 with h | h <;> positivity
  have hrb := ruhe_bounds_d1 (sigmaB_posSemidef H).isHermitian
    (layerTB_posSemidef p q W1 W2).isHermitian (by simpa [Matrix.trace] using hB_pos)
  have hrw := ruhe_bounds_d1 (sigmaW_posSemidef H).isHermitian
    (layerTW_posSemidef (n := 2) (by decide) hpq W1 W2).isHermitian
    (by simpa [Matrix.trace] using hW_pos)
  have hTB0 : layerTB p q W1 W2 0 0 = (w1 + layerBeta1 p q * w2) ^ 2 := by
    rw [layerTB_def]; simp [W1, W2, Matrix.mul_apply, Function.swap]; ring
  have hTW0 : layerTW 2 p q W1 W2 0 0 =
      w1 ^ 2 + 2 * layerBeta2 2 p q * w1 * w2 + layerBeta3 2 p q * w2 ^ 2 := by
    rw [layerTW_def]; simp [W1, W2, Matrix.mul_apply, Function.swap]; ring
  refine ⟨fun h ↦ hB_pos (by rw [h, Matrix.trace_zero]),
    fun h ↦ hW_pos (by rw [h, Matrix.trace_zero]),
    hrb.1.trans hTB0, hrb.2.trans hTB0, hrw.1.trans hTW0, hrw.2.trans hTW0,
    by rw [htBX, htB]; field_simp [hB0], ?_⟩
  rw [htWX, htW]
  have hs : (a - b) ^ 2 + (c - d) ^ 2 ≠ 0 := by rcases hW0 with h | h <;> positivity
  field_simp [hs]

private lemma pathGraph4_d2_case3 {p q : ℝ} (hpq : 0 < p + q)
    (h1B : (9 / 4 : ℝ) < (1 + layerBeta1 p q) ^ 2)
    (h1W : (5 / 4 : ℝ) < 1 + 2 * layerBeta2 2 p q + layerBeta3 2 p q) :
    let W1 : Matrix (Fin 2) (Fin 2) ℝ := 1; let W2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := by
      classical exact gnnPreActF W1 W2 featH3 (graphNormAdj pathGraph4)
    sigmaB featH3 ≠ 0 ∧ sigmaW featH3 ≠ 0 ∧
    (sigmaB X).trace / (sigmaB featH3).trace <
      (∑ i, (sigmaB_posSemidef featH3).isHermitian.eigenvaluesInc i *
        (layerTB_posSemidef p q W1 W2).isHermitian.eigenvalues₀ i) /
        (∑ i, (sigmaB_posSemidef featH3).isHermitian.eigenvalues₀ i) ∧
    (sigmaW X).trace / (sigmaW featH3).trace <
      (∑ i, (sigmaW_posSemidef featH3).isHermitian.eigenvaluesInc i *
        (layerTW_posSemidef (n := 2) (by decide) hpq W1 W2).isHermitian.eigenvalues₀ i) /
        (∑ i, (sigmaW_posSemidef featH3).isHermitian.eigenvalues₀ i) := by
  classical
  dsimp only
  obtain ⟨hSB, hSW, htrBH, htrWH, htrBX, htrWX⟩ := featH3_covariances
  refine ⟨fun h ↦ by rw [h, Matrix.trace_zero] at htrBH; norm_num at htrBH,
    fun h ↦ by rw [h, Matrix.trace_zero] at htrWH; norm_num at htrWH, ?_, ?_⟩
  · have hTB : layerTB p q (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 =
        Matrix.diagonal ![(1 + layerBeta1 p q) ^ 2, (1 + layerBeta1 p q) ^ 2] := by
      rw [layerTB_def]; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have c1 := herm_eigenvalues_congr hSB (sigmaB_posSemidef featH3).isHermitian
      (hSB ▸ (sigmaB_posSemidef featH3).isHermitian)
    have c2 := herm_eigenvalues_congr hTB
      (layerTB_posSemidef p q (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).isHermitian
      (hTB ▸ (layerTB_posSemidef p q (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).isHermitian)
    rw [c1.1, c1.2, c2.2, ruhe_lower_d2_diag (by norm_num) (by norm_num) _ _, htrBH, htrBX]
    linarith
  · have hTW : layerTW 2 p q (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 =
        Matrix.diagonal ![1 + 2 * layerBeta2 2 p q + layerBeta3 2 p q,
          1 + 2 * layerBeta2 2 p q + layerBeta3 2 p q] := by
      rw [layerTW_def]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    have c1 := herm_eigenvalues_congr hSW (sigmaW_posSemidef featH3).isHermitian
      (hSW ▸ (sigmaW_posSemidef featH3).isHermitian)
    have c2 := herm_eigenvalues_congr hTW
      (layerTW_posSemidef (n := 2) (by decide) hpq (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).isHermitian
      (hTW ▸ (layerTW_posSemidef (n := 2) (by decide) hpq
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).isHermitian)
    rw [c1.1, c1.2, c2.2, ruhe_lower_d2_diag (by norm_num) (by norm_num) _ _, htrWH, htrWX]
    linarith

/-- Standard-Lean-axioms disproof of `thm:feat_transform_across_layers_F` on a connected
4-node simple graph (`pathGraph4`) of positive degrees (`p = 9/10, q = 1/10`), refuting both
lower bounds (`d = 1` and `d = 2`) and both upper bounds (`d = 1`). -/
theorem thm_feat_transform_empirical_path_disproof :
    let p : ℝ := 9 / 10
    let q : ℝ := 1 / 10
    have hpq : 0 < p + q := by norm_num
    ∃ G : SimpleGraph (Fin 2 × Fin 2), G.Connected ∧
      (by classical exact ∀ v, 0 < G.degree v) ∧
      (∃ (W1 W2 : Matrix (Fin 1) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ),
        let X : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := by
          classical exact gnnPreActF W1 W2 H (graphNormAdj G)
        let hB := (sigmaB_posSemidef H).isHermitian; let hW := (sigmaW_posSemidef H).isHermitian
        let hTB := (layerTB_posSemidef p q W1 W2).isHermitian
        let hTW := (layerTW_posSemidef (n := 2) (by decide) hpq W1 W2).isHermitian
        sigmaB H ≠ 0 ∧ sigmaW H ≠ 0 ∧
        (sigmaB X).trace / (sigmaB H).trace <
          (∑ i : Fin (Fintype.card (Fin 1)), hB.eigenvaluesInc i * hTB.eigenvalues₀ i) /
            (∑ i : Fin (Fintype.card (Fin 1)), hB.eigenvalues₀ i) ∧
        (sigmaW X).trace / (sigmaW H).trace <
          (∑ i : Fin (Fintype.card (Fin 1)), hW.eigenvaluesInc i * hTW.eigenvalues₀ i) /
            (∑ i : Fin (Fintype.card (Fin 1)), hW.eigenvalues₀ i)) ∧
      (∃ (W1 W2 : Matrix (Fin 1) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ),
        let X : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := by
          classical exact gnnPreActF W1 W2 H (graphNormAdj G)
        let hB := (sigmaB_posSemidef H).isHermitian; let hW := (sigmaW_posSemidef H).isHermitian
        let hTB := (layerTB_posSemidef p q W1 W2).isHermitian
        let hTW := (layerTW_posSemidef (n := 2) (by decide) hpq W1 W2).isHermitian
        sigmaB H ≠ 0 ∧ sigmaW H ≠ 0 ∧
        (∑ i : Fin (Fintype.card (Fin 1)), hB.eigenvalues₀ i * hTB.eigenvalues₀ i) /
            (∑ i : Fin (Fintype.card (Fin 1)), hB.eigenvalues₀ i) <
          (sigmaB X).trace / (sigmaB H).trace ∧
        (∑ i : Fin (Fintype.card (Fin 1)), hW.eigenvalues₀ i * hTW.eigenvalues₀ i) /
            (∑ i : Fin (Fintype.card (Fin 1)), hW.eigenvalues₀ i) <
          (sigmaW X).trace / (sigmaW H).trace) ∧
      (∃ (W1 W2 : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ),
        let X : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := by
          classical exact gnnPreActF W1 W2 H (graphNormAdj G)
        let hB := (sigmaB_posSemidef H).isHermitian; let hW := (sigmaW_posSemidef H).isHermitian
        let hTB := (layerTB_posSemidef p q W1 W2).isHermitian
        let hTW := (layerTW_posSemidef (n := 2) (by decide) hpq W1 W2).isHermitian
        sigmaB H ≠ 0 ∧ sigmaW H ≠ 0 ∧
        (sigmaB X).trace / (sigmaB H).trace <
          (∑ i : Fin (Fintype.card (Fin 2)), hB.eigenvaluesInc i * hTB.eigenvalues₀ i) /
            (∑ i : Fin (Fintype.card (Fin 2)), hB.eigenvalues₀ i) ∧
        (sigmaW X).trace / (sigmaW H).trace <
          (∑ i : Fin (Fintype.card (Fin 2)), hW.eigenvaluesInc i * hTW.eigenvalues₀ i) /
            (∑ i : Fin (Fintype.card (Fin 2)), hW.eigenvalues₀ i)) := by
  classical
  obtain ⟨h1B, h1W, h1Bl, _, h1Wl, _, h1Br, h1Wr⟩ := pathGraph4_d1_ruhe (p := 9 / 10)
    (q := 1 / 10) (by norm_num) 1 1 2 0 0 (-2) (by norm_num) (Or.inl (by norm_num))
  obtain ⟨h2B, h2W, _, h2Bu, _, h2Wu, h2Br, h2Wr⟩ := pathGraph4_d1_ruhe (p := 9 / 10)
    (q := 1 / 10) (by norm_num) 1 (-1) 3 1 (-1) (-3) (by norm_num) (Or.inl (by norm_num))
  refine ⟨pathGraph4, pathGraph4_connected, pathGraph4_deg_pos,
    ⟨Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, mkRow4 2 0 0 (-2), h1B, h1W,
      by rw [h1Bl, h1Br, layerBeta1_def]; norm_num,
      by rw [h1Wl, h1Wr, layerBeta2_def, layerBeta3_def]; norm_num⟩,
    ⟨Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ -1, mkRow4 3 1 (-1) (-3), h2B, h2W,
      by rw [h2Bu, h2Br, layerBeta1_def]; norm_num,
      by rw [h2Wu, h2Wr, layerBeta2_def, layerBeta3_def]; norm_num⟩,
    ⟨1, 1, featH3, pathGraph4_d2_case3 (by norm_num) (by rw [layerBeta1_def]; norm_num)
      (by rw [layerBeta2_def, layerBeta3_def]; norm_num)⟩⟩

/-- Exact-recovery empirical disproof of `thm:feat_transform_across_layers_F` on `pathGraph4`
at `p = 9/10, q = 1/100` (`ExactRecoveryRegime 2 a b`). -/
theorem thm_feat_transform_empirical_path_exact_recovery_disproof :
    ∃ (p q : unitInterval) (a b : ℝ) (hpq : 0 < (p : ℝ) + (q : ℝ))
        (G : SimpleGraph (Fin 2 × Fin 2)),
      ExactRecoveryRegime 2 a b ∧
      (p : ℝ) = a * Real.log 4 / 4 ∧
      (q : ℝ) = b * Real.log 4 / 4 ∧
      G.Connected ∧
      (by classical exact ∀ v, 0 < G.degree v) ∧
      (∃ (W1 W2 : Matrix (Fin 1) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ),
        let X : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := by
          classical exact gnnPreActF W1 W2 H (graphNormAdj G)
        let hB := (sigmaB_posSemidef H).isHermitian; let hW := (sigmaW_posSemidef H).isHermitian
        let hTB := (layerTB_posSemidef (p : ℝ) (q : ℝ) W1 W2).isHermitian
        let hTW := (layerTW_posSemidef (n := 2) (by decide) hpq W1 W2).isHermitian
        sigmaB H ≠ 0 ∧ sigmaW H ≠ 0 ∧
        (sigmaB X).trace / (sigmaB H).trace <
          (∑ i : Fin (Fintype.card (Fin 1)), hB.eigenvaluesInc i * hTB.eigenvalues₀ i) /
            (∑ i : Fin (Fintype.card (Fin 1)), hB.eigenvalues₀ i) ∧
        (sigmaW X).trace / (sigmaW H).trace <
          (∑ i : Fin (Fintype.card (Fin 1)), hW.eigenvaluesInc i * hTW.eigenvalues₀ i) /
            (∑ i : Fin (Fintype.card (Fin 1)), hW.eigenvalues₀ i)) := by
  classical
  rcases exactRecovery_nineTenths_oneHundredth with ⟨hreg, hpa, hqb⟩
  obtain ⟨h1B, h1W, h1Bl, _, h1Wl, _, h1Br, h1Wr⟩ :=
    pathGraph4_d1_ruhe (p := (p9_10 : ℝ)) (q := (q1_100 : ℝ)) (by norm_num [p9_10, q1_100])
      1 1 2 0 0 (-2) (by norm_num) (Or.inl (by norm_num))
  refine ⟨p9_10, q1_100, _, _, by norm_num [p9_10, q1_100], pathGraph4, hreg, hpa, hqb,
    pathGraph4_connected, pathGraph4_deg_pos,
    Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, mkRow4 2 0 0 (-2), h1B, h1W,
    by rw [h1Bl, h1Br, layerBeta1_def]; norm_num [p9_10, q1_100],
    by rw [h1Wl, h1Wr, layerBeta2_def, layerBeta3_def]; norm_num [p9_10, q1_100]⟩

end Papers.arxiv_2307_01951

