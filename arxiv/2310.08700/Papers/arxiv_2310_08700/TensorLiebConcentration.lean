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

public import PaperLib.Analysis.Matrix.EpsteinConcavity
public import PaperLib.Analysis.Matrix.LiebConcavity
public import Papers.arxiv_2310_08700.TensorCourantFischer

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar

/-!
# Lieb–Seiringer Joint Concavity and Multi-Tensor Laplace Transform Tail Bounds

This module formalizes Section 4.3 (`\label{thm:Lieb-Seiringer Joint Concavity for Tensors}`,
Equations (36)–(37)), Lemma 2 (`\label{lma:expectation trace exp bound}`, Equations (49)–(50)),
and Theorem 3 (`\label{thm:minmax Laplace TF}`, Equations (53)–(54)) of Shih-Yu Chang,
*Algebraic Connectivity Characterization of Ensemble Random Hypergraphs*
(`TenConHypergraph_v2.tex`, `arXiv:2310.08700`).

## Main declarations

- **Lieb–Seiringer joint concavity (`\label{thm:Lieb-Seiringer Joint Concavity for Tensors}`,
  Equations (36)–(37))**:
  `concaveOn_re_trace_exp_add_conjTranspose_cfc_log`, `liebSeiringer_jointConcavity`,
  `integral_trace_exp_add_conjTranspose_le`.
- **Subadditivity of projected tensor CGF and Laplace transform bound
  (`\label{lma:expectation trace exp bound}`, `\label{thm:minmax Laplace TF}`,
  Equations (49)–(54))**:
  `integral_trace_exp_sum_conjTranspose_le`, `prob_kthEigenvalue_sum_ge_le`.

## Source correspondence

All references are to `TenConHypergraph_v2.tex`:
- Theorem 2 (`\label{thm:Lieb-Seiringer Joint Concavity for Tensors}`, Equations (36)–(37)):
  `concaveOn_re_trace_exp_add_conjTranspose_cfc_log`, `liebSeiringer_jointConcavity`,
  `integral_trace_exp_add_conjTranspose_le`.
- Lemma 2 (`\label{lma:expectation trace exp bound}`, Equations (49)–(50)):
  `integral_trace_exp_sum_conjTranspose_le`.
- Theorem 3 (`\label{thm:minmax Laplace TF}`, Equations (51)–(52)):
  `prob_kthEigenvalue_sum_ge_le`.

See `README.md#formalization-notes` for formalization notes on Equation (52).
-/

public section

noncomputable section

open Filter MeasureTheory Module NormedSpace ProbabilityTheory Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2310_08700

/-! ### 1. Lieb–Seiringer Joint Concavity for Tensors (Theorem 2) -/

section LiebSeiringer

open scoped Matrix.Norms.L2Operator

variable {d r 𝕜 : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] [RCLike 𝕜]

private lemma exp_fromBlocks (A : Matrix d d 𝕜) (B : Matrix r r 𝕜) :
    NormedSpace.exp (Matrix.fromBlocks A (0 : Matrix d r 𝕜) 0 B) =
      Matrix.fromBlocks (NormedSpace.exp A) 0 0 (NormedSpace.exp B) := by
  let _ : NormedAlgebra ℝ (Matrix (d ⊕ r) (d ⊕ r) 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix r r 𝕜) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (d ⊕ r) (d ⊕ r) 𝕜) :=
    .restrictScalars ℚ ℝ (Matrix (d ⊕ r) (d ⊕ r) 𝕜)
  let +nondep : NormedAlgebra ℚ (Matrix d d 𝕜) := .restrictScalars ℚ ℝ (Matrix d d 𝕜)
  let +nondep : NormedAlgebra ℚ (Matrix r r 𝕜) := .restrictScalars ℚ ℝ (Matrix r r 𝕜)
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), NormedSpace.exp_eq_tsum (𝕂 := ℝ),
    NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hpow (k : ℕ) : (Matrix.fromBlocks A (0 : Matrix d r 𝕜) 0 B) ^ k =
      Matrix.fromBlocks (A ^ k) 0 0 (B ^ k) := by
    induction k with
    | zero => simp [Matrix.fromBlocks_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, Matrix.fromBlocks_multiply]; simp
  have hterm (k : ℕ) :
      (Nat.factorial k : ℝ)⁻¹ • (Matrix.fromBlocks A (0 : Matrix d r 𝕜) 0 B) ^ k =
        Matrix.fromBlocks ((Nat.factorial k : ℝ)⁻¹ • A ^ k) 0 0
          ((Nat.factorial k : ℝ)⁻¹ • B ^ k) := by
    rw [hpow k, Matrix.fromBlocks_smul, smul_zero, smul_zero]
  simp_rw [hterm]
  have hs : Summable fun k : ℕ ↦ Matrix.fromBlocks ((Nat.factorial k : ℝ)⁻¹ • A ^ k) 0 0
      ((Nat.factorial k : ℝ)⁻¹ • B ^ k) := by
    have hs_entry (i j : d ⊕ r) : Summable fun k : ℕ ↦
        (Matrix.fromBlocks ((Nat.factorial k : ℝ)⁻¹ • A ^ k) 0 0
          ((Nat.factorial k : ℝ)⁻¹ • B ^ k)) i j := by
      rcases i with i | i <;> rcases j with j | j
      · simp only [Matrix.fromBlocks_apply₁₁]
        let Ld : Matrix d d 𝕜 →L[ℝ] 𝕜 :=
          { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            cont := continuous_apply_apply i j }
        have hLd := (Ld.hasSum (NormedSpace.expSeries_summable (𝕂 := ℝ) A).hasSum).summable
        have hLd_apply (M : Matrix d d 𝕜) : Ld M = M i j := rfl
        simpa only [NormedSpace.expSeries_apply_eq, hLd_apply] using hLd
      · simp [summable_zero]
      · simp [summable_zero]
      · simp only [Matrix.fromBlocks_apply₂₂]
        let Lr : Matrix r r 𝕜 →L[ℝ] 𝕜 :=
          { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            cont := continuous_apply_apply i j }
        have hLr := (Lr.hasSum (NormedSpace.expSeries_summable (𝕂 := ℝ) B).hasSum).summable
        have hLr_apply (M : Matrix r r 𝕜) : Lr M = M i j := rfl
        simpa only [NormedSpace.expSeries_apply_eq, hLr_apply] using hLr
    exact Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hs_entry i j
  ext i j
  let L : Matrix (d ⊕ r) (d ⊕ r) 𝕜 →L[ℝ] 𝕜 :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply_apply i j }
  have hL_apply (M : Matrix (d ⊕ r) (d ⊕ r) 𝕜) : L M = M i j := rfl
  change L (∑' k : ℕ, Matrix.fromBlocks ((Nat.factorial k : ℝ)⁻¹ • A ^ k) 0 0
      ((Nat.factorial k : ℝ)⁻¹ • B ^ k)) = _
  rw [L.map_tsum hs]
  simp_rw [hL_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁]
    let Ld : Matrix d d 𝕜 →L[ℝ] 𝕜 :=
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_apply_apply i j }
    have hLd_apply (M : Matrix d d 𝕜) : Ld M = M i j := rfl
    have hLd := (Ld.map_tsum (NormedSpace.expSeries_summable (𝕂 := ℝ) A)).symm
    simpa only [NormedSpace.expSeries_apply_eq, hLd_apply] using hLd
  · simp
  · simp
  · simp only [Matrix.fromBlocks_apply₂₂]
    let Lr : Matrix r r 𝕜 →L[ℝ] 𝕜 :=
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_apply_apply i j }
    have hLr_apply (M : Matrix r r 𝕜) : Lr M = M i j := rfl
    have hLr := (Lr.map_tsum (NormedSpace.expSeries_summable (𝕂 := ℝ) B)).symm
    simpa only [NormedSpace.expSeries_apply_eq, hLr_apply] using hLr

end LiebSeiringer

section PosDefBlocks

variable {d r 𝕜 : Type*} [Finite d] [Finite r] [DecidableEq r] [RCLike 𝕜]

private lemma posDef_fromBlocks_one {X : Matrix d d 𝕜} (hX : X.PosDef) :
    (Matrix.fromBlocks X (0 : Matrix d r 𝕜) (0 : Matrix r d 𝕜) (1 : Matrix r r 𝕜)).PosDef := by
  cases nonempty_fintype d
  cases nonempty_fintype r
  have hH : (Matrix.fromBlocks X 0 0 (1 : Matrix r r 𝕜)).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hX.isHermitian.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  have hsplit : star v ⬝ᵥ Matrix.fromBlocks X 0 0 (1 : Matrix r r 𝕜) *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ X *ᵥ (v ∘ Sum.inl) +
        star (v ∘ Sum.inr) ⬝ᵥ (1 : Matrix r r 𝕜) *ᵥ (v ∘ Sum.inr) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rfl
  rw [hsplit]
  by_cases h1 : v ∘ Sum.inl = 0
  · have h2 : v ∘ Sum.inr ≠ 0 := by
      intro h2; apply hv; ext i; rcases i with i | j
      · exact congrFun h1 i
      · exact congrFun h2 j
    exact add_pos_of_nonneg_of_pos (hX.posSemidef.dotProduct_mulVec_nonneg _)
      (Matrix.PosDef.one.dotProduct_mulVec_pos h2)
  · exact add_pos_of_pos_of_nonneg (hX.dotProduct_mulVec_pos h1)
      (Matrix.PosDef.one.posSemidef.dotProduct_mulVec_nonneg _)

end PosDefBlocks

section LiebSeiringer

open scoped Matrix.Norms.L2Operator

variable {d r 𝕜 : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] [RCLike 𝕜]

private lemma rpow_fromBlocks_posDef {X : Matrix d d 𝕜} (hX : X.PosDef) (s : ℝ) :
    (Matrix.fromBlocks X (0 : Matrix d r 𝕜) (0 : Matrix r d 𝕜) (1 : Matrix r r 𝕜)) ^ s =
      Matrix.fromBlocks (X ^ s) 0 0 ((1 : Matrix r r 𝕜) ^ s) := by
  have hXpd := posDef_fromBlocks_one (r := r) hX
  rw [hXpd.rpow_eq_exp_smul_cfc_log, hX.rpow_eq_exp_smul_cfc_log,
    Matrix.PosDef.one.rpow_eq_exp_smul_cfc_log]
  have hlog : cfc Real.log (Matrix.fromBlocks X (0 : Matrix d r 𝕜) 0 (1 : Matrix r r 𝕜)) =
      Matrix.fromBlocks (cfc Real.log X) 0 0 (cfc Real.log (1 : Matrix r r 𝕜)) := by
    have hlogH : (Matrix.fromBlocks (cfc Real.log X) (0 : Matrix d r 𝕜) 0
        (cfc Real.log (1 : Matrix r r 𝕜))).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log X)).eq]
    rw [← hlogH.cfc_log_exp]
    congr 1
    rw [exp_fromBlocks, hX.exp_cfc_log, Matrix.PosDef.one.exp_cfc_log]
  rw [hlog, Matrix.fromBlocks_smul, smul_zero, smul_zero, exp_fromBlocks]

private lemma trace_rpow_fromBlocks_zero_left {Z : Matrix r r 𝕜} (hZ : Z.PosDef)
    {p : ℝ} (hp : 0 < p) :
    ((Matrix.fromBlocks (0 : Matrix d d 𝕜) 0 0 Z) ^ p).trace = (Z ^ p).trace := by
  let A : Matrix (d ⊕ r) (d ⊕ r) 𝕜 := Matrix.fromBlocks (0 : Matrix d d 𝕜) 0 0 Z
  have hA_herm : A.IsHermitian := by
    simp [A, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hZ.isHermitian.eq]
  have hA_nn : (0 : Matrix (d ⊕ r) (d ⊕ r) 𝕜) ≤ A := by
    rw [Matrix.nonneg_iff_posSemidef]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA_herm fun v ↦ ?_
    have hsplit : star v ⬝ᵥ A *ᵥ v =
        star (v ∘ Sum.inr) ⬝ᵥ Z *ᵥ (v ∘ Sum.inr) := by
      simp only [A, dotProduct, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Fintype.sum_sum_type, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add]
      simp
    rw [hsplit]
    exact hZ.posSemidef.dotProduct_mulVec_nonneg _
  rw [CFC.rpow_eq_cfc_real hA_nn, CFC.rpow_eq_cfc_real hZ.posSemidef.nonneg]
  let Vd : Matrix (d ⊕ r) d 𝕜 := Matrix.of fun i j ↦
    match i with
    | Sum.inl i' => (1 : Matrix d d 𝕜) i' j
    | Sum.inr _ => 0
  let Vr : Matrix (d ⊕ r) r 𝕜 := Matrix.of fun i j ↦
    match i with
    | Sum.inl _ => 0
    | Sum.inr i' => (1 : Matrix r r 𝕜) i' j
  have hAVd : A * Vd = Vd * (0 : Matrix d d 𝕜) := by
    ext i j
    rcases i with i | i <;>
      simp [A, Vd, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hAVr : A * Vr = Vr * Z := by
    ext i j
    rcases i with i | i <;>
      simp [A, Vr, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hcfc_d := hA_herm.cfc_mul_eq_mul_cfc Matrix.isHermitian_zero hAVd (fun x : ℝ ↦ x ^ p)
  have hcfc_r := hA_herm.cfc_mul_eq_mul_cfc hZ.isHermitian hAVr (fun x : ℝ ↦ x ^ p)
  have hzero_cfc : cfc (fun x : ℝ ↦ x ^ p) (0 : Matrix d d 𝕜) = 0 := by
    by_cases hd : Nonempty d
    · rw [cfc_congr (g := fun _ : ℝ ↦ (0 : ℝ) ^ p) fun x hx ↦ by
        rw [spectrum.zero_eq] at hx
        simp [Set.mem_singleton_iff.mp hx],
        cfc_const ((0 : ℝ) ^ p) (0 : Matrix d d 𝕜) Matrix.isHermitian_zero.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one, Real.zero_rpow hp.ne', zero_smul]
    · rw [not_nonempty_iff] at hd
      exact Subsingleton.elim _ 0
  have hcfc_eq : cfc (fun x : ℝ ↦ x ^ p) A =
      Matrix.fromBlocks (0 : Matrix d d 𝕜) 0 0 (cfc (fun x : ℝ ↦ x ^ p) Z) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have h := congr_fun₂ hcfc_d (Sum.inl i) j
      simpa [Vd, hzero_cfc, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    · have h := congr_fun₂ hcfc_r (Sum.inl i) j
      simpa [Vr, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    · have h := congr_fun₂ hcfc_d (Sum.inr i) j
      simpa [Vd, hzero_cfc, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    · have h := congr_fun₂ hcfc_r (Sum.inr i) j
      simpa [Vr, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
  rw [hcfc_eq]
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma epstein_step_concave {H : Matrix r r 𝕜} (hH : H.IsHermitian)
    (W : Matrix d r 𝕜) (hW : Wᴴ * W = 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ {X : Matrix d d 𝕜 | X.PosDef}
      (fun X ↦ RCLike.re (((NormedSpace.exp ((s / 2) • H) * Wᴴ * X ^ s * W *
        NormedSpace.exp ((s / 2) • H)) ^ (1 / s))).trace) := by
  let K : Matrix (d ⊕ r) (d ⊕ r) 𝕜 :=
    Matrix.fromBlocks 0 (W * NormedSpace.exp ((s / 2) • H)) 0 0
  have hconc := Matrix.concaveOn_re_trace_conj_rpow_inv K hs
  refine ⟨TauCeti.convex_setOfPred_posDef, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hX₁ hX₂
  have hcomb : Matrix.fromBlocks (a • X₁ + b • X₂) (0 : Matrix d r 𝕜) 0 (1 : Matrix r r 𝕜) =
      a • Matrix.fromBlocks X₁ 0 0 1 + b • Matrix.fromBlocks X₂ 0 0 1 := by
    rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    simp [← add_smul, hab]
  have hstep := hconc.2 (posDef_fromBlocks_one (r := r) hX₁) (posDef_fromBlocks_one (r := r) hX₂)
    ha hb hab
  rw [← hcomb] at hstep
  have heval (X : Matrix d d 𝕜) (hX : X.PosDef) :
      RCLike.re ((Kᴴ * (Matrix.fromBlocks X 0 0 (1 : Matrix r r 𝕜)) ^ s * K) ^ (1 / s)).trace =
      RCLike.re ((NormedSpace.exp ((s / 2) • H) * Wᴴ * X ^ s * W *
        NormedSpace.exp ((s / 2) • H)) ^ (1 / s)).trace := by
    let _ : NormedAlgebra ℝ (Matrix r r 𝕜) := Matrix.l2OpNormedAlgebraReal
    have hsH : ((s / 2) • H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
    have hexpH : (NormedSpace.exp ((s / 2) • H))ᴴ = NormedSpace.exp ((s / 2) • H) := by
      rw [← CFC.real_exp_eq_normedSpace_exp hsH.isSelfAdjoint]
      exact (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.exp _)).eq
    have hKprod : Kᴴ * (Matrix.fromBlocks X 0 0 (1 : Matrix r r 𝕜)) ^ s * K =
        Matrix.fromBlocks 0 0 0 (NormedSpace.exp ((s / 2) • H) * Wᴴ * X ^ s * W *
          NormedSpace.exp ((s / 2) • H)) := by
      rw [rpow_fromBlocks_posDef hX s]
      dsimp only [K]
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, hexpH, Matrix.mul_assoc]
    have hZpd : (NormedSpace.exp ((s / 2) • H) * Wᴴ * X ^ s * W *
        NormedSpace.exp ((s / 2) • H)).PosDef := by
      have hXs : (X ^ s).PosDef := by
        rw [hX.rpow_eq_exp_smul_cfc_log]
        exact (Matrix.IsHermitian.smul
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log X))
          (IsSelfAdjoint.all s)).posDef_exp
      let M : Matrix d r 𝕜 := W * NormedSpace.exp ((s / 2) • H)
      have hM : Function.Injective M.mulVec := by
        intro v₁ v₂ hv
        have hv' := congrArg (fun u ↦ (NormedSpace.exp (-(s / 2) • H)) *ᵥ (Wᴴ *ᵥ u)) hv
        have hexp_inv : NormedSpace.exp (-(s / 2) • H) * NormedSpace.exp ((s / 2) • H) = 1 := by
          let _ : NormedAlgebra ℝ (Matrix r r 𝕜) := Matrix.l2OpNormedAlgebraReal
          let +nondep : NormedAlgebra ℚ (Matrix r r 𝕜) := .restrictScalars ℚ ℝ (Matrix r r 𝕜)
          have hcomm : Commute (-((s / 2) • H)) ((s / 2) • H) :=
            (Commute.refl ((s / 2) • H)).neg_left
          rw [neg_smul, ← NormedSpace.exp_add_of_commute hcomm, neg_add_cancel,
            NormedSpace.exp_zero]
        simpa only [M, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hW, Matrix.mul_one,
          hexp_inv, Matrix.one_mulVec] using hv'
      have heqM : NormedSpace.exp ((s / 2) • H) * Wᴴ * X ^ s * W *
          NormedSpace.exp ((s / 2) • H) = Mᴴ * X ^ s * M := by
        simp [M, Matrix.conjTranspose_mul, hexpH, Matrix.mul_assoc]
      rw [heqM]
      exact hXs.conjTranspose_mul_mul_same hM
    rw [hKprod, trace_rpow_fromBlocks_zero_left hZpd (div_pos zero_lt_one hs.1)]
  dsimp only at hstep ⊢
  rw [heval _ hX₁, heval _ hX₂, heval _ (TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab)]
    at hstep
  exact hstep

private lemma tendsto_slope_log_one_add (u : ℝ) :
    Tendsto (fun s : ℝ ↦ s⁻¹ * Real.log (1 + s * u)) (𝓝[>] 0) (𝓝 u) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s * u)) u 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s * u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add 1
    simpa using h1.log (by norm_num)
  have hsl := hd.tendsto_slope_zero.mono_left
    (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi 0) ↦ ne_of_gt hx)
  refine hsl.congr' (eventually_mem_nhdsWithin.mono fun s _ ↦ ?_)
  simp [smul_eq_mul]

omit [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] [RCLike 𝕜] in
private lemma exp_taylor_rem_algebra {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖NormedSpace.exp (s • A) - (1 + s • A)‖ ≤ C * s ^ 2 := by
  refine ⟨‖A‖ ^ 2 * Real.exp ‖A‖, by positivity, fun s hs0 hs1 ↦ ?_⟩
  have hhas : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (s • A) ^ k)
      (NormedSpace.exp (s • A)) := by
    have hs := (NormedSpace.expSeries_summable (𝕂 := ℝ) (s • A)).hasSum
    simp_rw [NormedSpace.expSeries_apply_eq] at hs
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact hs
  have hshift := (hasSum_nat_add_iff' 2).mpr hhas
  rw [show ∑ i ∈ Finset.range 2, (Nat.factorial i : ℝ)⁻¹ • (s • A) ^ i = 1 + s • A by
    simp [Finset.sum_range_succ]] at hshift
  have hmem : NormedSpace.exp (s • A) - (1 + s • A) ∈
      Metric.closedBall (0 : 𝔸) (‖A‖ ^ 2 * Real.exp ‖A‖ * s ^ 2) := by
    refine Metric.isClosed_closedBall.mem_of_tendsto hshift.tendsto_sum_nat ?_
    rw [Filter.eventually_atTop]
    refine ⟨0, fun N _ ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le (k : ℕ) :
        ‖(Nat.factorial (k + 2) : ℝ)⁻¹ • (s • A) ^ (k + 2)‖ ≤
          (‖A‖ ^ 2 * ((Nat.factorial k : ℝ)⁻¹ * ‖A‖ ^ k)) * s ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_pow, norm_smul,
        Real.norm_of_nonneg (pow_nonneg hs0 _)]
      have hpow_le : s ^ (k + 2) ≤ s ^ 2 := by
        rw [pow_add]
        exact mul_le_of_le_one_left (sq_nonneg s) (pow_le_one₀ hs0 hs1)
      have hfac_le : (Nat.factorial (k + 2) : ℝ)⁻¹ ≤ (Nat.factorial k : ℝ)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        exact_mod_cast Nat.factorial_le (by omega)
      calc (Nat.factorial (k + 2) : ℝ)⁻¹ * (s ^ (k + 2) * ‖A ^ (k + 2)‖)
          ≤ (Nat.factorial k : ℝ)⁻¹ * (s ^ 2 * ‖A‖ ^ (k + 2)) := by
            gcongr
            exact norm_pow_le' A (by omega)
        _ = (‖A‖ ^ 2 * ((Nat.factorial k : ℝ)⁻¹ * ‖A‖ ^ k)) * s ^ 2 := by
            rw [pow_add]; ring
    calc ∑ k ∈ Finset.range N, ‖(Nat.factorial (k + 2) : ℝ)⁻¹ • (s • A) ^ (k + 2)‖
        ≤ ∑ k ∈ Finset.range N, (‖A‖ ^ 2 * ((Nat.factorial k : ℝ)⁻¹ * ‖A‖ ^ k)) * s ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = (‖A‖ ^ 2 * ∑ k ∈ Finset.range N, (Nat.factorial k : ℝ)⁻¹ * ‖A‖ ^ k) * s ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (‖A‖ ^ 2 * Real.exp ‖A‖) * s ^ 2 := by
          gcongr
          simpa [div_eq_inv_mul] using Real.sum_le_exp_of_nonneg (norm_nonneg A) N
  simpa using hmem

omit [Fintype d] [DecidableEq d] in
private lemma exp_taylor_rem {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m 𝕜) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖NormedSpace.exp (s • A) - (1 + s • A)‖ ≤ C * s ^ 2 := by
  let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact exp_taylor_rem_algebra A

private lemma tendsto_re_trace_epstein_limit {H : Matrix r r 𝕜} (hH : H.IsHermitian)
    (W : Matrix d r 𝕜) (hW : Wᴴ * W = 1) {X : Matrix d d 𝕜} (hX : X.PosDef) :
    Tendsto (fun n : ℕ ↦
      let s : ℝ := 1 / ((n : ℝ) + 2)
      RCLike.re (((NormedSpace.exp ((s / 2) • H) * Wᴴ * X ^ s * W *
        NormedSpace.exp ((s / 2) • H)) ^ (1 / s))).trace)
      atTop (𝓝 (RCLike.re (NormedSpace.exp (H + Wᴴ * cfc Real.log X * W)).trace)) := by
  let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix r r 𝕜) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d 𝕜) := .restrictScalars ℚ ℝ (Matrix d d 𝕜)
  let +nondep : NormedAlgebra ℚ (Matrix r r 𝕜) := .restrictScalars ℚ ℝ (Matrix r r 𝕜)
  set L : Matrix d d 𝕜 := cfc Real.log X
  have hL : L.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log X)
  set Y : Matrix r r 𝕜 := H + Wᴴ * L * W
  have hY : Y.IsHermitian := hH.add (Matrix.isHermitian_conjTranspose_mul_mul W hL)
  suffices hcont_lim : Tendsto (fun s : ℝ ↦
      RCLike.re (((NormedSpace.exp ((s / 2) • H) * Wᴴ * X ^ s * W *
        NormedSpace.exp ((s / 2) • H)) ^ (1 / s))).trace)
      (𝓝[>] 0) (𝓝 (RCLike.re (NormedSpace.exp Y).trace)) by
    have hs_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n ↦ div_pos zero_lt_one (by positivity))
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact hcont_lim.comp hs_tend
  obtain ⟨CH, hCH0, hCH⟩ := exp_taylor_rem ((1 / 2 : ℝ) • H)
  obtain ⟨CL, hCL0, hCL⟩ := exp_taylor_rem L
  let G : ℝ → Matrix r r 𝕜 := fun s ↦
    NormedSpace.exp ((s / 2) • H) * Wᴴ * X ^ s * W * NormedSpace.exp ((s / 2) • H)
  have hG_taylor : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      ‖G s - (1 + s • Y)‖ ≤ C * s ^ 2 := by
    let K₁ : ℝ := ‖(1 / 2 : ℝ) • H‖ + CH
    let K₂ : ℝ := ‖Wᴴ * L * W‖ + ‖Wᴴ‖ * ‖W‖ * CL
    refine ⟨2 * CH + ‖Wᴴ‖ * ‖W‖ * CL + 2 * K₁ * K₂ + K₁ ^ 2 + K₁ ^ 2 * K₂, by positivity,
      fun s hs0 hs1 ↦ ?_⟩
    have hs2 : s ^ 2 ≤ s := by nlinarith
    have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith
    have hE_eq : (s / 2) • H = s • ((1 / 2 : ℝ) • H) := by rw [smul_smul]; ring_nf
    set E := NormedSpace.exp ((s / 2) • H)
    set R₁ := E - (1 + s • ((1 / 2 : ℝ) • H))
    have hR₁ : ‖R₁‖ ≤ CH * s ^ 2 := by simpa [R₁, E, hE_eq] using hCH s hs0.le hs1
    set D₁ := s • ((1 / 2 : ℝ) • H) + R₁
    have hE_D₁ : E = 1 + D₁ := by
      dsimp only [D₁, R₁]
      rw [← add_assoc, add_sub_cancel]
    have hD₁_norm : ‖D₁‖ ≤ K₁ * s := by
      calc ‖D₁‖ ≤ ‖s • ((1 / 2 : ℝ) • H)‖ + ‖R₁‖ := norm_add_le _ _
        _ ≤ s * ‖(1 / 2 : ℝ) • H‖ + CH * s ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg hs0.le]; gcongr
        _ ≤ s * ‖(1 / 2 : ℝ) • H‖ + CH * s := by gcongr
        _ = K₁ * s := by simp [K₁]; ring
    have hXs_eq : X ^ s = NormedSpace.exp (s • L) := hX.rpow_eq_exp_smul_cfc_log s
    set R₂ := X ^ s - (1 + s • L)
    have hR₂ : ‖R₂‖ ≤ CL * s ^ 2 := by simpa [R₂, hXs_eq] using hCL s hs0.le hs1
    set D₂ := s • (Wᴴ * L * W) + Wᴴ * R₂ * W
    have hWXsW : Wᴴ * X ^ s * W = 1 + D₂ := by
      have hXs_decomp : X ^ s = 1 + s • L + R₂ := by simp [R₂]
      rw [hXs_decomp, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_one, hW, Matrix.mul_smul, Matrix.smul_mul]
      simp only [D₂, add_assoc]
    have hD₂_norm : ‖D₂‖ ≤ K₂ * s := by
      have hR₂_conj : ‖Wᴴ * R₂ * W‖ ≤ ‖Wᴴ‖ * ‖W‖ * CL * s ^ 2 := by
        calc ‖Wᴴ * R₂ * W‖ ≤ ‖Wᴴ * R₂‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖Wᴴ‖ * ‖R₂‖) * ‖W‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
              (norm_nonneg _)
          _ ≤ (‖Wᴴ‖ * (CL * s ^ 2)) * ‖W‖ := by gcongr
          _ = ‖Wᴴ‖ * ‖W‖ * CL * s ^ 2 := by ring
      calc ‖D₂‖ ≤ ‖s • (Wᴴ * L * W)‖ + ‖Wᴴ * R₂ * W‖ := norm_add_le _ _
        _ ≤ s * ‖Wᴴ * L * W‖ + ‖Wᴴ‖ * ‖W‖ * CL * s ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg hs0.le]; gcongr
        _ ≤ s * ‖Wᴴ * L * W‖ + ‖Wᴴ‖ * ‖W‖ * CL * s := by gcongr
        _ = K₂ * s := by simp [K₂]; ring
    have hG_expand : G s - (1 + s • Y) =
        (2 : ℝ) • R₁ + Wᴴ * R₂ * W + D₁ * D₂ + D₂ * D₁ + D₁ * D₁ + D₁ * D₂ * D₁ := by
      have hG_eq : G s = E * (Wᴴ * X ^ s * W) * E := by simp only [G, E, Matrix.mul_assoc]
      rw [hG_eq, hE_D₁, hWXsW]
      have h2D₁ : (2 : ℝ) • D₁ + D₂ - s • Y = (2 : ℝ) • R₁ + Wᴴ * R₂ * W := by
        simp only [D₁, D₂, Y, smul_add, smul_smul]
        have hhalf : (2 : ℝ) * (s * (1 / 2 : ℝ)) = s := by ring
        rw [hhalf]
        abel
      calc (1 + D₁) * (1 + D₂) * (1 + D₁) - (1 + s • Y)
          = (2 : ℝ) • D₁ + D₂ - s • Y + D₁ * D₂ + D₂ * D₁ + D₁ * D₁ + D₁ * D₂ * D₁ := by
            rw [two_smul]
            noncomm_ring
        _ = (2 : ℝ) • R₁ + Wᴴ * R₂ * W + D₁ * D₂ + D₂ * D₁ + D₁ * D₁ + D₁ * D₂ * D₁ := by
            rw [h2D₁]
    rw [hG_expand]
    have hR₂_conj : ‖Wᴴ * R₂ * W‖ ≤ ‖Wᴴ‖ * ‖W‖ * CL * s ^ 2 := by
      calc ‖Wᴴ * R₂ * W‖ ≤ ‖Wᴴ * R₂‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Wᴴ‖ * ‖R₂‖) * ‖W‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
            (norm_nonneg _)
        _ ≤ (‖Wᴴ‖ * (CL * s ^ 2)) * ‖W‖ := by gcongr
        _ = ‖Wᴴ‖ * ‖W‖ * CL * s ^ 2 := by ring
    calc ‖(2 : ℝ) • R₁ + Wᴴ * R₂ * W + D₁ * D₂ + D₂ * D₁ + D₁ * D₁ + D₁ * D₂ * D₁‖
        ≤ ‖(2 : ℝ) • R₁‖ + ‖Wᴴ * R₂ * W‖ + ‖D₁ * D₂‖ + ‖D₂ * D₁‖ + ‖D₁ * D₁‖ +
            ‖D₁ * D₂ * D₁‖ := by
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          exact norm_add_le _ _
      _ ≤ 2 * (CH * s ^ 2) + ‖Wᴴ‖ * ‖W‖ * CL * s ^ 2 + (K₁ * s) * (K₂ * s) +
            (K₂ * s) * (K₁ * s) + (K₁ * s) * (K₁ * s) + (K₁ * s) * (K₂ * s) * (K₁ * s) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          gcongr
          · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hD₁_norm hD₂_norm (norm_nonneg _)
              (by positivity))
          · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hD₂_norm hD₁_norm (norm_nonneg _)
              (by positivity))
          · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hD₁_norm hD₁_norm (norm_nonneg _)
              (by positivity))
          · calc ‖D₁ * D₂ * D₁‖ ≤ ‖D₁ * D₂‖ * ‖D₁‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ (‖D₁‖ * ‖D₂‖) * ‖D₁‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
                  (norm_nonneg _)
              _ ≤ (K₁ * s) * (K₂ * s) * (K₁ * s) := by gcongr
      _ ≤ (2 * CH + ‖Wᴴ‖ * ‖W‖ * CL + 2 * K₁ * K₂ + K₁ ^ 2 + K₁ ^ 2 * K₂) * s ^ 2 := by
          have hcub : (K₁ * s) * (K₂ * s) * (K₁ * s) = K₁ ^ 2 * K₂ * s ^ 3 := by ring
          rw [hcub]
          nlinarith [show (0 : ℝ) ≤ K₁ ^ 2 * K₂ by positivity]
  obtain ⟨C, hC0, hG_rem⟩ := hG_taylor
  have htr_cont : Continuous fun M : Matrix r r 𝕜 ↦ RCLike.re (NormedSpace.exp M).trace := by
    have htr : Continuous (Matrix.trace : Matrix r r 𝕜 → 𝕜) := by
      change Continuous fun M : Matrix r r 𝕜 ↦ ∑ i, M i i; fun_prop
    exact RCLike.reCLM.continuous.comp (htr.comp NormedSpace.exp_continuous)
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcont_at : ContinuousAt (fun e : ℝ ↦ RCLike.re (NormedSpace.exp (Y + e • 1)).trace) 0 :=
    (htr_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
  obtain ⟨δ_e, hδ_e, hball_e⟩ := Metric.continuousAt_iff.mp hcont_at (η / 2) (by linarith)
  set ε : ℝ := δ_e / 4
  have hε : 0 < ε := by positivity
  have hlow_close : |RCLike.re (NormedSpace.exp (Y - (2 * ε) • 1)).trace -
      RCLike.re (NormedSpace.exp Y).trace| < η / 2 := by
    have h1 := hball_e (x := -(2 * ε)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      simp only [ε]; linarith)
    simpa [sub_eq_add_neg, neg_smul, Real.dist_eq] using h1
  have hhigh_close : |RCLike.re (NormedSpace.exp (Y + (2 * ε) • 1)).trace -
      RCLike.re (NormedSpace.exp Y).trace| < η / 2 := by
    have h1 := hball_e (x := 2 * ε) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      simp only [ε]; linarith)
    simpa [Real.dist_eq] using h1
  have hlog_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∀ i : r, hY.eigenvalues i - 2 * ε ≤
        s⁻¹ * Real.log (1 + s * (hY.eigenvalues i - ε))) ∧
      (∀ i : r, s⁻¹ * Real.log (1 + s * (hY.eigenvalues i + ε)) ≤
        hY.eigenvalues i + 2 * ε) := by
    rw [eventually_and]
    refine ⟨?_, ?_⟩
    · rw [eventually_all]
      intro i
      have ht := (tendsto_slope_log_one_add (hY.eigenvalues i - ε)).eventually
        (Ioi_mem_nhds (by linarith : hY.eigenvalues i - 2 * ε < hY.eigenvalues i - ε))
      filter_upwards [ht] with s hs
      exact le_of_lt hs
    · rw [eventually_all]
      intro i
      have ht := (tendsto_slope_log_one_add (hY.eigenvalues i + ε)).eventually
        (Iio_mem_nhds (by linarith : hY.eigenvalues i + ε < hY.eigenvalues i + 2 * ε))
      filter_upwards [ht] with s hs
      exact le_of_lt hs
  have hs_small : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < s ∧ s ≤ 1 ∧ C * s ≤ ε ∧ s * (‖Y‖ + ε) < 1 := by
    refine Filter.Eventually.mono
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min 1 (min (ε / (C + 1)) (1 / (‖Y‖ + ε + 1)))))
      fun s hs ↦ ?_
    have hs_lt1 : s < 1 := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hs_ltC : s < ε / (C + 1) :=
      lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hs_ltY : s < 1 / (‖Y‖ + ε + 1) :=
      lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨hs.1, hs_lt1.le, ?_, ?_⟩
    · have h1 : s * (C + 1) < ε := (lt_div_iff₀ (by positivity)).mp hs_ltC
      nlinarith [hs.1]
    · have h1 : s * (‖Y‖ + ε + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hs_ltY
      nlinarith [hs.1]
  filter_upwards [hs_small, hlog_ev] with s ⟨hs0, hs1, hCs, hsY⟩ ⟨hlog_lo, hlog_hi⟩
  have hrem_bd : ‖G s - (1 + s • Y)‖ ≤ ε * s := by
    calc ‖G s - (1 + s • Y)‖ ≤ C * s ^ 2 := hG_rem s hs0 hs1
      _ = (C * s) * s := by ring
      _ ≤ ε * s := mul_le_mul_of_nonneg_right hCs hs0.le
  have hGs_H : (G s).IsHermitian := by
    have hsH : ((s / 2) • H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
    have hexpH : (NormedSpace.exp ((s / 2) • H))ᴴ = NormedSpace.exp ((s / 2) • H) := by
      rw [← CFC.real_exp_eq_normedSpace_exp hsH.isSelfAdjoint]
      exact (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.exp _)).eq
    have hXsH : (X ^ s).IsHermitian := by
      rw [CFC.rpow_eq_cfc_real hX.posSemidef.nonneg]
      exact Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
    have h1 := Matrix.isHermitian_conjTranspose_mul_mul W hXsH
    simpa only [G, Matrix.mul_assoc, hexpH] using Matrix.isHermitian_conjTranspose_mul_mul
      (NormedSpace.exp ((s / 2) • H)) h1
  have hdiff_H : (G s - (1 + s • Y)).IsHermitian :=
    hGs_H.sub (Matrix.isHermitian_one.add (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hY.eq]))
  have hdiff_le : G s - (1 + s • Y) ≤ (ε * s) • (1 : Matrix r r 𝕜) := by
    have hfin := (G s - (1 + s • Y)).finite_real_spectrum
    rw [show G s - (1 + s • Y) = cfc (fun x : ℝ ↦ x) (G s - (1 + s • Y)) from
          (cfc_id' ℝ _ hdiff_H.isSelfAdjoint).symm,
      show (ε * s) • (1 : Matrix r r 𝕜) = cfc (fun _ : ℝ ↦ ε * s) (G s - (1 + s • Y)) by
        rw [cfc_const (ε * s) _ hdiff_H.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
    refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
    rw [hdiff_H.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
    refine (le_abs_self _).trans ((by
      rw [hdiff_H.l2_opNorm_eq_norm_eigenvalues]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hdiff_H.eigenvalues i :
        _ ≤ ‖G s - (1 + s • Y)‖).trans hrem_bd)
  have hdiff_ge : -((ε * s) • (1 : Matrix r r 𝕜)) ≤ G s - (1 + s • Y) := by
    have hfin := (G s - (1 + s • Y)).finite_real_spectrum
    rw [show G s - (1 + s • Y) = cfc (fun x : ℝ ↦ x) (G s - (1 + s • Y)) from
          (cfc_id' ℝ _ hdiff_H.isSelfAdjoint).symm,
      show -((ε * s) • (1 : Matrix r r 𝕜)) = cfc (fun _ : ℝ ↦ -(ε * s)) (G s - (1 + s • Y)) by
        rw [cfc_const (-(ε * s)) _ hdiff_H.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, neg_smul]]
    refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
    rw [hdiff_H.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
    have habs : |hdiff_H.eigenvalues i| ≤ ε * s := (by
      rw [hdiff_H.l2_opNorm_eq_norm_eigenvalues]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hdiff_H.eigenvalues i :
        _ ≤ ‖G s - (1 + s • Y)‖).trans hrem_bd
    exact (abs_le.mp habs).1
  have hLo : 1 + s • (Y - ε • (1 : Matrix r r 𝕜)) ≤ G s := by
    rw [Matrix.le_iff] at hdiff_ge ⊢
    have heq : G s - (1 + s • (Y - ε • (1 : Matrix r r 𝕜))) =
        (G s - (1 + s • Y)) - -((ε * s) • (1 : Matrix r r 𝕜)) := by
      rw [smul_sub, smul_smul, mul_comm s ε]; abel
    rwa [heq]
  have hHi : G s ≤ 1 + s • (Y + ε • (1 : Matrix r r 𝕜)) := by
    rw [Matrix.le_iff] at hdiff_le ⊢
    have heq : (1 + s • (Y + ε • (1 : Matrix r r 𝕜))) - G s =
        (ε * s) • (1 : Matrix r r 𝕜) - (G s - (1 + s • Y)) := by
      rw [smul_add, smul_smul, mul_comm s ε]; abel
    rwa [heq]
  have hLo_pd : (1 + s • (Y - ε • (1 : Matrix r r 𝕜))).PosDef := by
    have hHlo : (1 + s • (Y - ε • (1 : Matrix r r 𝕜))).IsHermitian :=
      Matrix.isHermitian_one.add (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
          (hY.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all ε))).eq])
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHlo fun v hv ↦ ?_
    have hnorm_v : 0 < RCLike.re (star v ⬝ᵥ (1 : Matrix r r 𝕜) *ᵥ v) :=
      Matrix.PosDef.one.re_dotProduct_pos hv
    have hnorm_bd : |RCLike.re (star v ⬝ᵥ (s • (Y - ε • (1 : Matrix r r 𝕜))) *ᵥ v)| ≤
        (s * (‖Y‖ + ε)) * RCLike.re (star v ⬝ᵥ (1 : Matrix r r 𝕜) *ᵥ v) := by
      have hvv : RCLike.re (star v ⬝ᵥ (1 : Matrix r r 𝕜) *ᵥ v) = ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, RCLike.star_def,
          map_sum, RCLike.conj_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
      have hq : |RCLike.re (star v ⬝ᵥ (s • (Y - ε • (1 : Matrix r r 𝕜))) *ᵥ v)| ≤
          ‖s • (Y - ε • (1 : Matrix r r 𝕜))‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
        have h1 : RCLike.re (star v ⬝ᵥ (s • (Y - ε • (1 : Matrix r r 𝕜))) *ᵥ v) =
            RCLike.re ⟪(s • (Y - ε • (1 : Matrix r r 𝕜))).toEuclideanLin (WithLp.toLp 2 v),
              WithLp.toLp 2 v⟫_𝕜 := by
          simp [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, dotProduct,
            Matrix.mulVec, mul_comm]
        have hop : ‖(s • (Y - ε • (1 : Matrix r r 𝕜))).toEuclideanLin (WithLp.toLp 2 v)‖ ≤
            ‖s • (Y - ε • (1 : Matrix r r 𝕜))‖ * ‖WithLp.toLp 2 v‖ :=
          (s • (Y - ε • (1 : Matrix r r 𝕜))).l2_opNorm_mulVec (WithLp.toLp 2 v)
        rw [h1]
        calc |RCLike.re ⟪(s • (Y - ε • (1 : Matrix r r 𝕜))).toEuclideanLin (WithLp.toLp 2 v),
              WithLp.toLp 2 v⟫_𝕜|
            ≤ ‖⟪(s • (Y - ε • (1 : Matrix r r 𝕜))).toEuclideanLin (WithLp.toLp 2 v),
              WithLp.toLp 2 v⟫_𝕜‖ := RCLike.abs_re_le_norm _
          _ ≤ ‖(s • (Y - ε • (1 : Matrix r r 𝕜))).toEuclideanLin (WithLp.toLp 2 v)‖ *
              ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
          _ ≤ (‖s • (Y - ε • (1 : Matrix r r 𝕜))‖ * ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 v‖ := by
              gcongr
          _ = ‖s • (Y - ε • (1 : Matrix r r 𝕜))‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by ring
      have hnb2 : ‖s • (Y - ε • (1 : Matrix r r 𝕜))‖ ≤ s * (‖Y‖ + ε) := by
        rw [norm_smul, Real.norm_of_nonneg hs0.le]
        refine mul_le_mul_of_nonneg_left ?_ hs0.le
        calc ‖Y - ε • (1 : Matrix r r 𝕜)‖ ≤ ‖Y‖ + ‖ε • (1 : Matrix r r 𝕜)‖ := norm_sub_le _ _
          _ ≤ ‖Y‖ + ε * 1 := by
              rw [norm_smul, Real.norm_of_nonneg hε.le]; gcongr; exact Matrix.l2_opNorm_one_le
          _ = ‖Y‖ + ε := by ring
      rw [hvv]
      exact hq.trans (mul_le_mul_of_nonneg_right hnb2 (sq_nonneg _))
    rw [RCLike.pos_iff]
    refine ⟨?_, hHlo.im_star_dotProduct_mulVec_self v⟩
    rw [Matrix.add_mulVec, dotProduct_add, map_add]
    have habs_lo := (abs_le.mp hnorm_bd).1
    nlinarith
  have hGs_pd : (G s).PosDef := by
    simpa only [add_sub_cancel] using hLo_pd.add_posSemidef (Matrix.le_iff.mp hLo)
  have hlog_lo_mat : Y - (2 * ε) • (1 : Matrix r r 𝕜) ≤
      s⁻¹ • cfc Real.log (1 + s • (Y - ε • (1 : Matrix r r 𝕜))) := by
    have hfin := Y.finite_real_spectrum
    have h1 : 1 + s • (Y - ε • (1 : Matrix r r 𝕜)) =
        cfc (fun u : ℝ ↦ 1 + s * (u - ε)) Y := by
      have hlin : (fun u : ℝ ↦ 1 + s * (u - ε)) =
          fun u : ℝ ↦ ((1 : ℝ) + s * u) - s * ε := by ext u; ring
      rw [hlin,
        cfc_sub (a := Y) (fun u : ℝ ↦ (1 : ℝ) + s * u) (fun _ : ℝ ↦ s * ε)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_add (a := Y) (fun _ : ℝ ↦ (1 : ℝ)) (fun u : ℝ ↦ s * u)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_const (1 : ℝ) Y, map_one,
        cfc_const_mul s (fun u : ℝ ↦ u) Y (hfin.continuousOn _),
        cfc_id' ℝ Y hY.isSelfAdjoint, cfc_const (s * ε) Y, Algebra.algebraMap_eq_smul_one]
      rw [smul_sub, smul_smul]; abel
    have h2 : s⁻¹ • cfc Real.log (1 + s • (Y - ε • (1 : Matrix r r 𝕜))) =
        cfc (fun u : ℝ ↦ s⁻¹ * Real.log (1 + s * (u - ε))) Y := by
      rw [h1,
        ← cfc_comp Real.log (fun u : ℝ ↦ 1 + s * (u - ε)) Y hY.isSelfAdjoint
          ((hfin.image _).continuousOn Real.log) (hfin.continuousOn _)]
      exact (cfc_const_mul s⁻¹ (Real.log ∘ fun u : ℝ ↦ 1 + s * (u - ε)) Y
        (hfin.continuousOn _)).symm
    have h3 : Y - (2 * ε) • (1 : Matrix r r 𝕜) = cfc (fun u : ℝ ↦ u - 2 * ε) Y := by
      rw [cfc_sub (a := Y) (fun u : ℝ ↦ u) (fun _ : ℝ ↦ 2 * ε)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_id' ℝ Y hY.isSelfAdjoint, cfc_const (2 * ε) Y, Algebra.algebraMap_eq_smul_one]
    rw [h2, h3]
    refine cfc_mono (fun u hu ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
    rw [hY.spectrum_real_eq_range_eigenvalues] at hu; obtain ⟨i, rfl⟩ := hu
    exact hlog_lo i
  have hlog_hi_mat : s⁻¹ • cfc Real.log (1 + s • (Y + ε • (1 : Matrix r r 𝕜))) ≤
      Y + (2 * ε) • (1 : Matrix r r 𝕜) := by
    have hfin := Y.finite_real_spectrum
    have h1 : 1 + s • (Y + ε • (1 : Matrix r r 𝕜)) =
        cfc (fun u : ℝ ↦ 1 + s * (u + ε)) Y := by
      have hlin : (fun u : ℝ ↦ 1 + s * (u + ε)) =
          fun u : ℝ ↦ ((1 : ℝ) + s * u) + s * ε := by ext u; ring
      rw [hlin,
        cfc_add (a := Y) (fun u : ℝ ↦ (1 : ℝ) + s * u) (fun _ : ℝ ↦ s * ε)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_add (a := Y) (fun _ : ℝ ↦ (1 : ℝ)) (fun u : ℝ ↦ s * u)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_const (1 : ℝ) Y, map_one,
        cfc_const_mul s (fun u : ℝ ↦ u) Y (hfin.continuousOn _),
        cfc_id' ℝ Y hY.isSelfAdjoint, cfc_const (s * ε) Y, Algebra.algebraMap_eq_smul_one]
      rw [smul_add, smul_smul]; abel
    have h2 : s⁻¹ • cfc Real.log (1 + s • (Y + ε • (1 : Matrix r r 𝕜))) =
        cfc (fun u : ℝ ↦ s⁻¹ * Real.log (1 + s * (u + ε))) Y := by
      rw [h1,
        ← cfc_comp Real.log (fun u : ℝ ↦ 1 + s * (u + ε)) Y hY.isSelfAdjoint
          ((hfin.image _).continuousOn Real.log) (hfin.continuousOn _)]
      exact (cfc_const_mul s⁻¹ (Real.log ∘ fun u : ℝ ↦ 1 + s * (u + ε)) Y
        (hfin.continuousOn _)).symm
    have h3 : Y + (2 * ε) • (1 : Matrix r r 𝕜) = cfc (fun u : ℝ ↦ u + 2 * ε) Y := by
      rw [cfc_add (a := Y) (fun u : ℝ ↦ u) (fun _ : ℝ ↦ 2 * ε)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_id' ℝ Y hY.isSelfAdjoint, cfc_const (2 * ε) Y, Algebra.algebraMap_eq_smul_one]
    rw [h2, h3]
    refine cfc_mono (fun u hu ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
    rw [hY.spectrum_real_eq_range_eigenvalues] at hu; obtain ⟨i, rfl⟩ := hu
    exact hlog_hi i
  have hlog_mid : s⁻¹ • cfc Real.log (1 + s • (Y - ε • (1 : Matrix r r 𝕜))) ≤
      s⁻¹ • cfc Real.log (G s) ∧
      s⁻¹ • cfc Real.log (G s) ≤
      s⁻¹ • cfc Real.log (1 + s • (Y + ε • (1 : Matrix r r 𝕜))) := by
    have hsinv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp (Matrix.cfc_log_le_cfc_log_of_le hLo_pd hLo)).smul hsinv
    · rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp (Matrix.cfc_log_le_cfc_log_of_le hGs_pd hHi)).smul hsinv
  have hexp_eq : (G s) ^ (1 / s) = NormedSpace.exp (s⁻¹ • cfc Real.log (G s)) := by
    rw [one_div, hGs_pd.rpow_eq_exp_smul_cfc_log]
  have htr_lo : RCLike.re (NormedSpace.exp (Y - (2 * ε) • 1)).trace ≤
      RCLike.re ((G s) ^ (1 / s)).trace := by
    rw [hexp_eq]
    exact Matrix.re_trace_exp_le_of_le
      (hY.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (2 * ε))))
      (hlog_lo_mat.trans hlog_mid.1)
  have htr_hi : RCLike.re ((G s) ^ (1 / s)).trace ≤
      RCLike.re (NormedSpace.exp (Y + (2 * ε) • 1)).trace := by
    rw [hexp_eq]
    have hmidH : (s⁻¹ • cfc Real.log (G s)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (G s))).eq]
    exact Matrix.re_trace_exp_le_of_le hmidH (hlog_mid.2.trans hlog_hi_mat)
  rw [Real.dist_eq, abs_lt]
  have h1 := abs_lt.mp hlow_close
  have h2 := abs_lt.mp hhigh_close
  constructor <;> linarith

/-- **Single-isometry Lieb–Seiringer concavity**
(`\label{thm:Lieb-Seiringer Joint Concavity for Tensors}`):
for Hermitian `H : Matrix r r 𝕜` and any isometric tensor `W : Matrix d r 𝕜` (`Wᴴ * W = 1`), the
map `X ↦ Re Tr exp(H + Wᴴ ⋆_M (log X) ⋆_M W)` is concave on `{X : Matrix d d 𝕜 | X.PosDef}`. -/
theorem concaveOn_re_trace_exp_add_conjTranspose_cfc_log {H : Matrix r r 𝕜} (hH : H.IsHermitian)
    (W : Matrix d r 𝕜) (hW : Wᴴ * W = 1) :
    ConcaveOn ℝ {X : Matrix d d 𝕜 | X.PosDef}
      (fun X ↦ RCLike.re (NormedSpace.exp (H + Wᴴ * cfc Real.log X * W)).trace) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hX₁ hX₂
  have hX : (a • X₁ + b • X₂).PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
  let fn (n : ℕ) (X : Matrix d d 𝕜) : ℝ :=
    let s : ℝ := 1 / ((n : ℝ) + 2)
    RCLike.re (((NormedSpace.exp ((s / 2) • H) * Wᴴ * X ^ s * W *
      NormedSpace.exp ((s / 2) • H)) ^ (1 / s))).trace
  have hstep : ∀ n : ℕ, a * fn n X₁ + b * fn n X₂ ≤ fn n (a • X₁ + b • X₂) := fun n ↦ by
    have hs : (1 / ((n : ℝ) + 2)) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    exact (epstein_step_concave hH W hW hs).2 hX₁ hX₂ ha hb hab
  exact le_of_tendsto_of_tendsto
    (((tendsto_re_trace_epstein_limit hH W hW hX₁).const_mul a).add
      ((tendsto_re_trace_epstein_limit hH W hW hX₂).const_mul b))
    (tendsto_re_trace_epstein_limit hH W hW hX)
    (Filter.Eventually.of_forall hstep)

/-- **Theorem 2 (`\label{thm:Lieb-Seiringer Joint Concavity for Tensors}`, Equations (36)–(37))**:
for Hermitian `ℋ` and tensors `𝒰_i` (`i ∈ Fin N`) satisfying `∑ i, 𝒰_iᴴ ⋆_M 𝒰_i ⪯ ℐ`, the map
`(𝒜_1, …, 𝒜_N) ↦ Re Tr exp(ℋ + ∑ i, 𝒰_iᴴ ⋆_M (log 𝒜_i) ⋆_M 𝒰_i)` is jointly concave on
`N`-tuples of positive-definite tensors. -/
theorem liebSeiringer_jointConcavity {N : ℕ} {H : Matrix d d 𝕜} (hH : H.IsHermitian)
    (U : Fin N → Matrix d d 𝕜) (hU : ∑ i : Fin N, (U i)ᴴ * U i ≤ 1) :
    ConcaveOn ℝ {A : Fin N → Matrix d d 𝕜 | ∀ i, (A i).PosDef}
      (fun A ↦ RCLike.re (NormedSpace.exp
        (H + ∑ i : Fin N, (U i)ᴴ * cfc Real.log (A i) * U i)).trace) := by
  set R : Matrix d d 𝕜 := 1 - ∑ i : Fin N, (U i)ᴴ * U i
  have hRpsd : R.PosSemidef := Matrix.le_iff.mp hU
  set Upad : Matrix d d 𝕜 := CFC.sqrt R
  have hUpad_sq : Upadᴴ * Upad = R := by
    have hpsd_sqrt : (cfc NNReal.sqrt R).PosSemidef := by
      simpa only [sub_zero] using Matrix.le_iff.mp (cfc_predicate NNReal.sqrt R)
    have hsa : IsSelfAdjoint Upad := by
      change IsSelfAdjoint (CFC.sqrt R)
      rw [CFC.sqrt_eq_cfc]
      exact hpsd_sqrt.isHermitian.isSelfAdjoint
    have hUpad_eq : Upadᴴ = Upad := Matrix.isHermitian_iff_isSelfAdjoint.mpr hsa
    rw [hUpad_eq, CFC.sqrt_mul_sqrt_self R hRpsd.nonneg]
  let W : Matrix ((Fin N ⊕ Unit) × d) d 𝕜 := Matrix.of fun ⟨blk, p⟩ q ↦
    match blk with
    | Sum.inl i => U i p q
    | Sum.inr () => Upad p q
  have hWW : Wᴴ * W = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique]
    have hsum : (∑ i : Fin N, ∑ x : d, star (U i x p) * U i x q) +
        ∑ x : d, star (Upad x p) * Upad x q =
        ((∑ i : Fin N, (U i)ᴴ * U i) + Upadᴴ * Upad) p q := by
      simp [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hsum, hUpad_sq]
    simp [R]
  let emb (A : Fin N → Matrix d d 𝕜) :
      Matrix ((Fin N ⊕ Unit) × d) ((Fin N ⊕ Unit) × d) 𝕜 :=
    Matrix.of fun ⟨blk₁, p₁⟩ ⟨blk₂, p₂⟩ ↦
      if h : blk₁ = blk₂ then
        match blk₁ with
        | Sum.inl i => A i p₁ p₂
        | Sum.inr () => (1 : Matrix d d 𝕜) p₁ p₂
      else 0
  have hemb_pd {A : Fin N → Matrix d d 𝕜} (hA : ∀ i, (A i).PosDef) : (emb A).PosDef := by
    have hHemb : (emb A).IsHermitian := by
      ext ⟨blk₁, p₁⟩ ⟨blk₂, p₂⟩
      simp only [Matrix.conjTranspose_apply, emb, Matrix.of_apply]
      by_cases h : blk₁ = blk₂
      · subst h
        rcases blk₁ with i | ⟨⟩
        · simp [(hA i).isHermitian.apply p₁ p₂]
        · simp [Matrix.one_apply, eq_comm]
      · have h' : blk₂ ≠ blk₁ := Ne.symm h
        simp [h, h']
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHemb fun v hv ↦ ?_
    have hq : star v ⬝ᵥ emb A *ᵥ v =
        (∑ i : Fin N, star (fun p ↦ v (Sum.inl i, p)) ⬝ᵥ A i *ᵥ (fun p ↦ v (Sum.inl i, p))) +
        star (fun p ↦ v (Sum.inr (), p)) ⬝ᵥ (1 : Matrix d d 𝕜) *ᵥ (fun p ↦ v (Sum.inr (), p)) := by
      simp only [dotProduct, Matrix.mulVec, emb, Matrix.of_apply, Fintype.sum_prod_type,
        Fintype.sum_sum_type, Fintype.sum_unique, reduceCtorEq, ↓reduceDIte]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p₁ _ ↦ ?_
        congr 1
        simp only [Sum.inl.injEq]
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [Ne.symm hxi]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        simp
    rw [RCLike.pos_iff]
    refine ⟨?_, hHemb.im_star_dotProduct_mulVec_self v⟩
    rw [hq, map_add, map_sum]
    by_cases h_inr : (fun p ↦ v (Sum.inr (), p)) = 0
    · have hex : ∃ i : Fin N, (fun p ↦ v (Sum.inl i, p)) ≠ 0 := by
        by_contra hall; push Not at hall; apply hv
        ext ⟨blk, p⟩; rcases blk with i | ⟨⟩
        · exact congrFun (hall i) p
        · exact congrFun h_inr p
      obtain ⟨i₀, hi₀⟩ := hex
      have hpos : 0 < RCLike.re (star (fun p ↦ v (Sum.inl i₀, p)) ⬝ᵥ A i₀ *ᵥ
          (fun p ↦ v (Sum.inl i₀, p))) := (hA i₀).re_dotProduct_pos hi₀
      have hsum_nn : 0 ≤ ∑ i : Fin N, RCLike.re (star (fun p ↦ v (Sum.inl i, p)) ⬝ᵥ A i *ᵥ
          (fun p ↦ v (Sum.inl i, p))) :=
        Finset.sum_nonneg fun i _ ↦ (hA i).posSemidef.re_dotProduct_nonneg _
      have hsingle := Finset.single_le_sum (f := fun i : Fin N ↦
        RCLike.re (star (fun p ↦ v (Sum.inl i, p)) ⬝ᵥ A i *ᵥ (fun p ↦ v (Sum.inl i, p))))
        (fun i _ ↦ (hA i).posSemidef.re_dotProduct_nonneg _) (Finset.mem_univ i₀)
      have hinr_nn : 0 ≤ RCLike.re (star (fun p ↦ v (Sum.inr (), p)) ⬝ᵥ
          (1 : Matrix d d 𝕜) *ᵥ (fun p ↦ v (Sum.inr (), p))) :=
        Matrix.PosDef.one.posSemidef.re_dotProduct_nonneg _
      linarith
    · have hpos : 0 < RCLike.re (star (fun p ↦ v (Sum.inr (), p)) ⬝ᵥ
          (1 : Matrix d d 𝕜) *ᵥ (fun p ↦ v (Sum.inr (), p))) :=
        Matrix.PosDef.one.re_dotProduct_pos h_inr
      have hsum_nn : 0 ≤ ∑ i : Fin N, RCLike.re (star (fun p ↦ v (Sum.inl i, p)) ⬝ᵥ A i *ᵥ
          (fun p ↦ v (Sum.inl i, p))) :=
        Finset.sum_nonneg fun i _ ↦ (hA i).posSemidef.re_dotProduct_nonneg _
      linarith
  let emb0 (B : Fin N → Matrix d d 𝕜) :
      Matrix ((Fin N ⊕ Unit) × d) ((Fin N ⊕ Unit) × d) 𝕜 :=
    Matrix.of fun ⟨blk₁, p₁⟩ ⟨blk₂, p₂⟩ ↦
      if h : blk₁ = blk₂ then
        match blk₁ with
        | Sum.inl i => B i p₁ p₂
        | Sum.inr () => 0
      else 0
  have hemb_log {A : Fin N → Matrix d d 𝕜} (hA : ∀ i, (A i).PosDef) :
      cfc Real.log (emb A) = emb0 (fun i ↦ cfc Real.log (A i)) := by
    have hHlog : (emb0 (fun i ↦ cfc Real.log (A i))).IsHermitian := by
      ext ⟨blk₁, p₁⟩ ⟨blk₂, p₂⟩
      simp only [Matrix.conjTranspose_apply, emb0, Matrix.of_apply]
      by_cases h : blk₁ = blk₂
      · subst h
        rcases blk₁ with i | ⟨⟩
        · simp [(Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (A i))).apply
            p₁ p₂]
        · simp
      · simp [h, Ne.symm h]
    rw [← hHlog.cfc_log_exp]
    congr 1
    have hemb0_pow (B : Fin N → Matrix d d 𝕜) {k : ℕ} (hk : 1 ≤ k) :
        (emb0 B) ^ k = emb0 (fun i ↦ B i ^ k) := by
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k _ ih =>
        rw [pow_succ, ih]
        ext ⟨blk₁, p₁⟩ ⟨blk₂, p₂⟩
        simp only [Matrix.mul_apply, emb0, Matrix.of_apply, Fintype.sum_prod_type,
          Fintype.sum_sum_type, Fintype.sum_unique]
        rcases blk₁ with i₁ | ⟨⟩ <;> rcases blk₂ with i₂ | ⟨⟩
        · by_cases hi : i₁ = i₂
          · subst hi
            simp only [↓reduceDIte, reduceCtorEq, mul_zero, Finset.sum_const_zero, add_zero,
              Sum.inl.injEq]
            rw [Finset.sum_eq_single i₁]
            · simp [pow_succ, Matrix.mul_apply]
            · intro x _ hxi; simp [Ne.symm hxi]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          · simp [hi]
        · simp
        · simp
        · simp
    let _ : NormedAlgebra ℝ (Matrix ((Fin N ⊕ Unit) × d) ((Fin N ⊕ Unit) × d) 𝕜) :=
      Matrix.l2OpNormedAlgebraReal
    let _ : NormedAlgebra ℝ (Matrix d d 𝕜) := Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix ((Fin N ⊕ Unit) × d) ((Fin N ⊕ Unit) × d) 𝕜) :=
      .restrictScalars ℚ ℝ (Matrix ((Fin N ⊕ Unit) × d) ((Fin N ⊕ Unit) × d) 𝕜)
    let +nondep : NormedAlgebra ℚ (Matrix d d 𝕜) := .restrictScalars ℚ ℝ (Matrix d d 𝕜)
    have hsum_emb0 : Summable fun k : ℕ ↦
        (Nat.factorial k : ℝ)⁻¹ • (emb0 fun i ↦ cfc Real.log (A i)) ^ k := by
      change Summable fun k : ℕ ↦ fun x : (Fin N ⊕ Unit) × d ↦ fun y : (Fin N ⊕ Unit) × d ↦
        ((Nat.factorial k : ℝ)⁻¹ • (emb0 fun i ↦ cfc Real.log (A i)) ^ k) x y
      rw [Pi.summable]; intro ⟨blk₁, p₁⟩; rw [Pi.summable]; intro ⟨blk₂, p₂⟩
      rcases blk₁ with i₁ | ⟨⟩ <;> rcases blk₂ with i₂ | ⟨⟩
      · by_cases hi : i₁ = i₂
        · subst hi
          let Ld : Matrix d d 𝕜 →L[ℝ] 𝕜 :=
            { toFun := fun M ↦ M p₁ p₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
              cont := continuous_apply_apply p₁ p₂ }
          have hs_i := (Ld.hasSum
            (NormedSpace.expSeries_summable (𝕂 := ℝ) (cfc Real.log (A i₁))).hasSum).summable
          have hLd_apply (M : Matrix d d 𝕜) : Ld M = M p₁ p₂ := rfl
          simp_rw [NormedSpace.expSeries_apply_eq, hLd_apply] at hs_i
          refine hs_i.congr fun k ↦ ?_
          rcases k with _ | k
          · simp [emb0, Matrix.one_apply]
          · rw [hemb0_pow _ (Nat.succ_pos k)]; simp [emb0]
        · have hz : (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ •
              (emb0 fun i ↦ cfc Real.log (A i)) ^ k) (Sum.inl i₁, p₁) (Sum.inl i₂, p₂)) = 0 := by
            ext k; rcases k with _ | k
            · simp [hi]
            · rw [hemb0_pow _ (Nat.succ_pos k)]; simp [emb0, hi]
          rw [hz]; exact summable_zero
      · have hz : (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ •
            (emb0 fun i ↦ cfc Real.log (A i)) ^ k) (Sum.inl i₁, p₁) (Sum.inr (), p₂)) = 0 := by
          ext k; rcases k with _ | k
          · simp
          · rw [hemb0_pow _ (Nat.succ_pos k)]; simp [emb0]
        rw [hz]; exact summable_zero
      · have hz : (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ •
            (emb0 fun i ↦ cfc Real.log (A i)) ^ k) (Sum.inr (), p₁) (Sum.inl i₂, p₂)) = 0 := by
          ext k; rcases k with _ | k
          · simp
          · rw [hemb0_pow _ (Nat.succ_pos k)]; simp [emb0]
        rw [hz]; exact summable_zero
      · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
        simp only [Finset.mem_singleton] at hk
        rw [hemb0_pow _ (Nat.pos_of_ne_zero hk)]; simp [emb0]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    ext ⟨blk₁, p₁⟩ ⟨blk₂, p₂⟩
    let L : Matrix ((Fin N ⊕ Unit) × d) ((Fin N ⊕ Unit) × d) 𝕜 →L[ℝ] 𝕜 :=
      { toFun := fun M ↦ M (blk₁, p₁) (blk₂, p₂), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, cont := continuous_apply_apply _ _ }
    change emb A (blk₁, p₁) (blk₂, p₂) =
      L (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • (emb0 fun i ↦ cfc Real.log (A i)) ^ k)
    rw [L.map_tsum hsum_emb0]
    change emb A (blk₁, p₁) (blk₂, p₂) =
      ∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ •
        ((emb0 fun i ↦ cfc Real.log (A i)) ^ k) (blk₁, p₁) (blk₂, p₂)
    dsimp only [emb]
    rcases blk₁ with i₁ | ⟨⟩ <;> rcases blk₂ with i₂ | ⟨⟩
    · by_cases hi : i₁ = i₂
      · subst hi
        simp only [Matrix.of_apply, ↓reduceDIte]
        let Ld : Matrix d d 𝕜 →L[ℝ] 𝕜 :=
          { toFun := fun M ↦ M p₁ p₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            cont := continuous_apply_apply p₁ p₂ }
        have hLd_apply (M : Matrix d d 𝕜) : Ld M = M p₁ p₂ := rfl
        have hexp_i := Ld.map_tsum (NormedSpace.expSeries_summable (𝕂 := ℝ) (cfc Real.log (A i₁)))
        simp_rw [NormedSpace.expSeries_apply_eq] at hexp_i
        have hexp_def : NormedSpace.exp (cfc Real.log (A i₁)) =
            ∑' z : ℕ, (Nat.factorial z : ℝ)⁻¹ • cfc Real.log (A i₁) ^ z :=
          congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) _
        rw [← hexp_def, (hA i₁).exp_cfc_log] at hexp_i
        simp_rw [hLd_apply] at hexp_i
        rw [hexp_i]
        refine tsum_congr fun k ↦ ?_
        rcases k with _ | k
        · simp [emb0, Matrix.one_apply]
        · rw [hemb0_pow _ (Nat.succ_pos k)]; simp [emb0]
      · simp only [Matrix.of_apply, Sum.inl.injEq, hi, ↓reduceDIte]
        have hzero : (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ •
            ((emb0 fun i ↦ cfc Real.log (A i)) ^ k) (Sum.inl i₁, p₁) (Sum.inl i₂, p₂)) = 0 := by
          ext k; rcases k with _ | k
          · simp [hi]
          · rw [hemb0_pow _ (Nat.succ_pos k)]; simp [emb0, hi]
        rw [hzero]; exact tsum_zero.symm
    · simp only [Matrix.of_apply, reduceCtorEq, ↓reduceDIte]
      have hzero : (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ •
          ((emb0 fun i ↦ cfc Real.log (A i)) ^ k) (Sum.inl i₁, p₁) (Sum.inr (), p₂)) = 0 := by
        ext k; rcases k with _ | k
        · simp
        · rw [hemb0_pow _ (Nat.succ_pos k)]; simp [emb0]
      rw [hzero]; exact tsum_zero.symm
    · simp only [Matrix.of_apply, reduceCtorEq, ↓reduceDIte]
      have hzero : (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ •
          ((emb0 fun i ↦ cfc Real.log (A i)) ^ k) (Sum.inr (), p₁) (Sum.inl i₂, p₂)) = 0 := by
        ext k; rcases k with _ | k
        · simp
        · rw [hemb0_pow _ (Nat.succ_pos k)]; simp [emb0]
      rw [hzero]; exact tsum_zero.symm
    · simp only [Matrix.of_apply, ↓reduceDIte]
      have htsum_one : (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ •
          ((emb0 fun i ↦ cfc Real.log (A i)) ^ k) (Sum.inr (), p₁) (Sum.inr (), p₂)) =
          (1 : Matrix d d 𝕜) p₁ p₂ := by
        rw [tsum_eq_single 0]
        · simp [Matrix.one_apply]
        · intro k hk
          rw [hemb0_pow _ (Nat.pos_of_ne_zero hk)]; simp [emb0]
      exact htsum_one.symm
  have hconj_eq {A : Fin N → Matrix d d 𝕜} (hA : ∀ i, (A i).PosDef) :
      Wᴴ * cfc Real.log (emb A) * W =
        ∑ i : Fin N, (U i)ᴴ * cfc Real.log (A i) * U i := by
    rw [hemb_log hA]
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, W, emb0,
      Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique,
      ↓reduceDIte, mul_zero, zero_mul, reduceCtorEq, Finset.sum_const_zero, add_zero]
    congr 1; ext i; congr 1; ext y; congr 1
    simp only [Sum.inl.injEq]
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [hxi]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hconcW := concaveOn_re_trace_exp_add_conjTranspose_cfc_log hH W hWW
  refine ⟨fun A₁ hA₁ A₂ hA₂ a b ha hb hab i ↦
      TauCeti.convex_setOfPred_posDef (hA₁ i) (hA₂ i) ha hb hab,
    fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hA₁ hA₂
  have hA : ∀ i, (a • A₁ i + b • A₂ i).PosDef := fun i ↦
    TauCeti.convex_setOfPred_posDef (hA₁ i) (hA₂ i) ha hb hab
  have hemb_lin : a • emb A₁ + b • emb A₂ = emb (fun i ↦ a • A₁ i + b • A₂ i) := by
    ext ⟨blk₁, p₁⟩ ⟨blk₂, p₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, emb, Matrix.of_apply]
    by_cases h : blk₁ = blk₂
    · subst h
      rcases blk₁ with i | ⟨⟩
      · simp
      · simp only [↓reduceDIte]
        rw [← add_smul, hab, one_smul]
    · simp [h]
  have hstep := hconcW.2 (hemb_pd hA₁) (hemb_pd hA₂) ha hb hab
  dsimp only at hstep ⊢
  rw [hemb_lin, hconj_eq hA₁, hconj_eq hA₂, hconj_eq hA] at hstep
  simpa only [Pi.add_apply, Pi.smul_apply] using hstep

end LiebSeiringer

/-! ### 2. Projected CGF Subadditivity (Lemma 2) and Laplace Transform Bound (Theorem 3) -/

section Subadditivity

open scoped Matrix.Norms.L2Operator

variable {d r Ω : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype r] [DecidableEq r] in
private lemma isSymm_finsetSum_tc {ι : Type*} {s : Finset ι} {f : ι → Matrix r r ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => exact Matrix.isSymm_zero
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype r] [DecidableEq r] [IsProbabilityMeasure μ] in
private lemma isSymm_sum_ae_tc {ι : Type*} {Z : ι → Ω → Matrix r r ℝ} (s : Finset ι)
    (hZs : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, Z i ω).IsSymm := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZs] with ω hω
  exact isSymm_finsetSum_tc hω

omit [Fintype r] [DecidableEq r] [IsProbabilityMeasure μ] in
private lemma aemeasurable_finsetSum_tc {r ι : Type*} [Finite r] {Z : ι → Ω → Matrix r r ℝ}
    (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  have := Fintype.ofFinite r
  change AEMeasurable (fun ω ↦ fun i : r ↦ fun j : r ↦ (∑ k ∈ s, Z k ω) i j) μ
  rw [aemeasurable_pi_iff]; intro i
  rw [aemeasurable_pi_iff]; intro j
  have hsum : (fun ω ↦ (∑ k ∈ s, Z k ω) i j) = ∑ k ∈ s, fun ω ↦ Z k ω i j := by
    ext ω; simp [Matrix.sum_apply, Finset.sum_apply]
  rw [hsum]
  exact Finset.aemeasurable_sum s fun k _ ↦
    (measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable (hZm k))

omit [IsProbabilityMeasure μ] in
private lemma norm_sum_le_ae_tc {ι : Type*} {Z : ι → Ω → Matrix r r ℝ} {b : ℝ} (s : Finset ι)
    (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * b := by
  classical
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZb] with ω hω
  exact (norm_sum_le s fun i ↦ Z i ω).trans
    ((Finset.sum_le_sum fun i hi ↦ hω i hi).trans (by simp))

private lemma integrable_trace_exp_add_tc {H : Matrix r r ℝ} (hH : H.IsSymm)
    {Y : Ω → Matrix r r ℝ} (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {b : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ b) :
    Integrable (fun ω ↦ (NormedSpace.exp (H + Y ω)).trace) μ := by
  let _ : NormedAlgebra ℝ (Matrix r r ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix r r ℝ) := .restrictScalars ℚ ℝ (Matrix r r ℝ)
  have htr : Continuous (Matrix.trace : Matrix r r ℝ → ℝ) := by
    change Continuous fun M : Matrix r r ℝ ↦ ∑ i, M i i; fun_prop
  have hc : Continuous fun M : Matrix r r ℝ ↦ (NormedSpace.exp (H + M)).trace :=
    htr.comp (NormedSpace.exp_continuous.comp (continuous_const.add continuous_id))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card r : ℝ) * Real.exp (‖H‖ + b)) ?_
  filter_upwards [hYs, hYb] with ω hs hb
  have hsym : (H + Y ω).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hH.add hs)
  have hexp_norm : ‖NormedSpace.exp (H + Y ω)‖ ≤ Real.exp (‖H‖ + b) := by
    rw [← CFC.real_exp_eq_normedSpace_exp hsym.isSelfAdjoint]
    refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg x)]
    rw [hsym.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
      rw [hsym.l2_opNorm_eq_norm_eigenvalues]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hsym.eigenvalues i :
        _ ≤ ‖H + Y ω‖).trans (by linarith [norm_add_le H (Y ω), hb])))
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left hexp_norm (Nat.cast_nonneg _))

/-- **Probabilistic Lieb–Seiringer Jensen inequality**: for symmetric `H : Matrix r r ℝ`,
isometric `V : Matrix d r ℝ` (`Vᵀ * V = 1`), and bounded symmetric random tensor
`X : Ω → Matrix d d ℝ`,
`𝔼 Tr exp(H + Vᵀ ⋆_M X ⋆_M V) ≤ Tr exp(H + Vᵀ ⋆_M (log 𝔼 exp(X)) ⋆_M V)`. -/
theorem integral_trace_exp_add_conjTranspose_le {H : Matrix r r ℝ} (hH : H.IsSymm)
    (V : Matrix d r ℝ) (hV : Vᵀ * V = 1)
    {X : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ) (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    ∫ ω, (NormedSpace.exp (H + Vᵀ * X ω * V)).trace ∂μ ≤
      (NormedSpace.exp (H + Vᵀ * cfc Real.log (∫ ω, NormedSpace.exp (X ω) ∂μ) * V)).trace := by
  have hV' : Vᴴ * V = 1 := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV
  have hconc : ConcaveOn ℝ {M : Matrix d d ℝ | M.PosDef}
      (fun M ↦ (NormedSpace.exp (H + Vᵀ * cfc Real.log M * V)).trace) := by
    simpa only [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial] using
      concaveOn_re_trace_exp_add_conjTranspose_cfc_log (𝕜 := ℝ)
        (Matrix.isHermitian_iff_isSymm.mpr hH) V hV'
  set S : Set (Matrix d d ℝ) :=
    Set.Icc (Real.exp (-b) • (1 : Matrix d d ℝ)) (Real.exp b • 1)
  have hS_sub : S ⊆ {M : Matrix d d ℝ | M.PosDef} := fun M hM ↦ by
    change M.PosDef
    simpa only [add_sub_cancel] using
      (Matrix.PosDef.one.smul (Real.exp_pos (-b))).add_posSemidef (Matrix.le_iff.mp hM.1)
  have hS_conv : Convex ℝ S := by
    intro M₁ hM₁ M₂ hM₂ a c ha hc hac
    have h1 : a • (M₁ - Real.exp (-b) • 1) + c • (M₂ - Real.exp (-b) • 1) =
        a • M₁ + c • M₂ - Real.exp (-b) • 1 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]
    have h2 : a • (Real.exp b • 1 - M₁) + c • (Real.exp b • 1 - M₂) =
        Real.exp b • 1 - (a • M₁ + c • M₂) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]
    exact ⟨Matrix.le_iff.mpr (h1 ▸ ((Matrix.le_iff.mp hM₁.1).smul ha).add
      ((Matrix.le_iff.mp hM₂.1).smul hc)), Matrix.le_iff.mpr (h2 ▸
      ((Matrix.le_iff.mp hM₁.2).smul ha).add ((Matrix.le_iff.mp hM₂.2).smul hc))⟩
  set g : Matrix d d ℝ → ℝ := fun M ↦ (NormedSpace.exp (H + Vᵀ * cfc Real.log M * V)).trace
  have htr : Continuous (Matrix.trace : Matrix r r ℝ → ℝ) := by
    change Continuous fun M : Matrix r r ℝ ↦ ∑ i, M i i; fun_prop
  have hconj_cont : Continuous fun M : Matrix d d ℝ ↦ H + Vᵀ * M * V :=
    continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  let _ : NormedAlgebra ℝ (Matrix r r ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix r r ℝ) := .restrictScalars ℚ ℝ (Matrix r r ℝ)
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have hgf : (fun ω ↦ (NormedSpace.exp (H + Vᵀ * X ω * V)).trace) =ᵐ[μ]
      (g ∘ fun ω ↦ NormedSpace.exp (X ω)) := by
    filter_upwards [hXs] with ω hs
    simp only [g, Function.comp_apply, (Matrix.isHermitian_iff_isSymm.mpr hs).cfc_log_exp]
  have hexp_int : Integrable (fun ω ↦ NormedSpace.exp (X ω)) μ :=
    Integrable.of_bound
      ((NormedSpace.exp_continuous.measurable.comp_aemeasurable hXm).aestronglyMeasurable)
      (Real.exp b) (by
        filter_upwards [hXs, hXb] with ω hs hb
        have hsym := Matrix.isHermitian_iff_isSymm.mpr hs
        rw [← CFC.real_exp_eq_normedSpace_exp hsym.isSelfAdjoint]
        refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
        rw [Real.norm_of_nonneg (Real.exp_nonneg x)]
        rw [hsym.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
          rw [hsym.l2_opNorm_eq_norm_eigenvalues]
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm hsym.eigenvalues i :
            _ ≤ ‖X ω‖).trans hb)))
  have hY_meas : AEMeasurable (fun ω ↦ Vᵀ * X ω * V) μ :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const).measurable.comp_aemeasurable hXm
  have hY_symm : ∀ᵐ ω ∂μ, (Vᵀ * X ω * V).IsSymm := by
    filter_upwards [hXs] with ω hs
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hs.eq, Matrix.mul_assoc]
  have hY_bdd : ∀ᵐ ω ∂μ, ‖Vᵀ * X ω * V‖ ≤ ‖Vᵀ‖ * b * ‖V‖ := by
    filter_upwards [hXb] with ω hb
    calc ‖Vᵀ * X ω * V‖ ≤ ‖Vᵀ * X ω‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Vᵀ‖ * ‖X ω‖) * ‖V‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg _)
      _ ≤ ‖Vᵀ‖ * b * ‖V‖ := by gcongr
  have hHz := integrable_trace_exp_add_tc hH hY_meas hY_symm hY_bdd
  rw [integral_congr_ae hgf]
  exact (hconc.subset hS_sub hS_conv).le_map_integral
    (htr.comp_continuousOn (NormedSpace.exp_continuous.comp_continuousOn
      (hconj_cont.comp_continuousOn
        ((Matrix.contDiffOn_cfc_log (n := d) (𝕜 := ℝ) (k := 0)).continuousOn.mono hS_sub))))
    isClosed_Icc
    (by
      filter_upwards [hXs, hXb] with ω hs hb
      have hmem := Matrix.integral_exp_mem_Icc_real (μ := Measure.dirac ())
        (Z := fun _ : Unit ↦ X ω) aemeasurable_const
        (ae_of_all _ fun _ ↦ hs) (b := b) (ae_of_all _ fun _ ↦ hb)
      simpa only [integral_dirac] using hmem)
    hexp_int (hHz.congr hgf)

/-- **Lemma 2 (`\label{lma:expectation trace exp bound}`, Equations (49)–(50))**: for independent
bounded symmetric random tensors `X i` (`i ∈ s`), deterministic symmetric `A i` satisfying
`𝔼 exp(X i) ⪯ exp(A i)`, and an isometric projection `V` (`Vᵀ * V = 1`),
`𝔼 Tr exp(∑ i ∈ s, Vᵀ ⋆_M X i ⋆_M V) ≤ Tr exp(∑ i ∈ s, Vᵀ ⋆_M A i ⋆_M V)`. -/
theorem integral_trace_exp_sum_conjTranspose_le {ι : Type*} {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι} {b : ℝ}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm) (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b)
    {A : ι → Matrix d d ℝ} (hA_symm : ∀ i ∈ s, (A i).IsSymm)
    (hmgf : ∀ i ∈ s, ∫ ω, NormedSpace.exp (X i ω) ∂μ ≤ NormedSpace.exp (A i))
    (V : Matrix d r ℝ) (hV : Vᵀ * V = 1) :
    ∫ ω, (NormedSpace.exp (∑ i ∈ s, Vᵀ * X i ω * V)).trace ∂μ ≤
      (NormedSpace.exp (∑ i ∈ s, Vᵀ * A i * V)).trace := by
  let Z : ι → Ω → Matrix r r ℝ := fun i ω ↦ Vᵀ * X i ω * V
  have hZ_ind : iIndepFun Z μ :=
    hX_ind.comp (fun _ M ↦ Vᵀ * M * V) fun _ ↦
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hZ_meas (i : ι) : AEMeasurable (Z i) μ :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const).measurable.comp_aemeasurable (hX_meas i)
  have hZ_symm i (hi : i ∈ s) : ∀ᵐ ω ∂μ, (Z i ω).IsSymm := by
    filter_upwards [hX_symm i hi] with ω hω
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hω.eq]
    simp [Z, Matrix.mul_assoc]
  have hZ_bdd i (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ ‖Vᵀ‖ * b * ‖V‖ := by
    filter_upwards [hX_bdd i hi] with ω hb
    calc ‖Vᵀ * X i ω * V‖ ≤ ‖Vᵀ * X i ω‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Vᵀ‖ * ‖X i ω‖) * ‖V‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg _)
      _ ≤ ‖Vᵀ‖ * b * ‖V‖ := by gcongr
  suffices hgen : ∀ (H : Matrix r r ℝ), H.IsSymm →
      ∫ ω, (NormedSpace.exp (H + ∑ i ∈ s, Z i ω)).trace ∂μ ≤
        (NormedSpace.exp (H + ∑ i ∈ s, Vᵀ * A i * V)).trace by
    simpa only [zero_add] using hgen 0 Matrix.isSymm_zero
  classical
  induction s using Finset.induction with
  | empty => intro H _; simp
  | @insert a s' ha ih =>
    intro H hH
    have hXa_s := hX_symm a (Finset.mem_insert_self a s')
    have hXa_b := hX_bdd a (Finset.mem_insert_self a s')
    have hZa_s := hZ_symm a (Finset.mem_insert_self a s')
    have hZa_b := hZ_bdd a (Finset.mem_insert_self a s')
    have hZs' i hi := hZ_symm i (Finset.mem_insert_of_mem hi)
    have hZb' i hi := hZ_bdd i (Finset.mem_insert_of_mem hi)
    set Y : Ω → Matrix r r ℝ := fun ω ↦ ∑ i ∈ s', Z i ω
    have hYm := aemeasurable_finsetSum_tc hZ_meas s'
    have hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm := isSymm_sum_ae_tc s' hZs'
    have hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ (s'.card : ℝ) * (‖Vᵀ‖ * b * ‖V‖) := norm_sum_le_ae_tc s' hZb'
    have hpm := (show IndepFun Y (Z a) μ by
      simpa only [show (∑ j ∈ s', Z j) = Y from funext fun ω ↦ Finset.sum_apply ω s' Z] using
        hZ_ind.indepFun_finsetSum_of_notMem₀ hZ_meas ha).map_prod_eq_prod_map_map hYm (hZ_meas a)
    set F : Matrix r r ℝ × Matrix r r ℝ → ℝ := fun p ↦ (NormedSpace.exp (H + p.2 + p.1)).trace
    let _ : NormedAlgebra ℝ (Matrix r r ℝ) := Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix r r ℝ) := .restrictScalars ℚ ℝ (Matrix r r ℝ)
    have htr : Continuous (Matrix.trace : Matrix r r ℝ → ℝ) := by
      change Continuous fun M : Matrix r r ℝ ↦ ∑ i, M i i; fun_prop
    have hFc : Continuous F := htr.comp
      (NormedSpace.exp_continuous.comp ((continuous_const.add continuous_snd).add continuous_fst))
    have hFp : Integrable F ((μ.map Y).prod (μ.map (Z a))) := by
      rw [← hpm, integrable_map_measure hFc.aestronglyMeasurable (hYm.prodMk (hZ_meas a))]
      change Integrable (fun ω ↦ F (Y ω, Z a ω)) μ
      simp_rw [show ∀ ω, F (Y ω, Z a ω) = (NormedSpace.exp (H + (Z a ω + Y ω))).trace from
        fun _ ↦ by dsimp only [F]; rw [add_assoc]]
      exact integrable_trace_exp_add_tc hH ((hZ_meas a).add hYm)
        (by filter_upwards [hZa_s, hYs] with ω h1 h2; exact h1.add h2)
        (b := ‖Vᵀ‖ * b * ‖V‖ + (s'.card : ℝ) * (‖Vᵀ‖ * b * ‖V‖))
        (by filter_upwards [hZa_b, hYb] with ω h1 h2; linarith [norm_add_le (Z a ω) (Y ω)])
    have hinner (y : Matrix r r ℝ) :
        ∫ z, F (y, z) ∂(μ.map (Z a)) =
          ∫ ω₂, (NormedSpace.exp ((H + y) + Z a ω₂)).trace ∂μ := by
      have hc : Continuous fun z ↦ F (y, z) := hFc.comp (continuous_const.prodMk continuous_id)
      rw [integral_map (hZ_meas a) hc.aestronglyMeasurable]
      congr 1; ext ω₂; simp only [F, add_assoc, add_comm (Z a ω₂) y]
    set La : Matrix r r ℝ := Vᵀ * cfc Real.log (∫ ω, NormedSpace.exp (X a ω) ∂μ) * V
    have hLa_symm : La.IsSymm := by
      have hc : (cfc Real.log (∫ ω, NormedSpace.exp (X a ω) ∂μ)).IsSymm := by
        rw [← Matrix.isHermitian_iff_isSymm]
        exact Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hc.eq]
      simp [La, Matrix.mul_assoc]
    have hLa_le : La ≤ Vᵀ * A a * V := by
      have hlog_le : cfc Real.log (∫ ω, NormedSpace.exp (X a ω) ∂μ) ≤ A a := by
        have hpd := Matrix.posDef_integral_exp_real (hX_meas a) hXa_s hXa_b
        have hAaH := Matrix.isHermitian_iff_isSymm.mpr (hA_symm a (Finset.mem_insert_self a s'))
        exact (Matrix.cfc_log_le_cfc_log_of_le hpd (hmgf a (Finset.mem_insert_self a s'))).trans_eq
          hAaH.cfc_log_exp
      rw [Matrix.le_iff] at hlog_le ⊢
      have hV' : Vᴴ * V = 1 := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV
      have heq : Vᵀ * A a * V - La =
          Vᴴ * (A a - cfc Real.log (∫ ω, NormedSpace.exp (X a ω) ∂μ)) * V := by
        simp only [La, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]
      exact hlog_le.conjTranspose_mul_mul_same V
    have hVaA_symm : (Vᵀ * A a * V).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (hA_symm a (Finset.mem_insert_self a s')).eq, Matrix.mul_assoc]
    have hlhs : Integrable (fun ω₁ ↦ ∫ ω₂, (NormedSpace.exp ((H + Y ω₁) + Z a ω₂)).trace ∂μ) μ := by
      have hy := hFp.integral_prod_left
      rw [integrable_map_measure hy.aestronglyMeasurable hYm] at hy
      exact hy.congr (Filter.Eventually.of_forall fun ω₁ ↦ hinner (Y ω₁))
    calc ∫ ω, (NormedSpace.exp (H + ∑ i ∈ insert a s', Z i ω)).trace ∂μ
        = ∫ ω, F (Y ω, Z a ω) ∂μ := by
            congr 1; ext ω; simp only [F, Y, Finset.sum_insert ha, add_assoc]
      _ = ∫ y, (∫ z, F (y, z) ∂(μ.map (Z a))) ∂(μ.map Y) := by
            rw [← integral_map (hYm.prodMk (hZ_meas a)) hFc.aestronglyMeasurable, hpm,
              integral_prod F hFp]
      _ = ∫ ω₁, (∫ ω₂, (NormedSpace.exp ((H + Y ω₁) + Z a ω₂)).trace ∂μ) ∂μ := by
            rw [integral_map hYm hFp.integral_prod_left.aestronglyMeasurable]
            congr 1; ext ω₁; exact hinner (Y ω₁)
      _ ≤ ∫ ω₁, (NormedSpace.exp ((H + La) + Y ω₁)).trace ∂μ := by
            refine integral_mono_ae hlhs
              (integrable_trace_exp_add_tc (hH.add hLa_symm) hYm hYs hYb) ?_
            filter_upwards [hYs] with ω₁ hY₁
            simpa only [La, Z, add_assoc, add_comm (Y ω₁) La] using
              integral_trace_exp_add_conjTranspose_le (hH.add hY₁) V hV
                (hX_meas a) hXa_s hXa_b
      _ ≤ ∫ ω₁, (NormedSpace.exp ((H + Vᵀ * A a * V) + Y ω₁)).trace ∂μ := by
            refine integral_mono_ae
              (integrable_trace_exp_add_tc (hH.add hLa_symm) hYm hYs hYb)
              (integrable_trace_exp_add_tc (hH.add hVaA_symm) hYm hYs hYb) ?_
            filter_upwards [hYs] with ω₁ hY₁
            have hsym1 : ((H + La) + Y ω₁).IsHermitian :=
              Matrix.isHermitian_iff_isSymm.mpr ((hH.add hLa_symm).add hY₁)
            have hle1 : (H + La) + Y ω₁ ≤ (H + Vᵀ * A a * V) + Y ω₁ := by gcongr
            simpa only [RCLike.re_to_real] using
              Matrix.re_trace_exp_le_of_le (𝕜 := ℝ) hsym1 hle1
      _ ≤ (NormedSpace.exp ((H + Vᵀ * A a * V) + ∑ i ∈ s', Vᵀ * A i * V)).trace :=
            ih (fun i hi ↦ hX_symm i (Finset.mem_insert_of_mem hi))
              (fun i hi ↦ hX_bdd i (Finset.mem_insert_of_mem hi))
              (fun i hi ↦ hA_symm i (Finset.mem_insert_of_mem hi))
              (fun i hi ↦ hmgf i (Finset.mem_insert_of_mem hi))
              hZs' hZb' (H + Vᵀ * A a * V) (hH.add hVaA_symm)
      _ = (NormedSpace.exp (H + ∑ i ∈ insert a s', Vᵀ * A i * V)).trace := by
            rw [Finset.sum_insert ha, add_assoc]

/-- **Theorem 3 (`\label{thm:minmax Laplace TF}`, Equations (53)–(54))**: for independent bounded
symmetric random tensors `X i` (`i ∈ Fin N`), deterministic symmetric `A i`, and `f : ℝ → ℝ`
satisfying `𝔼 exp(t X i) ⪯ exp(f(t) A i)` for `t > 0`, for any `1 ≤ k ≤ card d`, `θ : ℝ`,
`t > 0`, and isometric compression `V : Matrix d (Fin (card d - k + 1)) ℝ` (`Vᵀ * V = 1`),
`Pr(λ_k(∑ i, X i) ≥ θ) ≤ e^{-tθ} Tr exp(f(t) ∑ i, Vᵀ ⋆_M A i ⋆_M V)`. -/
theorem prob_kthEigenvalue_sum_ge_le {N : ℕ} {X : Fin N → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {b : ℝ} (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b)
    {A : Fin N → Matrix d d ℝ} (hA_symm : ∀ i, (A i).IsSymm) {f : ℝ → ℝ}
    (hmgf : ∀ i : Fin N, ∀ t : ℝ, 0 < t →
      ∫ ω, NormedSpace.exp (t • X i ω) ∂μ ≤ NormedSpace.exp (f t • A i))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card d) (θ : ℝ)
    {t : ℝ} (ht : 0 < t)
    {V : Matrix d (Fin (Fintype.card d - k + 1)) ℝ} (hV : Vᵀ * V = 1) :
    μ.real {ω | θ ≤ kthEigenvalue (∑ i : Fin N, X i ω) k} ≤
      Real.exp (-t * θ) *
        (NormedSpace.exp (f t • ∑ i : Fin N, Vᵀ * A i * V)).trace := by
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i : Fin N, X i ω) μ :=
    aemeasurable_finsetSum_tc hX_meas Finset.univ
  have hsum_symm : ∀ᵐ ω ∂μ, (∑ i : Fin N, X i ω).IsSymm :=
    isSymm_sum_ae_tc Finset.univ fun i _ ↦ hX_symm i
  have hsum_bdd : ∀ᵐ ω ∂μ, ‖∑ i : Fin N, X i ω‖ ≤ (N : ℝ) * b := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      norm_sum_le_ae_tc Finset.univ fun i _ ↦ hX_bdd i
  have h1 := prob_kthEigenvalue_ge_le hsum_meas hsum_symm hsum_bdd hk1 hk2 θ ht hV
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
    (A := fun i ↦ f t • A i) (fun i _ ↦ (hA_symm i).smul (f t))
    (fun i _ ↦ hmgf i t ht) V hV
  have hrew : (fun ω ↦ (tensorExp (t • (Vᵀ * (∑ i : Fin N, X i ω) * V))).trace) =
      fun ω ↦ (NormedSpace.exp (∑ i ∈ Finset.univ, Vᵀ * (t • X i ω) * V)).trace := by
    ext ω
    rw [tensorExp_def]
    congr 2
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  have hsumA : (∑ i ∈ Finset.univ, Vᵀ * (f t • A i) * V) = f t • ∑ i : Fin N, Vᵀ * A i * V := by
    simp only [Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  rw [hrew] at h1
  rw [hsumA] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

end Subadditivity

end Papers.arxiv_2310_08700
