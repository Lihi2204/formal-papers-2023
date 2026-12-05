module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaimae Mezzat, Samir Kabbaj, Abdelkarim
   Bourouihia, "$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator",
   arXiv:2303.16057, https://arxiv.org/abs/2303.16057. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2303_16057.BAdjoint
import PaperLib.Analysis.GeneralizedFrame.Shift
import Mathlib.Analysis.PSeries

/-!
# Concrete $b$-Adjoint Examples and Sharpness Counterexamples

This module formalizes the sharpness counterexamples and worked examples of Section 2.3
(`main.tex` lines 737–815) of Chaimae Mezzat, Samir Kabbaj, and Abdelkarim Bourouihia,
*"$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator"* (`arXiv:2303.16057v1`), under
standard Lean axioms; general $b$-adjoint theory lives in `Papers.arxiv_2303_16057.BAdjoint`.

## Main declarations and source correspondence

* **Section 2.3 standing-assumption sharpness (`main.tex` line 668)**:
  `exists_isBOrthonormalBasis_summable_norm_finTwo`, `lpOneScalarBilinear`,
  `lpOneScalarBilinear_apply`, `denseRange_lpOneScalarBilinear`,
  `exists_isBOrthonormalBasis_not_exists_bAdjoint_lp_one`.
* **Example 7 (`main.tex` lines 737–759)**: `example2Bilinear`,
  `opNorm_example2Bilinear_le`, `bDual_example2Bilinear_apply`,
  `bLinearSpan_example2Bilinear_eq_top`, `example7OpU`, `example7PaperOpV`,
  `not_isBAdjoint_example7PaperOpV`, `example7OpV`, `isBAdjoint_example7`, `bAdjoint_example7`.
* **Example 8 (`main.tex` lines 761–792)**: `dense_lp_one_inter_two`,
  `example8Bilinear`, `opNorm_example8Bilinear_le`, `bDual_example8Bilinear_apply`,
  `example8LeftShift`, `opNorm_example8LeftShift_eq_one`, `L2ComplexSeq`, `example8RightShift`,
  `example8RightShift_bDual_example8LeftShift`, `not_exists_isBAdjoint_example8LeftShift`,
  `not_isBAdjoint_example8`, `lpOneLeftShift`, `opNorm_lpOneLeftShift_eq_one`,
  `isBAdjoint_lpOneLeftShift`, `bAdjoint_lpOneLeftShift`.
* **Remark 2.3 & Example 9 (`main.tex` lines 794–815)**: `example9Bilinear`,
  `bDual_example9Bilinear_apply`, `bLinearSpan_example9Bilinear_eq_top`, `example9OpV`,
  `not_exists_isBAdjoint_example9`, `exists_clm_not_exists_isBAdjoint`.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2303_16057

/-! ### Non-vacuity on finite index sets and $\ell^1(\mathbb{N}; \mathbb{C})$ sharpness analysis -/

section SharpnessAndLpOne

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def finTwoWitnessBilinear : Euc 2 →L[ℝ] Euc 2 →L[ℝ] Euc 4 :=
  (EuclideanSpace.proj 0).smulRight
    ((EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![1, 0, 0, 0]) +
      (EuclideanSpace.proj 1).smulRight (WithLp.toLp 2 ![0, 0, 1, 0])) +
  (EuclideanSpace.proj 1).smulRight
    ((EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![0, 1, 0, 0]) +
      (EuclideanSpace.proj 1).smulRight (WithLp.toLp 2 ![0, 0, 0, 1]))

private lemma finTwoWitnessBilinear_apply (h x : Euc 2) :
    finTwoWitnessBilinear h x =
      WithLp.toLp 2 ![h 0 * x 0, h 1 * x 0, h 0 * x 1, h 1 * x 1] := by
  ext i; fin_cases i <;> simp [finTwoWitnessBilinear]

private lemma bDual_finTwoWitnessBilinear (z : Euc 4) (x : Euc 2) :
    bDual finTwoWitnessBilinear z x =
      WithLp.toLp 2 ![x 0 * z 0 + x 1 * z 2, x 0 * z 1 + x 1 * z 3] := by
  symm; refine eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_four,
    finTwoWitnessBilinear_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Concrete finite-index non-vacuity witness on nontrivial multi-dimensional spaces
(`H = ℝ²`, `B = ℝ²`, `Z = ℝ⁴`, `ι = Fin 2`) simultaneously satisfying `IsBOrthonormalBasis`,
`Summable (fun i ↦ ‖x i‖)`, `bClosedSpan ℝ x = ⊤`, and `Dense (bLinearSpan b : Set Z)`. -/
theorem exists_isBOrthonormalBasis_summable_norm_finTwo :
    ∃ (b : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 4))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Dense (bLinearSpan b : Set (EuclideanSpace ℝ (Fin 4))) ∧
        bClosedSpan ℝ x = ⊤ ∧ IsBOrthonormalBasis b x ∧ Summable (fun i : Fin 2 ↦ ‖x i‖) := by
  let x : Fin 2 → Euc 2 := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have horth : IsBOrthonormal finTwoWitnessBilinear x := isBOrthonormal_iff.mpr fun h i j ↦ by
    rw [finTwoWitnessBilinear_apply, bDual_finTwoWitnessBilinear]
    ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [x]
  have hcomp : IsBComplete finTwoWitnessBilinear x := isBComplete_iff.mpr fun z hz ↦ by
    have h0 := hz 0; have h1 := hz 1
    rw [bDual_finTwoWitnessBilinear] at h0 h1
    have hz0 : z 0 = 0 := by simpa [x] using congrArg (fun v : Euc 2 ↦ v 0) h0
    have hz1 : z 1 = 0 := by simpa [x] using congrArg (fun v : Euc 2 ↦ v 1) h0
    have hz2 : z 2 = 0 := by simpa [x] using congrArg (fun v : Euc 2 ↦ v 0) h1
    have hz3 : z 3 = 0 := by simpa [x] using congrArg (fun v : Euc 2 ↦ v 1) h1
    ext k; rw [PiLp.zero_apply]; fin_cases k <;> assumption
  have hbasis : IsBOrthonormalBasis finTwoWitnessBilinear x :=
    horth.isBOrthonormalBasis_of_isBComplete hcomp
  have hspan_top : Submodule.span ℝ (Set.range x) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hy : y = y 0 • x 0 + y 1 • x 1 := by ext k; fin_cases k <;> simp [x]
    rw [hy]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hcl_top : bClosedSpan ℝ x = ⊤ := by
    rw [bClosedSpan_def, hspan_top]
    exact eq_top_iff.mpr ((le_refl ⊤).trans (Submodule.le_topologicalClosure ⊤))
  have hdense_x : Dense (Submodule.span ℝ (Set.range x) : Set (Euc 2)) := by
    rw [hspan_top]; exact dense_univ
  exact ⟨finTwoWitnessBilinear, x, (isBComplete_iff_dense_bLinearSpan hdense_x).mp hcomp,
    hcl_top, hbasis, summable_norm_of_finite x⟩

private lemma summable_norm_sq_le_sq_tsum {ι : Type*} {f : ι → ℝ} (hnonneg : ∀ i, 0 ≤ f i)
    (hf : Summable f) :
    Summable (fun i ↦ f i ^ 2) ∧ (∑' i, f i ^ 2) ≤ (∑' i, f i) ^ 2 := by
  let S : ℝ := ∑' i, f i
  have hsq_le : ∀ i, f i ^ 2 ≤ S * f i := fun i ↦ by
    calc f i ^ 2 = f i * f i := sq (f i)
      _ ≤ S * f i := mul_le_mul_of_nonneg_right (hf.le_tsum i fun j _ ↦ hnonneg j) (hnonneg i)
  have hsum_sq : Summable (fun i ↦ f i ^ 2) :=
    Summable.of_nonneg_of_le (fun i ↦ sq_nonneg (f i)) hsq_le (hf.mul_left S)
  exact ⟨hsum_sq,
    (hsum_sq.tsum_le_tsum hsq_le (hf.mul_left S)).trans_eq (by rw [tsum_mul_left, sq])⟩

private lemma summable_norm_sq_of_lp_one (y : lp (fun _ : ℕ ↦ ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) ∧ (∑' n : ℕ, ‖y n‖ ^ 2) ≤ ‖y‖ ^ 2 := by
  have h1 : (1 : ℝ≥0∞).toReal = (1 : ℕ) := by norm_num
  have hsum1 : Summable (fun n : ℕ ↦ ‖y n‖) := by
    simpa only [h1, Real.rpow_natCast, pow_one] using (lp.memℓp y).summable (by norm_num)
  have hnorm1 : ‖y‖ = ∑' n : ℕ, ‖y n‖ := by
    simpa only [h1, Real.rpow_natCast, pow_one] using
      lp.norm_rpow_eq_tsum (p := 1) (by norm_num) y
  obtain ⟨hsq, hle⟩ := summable_norm_sq_le_sq_tsum (fun n ↦ norm_nonneg (y n)) hsum1
  exact ⟨hsq, hle.trans_eq (by rw [hnorm1])⟩

private def lpOneToTwo : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨y, memℓp_gen (by
        have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
        simpa only [h2, Real.rpow_natCast] using (summable_norm_sq_of_lp_one y).1)⟩
      map_add' := fun _ _ ↦ lp.ext rfl
      map_smul' := fun _ _ ↦ lp.ext rfl }
    1 fun y ↦ by
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
      refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
      simp only [h2, Real.rpow_natCast, one_mul]; exact (summable_norm_sq_of_lp_one y).2

private lemma lpOneToTwo_apply (y : lp (fun _ : ℕ ↦ ℂ) 1) (n : ℕ) : lpOneToTwo y n = y n := by
  simp [lpOneToTwo]

private lemma lpOneToTwo_single (i : ℕ) (c : ℂ) :
    lpOneToTwo (lp.single 1 i c) = lp.single 2 i c :=
  lp.ext <| funext fun n ↦ by simp [lpOneToTwo_apply, lp.single_apply]

/-- Bounded scalar-sequence bilinear map `ℂ × ℓ¹(ℕ; ℂ) → ℓ²(ℕ; ℂ)` sending `(h, y)` to `h • y`
via the contractive inclusion `ℓ¹(ℕ; ℂ) ↪ ℓ²(ℕ; ℂ)`. -/
def lpOneScalarBilinear : ℂ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  mkBilinearCLM
    { toFun := fun h ↦
        { toFun := fun y ↦ h • lpOneToTwo y
          map_add' := fun y₁ y₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun c y ↦ by rw [map_smul, smul_comm]; rfl }
      map_add' := fun h₁ h₂ ↦ LinearMap.ext fun y ↦ add_smul h₁ h₂ (lpOneToTwo y)
      map_smul' := fun c h ↦ LinearMap.ext fun y ↦ mul_smul c h (lpOneToTwo y) }
    1 fun h y ↦ by
      have hop : ‖lpOneToTwo‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      calc ‖h • lpOneToTwo y‖ = ‖h‖ * ‖lpOneToTwo y‖ := norm_smul h (lpOneToTwo y)
        _ ≤ ‖h‖ * (‖lpOneToTwo‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (lpOneToTwo.le_opNorm y) (norm_nonneg h)
        _ ≤ ‖h‖ * (1 * ‖y‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hop (norm_nonneg y)) (norm_nonneg h)
        _ = 1 * ‖h‖ * ‖y‖ := by ring

private lemma lpOneScalarBilinear_eq_smul (h : ℂ) (y : lp (fun _ : ℕ ↦ ℂ) 1) :
    lpOneScalarBilinear h y = h • lpOneToTwo y := by simp [lpOneScalarBilinear]

@[simp, grind =] theorem lpOneScalarBilinear_apply (h : ℂ) (y : lp (fun _ : ℕ ↦ ℂ) 1) (n : ℕ) :
    lpOneScalarBilinear h y n = h * y n := by
  rw [lpOneScalarBilinear_eq_smul, lp.coeFn_smul, Pi.smul_apply, lpOneToTwo_apply, smul_eq_mul]

private lemma bDual_lpOneScalarBilinear (z : lp (fun _ : ℕ ↦ ℂ) 2)
    (y : lp (fun _ : ℕ ↦ ℂ) 1) : bDual lpOneScalarBilinear z y = ⟪lpOneToTwo y, z⟫_ℂ := by
  symm; refine eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_
  calc ⟪h, ⟪lpOneToTwo y, z⟫_ℂ⟫_ℂ
      = ⟪h • (1 : ℂ), ⟪lpOneToTwo y, z⟫_ℂ • (1 : ℂ)⟫_ℂ := by simp
    _ = starRingEnd ℂ h * (⟪lpOneToTwo y, z⟫_ℂ * ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ) := by
        rw [inner_smul_left, inner_smul_right]
    _ = starRingEnd ℂ h * ⟪lpOneToTwo y, z⟫_ℂ := by simp
    _ = ⟪h • lpOneToTwo y, z⟫_ℂ := (inner_smul_left _ _ _).symm
    _ = ⟪lpOneScalarBilinear h y, z⟫_ℂ := by rw [lpOneScalarBilinear_eq_smul]

private def lpOneBasis (i : ℕ) : lp (fun _ : ℕ ↦ ℂ) 1 := lp.single 1 i (1 : ℂ)

private lemma bDual_lpOneScalarBilinear_basis (z : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    bDual lpOneScalarBilinear z (lpOneBasis i) = z i := by
  rw [bDual_lpOneScalarBilinear, lpOneBasis, lpOneToTwo_single, lp.inner_single_left]
  calc ⟪(1 : ℂ), z i⟫_ℂ = ⟪(1 : ℂ), (z i) • (1 : ℂ)⟫_ℂ := by simp
    _ = z i * ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ := inner_smul_right _ _ _
    _ = z i := by simp

private lemma lpOneScalarBilinear_basis (h : ℂ) (i : ℕ) :
    lpOneScalarBilinear h (lpOneBasis i) = lp.single 2 i h :=
  lp.ext <| funext fun n ↦ by
    simp [lpOneBasis, lpOneScalarBilinear_apply, lp.single_apply, Pi.single_apply]

private lemma isBOrthonormalBasis_lpOneBasis :
    IsBOrthonormalBasis lpOneScalarBilinear lpOneBasis := by
  have horth : IsBOrthonormal lpOneScalarBilinear lpOneBasis :=
    isBOrthonormal_iff.mpr fun h i j ↦ by
      rw [lpOneScalarBilinear_basis, bDual_lpOneScalarBilinear_basis, lp.single_apply]
      split_ifs with hij
      · subst hij; simp
      · exact Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℂ) (Ne.symm hij) h
  have hcomp : IsBComplete lpOneScalarBilinear lpOneBasis :=
    isBComplete_iff.mpr fun z hz ↦ lp.ext <| funext fun i ↦ by
      rw [lp.coeFn_zero, Pi.zero_apply, ← bDual_lpOneScalarBilinear_basis]; exact hz i
  exact horth.isBOrthonormalBasis_of_isBComplete hcomp

private lemma bClosedSpan_lpOneBasis_eq_top : bClosedSpan ℂ lpOneBasis = ⊤ := by
  rw [eq_top_iff]; intro y _
  have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 1) ENNReal.one_ne_top y
  refine (isClosed_bClosedSpan ℂ lpOneBasis).mem_of_tendsto hs (Eventually.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hsmul : lp.single 1 i (y i) = (y i) • lpOneBasis i :=
    lp.ext <| funext fun n ↦ by simp [lpOneBasis, lp.single_apply, Pi.single_apply]
  rw [hsmul]; exact Submodule.smul_mem _ _ (mem_bClosedSpan_range lpOneBasis i)

private lemma mem_bClosedSpan_lpOneBasis (v : lp (fun _ : ℕ ↦ ℂ) 1) :
    v ∈ bClosedSpan ℂ lpOneBasis := by
  rw [bClosedSpan_lpOneBasis_eq_top]; trivial

private lemma lp_sum_single_eq {p : ℝ≥0∞} (s : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ s, lp.single p i (f i) : lp (fun _ : ℕ ↦ ℂ) p) n =
      ∑ i ∈ s, (Pi.single i (f i) : ℕ → ℂ) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih,
      lp.single_apply]

/-- The bounded bilinear map `lpOneScalarBilinear` has dense joint range in `ℓ²(ℕ; ℂ)`. -/
theorem denseRange_lpOneScalarBilinear :
    DenseRange (fun p : ℂ × lp (fun _ : ℕ ↦ ℂ) 1 ↦ lpOneScalarBilinear p.1 p.2) := by
  rw [denseRange_iff_closure_range]; refine Set.eq_univ_of_forall fun z ↦ ?_
  have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top z
  refine isClosed_closure.mem_of_tendsto hs (Eventually.of_forall fun s ↦ subset_closure ?_)
  refine ⟨(1, ∑ i ∈ s, lp.single 1 i (z i)), lp.ext <| funext fun n ↦ ?_⟩
  rw [lpOneScalarBilinear_apply, one_mul, lp_sum_single_eq, lp_sum_single_eq]

/-- Counterexample on `H = ℂ`, `B = ℓ¹(ℕ; ℂ)`, `Z = ℓ²(ℕ; ℂ)` showing that if
`Summable (fun i : ℕ ↦ ‖x i‖)` is dropped without requiring `IsBBessel`, a bounded operator `U`
on `bClosedSpan ℂ x = ⊤` for a $b$-orthonormal basis `x` with `DenseRange` bilinear map `b` can
simultaneously violate convergence of `∑ i, b (h i) (U x_i)` and admit no $b$-adjoint `V`. -/
theorem exists_isBOrthonormalBasis_not_exists_bAdjoint_lp_one :
    ∃ (b : ℂ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (x : ℕ → lp (fun _ : ℕ ↦ ℂ) 1)
      (U : bClosedSpan ℂ x →L[ℂ] bClosedSpan ℂ x),
      DenseRange (fun p : ℂ × lp (fun _ : ℕ ↦ ℂ) 1 ↦ b p.1 p.2) ∧
        IsBOrthonormalBasis b x ∧
        bClosedSpan ℂ x = ⊤ ∧
        (¬ ∃ V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
          ∀ (z : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ),
            bDual b (V z) (x i) = bDual b z (U (bClosedSpanElem x i) : lp (fun _ : ℕ ↦ ℂ) 1)) ∧
        (¬ ∃ V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
          IsBAdjointOn b (bClosedSpan ℂ x) U V) ∧
        (∃ (z : lp (fun _ : ℕ ↦ ℂ) 2) (h : ℕ → ℂ),
          HasSum (fun i ↦ b (h i) (x i)) z ∧
            ¬ Summable (fun i ↦ b (h i) (U (bClosedSpanElem x i) : lp (fun _ : ℕ ↦ ℂ) 1))) := by
  have h1_toReal : (1 : ℝ≥0∞).toReal = (1 : ℕ) := by norm_num
  have hsum_coord : ∀ y : lp (fun _ : ℕ ↦ ℂ) 1, Summable (fun n : ℕ ↦ ‖y n‖) := fun y ↦ by
    simpa only [h1_toReal, Real.rpow_natCast, pow_one] using (lp.memℓp y).summable (by norm_num)
  have hnorm1 : ∀ y : lp (fun _ : ℕ ↦ ℂ) 1, ‖y‖ = ∑' n : ℕ, ‖y n‖ := fun y ↦ by
    simpa only [h1_toReal, Real.rpow_natCast, pow_one] using
      lp.norm_rpow_eq_tsum (p := 1) (by norm_num) y
  let U₀ : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ (∑' n : ℕ, y n) • lpOneBasis 0
        map_add' := fun y₁ y₂ ↦ by
          rw [← add_smul, ← (hsum_coord y₁).of_norm.tsum_add (hsum_coord y₂).of_norm]; rfl
        map_smul' := fun c y ↦ by
          have hs := (hsum_coord y).of_norm
          have hsc : (∑' n : ℕ, (c • y) n) = c • ∑' n : ℕ, y n := (hs.hasSum.const_smul c).tsum_eq
          rw [hsc, smul_eq_mul, RingHom.id_apply, mul_smul] }
      1 fun y ↦ by
        have hnorm_e0 : ‖lpOneBasis 0‖ = 1 := by
          rw [lpOneBasis,
            lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 1) 0 (1 : ℂ),
            norm_one]
        calc ‖(∑' n : ℕ, y n) • lpOneBasis 0‖
            = ‖∑' n : ℕ, y n‖ * ‖lpOneBasis 0‖ := norm_smul _ _
          _ ≤ (∑' n : ℕ, ‖y n‖) * 1 := by
              rw [hnorm_e0]; gcongr; exact norm_tsum_le_tsum_norm (hsum_coord y)
          _ = 1 * ‖y‖ := by rw [← hnorm1 y]; ring
  let U : bClosedSpan ℂ lpOneBasis →L[ℂ] bClosedSpan ℂ lpOneBasis :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ ⟨U₀ y, mem_bClosedSpan_lpOneBasis (U₀ y)⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add U₀ (y₁ : lp (fun _ : ℕ ↦ ℂ) 1) y₂)
        map_smul' := fun c y ↦ Subtype.ext (map_smul U₀ c (y : lp (fun _ : ℕ ↦ ℂ) 1)) }
      ‖U₀‖ fun y ↦ U₀.le_opNorm (y : lp (fun _ : ℕ ↦ ℂ) 1)
  have hU_basis : ∀ i : ℕ, (U (bClosedSpanElem lpOneBasis i) : lp (fun _ : ℕ ↦ ℂ) 1) =
      lpOneBasis 0 := fun i ↦ by
    have h1 : (U (bClosedSpanElem lpOneBasis i) : lp (fun _ : ℕ ↦ ℂ) 1) =
        U₀ (bClosedSpanElem lpOneBasis i : lp (fun _ : ℕ ↦ ℂ) 1) := rfl
    rw [h1, coe_bClosedSpanElem]
    have h2 : U₀ (lpOneBasis i) = (∑' n : ℕ, (lpOneBasis i : ℕ → ℂ) n) • lpOneBasis 0 := rfl
    rw [h2]
    have hts : (∑' n : ℕ, (lpOneBasis i : ℕ → ℂ) n) = 1 := by
      rw [tsum_eq_single i]
      · simp [lpOneBasis]
      · intro n hni; simp [lpOneBasis, lp.single_apply, Pi.single_eq_of_ne hni]
    rw [hts, one_smul]
  have hno_V : ¬ ∃ V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ∀ (z : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ),
        bDual lpOneScalarBilinear (V z) (lpOneBasis i) =
          bDual lpOneScalarBilinear z
            (U (bClosedSpanElem lpOneBasis i) : lp (fun _ : ℕ ↦ ℂ) 1) := by
    rintro ⟨V, hV⟩
    let z₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
    have hconst : ∀ i : ℕ, V z₀ i = 1 := fun i ↦ by
      have hi := hV z₀ i
      rw [hU_basis i, bDual_lpOneScalarBilinear_basis, bDual_lpOneScalarBilinear_basis] at hi
      simpa [z₀] using hi
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    have hsum_V : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
      have hs := (lp.memℓp (V z₀)).summable (by norm_num)
      simpa [h2, hconst] using hs
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum_V.tendsto_atTop_zero)
  have hno_adjOn : ¬ ∃ V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsBAdjointOn lpOneScalarBilinear (bClosedSpan ℂ lpOneBasis) U V := by
    rw [exists_congr fun _ ↦ isBAdjointOn_bClosedSpan_iff]; exact hno_V
  have hdiv : ∃ (z : lp (fun _ : ℕ ↦ ℂ) 2) (h : ℕ → ℂ),
      HasSum (fun i ↦ lpOneScalarBilinear (h i) (lpOneBasis i)) z ∧
        ¬ Summable (fun i ↦ lpOneScalarBilinear (h i)
          (U (bClosedSpanElem lpOneBasis i) : lp (fun _ : ℕ ↦ ℂ) 1)) := by
    let h : ℕ → ℂ := fun n ↦ Complex.ofReal (((n + 1 : ℕ) : ℝ)⁻¹)
    have hnorm_h : ∀ n : ℕ, ‖h n‖ = ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
      change ‖Complex.ofReal (((n + 1 : ℕ) : ℝ)⁻¹)‖ = ((n + 1 : ℕ) : ℝ)⁻¹
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsq_sum : Summable (fun n : ℕ ↦ ‖h n‖ ^ 2) := by
      have hfun : (fun n : ℕ ↦ ‖h n‖ ^ 2) = fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
        funext fun n ↦ by rw [hnorm_h, inv_pow, one_div]
      rw [hfun]
      exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    have hs_z :=
      isBOrthonormalBasis_lpOneBasis.isBOrthonormal.summable_of_summable_norm_sq hsq_sum
    refine ⟨∑' i, lpOneScalarBilinear (h i) (lpOneBasis i), h, hs_z.hasSum, fun hsum_u ↦ ?_⟩
    have hsum_c : Summable h := by
      have hmap := (lpOneScalarBilinear.flip (lpOneBasis 0)).adjoint.summable hsum_u
      refine hmap.congr fun i ↦ ?_
      rw [hU_basis i, ← bDual_def]
      exact isBOrthonormalBasis_lpOneBasis.isBOrthonormal.bDual_self (h i) 0
    have hsum_r : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
      have hmap := Complex.reCLM.summable hsum_c
      refine hmap.congr fun n ↦ ?_
      change (Complex.ofReal (((n + 1 : ℕ) : ℝ)⁻¹)).re = ((n + 1 : ℕ) : ℝ)⁻¹
      exact Complex.ofReal_re _
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsum_r)
  exact ⟨lpOneScalarBilinear, lpOneBasis, U,
    denseRange_lpOneScalarBilinear, isBOrthonormalBasis_lpOneBasis,
    bClosedSpan_lpOneBasis_eq_top, hno_V, hno_adjOn, hdiv⟩

end SharpnessAndLpOne

/-! ### Finite-dimensional $b$-adjoint on $\mathbb{R}^4 \times \mathbb{R}^2 \to \mathbb{R}^3$ -/

section Example7

/-- The bounded bilinear map `ℝ⁴ × ℝ² → ℝ³` sending `(h, x)` to
`(h 0 * x 0, h 0 * x 1, h 1 * x 0)`. -/
def example2Bilinear :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj 0).smulRight
    ((EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![1, 0, 0]) +
      (EuclideanSpace.proj 1).smulRight (WithLp.toLp 2 ![0, 1, 0])) +
  (EuclideanSpace.proj 1).smulRight
    ((EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![0, 0, 1]))

@[simp, grind =] theorem example2Bilinear_apply (h : EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 2)) :
    example2Bilinear h x = WithLp.toLp 2 ![h 0 * x 0, h 0 * x 1, h 1 * x 0] := by
  ext i; fin_cases i <;> simp [example2Bilinear]

/-- Sharp bilinear norm bound `‖example2Bilinear‖ ≤ 1`. -/
theorem opNorm_example2Bilinear_le : ‖example2Bilinear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq : ‖example2Bilinear h x‖ ^ 2 ≤ (1 * ‖h‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, one_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_two,
      example2Bilinear_apply]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [sq_nonneg (h 1 * x 1), sq_nonneg (h 2 * x 0), sq_nonneg (h 2 * x 1),
      sq_nonneg (h 3 * x 0), sq_nonneg (h 3 * x 1)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Coordinate formula for `bDual example2Bilinear z x`:
`WithLp.toLp 2 ![x 0 * z 0 + x 1 * z 1, x 0 * z 2, 0, 0]`. -/
@[simp, grind =] theorem bDual_example2Bilinear_apply (z : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    bDual example2Bilinear z x =
      WithLp.toLp 2 ![x 0 * z 0 + x 1 * z 1, x 0 * z 2, 0, 0] := by
  symm; refine eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three,
    example2Bilinear_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]; ring

/-- `bLinearSpan example2Bilinear` equals the entire space `EuclideanSpace ℝ (Fin 3)`. -/
theorem bLinearSpan_example2Bilinear_eq_top : bLinearSpan example2Bilinear = ⊤ := by
  rw [eq_top_iff]; intro z _
  let e₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 0, 0]
  let f₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let f₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hz : z = z 0 • example2Bilinear e₀ f₀ + z 1 • example2Bilinear e₀ f₁ +
      z 2 • example2Bilinear e₁ f₀ := by ext k; fin_cases k <;> simp [e₀, e₁, f₀, f₁]
  rw [hz]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.smul_mem _ _ (apply_mem_bLinearSpan _ _ _))
      (Submodule.smul_mem _ _ (apply_mem_bLinearSpan _ _ _)))
    (Submodule.smul_mem _ _ (apply_mem_bLinearSpan _ _ _))

/-- The linear operator `U : ℝ² →L[ℝ] ℝ²` determined by `U(f₀) = f₀ + f₁` and `U(f₁) = 0`,
sending `x` to `(x 0, x 0)`. -/
def example7OpU : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![1, 1])

@[simp, grind =] theorem example7OpU_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example7OpU x = WithLp.toLp 2 ![x 0, x 0] := by
  ext i; fin_cases i <;> simp [example7OpU]

/-- The diagonal operator `z ↦ (z 0, 0, z 2)` on `ℝ³`, omitting the `z 1` contribution in the
first coordinate of `bDual example2Bilinear z (example7OpU x)`. -/
def example7PaperOpV : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![1, 0, 0]) +
  (EuclideanSpace.proj 2).smulRight (WithLp.toLp 2 ![0, 0, 1])

@[simp, grind =] theorem example7PaperOpV_apply (z : EuclideanSpace ℝ (Fin 3)) :
    example7PaperOpV z = WithLp.toLp 2 ![z 0, 0, z 2] := by
  ext i; fin_cases i <;> simp [example7PaperOpV]

/-- `example7PaperOpV` (`diag(1, 0, 1)`) is not a $b$-adjoint of `example7OpU` for
`example2Bilinear`, as witnessed at `x = (1, 0)` and `z = (0, 1, 0)`. -/
theorem not_isBAdjoint_example7PaperOpV :
    ¬ IsBAdjoint example2Bilinear example7OpU example7PaperOpV := by
  intro hadj
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0)
    (isBAdjoint_iff.mp hadj (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1, 0]))
  simp at h

/-- The true $b$-adjoint operator `V : ℝ³ →L[ℝ] ℝ³` of `example7OpU` for `example2Bilinear`,
given by `V(z) = (z 0 + z 1, 0, z 2)`. -/
def example7OpV : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![1, 0, 0]) +
  (EuclideanSpace.proj 1).smulRight (WithLp.toLp 2 ![1, 0, 0]) +
  (EuclideanSpace.proj 2).smulRight (WithLp.toLp 2 ![0, 0, 1])

@[simp, grind =] theorem example7OpV_apply (z : EuclideanSpace ℝ (Fin 3)) :
    example7OpV z = WithLp.toLp 2 ![z 0 + z 1, 0, z 2] := by
  ext i; fin_cases i <;> simp [example7OpV]

/-- `example7OpV` is a $b$-adjoint of `example7OpU` with respect to `example2Bilinear`. -/
theorem isBAdjoint_example7 : IsBAdjoint example2Bilinear example7OpU example7OpV := by
  refine isBAdjoint_iff.mpr fun x z ↦ ?_
  ext k; fin_cases k <;> simp; ring

/-- Canonical $b$-adjoint identification `bAdjoint example2Bilinear example7OpU = example7OpV`. -/
theorem bAdjoint_example7 : bAdjoint example2Bilinear example7OpU = example7OpV := by
  have hdense : Dense (bLinearSpan example2Bilinear : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [bLinearSpan_example2Bilinear_eq_top]; exact dense_univ
  exact bAdjoint_eq_of_isBAdjoint hdense isBAdjoint_example7

end Example7

/-! ### Unilateral shifts on sequence spaces ($\ell^2$, $\ell^\infty$, and $\ell^1$) -/

section Example8

/-- The intersection $\ell^2(\mathbb{N}; \mathbb{C}) \cap \ell^1(\mathbb{N}; \mathbb{C})$ is dense
in $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem dense_lp_one_inter_two : Dense {z : lp (fun _ : ℕ ↦ ℂ) 2 | Memℓp (z : ℕ → ℂ) 1} := by
  rw [dense_iff_closure_eq]; refine Set.eq_univ_of_forall fun z ↦ ?_
  have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top z
  refine isClosed_closure.mem_of_tendsto hs (Eventually.of_forall fun s ↦ subset_closure ?_)
  change Memℓp ((∑ i ∈ s, lp.single 2 i (z i) : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) 1
  have hcoe : ((∑ i ∈ s, lp.single 2 i (z i) : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) =
      ((∑ i ∈ s, lp.single 1 i (z i) : lp (fun _ : ℕ ↦ ℂ) 1) : ℕ → ℂ) := by
    ext n; rw [lp_sum_single_eq, lp_sum_single_eq]
  rw [hcoe]; exact lp.memℓp _

private lemma summable_mul_infty_sq (h : lp (fun _ : ℕ ↦ ℂ) 2) (y : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    Summable (fun n : ℕ ↦ ‖h n * y n‖ ^ 2) ∧
      (∑' n : ℕ, ‖h n * y n‖ ^ 2) ≤ (‖h‖ * ‖y‖) ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  have hsum_h : Summable (fun n : ℕ ↦ ‖h n‖ ^ 2) := by
    simpa only [h2, Real.rpow_natCast] using (lp.memℓp h).summable (by norm_num)
  have hnorm_h : ‖h‖ ^ 2 = ∑' n : ℕ, ‖h n‖ ^ 2 := by
    simpa only [h2, Real.rpow_natCast] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) h
  have hterm : ∀ n : ℕ, ‖h n * y n‖ ^ 2 ≤ ‖y‖ ^ 2 * ‖h n‖ ^ 2 := fun n ↦ by
    have hy_le : ‖y n‖ ≤ ‖y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero y n
    calc ‖h n * y n‖ ^ 2 = ‖h n‖ ^ 2 * ‖y n‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ ‖h n‖ ^ 2 * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_le 2) (sq_nonneg _)
      _ = ‖y‖ ^ 2 * ‖h n‖ ^ 2 := mul_comm _ _
  have hsum_hy : Summable (fun n : ℕ ↦ ‖h n * y n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (hsum_h.mul_left (‖y‖ ^ 2))
  exact ⟨hsum_hy, (hsum_hy.tsum_le_tsum hterm (hsum_h.mul_left (‖y‖ ^ 2))).trans_eq
    (by rw [tsum_mul_left, ← hnorm_h]; ring)⟩

private lemma memℓp_two_mul_infty (h : lp (fun _ : ℕ ↦ ℂ) 2) (y : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    Memℓp (fun n : ℕ ↦ h n * y n) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  exact memℓp_gen (by simpa only [h2, Real.rpow_natCast] using (summable_mul_infty_sq h y).1)

/-- Coordinatewise multiplication bilinear map
`φ : ℓ²(ℕ; ℂ) →L[ℂ] ℓ^∞(ℕ; ℂ) →L[ℂ] ℓ²(ℕ; ℂ)` sending `(h, y)` to `(h n * y n)_n`. -/
def example8Bilinear :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  mkBilinearCLM
    { toFun := fun h ↦
        { toFun := fun y ↦ ⟨fun n ↦ h n * y n, memℓp_two_mul_infty h y⟩
          map_add' := fun y₁ y₂ ↦ lp.ext <| funext fun n ↦ mul_add (h n) (y₁ n) (y₂ n)
          map_smul' := fun c y ↦ lp.ext <| funext fun n ↦ by
            change h n * (c * y n) = c * (h n * y n); ring }
      map_add' := fun h₁ h₂ ↦ LinearMap.ext fun y ↦
        lp.ext <| funext fun n ↦ add_mul (h₁ n) (h₂ n) (y n)
      map_smul' := fun c h ↦ LinearMap.ext fun y ↦
        lp.ext <| funext fun n ↦ mul_assoc c (h n) (y n) }
    1 fun h y ↦ by
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
      refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
      simp only [h2, Real.rpow_natCast, one_mul]; exact (summable_mul_infty_sq h y).2

@[simp, grind =] theorem example8Bilinear_apply (h : lp (fun _ : ℕ ↦ ℂ) 2)
    (y : lp (fun _ : ℕ ↦ ℂ) ⊤) (n : ℕ) : example8Bilinear h y n = h n * y n := by
  simp [example8Bilinear]

/-- Operator-norm bound `‖example8Bilinear‖ ≤ 1`. -/
theorem opNorm_example8Bilinear_le : ‖example8Bilinear‖ ≤ 1 :=
  opNorm_mkBilinearCLM_le _ zero_le_one _

/-- Coordinate formula `bDual example8Bilinear z y n = star (y n) * z n`. -/
@[simp, grind =] theorem bDual_example8Bilinear_apply (z : lp (fun _ : ℕ ↦ ℂ) 2)
    (y : lp (fun _ : ℕ ↦ ℂ) ⊤) (n : ℕ) : bDual example8Bilinear z y n = star (y n) * z n := by
  have hmem : Memℓp (fun k : ℕ ↦ star (y k) * z k) 2 := by
    let y_conj : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
      ⟨fun k ↦ star (y k), memℓp_infty ⟨‖y‖, by
        rintro _ ⟨k, rfl⟩; dsimp only; rw [norm_star]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero y k⟩⟩
    convert memℓp_two_mul_infty z y_conj using 1; ext k; exact mul_comm _ _
  let w : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ star (y k) * z k, hmem⟩
  have hw : w = bDual example8Bilinear z y := by
    refine eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext k
    simp only [w, example8Bilinear_apply, RCLike.inner_apply, map_mul, RCLike.star_def]; ring
  rw [← hw]

/-- The unilateral left shift `U : ℓ^∞(ℕ; ℂ) →L[ℂ] ℓ^∞(ℕ; ℂ)` sending `x` to `(x (n + 1))_n`. -/
def example8LeftShift : lp (fun _ : ℕ ↦ ℂ) ⊤ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1), memℓp_infty ⟨‖x‖, by
        rintro _ ⟨n, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + 1)⟩⟩
      map_add' := fun _ _ ↦ lp.ext rfl
      map_smul' := fun _ _ ↦ lp.ext rfl }
    1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + 1)

@[simp, grind =] theorem example8LeftShift_apply (x : lp (fun _ : ℕ ↦ ℂ) ⊤) (n : ℕ) :
    example8LeftShift x n = x (n + 1) := by simp [example8LeftShift]

/-- The operator norm of `example8LeftShift` on `ℓ^∞(ℕ; ℂ)` equals `1`. -/
theorem opNorm_example8LeftShift_eq_one : ‖example8LeftShift‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let e₁ : lp (fun _ : ℕ ↦ ℂ) ⊤ := lp.single ⊤ 1 (1 : ℂ)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) ENNReal.zero_lt_top 1 (1 : ℂ), norm_one]
  have h0 : 1 ≤ ‖example8LeftShift e₁‖ := by
    have hval : example8LeftShift e₁ 0 = 1 := by simp [e₁]
    calc (1 : ℝ) = ‖example8LeftShift e₁ 0‖ := by rw [hval, norm_one]
      _ ≤ ‖example8LeftShift e₁‖ :=
          lp.norm_apply_le_norm ENNReal.top_ne_zero (example8LeftShift e₁) 0
  calc (1 : ℝ) ≤ ‖example8LeftShift e₁‖ := h0
    _ ≤ ‖example8LeftShift‖ * ‖e₁‖ := example8LeftShift.le_opNorm e₁
    _ = ‖example8LeftShift‖ := by rw [he₁_norm, mul_one]

/-- The complex Hilbert sequence space $\ell^2(\mathbb{N}; \mathbb{C})$. -/
abbrev L2ComplexSeq := lp (fun _ : ℕ ↦ ℂ) 2

/-- The isometric unilateral right shift `V : ℓ²(ℕ; ℂ) →L[ℂ] ℓ²(ℕ; ℂ)` sending `z` to
`(0, z 0, z 1, ...)`. -/
def example8RightShift : L2ComplexSeq →L[ℂ] L2ComplexSeq :=
  InnerProductSpace.lpRightShift ℂ ℂ

theorem example8RightShift_def (z : lp (fun _ : ℕ ↦ ℂ) 2) :
    (example8RightShift z : ℕ → ℂ) = fun n ↦ match n with | 0 => 0 | n + 1 => z n :=
  InnerProductSpace.lpRightShift_def z

@[simp, grind =] theorem example8RightShift_apply_zero (z : lp (fun _ : ℕ ↦ ℂ) 2) :
    example8RightShift z 0 = 0 := InnerProductSpace.lpRightShift_apply_zero z

@[simp, grind =] theorem example8RightShift_apply_succ (z : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    example8RightShift z (n + 1) = z n := InnerProductSpace.lpRightShift_apply_succ z n

/-- Shifted-index identity for `example8Bilinear`: applying `example8RightShift` to
`bDual example8Bilinear z (example8LeftShift y)` yields
`bDual example8Bilinear (example8RightShift z) y`. -/
theorem example8RightShift_bDual_example8LeftShift (z : lp (fun _ : ℕ ↦ ℂ) 2)
    (y : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    example8RightShift (bDual example8Bilinear z (example8LeftShift y)) =
      bDual example8Bilinear (example8RightShift z) y := by
  ext (_ | n)
  · rw [example8RightShift_apply_zero, bDual_example8Bilinear_apply,
      example8RightShift_apply_zero, mul_zero]
  · rw [example8RightShift_apply_succ, bDual_example8Bilinear_apply,
      bDual_example8Bilinear_apply, example8LeftShift_apply, example8RightShift_apply_succ]

/-- `example8LeftShift` admits no $b$-adjoint `V : ℓ²(ℕ; ℂ) →L[ℂ] ℓ²(ℕ; ℂ)` with respect to
`example8Bilinear`, since at index `0` for `y = e₁` and `z = e₀` one has
`bDual φ (V z) y 0 = 0` whereas `bDual φ z (U y) 0 = 1`. -/
theorem not_exists_isBAdjoint_example8LeftShift :
    ¬ ∃ V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsBAdjoint example8Bilinear example8LeftShift V := by
  rintro ⟨V, hV⟩
  let y : lp (fun _ : ℕ ↦ ℂ) ⊤ := lp.single ⊤ 1 (1 : ℂ)
  let z : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have h0 := congrArg (fun w : lp (fun _ : ℕ ↦ ℂ) 2 ↦ w 0) (isBAdjoint_iff.mp hV y z)
  simp only [bDual_example8Bilinear_apply, example8LeftShift_apply] at h0; simp [y, z] at h0

/-- In particular, `example8RightShift` is not a $b$-adjoint of `example8LeftShift` for
`example8Bilinear`. -/
theorem not_isBAdjoint_example8 :
    ¬ IsBAdjoint example8Bilinear example8LeftShift example8RightShift :=
  fun h ↦ not_exists_isBAdjoint_example8LeftShift ⟨example8RightShift, h⟩

/-- The unilateral left shift `U : ℓ¹(ℕ; ℂ) →L[ℂ] ℓ¹(ℕ; ℂ)` sending `y` to `(y (n + 1))_n`. -/
def lpOneLeftShift : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨fun n ↦ y (n + 1), memℓp_gen (by
        have h1 : (1 : ℝ≥0∞).toReal = (1 : ℕ) := by norm_num
        have hs : Summable (fun n : ℕ ↦ ‖y n‖) := by
          simpa only [h1, Real.rpow_natCast, pow_one] using (lp.memℓp y).summable (by norm_num)
        simpa only [h1, Real.rpow_natCast, pow_one] using (summable_nat_add_iff 1).mpr hs)⟩
      map_add' := fun _ _ ↦ lp.ext rfl
      map_smul' := fun _ _ ↦ lp.ext rfl }
    1 fun y ↦ by
      have h1 : (1 : ℝ≥0∞).toReal = (1 : ℕ) := by norm_num
      have hs : Summable (fun n : ℕ ↦ ‖y n‖) := by
        simpa only [h1, Real.rpow_natCast, pow_one] using (lp.memℓp y).summable (by norm_num)
      have hnorm : ‖y‖ = ∑' n : ℕ, ‖y n‖ := by
        simpa only [h1, Real.rpow_natCast, pow_one] using
          lp.norm_rpow_eq_tsum (p := 1) (by norm_num) y
      refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
      simp only [h1, Real.rpow_natCast, pow_one, one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsplit := hs.tsum_eq_zero_add; linarith [norm_nonneg (y 0)]

@[simp, grind =] theorem lpOneLeftShift_apply (y : lp (fun _ : ℕ ↦ ℂ) 1) (n : ℕ) :
    lpOneLeftShift y n = y (n + 1) := by simp [lpOneLeftShift]

/-- The operator norm of `lpOneLeftShift` on `ℓ¹(ℕ; ℂ)` equals `1`. -/
theorem opNorm_lpOneLeftShift_eq_one : ‖lpOneLeftShift‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 1 := lp.single 1 1 (1 : ℂ)
  have he₁ : ‖e₁‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 1) 1 (1 : ℂ), norm_one]
  have hshift : lpOneLeftShift e₁ = lp.single 1 0 (1 : ℂ) :=
    lp.ext <| funext fun n ↦ by simp [e₁, lpOneLeftShift_apply, lp.single_apply, Pi.single_apply]
  have hnorm_shift : ‖lpOneLeftShift e₁‖ = 1 := by
    rw [hshift, lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 1) 0 (1 : ℂ),
      norm_one]
  have hle := lpOneLeftShift.le_opNorm e₁; rw [hnorm_shift, he₁, mul_one] at hle; exact hle

/-- Repaired infinite-dimensional unilateral-shift duality: for scalar-sequence multiplication
`lpOneScalarBilinear : ℂ →L[ℂ] ℓ¹(ℕ; ℂ) →L[ℂ] ℓ²(ℕ; ℂ)`, the right shift `example8RightShift` on
`ℓ²(ℕ; ℂ)` is the $b$-adjoint of the left shift `lpOneLeftShift` on `ℓ¹(ℕ; ℂ)`. -/
theorem isBAdjoint_lpOneLeftShift :
    IsBAdjoint lpOneScalarBilinear lpOneLeftShift example8RightShift := by
  refine isBAdjoint_iff.mpr fun y z ↦ ?_
  rw [bDual_lpOneScalarBilinear, bDual_lpOneScalarBilinear, example8RightShift,
    ← InnerProductSpace.inner_lpLeftShift_left]
  congr 1; ext n
  rw [InnerProductSpace.lpLeftShift_apply, lpOneToTwo_apply, lpOneToTwo_apply,
    lpOneLeftShift_apply]

/-- Canonical $b$-adjoint identification
`bAdjoint lpOneScalarBilinear lpOneLeftShift = example8RightShift`. -/
theorem bAdjoint_lpOneLeftShift :
    bAdjoint lpOneScalarBilinear lpOneLeftShift = example8RightShift :=
  (eq_bAdjoint_of_isBAdjoint_of_isBComplete isBOrthonormalBasis_lpOneBasis.isBComplete
    isBAdjoint_lpOneLeftShift).symm

end Example8

/-! ### Non-existence of a pre-image operator under the $b$-adjoint correspondence -/

section Example9

/-- The bounded bilinear map `ℝ³ × ℝ² → ℝ⁴` sending `(h, x)` to
`((h 0 + h 2) * x 0 + h 2 * x 1, (h 0 + h 2) * x 1 - h 2 * x 0, h 1 * x 0, h 1 * x 1)`. -/
def example9Bilinear :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj 0).smulRight
    ((EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![1, 0, 0, 0]) +
      (EuclideanSpace.proj 1).smulRight (WithLp.toLp 2 ![0, 1, 0, 0])) +
  (EuclideanSpace.proj 1).smulRight
    ((EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![0, 0, 1, 0]) +
      (EuclideanSpace.proj 1).smulRight (WithLp.toLp 2 ![0, 0, 0, 1])) +
  (EuclideanSpace.proj 2).smulRight
    ((EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![1, -1, 0, 0]) +
      (EuclideanSpace.proj 1).smulRight (WithLp.toLp 2 ![1, 1, 0, 0]))

@[simp, grind =] theorem example9Bilinear_apply (h : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    example9Bilinear h x = WithLp.toLp 2 ![(h 0 + h 2) * x 0 + h 2 * x 1,
      (h 0 + h 2) * x 1 - h 2 * x 0, h 1 * x 0, h 1 * x 1] := by
  ext i; fin_cases i <;> simp [example9Bilinear] <;> ring

/-- Coordinate formula for `bDual example9Bilinear z x`:
`WithLp.toLp 2 ![x 0 * z 0 + x 1 * z 1, x 0 * z 2 + x 1 * z 3,
  (x 0 + x 1) * z 0 + (x 1 - x 0) * z 1]`. -/
@[simp, grind =] theorem bDual_example9Bilinear_apply (z : EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 2)) :
    bDual example9Bilinear z x = WithLp.toLp 2 ![x 0 * z 0 + x 1 * z 1, x 0 * z 2 + x 1 * z 3,
      (x 0 + x 1) * z 0 + (x 1 - x 0) * z 1] := by
  symm; refine eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four,
    example9Bilinear_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]; ring

/-- `bLinearSpan example9Bilinear` equals the entire space `EuclideanSpace ℝ (Fin 4)`. -/
theorem bLinearSpan_example9Bilinear_eq_top : bLinearSpan example9Bilinear = ⊤ := by
  rw [eq_top_iff]; intro z _
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let f₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let f₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hz : z = z 0 • example9Bilinear e₀ f₀ + z 1 • example9Bilinear e₀ f₁ +
      z 2 • example9Bilinear e₁ f₀ + z 3 • example9Bilinear e₁ f₁ := by
    ext k; fin_cases k <;> simp [e₀, e₁, f₀, f₁]
  have hm := fun h f (c : ℝ) ↦ Submodule.smul_mem _ c (apply_mem_bLinearSpan example9Bilinear h f)
  rw [hz]; exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (hm e₀ f₀ (z 0)) (hm e₀ f₁ (z 1))) (hm e₁ f₀ (z 2))) (hm e₁ f₁ (z 3))

/-- The bounded linear operator `V : ℝ⁴ →L[ℝ] ℝ⁴` sending `u₀` to `u₁` and `u₁, u₂, u₃` to `0`,
i.e. `V(z) = (0, z 0, 0, 0)`. -/
def example9OpV : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![0, 1, 0, 0])

@[simp, grind =] theorem example9OpV_apply (z : EuclideanSpace ℝ (Fin 4)) :
    example9OpV z = WithLp.toLp 2 ![0, z 0, 0, 0] := by
  ext i; fin_cases i <;> simp [example9OpV]

/-- No bounded linear operator `U : ℝ² →L[ℝ] ℝ²` satisfies
`IsBAdjoint example9Bilinear U example9OpV`. -/
theorem not_exists_isBAdjoint_example9 :
    ¬ ∃ U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsBAdjoint example9Bilinear U example9OpV := by
  rintro ⟨U, hU⟩
  let f₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
    (isBAdjoint_iff.mp hU f₁ (WithLp.toLp 2 ![1, 0, 0, 0]))
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
    (isBAdjoint_iff.mp hU f₁ (WithLp.toLp 2 ![0, 0, 1, 0]))
  simp [f₁] at h0 h1; linarith

/-- Converse failure for the $b$-adjoint correspondence: even when `bLinearSpan b = ⊤`, there
exist a bounded bilinear map `b` and a bounded linear operator `V` on `Z` that is not the
$b$-adjoint of any bounded linear operator `U` on `B`. -/
theorem exists_clm_not_exists_isBAdjoint :
    ∃ (b : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 4))
      (V : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)),
      bLinearSpan b = ⊤ ∧
        ¬ ∃ U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), IsBAdjoint b U V :=
  ⟨example9Bilinear, example9OpV, bLinearSpan_example9Bilinear_eq_top,
    not_exists_isBAdjoint_example9⟩

end Example9

end Papers.arxiv_2303_16057
