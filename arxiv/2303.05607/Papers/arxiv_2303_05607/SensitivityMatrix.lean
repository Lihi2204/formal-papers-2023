module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "An Improved Data
   Augmentation Scheme for Model Predictive Control Policy Approximation", arXiv:2303.05607
   (v2), https://arxiv.org/abs/2303.05607v2, DOI: https://doi.org/10.1109/LCSYS.2023.3282383.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05607.SensitivityDefs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# KKT Jacobian Matrix, Nonsingularity, Sensitivity Identity, and Regularity of `compactKKTMap`

Matrix-level and differential-calculus foundations for the compact active KKT residual map in
Section II.A of `arXiv:2303.05607v2`:

1. **KKT Matrix Symmetry & Block Action**: `coordSecondDerivW_eq_hessianMatrix`, `kktMatrix_isSymm`,
   and explicit block actions `kktMatrix_mulVec_ofPrimalDual_apply{_w,_eq,_ineq,}`.
2. **Nonsingularity & Implicit Sensitivity Identity**: `kktMatrix_mulVec_eq_zero_imp`,
   `kktMatrix_isUnit_of_hasLICQ_hasSSOSC`, `kktMatrix_mul_sensitivityMatrix`, and
   `kktMatrix_mul_sensitivityMatrix_add_paramSensitivityMatrix` (`\eqref{Eq:SensitivityUpdate1}`).
3. **Smoothness & Fréchet Derivatives of `compactKKTMap`**: `contDiffAt_compactKKTMap_of_order`
   ($C^{k+1} \Rightarrow C^k$), `contDiffAt_compactKKTMap` ($C^2 \Rightarrow C^1$),
   `contDiffAt_compactKKTMap_two` ($C^3 \Rightarrow C^2$), `hasFDerivAt_compactKKTMap`, and
   `hasFDerivAt_compactKKTMap_state`.

## Source correspondence

Anchored to `main_PredCorrDataAug.tex` (`arXiv:2303.05607v2`,
lines 183–246): `\label{Eq:KKTcompact}`, and `\eqref{Eq:SensitivityUpdate1}`. See
`Papers/arxiv_2303_05607/README.md` for formalization notes.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2303_05607

/-! ### 1. KKT Matrix Symmetry and Block Action -/

section KKTMatrixProperties
variable {n_w n_p n_c n_g : ℕ}

private lemma sum_ofLp_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ s : Fin n, v.ofLp s • EuclideanSpace.single s (1 : ℝ) = v := by
  ext r; simp [Pi.single_apply]

private lemma fderiv_apply_eq_sum_coordDerivW (φ : EuclideanSpace ℝ (Fin n_w) → ℝ)
    (w dw : EuclideanSpace ℝ (Fin n_w)) :
    fderiv ℝ φ w dw = ∑ s : Fin n_w, coordDerivW φ w s * dw.ofLp s := by
  conv_lhs => rw [← sum_ofLp_smul_single dw]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, smul_eq_mul, coordDerivW_def, mul_comm]

private lemma fderiv_apply_eq_sum_coordDerivP (φ : EuclideanSpace ℝ (Fin n_p) → ℝ)
    (p dp : EuclideanSpace ℝ (Fin n_p)) :
    fderiv ℝ φ p dp = ∑ q : Fin n_p, coordDerivP φ p q * dp.ofLp q := by
  conv_lhs => rw [← sum_ofLp_smul_single dp]
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, smul_eq_mul, coordDerivP_def, mul_comm]

private lemma sum_mul_sum_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (c : ι → κ → ℝ) :
    ∑ x : ι, a x * ∑ y : κ, c x y * b y = ∑ y : κ, b y * ∑ x : ι, c x y * a x := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

private lemma sum_sum_mul_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : κ → ℝ) (b : ι → ℝ) (c : ι → κ → ℝ) :
    ∑ x : ι, (∑ y : κ, a y * c x y) * b x = ∑ y : κ, a y * ∑ x : ι, c x y * b x := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

private lemma hasFDerivAt_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x) (v : E) :
    HasFDerivAt (fun y ↦ fderiv ℝ φ y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private lemma contDiffAt_lagrangian_w (P : ParametricNLP n_w n_p n_c n_g)
    {w : EuclideanSpace ℝ (Fin n_w)} (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (hObj : ContDiffAt ℝ 2 (fun y ↦ P.obj y p) w)
    (hEq : ∀ i, ContDiffAt ℝ 2 (fun y ↦ P.eqCon i y p) w)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (fun y ↦ P.ineqCon j y p) w) :
    ContDiffAt ℝ 2 (fun y ↦ P.lagrangian y p lam mu) w :=
  (hObj.add (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hEq i))).add
    (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hIneq j))

/-- Under $C^2$ regularity at `w`, `coordSecondDerivW φ w r s` coincides with the `(r, s)` entry of
`Optimization.hessianMatrix φ w`. -/
theorem coordSecondDerivW_eq_hessianMatrix {φ : EuclideanSpace ℝ (Fin n_w) → ℝ}
    {w : EuclideanSpace ℝ (Fin n_w)} (hφ : ContDiffAt ℝ 2 φ w) (r s : Fin n_w) :
    coordSecondDerivW φ w r s = Optimization.hessianMatrix φ w r s := by
  rw [coordSecondDerivW_def, Optimization.hessianMatrix_apply]
  simp only [coordDerivW_def]
  rw [(hasFDerivAt_fderiv_apply hφ (EuclideanSpace.single r 1)).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hφ.isSymmSndFDerivAt (by norm_num) (EuclideanSpace.single s 1) (EuclideanSpace.single r 1)

/-- Symmetry of the KKT Jacobian matrix `kktMatrix P A w lam mu p` under $C^2$ regularity at `w`. -/
theorem kktMatrix_isSymm (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    {w : EuclideanSpace ℝ (Fin n_w)} (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (hObj : ContDiffAt ℝ 2 (fun y ↦ P.obj y p) w)
    (hEq : ∀ i, ContDiffAt ℝ 2 (fun y ↦ P.eqCon i y p) w)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (fun y ↦ P.ineqCon j y p) w) :
    (kktMatrix P A w lam mu p).IsSymm := by
  have hLag := contDiffAt_lagrangian_w P lam mu p hObj hEq hIneq
  ext row col
  rcases row with r | (i | j) <;> rcases col with s | (i' | j')
  · simp only [transpose_apply, kktMatrix_ww, coordSecondDerivW_eq_hessianMatrix hLag]
    exact congr_fun (congr_fun (Optimization.hessianMatrix_isSymm hLag) r) s
  all_goals simp

/-- Primal block row action of `kktMatrix` on `ofPrimalDual A dw dlam dmu`. -/
theorem kktMatrix_mulVec_ofPrimalDual_apply_w (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w dw : EuclideanSpace ℝ (Fin n_w)) (lam dlam : Fin n_c → ℝ)
    (mu dmu : Fin n_g → ℝ) (p : EuclideanSpace ℝ (Fin n_p)) (r : Fin n_w) :
    (kktMatrix P A w lam mu p *ᵥ (ofPrimalDual A dw dlam dmu).ofLp) (Sum.inl r) =
      (∑ s : Fin n_w, coordSecondDerivW (fun y ↦ P.lagrangian y p lam mu) w r s * dw.ofLp s) +
      (∑ i : Fin n_c, coordDerivW (fun y ↦ P.eqCon i y p) w r * dlam i) +
      (∑ j : {j : Fin n_g // j ∈ A}, coordDerivW (fun y ↦ P.ineqCon j.1 y p) w r * dmu j.1) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, kktMatrix_ww, kktMatrix_w_eq,
    kktMatrix_w_ineq, ofPrimalDual_apply_w, ofPrimalDual_apply_eq, ofPrimalDual_apply_ineq]
  ring

/-- Equality constraint block row action of `kktMatrix` on `ofPrimalDual A dw dlam dmu`. -/
theorem kktMatrix_mulVec_ofPrimalDual_apply_eq (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w dw : EuclideanSpace ℝ (Fin n_w)) (lam dlam : Fin n_c → ℝ)
    (mu dmu : Fin n_g → ℝ) (p : EuclideanSpace ℝ (Fin n_p)) (i : Fin n_c) :
    (kktMatrix P A w lam mu p *ᵥ (ofPrimalDual A dw dlam dmu).ofLp) (Sum.inr (Sum.inl i)) =
      ∑ s : Fin n_w, coordDerivW (fun y ↦ P.eqCon i y p) w s * dw.ofLp s := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Active inequality constraint block row action of `kktMatrix` on `ofPrimalDual A dw dlam dmu`. -/
theorem kktMatrix_mulVec_ofPrimalDual_apply_ineq (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w dw : EuclideanSpace ℝ (Fin n_w)) (lam dlam : Fin n_c → ℝ)
    (mu dmu : Fin n_g → ℝ) (p : EuclideanSpace ℝ (Fin n_p)) (j : {j : Fin n_g // j ∈ A}) :
    (kktMatrix P A w lam mu p *ᵥ (ofPrimalDual A dw dlam dmu).ofLp) (Sum.inr (Sum.inr j)) =
      ∑ s : Fin n_w, coordDerivW (fun y ↦ P.ineqCon j.1 y p) w s * dw.ofLp s := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Full coordinatewise block action of `kktMatrix` on `ofPrimalDual A dw dlam dmu`. -/
theorem kktMatrix_mulVec_ofPrimalDual_apply (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w dw : EuclideanSpace ℝ (Fin n_w)) (lam dlam : Fin n_c → ℝ)
    (mu dmu : Fin n_g → ℝ) (p : EuclideanSpace ℝ (Fin n_p)) (row : ActiveIndex n_w n_c A) :
    (kktMatrix P A w lam mu p *ᵥ (ofPrimalDual A dw dlam dmu).ofLp) row =
      match row with
      | Sum.inl r =>
        (∑ s : Fin n_w, coordSecondDerivW (fun y ↦ P.lagrangian y p lam mu) w r s * dw.ofLp s) +
        (∑ i : Fin n_c, coordDerivW (fun y ↦ P.eqCon i y p) w r * dlam i) +
        (∑ j : {j : Fin n_g // j ∈ A}, coordDerivW (fun y ↦ P.ineqCon j.1 y p) w r * dmu j.1)
      | Sum.inr (Sum.inl i) =>
        ∑ s : Fin n_w, coordDerivW (fun y ↦ P.eqCon i y p) w s * dw.ofLp s
      | Sum.inr (Sum.inr j) =>
        ∑ s : Fin n_w, coordDerivW (fun y ↦ P.ineqCon j.1 y p) w s * dw.ofLp s := by
  rcases row with r | (i | j)
  · exact kktMatrix_mulVec_ofPrimalDual_apply_w P A w dw lam dlam mu dmu p r
  · exact kktMatrix_mulVec_ofPrimalDual_apply_eq P A w dw lam dlam mu dmu p i
  · exact kktMatrix_mulVec_ofPrimalDual_apply_ineq P A w dw lam dlam mu dmu p j

end KKTMatrixProperties

/-! ### 2. Nonsingularity of KKT Matrix and Implicit Sensitivity Identity -/

section NonsingularAndSensitivity
variable {n_w n_p n_c n_g : ℕ}

/-- Kernel triviality of `kktMatrix P (P.activeFinset w p) w lam mu p` under $C^2$ regularity,
vanishing inactive multipliers, LICQ, and SSOSC. -/
theorem kktMatrix_mulVec_eq_zero_imp (P : ParametricNLP n_w n_p n_c n_g)
    {w : EuclideanSpace ℝ (Fin n_w)} {lam : Fin n_c → ℝ} {mu : Fin n_g → ℝ}
    {p : EuclideanSpace ℝ (Fin n_p)} (hObj : ContDiffAt ℝ 2 (fun y ↦ P.obj y p) w)
    (hEq : ∀ i, ContDiffAt ℝ 2 (fun y ↦ P.eqCon i y p) w)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (fun y ↦ P.ineqCon j y p) w)
    (hmu_inact : ∀ j ∉ P.activeFinset w p, mu j = 0)
    (hlicq : P.HasLICQ w p) (hssosc : P.HasSSOSC w lam mu p)
    {v : ActiveIndex n_w n_c (P.activeFinset w p) → ℝ}
    (hv : kktMatrix P (P.activeFinset w p) w lam mu p *ᵥ v = 0) :
    v = 0 := by
  let A := P.activeFinset w p
  let s : ActiveState n_w n_c A := WithLp.toLp 2 v
  let dw := stateW s; let dlam := stateLam s; let dmu := stateMu s
  have hsv : (ofPrimalDual A dw dlam dmu).ofLp = v := by rw [ofPrimalDual_toPrimalDual]
  rw [← hsv] at hv
  have heq0 : ∀ i : Fin n_c, fderiv ℝ (fun y ↦ P.eqCon i y p) w dw = 0 := fun i ↦ by
    have hi := congr_fun hv (Sum.inr (Sum.inl i))
    rwa [kktMatrix_mulVec_ofPrimalDual_apply_eq, ← fderiv_apply_eq_sum_coordDerivW] at hi
  have hineq0 : ∀ j : {j : Fin n_g // j ∈ A},
      fderiv ℝ (fun y ↦ P.ineqCon j.1 y p) w dw = 0 := fun j ↦ by
    have hj := congr_fun hv (Sum.inr (Sum.inr j))
    rwa [kktMatrix_mulVec_ofPrimalDual_apply_ineq, ← fderiv_apply_eq_sum_coordDerivW] at hj
  have hcone : dw ∈ P.criticalCone w p mu := by
    rw [Optimization.ParametricNLP.mem_criticalCone_iff]
    refine ⟨fun j hj ↦ (hineq0 ⟨j, (P.mem_activeFinset_iff).2 hj⟩).le, fun j hpos ↦ ?_, heq0⟩
    have hjA : j ∈ A := by
      by_contra hnot; rw [hmu_inact j hnot] at hpos; exact lt_irrefl 0 hpos
    exact hineq0 ⟨j, hjA⟩
  have hLag := contDiffAt_lagrangian_w P lam mu p hObj hEq hIneq
  have hquad :
      dw.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun y ↦ P.lagrangian y p lam mu) w *ᵥ dw.ofLp) =
        0 := by
    have hsum0 : ∑ r : Fin n_w, dw.ofLp r *
        (kktMatrix P A w lam mu p *ᵥ (ofPrimalDual A dw dlam dmu).ofLp) (Sum.inl r) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [congr_fun hv (Sum.inl r), Pi.zero_apply, mul_zero]
    simp only [kktMatrix_mulVec_ofPrimalDual_apply_w, mul_add, Finset.sum_add_distrib] at hsum0
    have h2 : ∑ r : Fin n_w, dw.ofLp r *
        ∑ i : Fin n_c, coordDerivW (fun y ↦ P.eqCon i y p) w r * dlam i = 0 := by
      rw [sum_mul_sum_comm]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← fderiv_apply_eq_sum_coordDerivW, heq0 i, mul_zero]
    have h3 : ∑ r : Fin n_w, dw.ofLp r *
        ∑ j : {j : Fin n_g // j ∈ A}, coordDerivW (fun y ↦ P.ineqCon j.1 y p) w r * dmu j.1 =
          0 := by
      rw [sum_mul_sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [← fderiv_apply_eq_sum_coordDerivW, hineq0 j, mul_zero]
    rw [h2, h3, add_zero, add_zero] at hsum0
    simpa only [dotProduct, mulVec, coordSecondDerivW_eq_hessianMatrix hLag] using hsum0
  have hdw0 : dw = 0 := by
    by_contra hne
    exact (((Optimization.ParametricNLP.hasSOSC_iff_hessianMatrix P w p lam mu).1 hssosc)
      dw hcone hne).ne' hquad
  have hcomb : (∑ i : Fin n_c, dlam i • fderiv ℝ (fun y ↦ P.eqCon i y p) w) +
      (∑ j : Fin n_g, dmu j • fderiv ℝ (fun y ↦ P.ineqCon j y p) w) = 0 := by
    ext dx
    rw [← sum_ofLp_smul_single dx]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      map_sum, map_smul, zero_apply, ← coordDerivW_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hr := congr_fun hv (Sum.inl r)
    rw [kktMatrix_mulVec_ofPrimalDual_apply_w] at hr
    simp only [hdw0, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hr
    have hsub : ∑ j : Fin n_g, dmu j * coordDerivW (fun y ↦ P.ineqCon j y p) w r =
        ∑ j : {j : Fin n_g // j ∈ A}, coordDerivW (fun y ↦ P.ineqCon j.1 y p) w r * dmu j.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n_g ↦ j ∈ A)]
      have hinact : ∑ j ∈ Finset.univ.filter (fun j : Fin n_g ↦ j ∉ A),
          dmu j * coordDerivW (fun y ↦ P.ineqCon j y p) w r = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [dmu, stateMu_notMem s (Finset.mem_filter.1 hj).2]
      rw [hinact, add_zero, Finset.sum_subtype (Finset.univ.filter (fun j : Fin n_g ↦ j ∈ A))
        (p := fun j : Fin n_g ↦ j ∈ A) (fun _ ↦ Finset.mem_filter_univ _)]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsub]
    calc (∑ i : Fin n_c, dlam i * coordDerivW (fun y ↦ P.eqCon i y p) w r) +
          (∑ j : {j : Fin n_g // j ∈ A}, coordDerivW (fun y ↦ P.ineqCon j.1 y p) w r * dmu j.1)
        = (∑ i : Fin n_c, coordDerivW (fun y ↦ P.eqCon i y p) w r * dlam i) +
          (∑ j : {j : Fin n_g // j ∈ A},
            coordDerivW (fun y ↦ P.ineqCon j.1 y p) w r * dmu j.1) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = 0 := hr
  obtain ⟨hdlam0, hdmu0⟩ :=
    (Optimization.ParametricNLP.hasLICQ_iff_forall_sum_eq_zero P w p).1 hlicq dlam dmu
      (fun j hj ↦ stateMu_notMem s (by simpa [A, P.mem_activeFinset_iff] using hj)) hcomb
  rw [← hsv]
  ext k; rcases k with r | (i | j)
  · exact congr_arg (fun z : EuclideanSpace ℝ (Fin n_w) ↦ z.ofLp r) hdw0
  · exact congr_fun hdlam0 i
  · simpa [dmu, stateMu_mem s j.2] using congr_fun hdmu0 j.1

/-- Nonsingularity (`IsUnit`) of `kktMatrix P (P.activeFinset w p) w lam mu p` at any point
satisfying $C^2$ regularity, vanishing inactive multipliers, LICQ, and SSOSC. -/
theorem kktMatrix_isUnit_of_hasLICQ_hasSSOSC (P : ParametricNLP n_w n_p n_c n_g)
    {w : EuclideanSpace ℝ (Fin n_w)} {lam : Fin n_c → ℝ} {mu : Fin n_g → ℝ}
    {p : EuclideanSpace ℝ (Fin n_p)} (hObj : ContDiffAt ℝ 2 (fun y ↦ P.obj y p) w)
    (hEq : ∀ i, ContDiffAt ℝ 2 (fun y ↦ P.eqCon i y p) w)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (fun y ↦ P.ineqCon j y p) w)
    (hmu_inact : ∀ j ∉ P.activeFinset w p, mu j = 0)
    (hlicq : P.HasLICQ w p) (hssosc : P.HasSSOSC w lam mu p) :
    IsUnit (kktMatrix P (P.activeFinset w p) w lam mu p) := by
  rw [← Matrix.isUnit_toLin'_iff, LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  exact kktMatrix_mulVec_eq_zero_imp P hObj hEq hIneq hmu_inact hlicq hssosc hv

/-- Matrix product `kktMatrix * sensitivityMatrix = -paramSensitivityMatrix` when `kktMatrix` is
nonsingular. -/
theorem kktMatrix_mul_sensitivityMatrix (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ)
    (mu : Fin n_g → ℝ) (p : EuclideanSpace ℝ (Fin n_p))
    (hunit : IsUnit (kktMatrix P A w lam mu p)) :
    kktMatrix P A w lam mu p * sensitivityMatrix P A w lam mu p =
      -paramSensitivityMatrix P A w lam mu p := by
  rw [sensitivityMatrix_def, Matrix.mul_neg]; congr 1
  exact Matrix.mul_nonsing_inv_cancel_left (kktMatrix P A w lam mu p)
    (paramSensitivityMatrix P A w lam mu p) ((Matrix.isUnit_iff_isUnit_det _).1 hunit)

/-- Implicit function linear equation `M * H + N = 0` (`\eqref{Eq:SensitivityUpdate1}`). -/
theorem kktMatrix_mul_sensitivityMatrix_add_paramSensitivityMatrix
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (hunit : IsUnit (kktMatrix P A w lam mu p)) :
    kktMatrix P A w lam mu p * sensitivityMatrix P A w lam mu p +
      paramSensitivityMatrix P A w lam mu p = 0 := by
  rw [kktMatrix_mul_sensitivityMatrix P A w lam mu p hunit, neg_add_cancel]

end NonsingularAndSensitivity

/-! ### 3. Regularity and Fréchet Derivatives of `compactKKTMap` -/

section CompactKKTCalculus
variable {n_w n_p n_c n_g : ℕ}

private noncomputable def stateWCLM (A : Finset (Fin n_g)) :
    ActiveState n_w n_c A →L[ℝ] EuclideanSpace ℝ (Fin n_w) :=
  LinearMap.toContinuousLinearMap
    { toFun := stateW, map_add' := stateW_add, map_smul' := stateW_smul }

private noncomputable def stateLamCLM (A : Finset (Fin n_g)) :
    ActiveState n_w n_c A →L[ℝ] (Fin n_c → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := stateLam, map_add' := stateLam_add, map_smul' := stateLam_smul }

private noncomputable def stateMuACLM (A : Finset (Fin n_g)) :
    ActiveState n_w n_c A →L[ℝ] ({j : Fin n_g // j ∈ A} → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := stateMuA, map_add' := stateMuA_add, map_smul' := stateMuA_smul }

private noncomputable def wpCLM (A : Finset (Fin n_g)) :
    EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A →L[ℝ]
      EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) :=
  ((stateWCLM A).comp (ContinuousLinearMap.snd ℝ _ _)).prod (ContinuousLinearMap.fst ℝ _ _)

private lemma diffAt_w_of_contDiffAt {φ : EuclideanSpace ℝ (Fin n_w) ×
      EuclideanSpace ℝ (Fin n_p) → ℝ} {w : EuclideanSpace ℝ (Fin n_w)}
    {p : EuclideanSpace ℝ (Fin n_p)} {m : WithTop ℕ∞} (hm : m ≠ 0)
    (hφ : ContDiffAt ℝ m φ (w, p)) : DifferentiableAt ℝ (fun x ↦ φ (x, p)) w :=
  DifferentiableAt.comp (x := w) (g := φ) (f := fun x : EuclideanSpace ℝ (Fin n_w) ↦ (x, p))
    (hφ.differentiableAt hm) (differentiableAt_id.prodMk (differentiableAt_const p))

private lemma fderiv_partialW_eq {φ : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ}
    {z : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p)} (hz : DifferentiableAt ℝ φ z)
    (v : EuclideanSpace ℝ (Fin n_w)) :
    fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 v = fderiv ℝ φ z (v, 0) := by
  have hcomp : HasFDerivAt (fun x ↦ φ (x, z.2))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ _ _)) z.1 :=
    hz.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

private lemma coordDerivW_lagrangian_eq_sum (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ)
    (mu : Fin n_g → ℝ) (p : EuclideanSpace ℝ (Fin n_p))
    (hObj : DifferentiableAt ℝ (fun x ↦ P.obj x p) w)
    (hEq : ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) w)
    (hIneq : ∀ j, DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) w)
    (hmu_inact : ∀ j ∉ A, mu j = 0) (r : Fin n_w) :
    coordDerivW (fun x ↦ P.lagrangian x p lam mu) w r =
      coordDerivW (fun x ↦ P.obj x p) w r +
        (∑ i : Fin n_c, lam i * coordDerivW (fun x ↦ P.eqCon i x p) w r) +
        (∑ j : {j : Fin n_g // j ∈ A}, mu j.1 * coordDerivW (fun x ↦ P.ineqCon j.1 x p) w r) := by
  rw [← lagrangianGrad_ofLp_eq_coordDerivW,
    P.lagrangianGrad_eq_gradient_add _ _ _ _ hObj hEq hIneq]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    ← coordDerivW_eq_gradient_apply]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n_g ↦ j ∈ A)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n_g ↦ j ∉ A),
      mu j * coordDerivW (fun x ↦ P.ineqCon j x p) w r = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hmu_inact j (Finset.mem_filter.1 hj).2, zero_mul]
  rw [hzero, add_zero, Finset.sum_subtype (Finset.univ.filter (fun j : Fin n_g ↦ j ∈ A))
    (p := fun j : Fin n_g ↦ j ∈ A) (fun _ ↦ Finset.mem_filter_univ _)]

private lemma eventually_contDiffAt_nlp_of_order (P : ParametricNLP n_w n_p n_c n_g)
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {p₀ : EuclideanSpace ℝ (Fin n_p)} (k : ℕ)
    (hObj : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) P.objUncurry (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (P.eqConUncurry i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (P.ineqConUncurry j) (w₀, p₀)) :
    ∀ᶠ z in 𝓝 (w₀, p₀), ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) P.objUncurry z ∧
      (∀ i, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (P.eqConUncurry i) z) ∧
      (∀ j, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (P.ineqConUncurry j) z) := by
  have hne : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by simp
  exact (hObj.eventually hne).and ((Filter.eventually_all.2 fun i ↦ (hEq i).eventually hne).and
    (Filter.eventually_all.2 fun j ↦ (hIneq j).eventually hne))

private lemma eventuallyEq_compactKKTMap_w (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} (lam₀ : Fin n_c → ℝ)
    (mu₀ : Fin n_g → ℝ) {p₀ : EuclideanSpace ℝ (Fin n_p)} (k : ℕ) (r : Fin n_w)
    (hObj : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) P.objUncurry (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (P.eqConUncurry i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (P.ineqConUncurry j) (w₀, p₀)) :
    (fun z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A ↦
      (compactKKTMap P A z.2 z.1).ofLp (Sum.inl r)) =ᶠ[𝓝 (p₀, ofPrimalDual A w₀ lam₀ mu₀)]
    fun z ↦ coordDerivW (fun x ↦ P.obj x z.1) (stateW z.2) r +
      (∑ i : Fin n_c, stateLam z.2 i * coordDerivW (fun x ↦ P.eqCon i x z.1) (stateW z.2) r) +
      (∑ j : {j : Fin n_g // j ∈ A},
        stateMuA z.2 j * coordDerivW (fun x ↦ P.ineqCon j.1 x z.1) (stateW z.2) r) := by
  have hwp0 : wpCLM A (p₀, ofPrimalDual A w₀ lam₀ mu₀) = (w₀, p₀) := by
    ext <;> simp [wpCLM, stateWCLM]
  have hnb0 := eventually_contDiffAt_nlp_of_order P k hObj hEq hIneq
  rw [← hwp0] at hnb0
  have hne0 : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  filter_upwards [((wpCLM A).continuous.tendsto _).eventually hnb0] with z ⟨ho, he, hi⟩
  rw [compactKKTMap_apply_w, gradient_lagrangian_ofLp_eq_coordDerivW,
    coordDerivW_lagrangian_eq_sum P A (stateW z.2) (stateLam z.2) (stateMu z.2) z.1
      (diffAt_w_of_contDiffAt hne0 ho) (fun i ↦ diffAt_w_of_contDiffAt hne0 (he i))
      (fun j ↦ diffAt_w_of_contDiffAt hne0 (hi j)) (fun _ hj ↦ stateMu_notMem z.2 hj) r]
  have hmu_z : ∀ j : {j : Fin n_g // j ∈ A}, stateMu z.2 j.1 = stateMuA z.2 j :=
    fun j ↦ stateMu_mem z.2 j.2
  simp only [hmu_z]

private lemma contDiffAt_partialW_fderiv_of_order {φ : EuclideanSpace ℝ (Fin n_w) ×
      EuclideanSpace ℝ (Fin n_p) → ℝ} {w₀ : EuclideanSpace ℝ (Fin n_w)}
    {p₀ : EuclideanSpace ℝ (Fin n_p)} {k : ℕ}
    (hφ : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ (w₀, p₀))
    (v : EuclideanSpace ℝ (Fin n_w)) :
    ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun z : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) ↦
        fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 v) (w₀, p₀) := by
  have hev : (fun z : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) ↦
      fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 v) =ᶠ[𝓝 (w₀, p₀)] fun z ↦ fderiv ℝ φ z (v, 0) := by
    filter_upwards [(hφ.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)]
      with z hz using fderiv_partialW_eq hz v
  exact ((ContinuousLinearMap.apply ℝ ℝ (v, (0 : EuclideanSpace ℝ (Fin n_p)))).contDiff.contDiffAt
    |>.comp (w₀, p₀) (hφ.fderiv_right (m := (k : WithTop ℕ∞)) (by norm_cast))).congr_of_eventuallyEq
      hev

private lemma hasFDerivAt_partialW_fderiv {φ : EuclideanSpace ℝ (Fin n_w) ×
      EuclideanSpace ℝ (Fin n_p) → ℝ} {w₀ : EuclideanSpace ℝ (Fin n_w)}
    {p₀ : EuclideanSpace ℝ (Fin n_p)} (hφ : ContDiffAt ℝ 2 φ (w₀, p₀)) (r : Fin n_w) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) ↦
        coordDerivW (fun x ↦ φ (x, z.2)) z.1 r)
      ((ContinuousLinearMap.apply ℝ ℝ
          ((EuclideanSpace.single r (1 : ℝ)), (0 : EuclideanSpace ℝ (Fin n_p)))).comp
        (fderiv ℝ (fderiv ℝ φ) (w₀, p₀))) (w₀, p₀) := by
  have hev : (fun z : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) ↦
      coordDerivW (fun x ↦ φ (x, z.2)) z.1 r) =ᶠ[𝓝 (w₀, p₀)]
      fun z ↦ fderiv ℝ φ z (EuclideanSpace.single r 1, 0) := by
    filter_upwards [(hφ.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with z hz using fderiv_partialW_eq hz (EuclideanSpace.single r 1)
  exact (hasFDerivAt_fderiv_apply hφ (EuclideanSpace.single r 1, 0)).congr_of_eventuallyEq hev

/-- Joint $C^{k+1}$ regularity of `(obj, eqCon, ineqCon)` at `(w₀, p₀)` implies $C^k$ regularity of
`(p, s) ↦ compactKKTMap P A s p` at `(p₀, ofPrimalDual A w₀ lam₀ mu₀)`. -/
theorem contDiffAt_compactKKTMap_of_order (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} (lam₀ : Fin n_c → ℝ)
    (mu₀ : Fin n_g → ℝ) {p₀ : EuclideanSpace ℝ (Fin n_p)} (k : ℕ)
    (hObj : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) P.objUncurry (w₀, p₀))
    (hEq : ∀ i, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (P.eqConUncurry i) (w₀, p₀))
    (hIneq : ∀ j, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (P.ineqConUncurry j) (w₀, p₀)) :
    ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A ↦ compactKKTMap P A z.2 z.1)
      (p₀, ofPrimalDual A w₀ lam₀ mu₀) := by
  let s₀ := ofPrimalDual A w₀ lam₀ mu₀
  have hwp0 : wpCLM A (p₀, s₀) = (w₀, p₀) := by ext <;> simp [wpCLM, stateWCLM, s₀]
  have hle : (k : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
  have hToLp : ContDiff ℝ (k : WithTop ℕ∞)
      (WithLp.toLp 2 : (ActiveIndex n_w n_c A → ℝ) → ActiveState n_w n_c A) :=
    (WithLp.linearEquiv 2 ℝ (ActiveIndex n_w n_c A → ℝ)).symm.toContinuousLinearMap.contDiff
  have hpart : ∀ {φ : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ} (r : Fin n_w),
      ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ (w₀, p₀) →
      ContDiffAt ℝ (k : WithTop ℕ∞)
        (fun z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A ↦
          coordDerivW (fun x ↦ φ (x, z.1)) (stateW z.2) r) (p₀, s₀) := fun r hφ ↦
    ContDiffAt.comp (f := wpCLM A) (p₀, s₀)
      (by rw [hwp0]; exact contDiffAt_partialW_fderiv_of_order hφ (EuclideanSpace.single r 1))
      (wpCLM A).contDiff.contDiffAt
  refine hToLp.contDiffAt.comp (p₀, s₀) (contDiffAt_pi.2 fun row ↦ ?_)
  rcases row with r | (i | j)
  · refine ContDiffAt.congr_of_eventuallyEq ?_
      (eventuallyEq_compactKKTMap_w P A lam₀ mu₀ k r hObj hEq hIneq)
    refine ((hpart r hObj).add (ContDiffAt.sum fun i _ ↦ ?_)).add (ContDiffAt.sum fun j _ ↦ ?_)
    · let lamCLM : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj i).comp ((stateLamCLM A).comp (ContinuousLinearMap.snd ℝ _ _))
      exact lamCLM.contDiff.contDiffAt.mul (hpart r (hEq i))
    · let muCLM : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {j : Fin n_g // j ∈ A} ↦ ℝ) j).comp
          ((stateMuACLM A).comp (ContinuousLinearMap.snd ℝ _ _))
      exact muCLM.contDiff.contDiffAt.mul (hpart r (hIneq j.1))
  · exact (ContDiffAt.comp (g := P.eqConUncurry i) (f := wpCLM A) (p₀, s₀)
      (by rw [hwp0]; exact hEq i) (wpCLM A).contDiff.contDiffAt).of_le hle
  · exact (ContDiffAt.comp (g := P.ineqConUncurry j.1) (f := wpCLM A) (p₀, s₀)
      (by rw [hwp0]; exact hIneq j.1) (wpCLM A).contDiff.contDiffAt).of_le hle

/-- Joint $C^2$ regularity of `P` at `(w₀, p₀)` implies $C^1$ regularity of `compactKKTMap`. -/
theorem contDiffAt_compactKKTMap (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} (lam₀ : Fin n_c → ℝ)
    (mu₀ : Fin n_g → ℝ) {p₀ : EuclideanSpace ℝ (Fin n_p)} (hC2 : P.HasC2Regularity w₀ p₀) :
    ContDiffAt ℝ 1
      (fun z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A ↦ compactKKTMap P A z.2 z.1)
      (p₀, ofPrimalDual A w₀ lam₀ mu₀) :=
  contDiffAt_compactKKTMap_of_order P A lam₀ mu₀ 1 hC2.1 hC2.2.1 hC2.2.2

/-- Joint $C^3$ regularity of `P` at `(w₀, p₀)` implies $C^2$ regularity of `compactKKTMap`. -/
theorem contDiffAt_compactKKTMap_two (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} (lam₀ : Fin n_c → ℝ)
    (mu₀ : Fin n_g → ℝ) {p₀ : EuclideanSpace ℝ (Fin n_p)} (hC3 : P.HasC3Regularity w₀ p₀) :
    ContDiffAt ℝ 2
      (fun z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A ↦ compactKKTMap P A z.2 z.1)
      (p₀, ofPrimalDual A w₀ lam₀ mu₀) :=
  contDiffAt_compactKKTMap_of_order P A lam₀ mu₀ 2 hC3.1 hC3.2.1 hC3.2.2

private lemma fderiv_prod_split {φ : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hφ : DifferentiableAt ℝ φ (w₀, p₀)) (dw : EuclideanSpace ℝ (Fin n_w))
    (dp : EuclideanSpace ℝ (Fin n_p)) :
    fderiv ℝ φ (w₀, p₀) (dw, dp) =
      fderiv ℝ (fun x ↦ φ (x, p₀)) w₀ dw + fderiv ℝ (fun y ↦ φ (w₀, y)) p₀ dp := by
  have hv : (dw, dp) = (dw, 0) + (0, dp) := by ext <;> simp
  rw [hv, map_add]
  have h1 := hφ.hasFDerivAt.comp w₀ ((hasFDerivAt_id (𝕜 := ℝ) w₀).prodMk (hasFDerivAt_const p₀ w₀))
  have h2 := hφ.hasFDerivAt.comp p₀ ((hasFDerivAt_const w₀ p₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) p₀))
  exact congrArg₂ (· + ·) (congrArg (fun L ↦ L dw) h1.fderiv).symm
    (congrArg (fun L ↦ L dp) h2.fderiv).symm

private lemma sndFDeriv_prod_split {φ : EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hφ : ContDiffAt ℝ 2 φ (w₀, p₀)) (r : Fin n_w) (dw : EuclideanSpace ℝ (Fin n_w))
    (dp : EuclideanSpace ℝ (Fin n_p)) :
    fderiv ℝ (fderiv ℝ φ) (w₀, p₀) (dw, dp) (EuclideanSpace.single r 1, 0) =
      (∑ s : Fin n_w, coordSecondDerivW (fun x ↦ φ (x, p₀)) w₀ r s * dw.ofLp s) +
      (∑ q : Fin n_p,
        coordDerivP (fun y ↦ coordDerivW (fun x ↦ φ (x, y)) w₀ r) p₀ q * dp.ofLp q) := by
  have heq_vec : (dw, dp) =
      (∑ s : Fin n_w, dw.ofLp s • (EuclideanSpace.single s (1 : ℝ), 0)) +
      (∑ q : Fin n_p, dp.ofLp q • (0, EuclideanSpace.single q (1 : ℝ))) := by
    apply Prod.ext
    · simp only [Prod.smul_mk, smul_zero, Prod.fst_add, Prod.fst_sum,
        Finset.sum_const_zero, add_zero]
      exact (sum_ofLp_smul_single dw).symm
    · simp only [Prod.smul_mk, smul_zero, Prod.snd_add, Prod.snd_sum,
        Finset.sum_const_zero, zero_add]
      exact (sum_ofLp_smul_single dp).symm
  rw [heq_vec, map_add, add_apply, map_sum, map_sum, FunLike.coe_sum, FunLike.coe_sum,
    Finset.sum_apply, Finset.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have harg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n_w) ↦ (x, p₀))
        (ContinuousLinearMap.inl ℝ _ _) w₀ :=
      (hasFDerivAt_id w₀).prodMk (hasFDerivAt_const p₀ w₀)
    have h1 := (congr_arg (fun L ↦ L (EuclideanSpace.single s 1))
      ((hasFDerivAt_partialW_fderiv hφ r).comp w₀ harg).fderiv).symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inl_apply] at h1
    rw [map_smul, smul_apply, smul_eq_mul, h1, mul_comm]; rfl
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n_p) ↦ (w₀, y))
        (ContinuousLinearMap.inr ℝ _ _) p₀ :=
      (hasFDerivAt_const w₀ p₀).prodMk (hasFDerivAt_id p₀)
    have h2 := (congr_arg (fun L ↦ L (EuclideanSpace.single q 1))
      ((hasFDerivAt_partialW_fderiv hφ r).comp p₀ harg).fderiv).symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inr_apply] at h2
    rw [map_smul, smul_apply, smul_eq_mul, h2, mul_comm]; rfl

private lemma coordSecondDerivW_lagrangian_eq_sum (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} (lam₀ : Fin n_c → ℝ)
    (mu₀ : Fin n_g → ℝ) {p₀ : EuclideanSpace ℝ (Fin n_p)} (hC2 : P.HasC2Regularity w₀ p₀)
    (hmu_inact : ∀ j ∉ A, mu₀ j = 0) (r s : Fin n_w) :
    coordSecondDerivW (fun x ↦ P.lagrangian x p₀ lam₀ mu₀) w₀ r s =
      coordSecondDerivW (fun x ↦ P.obj x p₀) w₀ r s +
      (∑ i : Fin n_c, lam₀ i * coordSecondDerivW (fun x ↦ P.eqCon i x p₀) w₀ r s) +
      (∑ j : {j : Fin n_g // j ∈ A},
        mu₀ j.1 * coordSecondDerivW (fun x ↦ P.ineqCon j.1 x p₀) w₀ r s) := by
  have ho_w := hC2.contDiffAt_obj_x; have he_w := hC2.contDiffAt_eqCon_x
  have hi_w := hC2.contDiffAt_ineqCon_x
  have hevL : (fun x ↦ coordDerivW (fun x' ↦ P.lagrangian x' p₀ lam₀ mu₀) x r) =ᶠ[𝓝 w₀]
      fun x ↦ coordDerivW (fun x' ↦ P.obj x' p₀) x r +
        (∑ i : Fin n_c, lam₀ i * coordDerivW (fun x' ↦ P.eqCon i x' p₀) x r) +
        (∑ j : {j : Fin n_g // j ∈ A},
          mu₀ j.1 * coordDerivW (fun x' ↦ P.ineqCon j.1 x' p₀) x r) := by
    filter_upwards
      [(ho_w.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
        Filter.eventually_all.2 fun i ↦
          ((he_w i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
        Filter.eventually_all.2 fun j ↦
          ((hi_w j).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with x hxo hxe hxi using
        coordDerivW_lagrangian_eq_sum P A x lam₀ mu₀ p₀ hxo hxe hxi hmu_inact r
  rw [coordSecondDerivW_def, hevL.fderiv_eq]
  have hd_eq := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    ((hasFDerivAt_fderiv_apply (he_w i) (EuclideanSpace.single r 1)).congr_fderiv rfl).const_mul
      (lam₀ i)
  have hd_ineq := HasFDerivAt.fun_sum (u := Finset.univ) fun (j : {j : Fin n_g // j ∈ A}) _ ↦
    ((hasFDerivAt_fderiv_apply (hi_w j.1) (EuclideanSpace.single r 1)).congr_fderiv rfl).const_mul
      (mu₀ j.1)
  have hdL := (((hasFDerivAt_fderiv_apply ho_w
    (EuclideanSpace.single r 1)).congr_fderiv rfl).fun_add hd_eq).fun_add hd_ineq
  simp only [coordDerivW_def]; rw [hdL.fderiv]
  simp only [coordSecondDerivW_def, coordDerivW_def,
    (hasFDerivAt_fderiv_apply ho_w (EuclideanSpace.single r 1)).fderiv,
    fun i ↦ (hasFDerivAt_fderiv_apply (he_w i) (EuclideanSpace.single r 1)).fderiv,
    fun j : {j : Fin n_g // j ∈ A} ↦
      (hasFDerivAt_fderiv_apply (hi_w j.1) (EuclideanSpace.single r 1)).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]

private lemma coordDerivP_coordDerivW_lagrangian_eq_sum (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} (lam₀ : Fin n_c → ℝ)
    (mu₀ : Fin n_g → ℝ) {p₀ : EuclideanSpace ℝ (Fin n_p)} (hC2 : P.HasC2Regularity w₀ p₀)
    (hmu_inact : ∀ j ∉ A, mu₀ j = 0) (r : Fin n_w) (q : Fin n_p) :
    coordDerivP (fun y ↦ coordDerivW (fun x ↦ P.lagrangian x y lam₀ mu₀) w₀ r) p₀ q =
      coordDerivP (fun y ↦ coordDerivW (fun x ↦ P.obj x y) w₀ r) p₀ q +
      (∑ i : Fin n_c,
        lam₀ i * coordDerivP (fun y ↦ coordDerivW (fun x ↦ P.eqCon i x y) w₀ r) p₀ q) +
      (∑ j : {j : Fin n_g // j ∈ A},
        mu₀ j.1 * coordDerivP (fun y ↦ coordDerivW (fun x ↦ P.ineqCon j.1 x y) w₀ r) p₀ q) := by
  have hpartP : ∀ {φ : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_p) → ℝ},
      ContDiffAt ℝ 2 (Function.uncurry φ) (w₀, p₀) →
      DifferentiableAt ℝ (fun y ↦ coordDerivW (fun x ↦ φ x y) w₀ r) p₀ := fun hφ ↦
    ((contDiffAt_partialW_fderiv_of_order (k := 1) hφ (EuclideanSpace.single r 1)).comp p₀
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have hevL : (fun y ↦ coordDerivW (fun x ↦ P.lagrangian x y lam₀ mu₀) w₀ r) =ᶠ[𝓝 p₀]
      fun y ↦ coordDerivW (fun x ↦ P.obj x y) w₀ r +
        (∑ i : Fin n_c, lam₀ i * coordDerivW (fun x ↦ P.eqCon i x y) w₀ r) +
        (∑ j : {j : Fin n_g // j ∈ A},
          mu₀ j.1 * coordDerivW (fun x ↦ P.ineqCon j.1 x y) w₀ r) := by
    have hnb := (continuous_const.prodMk continuous_id |>.tendsto p₀).eventually
      (eventually_contDiffAt_nlp_of_order P 1 hC2.1 hC2.2.1 hC2.2.2)
    filter_upwards [hnb] with y ⟨hyo, hye, hyi⟩ using
      coordDerivW_lagrangian_eq_sum P A w₀ lam₀ mu₀ y
        (diffAt_w_of_contDiffAt (by norm_num) hyo)
        (fun i ↦ diffAt_w_of_contDiffAt (by norm_num) (hye i))
        (fun j ↦ diffAt_w_of_contDiffAt (by norm_num) (hyi j)) hmu_inact r
  rw [coordDerivP_def, hevL.fderiv_eq]
  have hd_eq_p := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hpartP (hC2.2.1 i)).hasFDerivAt.const_mul (lam₀ i)
  have hd_ineq_p := HasFDerivAt.fun_sum (u := Finset.univ) fun (j : {j : Fin n_g // j ∈ A}) _ ↦
    (hpartP (hC2.2.2 j.1)).hasFDerivAt.const_mul (mu₀ j.1)
  have hdL := ((hpartP hC2.1).hasFDerivAt.fun_add hd_eq_p).fun_add hd_ineq_p
  rw [hdL.fderiv]; simp [coordDerivP_def]

private lemma hasFDerivAt_mul_partialW (A : Finset (Fin n_g))
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ} {mu₀ : Fin n_g → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n_p)} (r : Fin n_w)
    (L : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A →L[ℝ] ℝ)
    {φ : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_p) → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (w₀, p₀)) :
    let s₀ := ofPrimalDual A w₀ lam₀ mu₀
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A ↦
        L z * coordDerivW (fun x ↦ φ x z.1) (stateW z.2) r)
      (L (p₀, s₀) • (((ContinuousLinearMap.apply ℝ ℝ
          ((EuclideanSpace.single r (1 : ℝ)), (0 : EuclideanSpace ℝ (Fin n_p)))).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (w₀, p₀))).comp (wpCLM A)) +
        (coordDerivW (fun x ↦ φ x p₀) w₀ r) • L) (p₀, s₀) := by
  intro s₀
  have hwp0 : wpCLM A (p₀, s₀) = (w₀, p₀) := by ext <;> simp [wpCLM, stateWCLM, s₀]
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A ↦
      coordDerivW (fun x ↦ φ x z.1) (stateW z.2) r)
      (((ContinuousLinearMap.apply ℝ ℝ
        ((EuclideanSpace.single r (1 : ℝ)), (0 : EuclideanSpace ℝ (Fin n_p)))).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (w₀, p₀))).comp (wpCLM A)) (p₀, s₀) :=
    (HasFDerivAt.comp (p₀, s₀) (by rw [hwp0]; exact hasFDerivAt_partialW_fderiv hφ r)
      (wpCLM A).hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  simpa only [s₀, stateW_ofPrimalDual] using L.hasFDerivAt.fun_mul hd

/-- Exact joint Fréchet derivative of `(p, s) ↦ compactKKTMap P A s p` at any point `(p₀, s₀)`
satisfying $C^2$ regularity and vanishing inactive multipliers `∀ j ∉ A, mu₀ j = 0`. -/
theorem hasFDerivAt_compactKKTMap (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ}
    {mu₀ : Fin n_g → ℝ} {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hC2 : P.HasC2Regularity w₀ p₀) (hmu_inact : ∀ j ∉ A, mu₀ j = 0) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A ↦ compactKKTMap P A z.2 z.1)
      (((paramSensitivityMatrix P A w₀ lam₀ mu₀
            p₀).toEuclideanLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ _ _)) +
        ((kktMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ _ _)))
      (p₀, ofPrimalDual A w₀ lam₀ mu₀) := by
  let s₀ := ofPrimalDual A w₀ lam₀ mu₀
  have hwp0 : wpCLM A (p₀, s₀) = (w₀, p₀) := by ext <;> simp [wpCLM, stateWCLM, s₀]
  let hToLp := (WithLp.linearEquiv 2 ℝ (ActiveIndex n_w n_c A → ℝ)).symm.toContinuousLinearMap
  let ofLpCLM : ActiveState n_w n_c A →L[ℝ] (ActiveIndex n_w n_c A → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ActiveIndex n_w n_c A → ℝ)).toContinuousLinearMap
  have hcomp_deriv : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A ↦
        (compactKKTMap P A z.2 z.1).ofLp)
      (ContinuousLinearMap.pi fun row ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) row).comp
          (ofLpCLM.comp
            (((paramSensitivityMatrix P A w₀ lam₀ mu₀
                  p₀).toEuclideanLin.toContinuousLinearMap.comp
                (ContinuousLinearMap.fst ℝ _ _)) +
              ((kktMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap.comp
                (ContinuousLinearMap.snd ℝ _ _)))))
      (p₀, s₀) := by
    refine hasFDerivAt_pi.2 fun row ↦ ?_
    rcases row with r | (i | j)
    · have hd0 := HasFDerivAt.comp (p₀, s₀)
        (by rw [hwp0]; exact hasFDerivAt_partialW_fderiv hC2.1 r) (wpCLM A).hasFDerivAt
      have hd1 := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin n_c) _ ↦
        hasFDerivAt_mul_partialW A (w₀ := w₀) (lam₀ := lam₀) (mu₀ := mu₀) (p₀ := p₀) r
          ((ContinuousLinearMap.proj i).comp ((stateLamCLM A).comp (ContinuousLinearMap.snd ℝ _ _)))
          (hC2.2.1 i)
      have hd2 := HasFDerivAt.fun_sum (u := Finset.univ) fun (j : {j : Fin n_g // j ∈ A}) _ ↦
        hasFDerivAt_mul_partialW A (w₀ := w₀) (lam₀ := lam₀) (mu₀ := mu₀) (p₀ := p₀) r
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
            ((stateMuACLM A).comp (ContinuousLinearMap.snd ℝ _ _)))
          (hC2.2.2 j.1)
      refine ((hd0.fun_add hd1).fun_add hd2).congr_of_eventuallyEq
        (eventuallyEq_compactKKTMap_w P A lam₀ mu₀ 1 r hC2.1 hC2.2.1 hC2.2.2) |>.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨dp, ds⟩ ↦ ?_
      have h_wp : wpCLM A (dp, ds) = (stateW ds, dp) := rfl
      have h_snd : ∀ z : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A,
          ContinuousLinearMap.snd ℝ _ _ z = z.2 := fun _ ↦ rfl
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
        h_snd, h_wp, stateLamCLM, stateMuACLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, stateLam_ofPrimalDual, stateMuA_ofPrimalDual]
      rw [sndFDeriv_prod_split hC2.1 r (stateW ds) dp]
      simp_rw [sndFDeriv_prod_split (hC2.2.1 _) r (stateW ds) dp,
        sndFDeriv_prod_split (hC2.2.2 _) r (stateW ds) dp]
      have hds : (ofPrimalDual A (stateW ds) (stateLam ds) (stateMu ds)).ofLp = ds.ofLp := by
        rw [ofPrimalDual_toPrimalDual]
      change _ = (paramSensitivityMatrix P A w₀ lam₀ mu₀ p₀ *ᵥ dp.ofLp) (Sum.inl r) +
        (kktMatrix P A w₀ lam₀ mu₀ p₀ *ᵥ ds.ofLp) (Sum.inl r)
      rw [← hds, kktMatrix_mulVec_ofPrimalDual_apply_w]
      have hmu_ds : ∀ j : {j : Fin n_g // j ∈ A}, stateMu ds j.1 = stateMuA ds j :=
        fun j ↦ stateMu_mem ds j.2
      simp only [mulVec, dotProduct, paramSensitivityMatrix_w, hmu_ds]
      simp_rw [coordSecondDerivW_lagrangian_eq_sum P A lam₀ mu₀ hC2 hmu_inact r,
        coordDerivP_coordDerivW_lagrangian_eq_sum P A lam₀ mu₀ hC2 hmu_inact r]
      simp only [mul_add, Finset.sum_add_distrib, add_mul, Function.uncurry_apply_pair,
        sum_sum_mul_comm]
      ring
    · have hd := HasFDerivAt.comp (p₀, s₀)
        (by rw [hwp0]; exact ((hC2.2.1 i).differentiableAt (by norm_num)).hasFDerivAt)
        (wpCLM A).hasFDerivAt
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨dp, ds⟩ ↦ ?_)
      have hds : (ofPrimalDual A (stateW ds) (stateLam ds) (stateMu ds)).ofLp = ds.ofLp := by
        rw [ofPrimalDual_toPrimalDual]
      change fderiv ℝ (Function.uncurry (P.eqCon i)) (w₀, p₀) (stateW ds, dp) =
        (paramSensitivityMatrix P A w₀ lam₀ mu₀ p₀ *ᵥ dp.ofLp) (Sum.inr (Sum.inl i)) +
        (kktMatrix P A w₀ lam₀ mu₀ p₀ *ᵥ ds.ofLp) (Sum.inr (Sum.inl i))
      rw [fderiv_prod_split ((hC2.2.1 i).differentiableAt (by norm_num)) (stateW ds) dp,
        fderiv_apply_eq_sum_coordDerivW, fderiv_apply_eq_sum_coordDerivP,
        ← hds, kktMatrix_mulVec_ofPrimalDual_apply_eq]
      simp [mulVec, dotProduct, add_comm]
    · have hd := HasFDerivAt.comp (p₀, s₀)
        (by rw [hwp0]; exact ((hC2.2.2 j.1).differentiableAt (by norm_num)).hasFDerivAt)
        (wpCLM A).hasFDerivAt
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨dp, ds⟩ ↦ ?_)
      have hds : (ofPrimalDual A (stateW ds) (stateLam ds) (stateMu ds)).ofLp = ds.ofLp := by
        rw [ofPrimalDual_toPrimalDual]
      change fderiv ℝ (Function.uncurry (P.ineqCon j.1)) (w₀, p₀) (stateW ds, dp) =
        (paramSensitivityMatrix P A w₀ lam₀ mu₀ p₀ *ᵥ dp.ofLp) (Sum.inr (Sum.inr j)) +
        (kktMatrix P A w₀ lam₀ mu₀ p₀ *ᵥ ds.ofLp) (Sum.inr (Sum.inr j))
      rw [fderiv_prod_split ((hC2.2.2 j.1).differentiableAt (by norm_num)) (stateW ds) dp,
        fderiv_apply_eq_sum_coordDerivW, fderiv_apply_eq_sum_coordDerivP,
        ← hds, kktMatrix_mulVec_ofPrimalDual_apply_ineq]
      simp [mulVec, dotProduct, add_comm]
  refine ((hToLp.hasFDerivAt.comp (p₀, s₀) hcomp_deriv).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ PiLp.ext fun k ↦ by simp [hToLp])).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun z ↦ PiLp.ext fun k ↦ by simp [hToLp, ofLpCLM]

/-- Partial Fréchet derivative of `x ↦ compactKKTMap P A x p` at `s` for fixed `p`:
`∂_s φ_A(s, p) = kktMatrix P A (stateW s) (stateLam s) (stateMu s) p`. -/
theorem hasFDerivAt_compactKKTMap_state (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p))
    (hC2 : P.HasC2Regularity (stateW s) p) :
    HasFDerivAt (fun x ↦ compactKKTMap P A x p)
      (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p).toEuclideanLin.toContinuousLinearMap
      s := by
  have hjoint := hasFDerivAt_compactKKTMap P A (lam₀ := stateLam s) hC2
    (fun _ hj ↦ stateMu_notMem s hj)
  rw [ofPrimalDual_toPrimalDual] at hjoint
  have hinr : HasFDerivAt (fun x : ActiveState n_w n_c A ↦ (p, x))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n_p)) (ActiveState n_w n_c A)) s :=
    (hasFDerivAt_const p s).prodMk (hasFDerivAt_id s)
  exact (hjoint.comp s hinr).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)

end CompactKKTCalculus

end Papers.arxiv_2303_05607
