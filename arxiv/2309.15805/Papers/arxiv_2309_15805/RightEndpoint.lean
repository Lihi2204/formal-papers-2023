module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Assanova, Elmira Bakirova, Roza
   Uteshova, "Novel approach for solving multipoint boundary value problem for
   integro-differential equation", arXiv:2309.15805, https://arxiv.org/abs/2309.15805. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15805.Parameterization

import TauCeti.Analysis.Matrix.Normed

/-!
# Subinterval Right-Endpoint Representation (Equation (2.19))

Derivation of the subinterval right-endpoint formula (Equation (2.19), `main.tex` lines 222–264):
for a regular partition `Δ_m ∈ σ(k, [0, T])`, any solution `u[·]` of the special Cauchy problem
(2.3)–(2.4) satisfies `u_r(t_r) = ∑_i D_{r,i}(Δ_m) λ_i + F_r(Δ_m)`.

## Main declarations

* `Papers.arxiv_2309_15805.specialCauchySolution_right_eq`:
  subinterval right-endpoint formula `u_r(t_r) = ∑_i D_{r,i}(Δ_m) λ_i + F_r(Δ_m)` (Equation (2.19)).

## Source correspondence

- Section 2, Equations (2.14)–(2.19) (`main.tex`, lines 222–264):
  `Papers.arxiv_2309_15805.specialCauchySolution_right_eq`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2309_15805

/-! ### Auxiliary Linear Helpers and Right-Endpoint Formula (Eq. 2.19) -/

section RightEndpointRepresentation

private theorem continuous_finset_sum_r {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_linftyOp_r {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) :
    @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) M := by
  rwa [Matrix.linftyOpTopologicalSpace_eq]

private noncomputable def mulVecCLM_r {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  M.mulVecLin.toContinuousLinearMap

private noncomputable def mulVecOpCLM_r (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := mulVecCLM_r
      map_add' := fun M N ↦ by ext x i; simp [mulVecCLM_r]
      map_smul' := fun c M ↦ by ext x i; simp [mulVecCLM_r] }
    1
    (fun M ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦
        Matrix.linfty_opNorm_mulVec M x)

private theorem continuous_mulVec_r {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : Continuous M)
    {v : ℝ → (Fin n → ℝ)} (hv : Continuous v) :
    Continuous fun t ↦ M t *ᵥ v t :=
  ((mulVecOpCLM_r n).continuous.comp (continuous_linftyOp_r hM)).clm_apply hv

private theorem continuous_linearPropagator_left_r {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t : ℝ) :
    Continuous fun τ : ℝ ↦ TauCeti.linearPropagator A t τ :=
  (TauCeti.continuous_linearPropagator (continuous_linftyOp_r hA)).comp
    (continuous_const.prodMk continuous_id)

private noncomputable def mulVecRightCLM_r {n : ℕ} (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }

private theorem integral_mulVec_const_r {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) (v : Fin n → ℝ) (a b : ℝ) :
    (∫ τ in a..b, M τ *ᵥ v) = (∫ τ in a..b, M τ) *ᵥ v := by
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  exact (mulVecRightCLM_r v).intervalIntegral_comp_comm
    ((continuous_linftyOp_r hM).intervalIntegrable a b)

private theorem cauchyOp_mulVec_const_r {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : Continuous P)
    (v : Fin n → ℝ) (a t : ℝ) :
    cauchyOp hT A P a t *ᵥ v = cauchyVecOp hT A (fun τ ↦ P τ *ᵥ v) a t := by
  have hcont : Continuous fun τ ↦ TauCeti.linearPropagator (extendMatrix hT A) t τ * P τ :=
    (continuous_linearPropagator_left_r (continuous_extendMatrix hT A) t).mul hP
  rw [cauchyOp_def, cauchyVecOp_def, ← integral_mulVec_const_r hcont v a t]
  simp_rw [Matrix.mulVec_mulVec]

/-- Formula for `μ_j` of a special Cauchy problem solution on a regular partition
(Equation (2.14), `main.tex` line 227). -/
theorem muOf_eq_of_isRegularPartition {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {lam : Fin Δ.m → Fin n → ℝ}
    {u : PiecewiseCont n Δ} (hu : IsSpecialCauchySolution A φ ψ Δ f lam u)
    (j : Fin k) :
    muOf Δ ψ u lam j =
      (∑ i : Fin Δ.m,
        (∑ p : Fin k, blockM A φ ψ Δ j p * blockV A φ ψ Δ p i +
          ∫ τ₁ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ j) τ₁) *ᵥ lam i) +
      ∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p := by
  let shift (s : Fin k) : Fin n → ℝ :=
    ∑ i : Fin Δ.m, (∫ τ₁ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ s) τ₁) *ᵥ lam i
  let ν : Fin k × Fin n → ℝ := fun q ↦ muOf Δ ψ u lam q.1 q.2 - shift q.1 q.2
  have hGmul (p : Fin k) :
      (fun l : Fin n ↦ (matrixG A φ ψ Δ *ᵥ ν) (p, l)) =
        ∑ s : Fin k, blockG A φ ψ Δ p s *ᵥ fun l ↦ ν (s, l) := by
    rw [matrixG_def]
    exact ofBlocks_mulVec_apply (blockG A φ ψ Δ) (fun s l ↦ ν (s, l)) p
  have hsys : (1 - matrixG A φ ψ Δ) *ᵥ ν =
      fun q : Fin k × Fin n ↦ (∑ i : Fin Δ.m, blockV A φ ψ Δ q.1 i *ᵥ lam i) q.2 +
        blockg A ψ Δ f q.1 q.2 := by
    ext ⟨p, l⟩
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    have hGp : (matrixG A φ ψ Δ *ᵥ ν) (p, l) =
        (∑ s : Fin k, blockG A φ ψ Δ p s *ᵥ fun l' ↦ ν (s, l')) l :=
      congr_fun (hGmul p) l
    have hmu_eq : muOf Δ ψ u lam p =
        (∑ s : Fin k, blockG A φ ψ Δ p s *ᵥ muOf Δ ψ u lam s) +
        (∑ i : Fin Δ.m, (∫ τ in Δ.left i..Δ.right i,
          extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left i) τ) *ᵥ lam i) +
        blockg A ψ Δ f p + shift p := by
      have hmu_lhs : muOf Δ ψ u lam p = ∑ s : Fin Δ.m, ∫ τ in Δ.left s..Δ.right s,
          extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ (extendSubinterval s (u s) τ + lam s) :=
        muOf_def Δ ψ u lam p
      rw [hmu_lhs]
      simp only [blockG_def, blockg_def, shift]
      have hterm (r : Fin Δ.m) :
          (∫ τ in Δ.left r..Δ.right r,
            extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ (extendSubinterval r (u r) τ + lam r)) =
          (∑ s : Fin k, (∫ τ in Δ.left r..Δ.right r,
            extendMatrix Δ.zero_le_T (ψ p) τ *
              cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) τ) *ᵥ
            muOf Δ ψ u lam s) +
          (∫ τ in Δ.left r..Δ.right r,
            extendMatrix Δ.zero_le_T (ψ p) τ *
              cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) *ᵥ lam r +
          (∫ τ in Δ.left r..Δ.right r,
            extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
              cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ) +
          (∫ τ in Δ.left r..Δ.right r, extendMatrix Δ.zero_le_T (ψ p) τ) *ᵥ lam r := by
        have hint := (isSpecialCauchySolution_iff_integral A φ ψ Δ f lam u).mp hu
        have hcongr :
            (∫ τ in Δ.left r..Δ.right r,
              extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ (extendSubinterval r (u r) τ + lam r)) =
            ∫ τ in Δ.left r..Δ.right r,
              ((∑ s : Fin k, (extendMatrix Δ.zero_le_T (ψ p) τ *
                cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) τ) *ᵥ
                muOf Δ ψ u lam s) +
              (extendMatrix Δ.zero_le_T (ψ p) τ *
                cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) *ᵥ lam r) +
              (extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
                cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ +
              extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ lam r) := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [Set.uIcc_of_le (Δ.left_le_right r)] at hτ
          rw [extendSubinterval_apply_mem r (u r) hτ, hint r τ hτ]
          simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
          abel
        have hcont_cΦ (s : Fin k) : Continuous fun τ : ℝ ↦
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) τ := by
          let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
            Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
          have hA' := continuous_linftyOp_r (continuous_extendMatrix Δ.zero_le_T A)
          have hφ' := continuous_linftyOp_r (continuous_extendMatrix Δ.zero_le_T (φ s))
          have hfac : cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) =
              fun t : ℝ ↦
                TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *
                  ∫ τ in Δ.left r..t,
                    TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *
                      extendMatrix Δ.zero_le_T (φ s) τ := by
            ext t
            have hLp : Continuous fun τ : ℝ ↦
                TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *
                  extendMatrix Δ.zero_le_T (φ s) τ :=
              (continuous_linearPropagator_left_r (continuous_extendMatrix Δ.zero_le_T A)
                (Δ.left r)).mul (continuous_extendMatrix Δ.zero_le_T (φ s))
            have hmul_eq : (∫ τ in Δ.left r..t,
                TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *
                  extendMatrix Δ.zero_le_T (φ s) τ) =
                TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *
                  ∫ τ in Δ.left r..t,
                    TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *
                      extendMatrix Δ.zero_le_T (φ s) τ := by
              have hcongr2 : (∫ τ in Δ.left r..t,
                  TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *
                    extendMatrix Δ.zero_le_T (φ s) τ) =
                  ∫ τ in Δ.left r..t,
                    TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *
                      (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *
                        extendMatrix Δ.zero_le_T (φ s) τ) := by
                refine intervalIntegral.integral_congr fun τ _ ↦ ?_
                rw [← Matrix.mul_assoc,
                  TauCeti.linearPropagator_mul_linearPropagator hA' t (Δ.left r) τ]
              rw [hcongr2]
              let mulL : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
                LinearMap.toContinuousLinearMap
                  { toFun := fun M ↦
                      TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) * M
                    map_add' := fun M N ↦ Matrix.mul_add _ M N
                    map_smul' := fun c M ↦ Matrix.mul_smul _ c M }
              exact mulL.intervalIntegral_comp_comm
                ((continuous_linftyOp_r hLp).intervalIntegrable _ _)
            rw [cauchyOp_def, hmul_eq]
          rw [hfac]
          have h1 : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
              (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ)
              (fun t ↦ TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *
                ∫ τ in Δ.left r..t,
                  TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *
                    extendMatrix Δ.zero_le_T (φ s) τ) :=
            ((TauCeti.continuous_linearPropagator hA').comp
              (continuous_id.prodMk continuous_const)).mul
              (intervalIntegral.continuous_primitive
                (fun u v ↦ ((continuous_linearPropagator_left_r
                  (continuous_extendMatrix Δ.zero_le_T A) (Δ.left r)).mul hφ').intervalIntegrable
                  u v) (Δ.left r))
          rwa [Matrix.linftyOpTopologicalSpace_eq] at h1
        have hcont_cA : Continuous fun τ : ℝ ↦
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ := by
          let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
            Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
          have hA' := continuous_linftyOp_r (continuous_extendMatrix Δ.zero_le_T A)
          have hfac : cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) =
              fun t : ℝ ↦
                TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *
                  ∫ τ in Δ.left r..t,
                    TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *
                      extendMatrix Δ.zero_le_T A τ := by
            ext t
            have hLp : Continuous fun τ : ℝ ↦
                TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *
                  extendMatrix Δ.zero_le_T A τ :=
              (continuous_linearPropagator_left_r (continuous_extendMatrix Δ.zero_le_T A)
                (Δ.left r)).mul (continuous_extendMatrix Δ.zero_le_T A)
            have hmul_eq : (∫ τ in Δ.left r..t,
                TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *
                  extendMatrix Δ.zero_le_T A τ) =
                TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *
                  ∫ τ in Δ.left r..t,
                    TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *
                      extendMatrix Δ.zero_le_T A τ := by
              have hcongr2 : (∫ τ in Δ.left r..t,
                  TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *
                    extendMatrix Δ.zero_le_T A τ) =
                  ∫ τ in Δ.left r..t,
                    TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *
                      (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *
                        extendMatrix Δ.zero_le_T A τ) := by
                refine intervalIntegral.integral_congr fun τ _ ↦ ?_
                rw [← Matrix.mul_assoc,
                  TauCeti.linearPropagator_mul_linearPropagator hA' t (Δ.left r) τ]
              rw [hcongr2]
              let mulL : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
                LinearMap.toContinuousLinearMap
                  { toFun := fun M ↦
                      TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) * M
                    map_add' := fun M N ↦ Matrix.mul_add _ M N
                    map_smul' := fun c M ↦ Matrix.mul_smul _ c M }
              exact mulL.intervalIntegral_comp_comm
                ((continuous_linftyOp_r hLp).intervalIntegrable _ _)
            rw [cauchyOp_def, hmul_eq]
          rw [hfac]
          have h1 : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
              (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ)
              (fun t ↦ TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t (Δ.left r) *
                ∫ τ in Δ.left r..t,
                  TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ *
                    extendMatrix Δ.zero_le_T A τ) :=
            ((TauCeti.continuous_linearPropagator hA').comp
              (continuous_id.prodMk continuous_const)).mul
              (intervalIntegral.continuous_primitive
                (fun u v ↦ ((continuous_linearPropagator_left_r
                  (continuous_extendMatrix Δ.zero_le_T A) (Δ.left r)).mul hA').intervalIntegrable
                  u v) (Δ.left r))
          rwa [Matrix.linftyOpTopologicalSpace_eq] at h1
        have hcont_cf : Continuous fun τ : ℝ ↦
            cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ :=
          continuous_iff_continuousAt.mpr fun t ↦ by
            have hd := hasDerivAt_linearPropagator_mulVec_add_integral
              (continuous_extendMatrix Δ.zero_le_T A) (continuous_extendVec Δ.zero_le_T f)
              (Δ.left r) 0 t
            have heq : (fun τ ↦
                TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ (Δ.left r) *ᵥ 0 +
                ∫ s in Δ.left r..τ,
                  TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ
                    extendVec Δ.zero_le_T f s) =
                cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) := by
              ext τ; rw [cauchyVecOp_def, Matrix.mulVec_zero, zero_add]
            rw [heq] at hd
            exact hd.continuousAt
        have hcΦ (s : Fin k) : Continuous fun τ : ℝ ↦
            (extendMatrix Δ.zero_le_T (ψ p) τ *
              cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) τ) *ᵥ
              muOf Δ ψ u lam s :=
          continuous_mulVec_r ((continuous_extendMatrix Δ.zero_le_T (ψ p)).mul (hcont_cΦ s))
            continuous_const
        have hcSum : Continuous fun τ : ℝ ↦
            ∑ s : Fin k, (extendMatrix Δ.zero_le_T (ψ p) τ *
              cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) τ) *ᵥ
              muOf Δ ψ u lam s :=
          continuous_pi fun i : Fin n ↦ by
            simp only [Finset.sum_apply]
            exact continuous_finset_sum_r Finset.univ fun s _ ↦ (continuous_apply i).comp (hcΦ s)
        have hcA : Continuous fun τ : ℝ ↦
            (extendMatrix Δ.zero_le_T (ψ p) τ *
              cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) *ᵥ lam r :=
          continuous_mulVec_r ((continuous_extendMatrix Δ.zero_le_T (ψ p)).mul hcont_cA)
            continuous_const
        have hcf : Continuous fun τ : ℝ ↦
            extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
              cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ :=
          continuous_mulVec_r (continuous_extendMatrix Δ.zero_le_T (ψ p)) hcont_cf
        have hclam : Continuous fun τ : ℝ ↦ extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ lam r :=
          continuous_mulVec_r (continuous_extendMatrix Δ.zero_le_T (ψ p)) continuous_const
        have hint1 := intervalIntegral.integral_add (μ := MeasureTheory.volume)
          ((hcSum.add hcA).intervalIntegrable (Δ.left r) (Δ.right r))
          ((hcf.add hclam).intervalIntegrable (Δ.left r) (Δ.right r))
        have hint2 := intervalIntegral.integral_add (μ := MeasureTheory.volume)
          (hcSum.intervalIntegrable (Δ.left r) (Δ.right r))
          (hcA.intervalIntegrable (Δ.left r) (Δ.right r))
        have hint3 := intervalIntegral.integral_add (μ := MeasureTheory.volume)
          (hcf.intervalIntegrable (Δ.left r) (Δ.right r))
          (hclam.intervalIntegrable (Δ.left r) (Δ.right r))
        have hsum_int :
            (∫ τ in Δ.left r..Δ.right r,
              ∑ s : Fin k, (extendMatrix Δ.zero_le_T (ψ p) τ *
                cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) τ) *ᵥ
                muOf Δ ψ u lam s) =
            ∑ s : Fin k, ∫ τ in Δ.left r..Δ.right r,
              (extendMatrix Δ.zero_le_T (ψ p) τ *
                cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) τ) *ᵥ
                muOf Δ ψ u lam s := by
          classical
          induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
            simp_rw [Finset.sum_insert hx]
            have hsi : IntervalIntegrable
                (fun τ ↦ ∑ i ∈ s, (extendMatrix Δ.zero_le_T (ψ p) τ *
                  cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ i)) (Δ.left r) τ) *ᵥ
                  muOf Δ ψ u lam i)
                MeasureTheory.volume (Δ.left r) (Δ.right r) := by
              have : (fun τ ↦ ∑ i ∈ s, (extendMatrix Δ.zero_le_T (ψ p) τ *
                  cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ i)) (Δ.left r) τ) *ᵥ
                  muOf Δ ψ u lam i) =
                  ∑ i ∈ s, fun τ ↦ (extendMatrix Δ.zero_le_T (ψ p) τ *
                    cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ i)) (Δ.left r) τ) *ᵥ
                    muOf Δ ψ u lam i := by ext τ; simp
              rw [this]
              exact IntervalIntegrable.sum s fun i _ ↦ (hcΦ i).intervalIntegrable _ _
            rw [intervalIntegral.integral_add (μ := MeasureTheory.volume)
              ((hcΦ x).intervalIntegrable _ _) hsi, ih]
        have hM1 (s : Fin k) := integral_mulVec_const_r
          ((continuous_extendMatrix Δ.zero_le_T (ψ p)).mul (hcont_cΦ s))
          (muOf Δ ψ u lam s) (Δ.left r) (Δ.right r)
        have hM2 := integral_mulVec_const_r
          ((continuous_extendMatrix Δ.zero_le_T (ψ p)).mul hcont_cA)
          (lam r) (Δ.left r) (Δ.right r)
        have hM3 := integral_mulVec_const_r
          (continuous_extendMatrix Δ.zero_le_T (ψ p)) (lam r) (Δ.left r) (Δ.right r)
        have hsum1 :
            (∑ s : Fin k, ∫ τ in Δ.left r..Δ.right r,
              (extendMatrix Δ.zero_le_T (ψ p) τ *
                cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) τ) *ᵥ
                muOf Δ ψ u lam s) =
            ∑ s : Fin k, (∫ τ in Δ.left r..Δ.right r,
              extendMatrix Δ.zero_le_T (ψ p) τ *
                cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) τ) *ᵥ
              muOf Δ ψ u lam s := Finset.sum_congr rfl fun s _ ↦ hM1 s
        dsimp only [Pi.add_apply] at hint1 hint2 hint3
        dsimp only [Pi.mul_apply] at hM1 hM2
        rw [hcongr, hint1, hint2, hint3, hsum_int, hsum1, hM2, hM3]
        abel
      simp_rw [hterm, Finset.sum_add_distrib, Matrix.sum_mulVec]
      rw [Finset.sum_comm]
    have hV_split :
        (∑ i : Fin Δ.m, blockV A φ ψ Δ p i *ᵥ lam i) =
          (∑ i : Fin Δ.m, (∫ τ in Δ.left i..Δ.right i,
            extendMatrix Δ.zero_le_T (ψ p) τ *
              cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left i) τ) *ᵥ lam i) +
          ∑ s : Fin k, blockG A φ ψ Δ p s *ᵥ shift s := by
      simp_rw [blockV_def, Matrix.add_mulVec, Finset.sum_add_distrib, Matrix.sum_mulVec]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [shift, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
    have hνs (s : Fin k) : (fun l' : Fin n ↦ ν (s, l')) = muOf Δ ψ u lam s - shift s := rfl
    have hmu_pl := congr_fun hmu_eq l
    have hV_pl := congr_fun hV_split l
    simp_rw [hνs, Matrix.mulVec_sub, Finset.sum_sub_distrib] at hGp
    simp only [Pi.sub_apply, Pi.add_apply] at hmu_pl hV_pl hGp
    dsimp only [ν]
    linarith
  rw [isRegularPartition_def] at hreg
  have hdet : IsUnit (1 - matrixG A φ ψ Δ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hreg
  have hν_sol : ν = (1 - matrixG A φ ψ Δ)⁻¹ *ᵥ
      fun q : Fin k × Fin n ↦ (∑ i : Fin Δ.m, blockV A φ ψ Δ q.1 i *ᵥ lam i) q.2 +
        blockg A ψ Δ f q.1 q.2 := by
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  ext l
  have hjl := congr_fun hν_sol (j, l)
  dsimp only [ν, shift] at hjl
  have hMinv :
      (fun l' : Fin n ↦ ((1 - matrixG A φ ψ Δ)⁻¹ *ᵥ
        fun q : Fin k × Fin n ↦ (∑ i : Fin Δ.m, blockV A φ ψ Δ q.1 i *ᵥ lam i) q.2 +
          blockg A ψ Δ f q.1 q.2) (j, l')) =
      ∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ
        ((∑ i : Fin Δ.m, blockV A φ ψ Δ p i *ᵥ lam i) + blockg A ψ Δ f p) := by
    have hof : (1 - matrixG A φ ψ Δ)⁻¹ = ofBlocks (blockM A φ ψ Δ) := by
      ext ⟨p1, i1⟩ ⟨p2, i2⟩
      simp [blockM_def]
    rw [hof]
    exact ofBlocks_mulVec_apply (blockM A φ ψ Δ)
      (fun p ↦ (∑ i : Fin Δ.m, blockV A φ ψ Δ p i *ᵥ lam i) + blockg A ψ Δ f p) j
  have hMinv_l := congr_fun hMinv l
  rw [sub_eq_iff_eq_add] at hjl
  rw [hjl, hMinv_l]
  simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.mulVec_add, Matrix.mulVec_sum,
    Matrix.mulVec_mulVec, Finset.sum_add_distrib, Finset.sum_apply, Pi.add_apply]
  rw [Finset.sum_comm]
  abel

private theorem intervalIntegral_finset_sum_r {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ τ in a..b, ∑ i ∈ s, f i τ) = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hsi : IntervalIntegrable (fun τ ↦ ∑ i ∈ s', f i τ) MeasureTheory.volume a b := by
      have heq : (fun τ ↦ ∑ i ∈ s', f i τ) = ∑ i ∈ s', f i := by ext τ; simp
      rw [heq]
      exact IntervalIntegrable.sum s' fun i hi ↦
        (hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b
    rw [intervalIntegral.integral_add (μ := MeasureTheory.volume)
      ((hf x (Finset.mem_insert_self x s')).intervalIntegrable a b) hsi,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Subinterval right-endpoint representation (Equation (2.19), line 252).**
For a regular partition `Δ_m ∈ σ(k, [0, T])`, any solution `u[·]` of the special Cauchy problem
(2.3)–(2.4) satisfies `u_r(t_r) = ∑_{i=1}^m D_{r,i}(Δ_m) λ_i + F_r(Δ_m)`. -/
theorem specialCauchySolution_right_eq {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {lam : Fin Δ.m → Fin n → ℝ}
    {u : PiecewiseCont n Δ} (hu : IsSpecialCauchySolution A φ ψ Δ f lam u)
    (r : Fin Δ.m) :
    u r ⟨Δ.right r, Set.right_mem_Icc.mpr (Δ.left_le_right r)⟩ =
      (∑ i : Fin Δ.m, blockD A φ ψ Δ r i *ᵥ lam i) + blockF A φ ψ Δ f r := by
  have hint := (isSpecialCauchySolution_iff_integral A φ ψ Δ f lam u).mp hu r (Δ.right r)
    (Set.right_mem_Icc.mpr (Δ.left_le_right r))
  simp_rw [muOf_eq_of_isRegularPartition hreg hu] at hint
  have hF_eq :
      cauchyVecOp Δ.zero_le_T A
        (fun τ ↦ ∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) τ *ᵥ
          (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p) + extendVec Δ.zero_le_T f τ)
        (Δ.left r) (Δ.right r) =
      (∑ j : Fin k, ∑ p : Fin k,
        cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) (Δ.right r) *ᵥ
          (blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p)) +
      cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) (Δ.right r) := by
    rw [cauchyVecOp_def]
    have hcontΦ (j : Fin k) : Continuous fun τ : ℝ ↦
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.right r) τ *ᵥ
          (extendMatrix Δ.zero_le_T (φ j) τ *ᵥ
            (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p)) :=
      continuous_mulVec_r
        (continuous_linearPropagator_left_r (continuous_extendMatrix Δ.zero_le_T A) (Δ.right r))
        (continuous_mulVec_r (continuous_extendMatrix Δ.zero_le_T (φ j)) continuous_const)
    have hcontSum : Continuous fun τ : ℝ ↦ ∑ j : Fin k,
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.right r) τ *ᵥ
          (extendMatrix Δ.zero_le_T (φ j) τ *ᵥ
            (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p)) :=
      continuous_pi fun i : Fin n ↦ by
        simp only [Finset.sum_apply]
        exact continuous_finset_sum_r Finset.univ fun j _ ↦ (continuous_apply i).comp (hcontΦ j)
    have hcontf : Continuous fun τ : ℝ ↦
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.right r) τ *ᵥ
          extendVec Δ.zero_le_T f τ :=
      continuous_mulVec_r
        (continuous_linearPropagator_left_r (continuous_extendMatrix Δ.zero_le_T A) (Δ.right r))
        (continuous_extendVec Δ.zero_le_T f)
    have hcongr :
        (∫ τ in Δ.left r..Δ.right r,
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.right r) τ *ᵥ
            (∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) τ *ᵥ
              (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p) + extendVec Δ.zero_le_T f τ)) =
        ∫ τ in Δ.left r..Δ.right r,
          (∑ j : Fin k, TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.right r) τ *ᵥ
            (extendMatrix Δ.zero_le_T (φ j) τ *ᵥ
              (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p))) +
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.right r) τ *ᵥ
            extendVec Δ.zero_le_T f τ := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [Matrix.mulVec_add, Matrix.mulVec_sum]
    rw [hcongr,
      intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (hcontSum.intervalIntegrable _ _) (hcontf.intervalIntegrable _ _),
      intervalIntegral_finset_sum_r Finset.univ (fun j _ ↦ hcontΦ j) _ _,
      ← cauchyVecOp_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← cauchyVecOp_def,
      ← cauchyOp_mulVec_const_r Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T (φ j)),
      Matrix.mulVec_sum]
  rw [hint, blockF_def, hF_eq]
  simp only [blockD_def, Matrix.mul_add, Matrix.mul_sum, Matrix.add_mulVec, Matrix.sum_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec, Finset.sum_add_distrib]
  have hswap :
      (∑ x : Fin k, ∑ x_1 : Fin Δ.m,
        (cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ x)) (Δ.left r) (Δ.right r) *
          ∫ τ₁ in Δ.left x_1..Δ.right x_1, extendMatrix Δ.zero_le_T (ψ x) τ₁) *ᵥ lam x_1) =
      ∑ x : Fin Δ.m, ∑ i : Fin k,
        (cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ i)) (Δ.left r) (Δ.right r) *
          ∫ τ₁ in Δ.left x..Δ.right x, extendMatrix Δ.zero_le_T (ψ i) τ₁) *ᵥ lam x :=
    Finset.sum_comm
  have hdiag :
      (∑ x : Fin Δ.m,
        (if x = r then cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) (Δ.right r)
          else 0) *ᵥ lam x) =
      cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) (Δ.right r) *ᵥ lam r := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  rw [Finset.sum_comm, hswap, hdiag]
  abel

end RightEndpointRepresentation

end Papers.arxiv_2309_15805
