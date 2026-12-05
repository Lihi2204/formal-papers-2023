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

public import Papers.arxiv_2309_15805.Representation

import TauCeti.Analysis.Matrix.Normed

/-!
# Exact Parameterization Algorithm Formulas (Equations (3.7)–(3.10))

Construction and verification of the exact parameterization algorithm from Section 3
(`main.tex`, lines 495–520):

1. Auxiliary parameter vector `μ*_s` (Equation (3.7)).
2. Continuous forcing vector `ℱ*(t)` (Equation (3.8)).
3. Fundamental-matrix closed-form solution `x*(t)` on subintervals `[t_{r-1}, t_r)` and at `T`
   (Equations (3.9)–(3.10)), proved to agree with the glued trajectory of Lemma 2.1(b) and to
   solve the degenerate-kernel multipoint boundary value problem (2.1)–(2.2).

## Main declarations

* `Papers.arxiv_2309_15805.muStar`:
  auxiliary vector `μ*_s` (Equation (3.7)).
* `Papers.arxiv_2309_15805.forcingFStar`:
  continuous forcing term `ℱ*(t)` (Equation (3.8)).
* `Papers.arxiv_2309_15805.closedFormSolution`,
  `Papers.arxiv_2309_15805.isDegenerateSolution_closedFormSolution`:
  closed-form fundamental-matrix trajectory (Equations (3.9)–(3.10)) and solution theorem.

## Source correspondence

- Section 3, Equations (3.7)–(3.10) (`main.tex`, lines 495–520):
  `Papers.arxiv_2309_15805.muStar`,
  `Papers.arxiv_2309_15805.forcingFStar`,
  `Papers.arxiv_2309_15805.closedFormSolution`,
  `Papers.arxiv_2309_15805.isDegenerateSolution_closedFormSolution`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2309_15805

section ExactAlgorithm

private theorem continuous_finset_sum_e {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_linftyOp_e {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) :
    @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) M := by
  rwa [Matrix.linftyOpTopologicalSpace_eq]

private noncomputable def mulVecCLM_e {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  M.mulVecLin.toContinuousLinearMap

private noncomputable def mulVecOpCLM_e (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := mulVecCLM_e
      map_add' := fun M N ↦ by ext x i; simp [mulVecCLM_e]
      map_smul' := fun c M ↦ by ext x i; simp [mulVecCLM_e] }
    1
    (fun M ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦
        Matrix.linfty_opNorm_mulVec M x)

private theorem continuous_mulVec_e {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : Continuous M)
    {v : ℝ → (Fin n → ℝ)} (hv : Continuous v) :
    Continuous fun t ↦ M t *ᵥ v t :=
  ((mulVecOpCLM_e n).continuous.comp (continuous_linftyOp_e hM)).clm_apply hv

private theorem continuous_linearPropagator_left_e {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t : ℝ) :
    Continuous fun τ : ℝ ↦ TauCeti.linearPropagator A t τ :=
  (TauCeti.continuous_linearPropagator (continuous_linftyOp_e hA)).comp
    (continuous_const.prodMk continuous_id)

private theorem cauchyOp_mulVec_const_e {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : Continuous P)
    (v : Fin n → ℝ) (a t : ℝ) :
    cauchyOp hT A P a t *ᵥ v = cauchyVecOp hT A (fun τ ↦ P τ *ᵥ v) a t := by
  rw [cauchyOp_def, cauchyVecOp_def]
  have hcont : Continuous fun τ : ℝ ↦ TauCeti.linearPropagator (extendMatrix hT A) t τ * P τ :=
    (continuous_linearPropagator_left_e (continuous_extendMatrix hT A) t).mul hP
  let rightMulV : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M *ᵥ v
        map_add' := fun M N ↦ Matrix.add_mulVec M N v
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
      ‖v‖
      (fun M ↦ mul_comm ‖M‖ ‖v‖ ▸ Matrix.linfty_opNorm_mulVec M v)
  simpa [rightMulV, Matrix.mulVec_mulVec] using
    (rightMulV.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a t)).symm

private theorem intervalIntegral_finset_sum_e {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-- Auxiliary vector `μ*_s` computed in Step VII of the exact parameterization algorithm
(Equation (3.7), line 496). -/
noncomputable def muStar {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ))
    (lamStar : Fin Δ.m → Fin n → ℝ) (s : Fin k) : Fin n → ℝ :=
  (∑ j : Fin Δ.m, (∑ p : Fin k, blockM A φ ψ Δ s p * blockV A φ ψ Δ p j) *ᵥ lamStar j) +
    ∑ p : Fin k, blockM A φ ψ Δ s p *ᵥ blockg A ψ Δ f p

/-- Continuous forcing term `ℱ*(t)` constructed in Step VII of the exact parameterization
algorithm (Equation (3.8), line 501). -/
noncomputable def forcingFStar {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ))
    (lamStar : Fin Δ.m → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  (∑ s : Fin k, extendMatrix Δ.zero_le_T (φ s) t *ᵥ
    (muStar A φ ψ Δ f lamStar s +
      ∑ r : Fin Δ.m, (∫ τ in Δ.left r..Δ.right r, extendMatrix Δ.zero_le_T (ψ s) τ) *ᵥ
        lamStar r)) +
    extendVec Δ.zero_le_T f t

/-- Closed-form fundamental-matrix solution `x*(t)` of Equations (3.9)–(3.10) (`main.tex`,
lines 515–519) constructed from subinterval fundamental matrices `X_r(t)` and `λ*`. -/
noncomputable def closedFormSolution {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ))
    (X : Fin Δ.m → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (lamStar : Fin Δ.m → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  if ht : 0 ≤ t ∧ t < T then
    let r : Fin Δ.m := Classical.choose (Δ.existsUnique_mem_Ico ht).exists
    (X r t * (X r (Δ.left r))⁻¹) *ᵥ lamStar r +
      X r t *ᵥ ∫ τ in Δ.left r..t, (X r τ)⁻¹ *ᵥ forcingFStar A φ ψ Δ f lamStar τ
  else
    let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩
    (X m' T * (X m' (Δ.left m'))⁻¹) *ᵥ lamStar m' +
      X m' T *ᵥ ∫ τ in Δ.left m'..T, (X m' τ)⁻¹ *ᵥ forcingFStar A φ ψ Δ f lamStar τ

/-- **Exact closed-form solution theorem (Section 3, Equations (3.7)–(3.10), lines 513–520).**
For a regular partition `Δ_m ∈ σ(k, [0, T])`, invertible subinterval fundamental matrices `X_r(t)`
solving `dX_r/dt = A(t) X_r(t)`, and a solution `λ*` of `Q_*(Δ_m) λ* = -F_*(Δ_m)`, the closed-form
expression (3.9)–(3.10) agrees on `[0, T]` with the glued trajectory of Lemma 2.1(b) and solves
the degenerate-kernel multipoint boundary value problem (2.1)–(2.2). -/
theorem isDegenerateSolution_closedFormSolution {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {d : Fin n → ℝ}
    {X : Fin Δ.m → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ (r : Fin Δ.m) (t : ℝ), HasDerivAt (X r) (extendMatrix Δ.zero_le_T A t * X r t) t)
    (hX_unit : ∀ r : Fin Δ.m, IsUnit (X r (Δ.left r)))
    {lamStar : Fin Δ.m → Fin n → ℝ}
    (hlam : matrixQStar A φ ψ Δ B *ᵥ (fun r : Fin Δ.m × Fin n ↦ lamStar r.1 r.2) =
      -vecFStar A φ ψ Δ B f d) :
    ∃ x : C(Set.Icc 0 T, Fin n → ℝ),
      (∀ t : Set.Icc 0 T, x t = closedFormSolution A φ ψ Δ f X lamStar t.1) ∧
      IsDegenerateSolution A φ ψ Δ B f d x := by
  have hunique := (specialCauchyUniquelySolvable_iff_isRegularPartition A φ ψ Δ).mpr hreg
  rw [isSpecialCauchyUniquelySolvable_def] at hunique
  obtain ⟨uStar, huStar, _⟩ := hunique f lamStar
  obtain ⟨hmatch, hu0, hsol⟩ := lemma_2_1_b hreg hlam huStar
  refine ⟨glueContinuousMap lamStar uStar hmatch hu0, fun ⟨t, ht⟩ ↦ ?_, hsol⟩
  have hmu_eq (s : Fin k) :
      muOf Δ ψ uStar lamStar s =
        muStar A φ ψ Δ f lamStar s +
          ∑ r : Fin Δ.m, (∫ τ in Δ.left r..Δ.right r, extendMatrix Δ.zero_le_T (ψ s) τ) *ᵥ
            lamStar r := by
    rw [muOf_eq_of_isRegularPartition hreg huStar s, muStar]
    simp only [Matrix.add_mulVec, Finset.sum_add_distrib]
    abel
  have hbranch (r : Fin Δ.m) (σ : ℝ) (hσ : σ ∈ Set.Icc (Δ.left r) (Δ.right r)) :
      lamStar r + uStar r ⟨σ, hσ⟩ =
        (X r σ * (X r (Δ.left r))⁻¹) *ᵥ lamStar r +
          X r σ *ᵥ ∫ τ in Δ.left r..σ, (X r τ)⁻¹ *ᵥ forcingFStar A φ ψ Δ f lamStar τ := by
    have hprop_l : X r σ * (X r (Δ.left r))⁻¹ =
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) σ (Δ.left r) :=
      fundamentalMatrix_mul_inv_eq_linearPropagator Δ.zero_le_T A (hX r) (hX_unit r) σ (Δ.left r)
    have hprop_τ (τ : ℝ) : X r σ * (X r τ)⁻¹ =
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) σ τ :=
      fundamentalMatrix_mul_inv_eq_linearPropagator Δ.zero_le_T A (hX r) (hX_unit r) σ τ
    have hint_rep := (isSpecialCauchySolution_iff_integral A φ ψ Δ f lamStar uStar).mp
      huStar r σ hσ
    have hF_cont : Continuous (forcingFStar A φ ψ Δ f lamStar) := by
      refine (continuous_pi fun i : Fin n ↦ ?_).add (continuous_extendVec Δ.zero_le_T f)
      simp only [Finset.sum_apply]
      exact continuous_finset_sum_e Finset.univ fun s _ ↦
        (continuous_apply i).comp (continuous_mulVec_e
          (continuous_extendMatrix Δ.zero_le_T (φ s)) continuous_const)
    have hX_inv_cont : Continuous fun τ : ℝ ↦ (X r τ)⁻¹ *ᵥ forcingFStar A φ ψ Δ f lamStar τ := by
      have hXinv : Continuous fun τ : ℝ ↦ (X r τ)⁻¹ := by
        have hX0_det : IsUnit (X r (Δ.left r)).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp (hX_unit r)
        have heq_inv : (fun τ : ℝ ↦ (X r τ)⁻¹) = fun τ : ℝ ↦
            (X r (Δ.left r))⁻¹ *
              TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ := by
          funext τ
          have hprop_inv := fundamentalMatrix_mul_inv_eq_linearPropagator
            Δ.zero_le_T A (hX r) (hX_unit r) (Δ.left r) τ
          calc (X r τ)⁻¹ = 1 * (X r τ)⁻¹ := (Matrix.one_mul _).symm
            _ = ((X r (Δ.left r))⁻¹ * X r (Δ.left r)) * (X r τ)⁻¹ := by
                rw [Matrix.nonsing_inv_mul (X r (Δ.left r)) hX0_det]
            _ = (X r (Δ.left r))⁻¹ * (X r (Δ.left r) * (X r τ)⁻¹) := Matrix.mul_assoc _ _ _
            _ = (X r (Δ.left r))⁻¹ *
                  TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.left r) τ := by
                rw [hprop_inv]
        rw [heq_inv]
        exact continuous_const.mul
          (continuous_linearPropagator_left_e (continuous_extendMatrix Δ.zero_le_T A) (Δ.left r))
      exact continuous_mulVec_e hXinv hF_cont
    have hmul_int :
        X r σ *ᵥ (∫ τ in Δ.left r..σ, (X r τ)⁻¹ *ᵥ forcingFStar A φ ψ Δ f lamStar τ) =
        cauchyVecOp Δ.zero_le_T A (forcingFStar A φ ψ Δ f lamStar) (Δ.left r) σ := by
      have hcomm := ((mulVecCLM_e (X r σ)).intervalIntegral_comp_comm
        (hX_inv_cont.intervalIntegrable (μ := MeasureTheory.volume) (Δ.left r) σ)).symm
      rw [cauchyVecOp_def]
      refine hcomm.trans (intervalIntegral.integral_congr fun τ _ ↦ ?_)
      change X r σ *ᵥ ((X r τ)⁻¹ *ᵥ forcingFStar A φ ψ Δ f lamStar τ) = _
      rw [Matrix.mulVec_mulVec, hprop_τ τ]
    have hF_cauchy :
        cauchyVecOp Δ.zero_le_T A (forcingFStar A φ ψ Δ f lamStar) (Δ.left r) σ =
        (∑ s : Fin k,
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ s)) (Δ.left r) σ *ᵥ
            muOf Δ ψ uStar lamStar s) +
        cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) σ := by
      rw [cauchyVecOp_def]
      have hcontΦ (s : Fin k) : Continuous fun τ ↦
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) σ τ *ᵥ
            (extendMatrix Δ.zero_le_T (φ s) τ *ᵥ muOf Δ ψ uStar lamStar s) :=
        continuous_mulVec_e
          (continuous_linearPropagator_left_e (continuous_extendMatrix Δ.zero_le_T A) σ)
          (continuous_mulVec_e (continuous_extendMatrix Δ.zero_le_T (φ s)) continuous_const)
      have hcontSum : Continuous fun τ ↦ ∑ s : Fin k,
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) σ τ *ᵥ
            (extendMatrix Δ.zero_le_T (φ s) τ *ᵥ muOf Δ ψ uStar lamStar s) :=
        continuous_pi fun i : Fin n ↦ by
          simp only [Finset.sum_apply]
          exact continuous_finset_sum_e Finset.univ fun s _ ↦ (continuous_apply i).comp (hcontΦ s)
      have hcontf : Continuous fun τ ↦
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) σ τ *ᵥ
            extendVec Δ.zero_le_T f τ :=
        continuous_mulVec_e
          (continuous_linearPropagator_left_e (continuous_extendMatrix Δ.zero_le_T A) σ)
          (continuous_extendVec Δ.zero_le_T f)
      have h1 (τ : ℝ) :
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) σ τ *ᵥ
            forcingFStar A φ ψ Δ f lamStar τ =
          (∑ s : Fin k, TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) σ τ *ᵥ
            (extendMatrix Δ.zero_le_T (φ s) τ *ᵥ muOf Δ ψ uStar lamStar s)) +
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) σ τ *ᵥ
            extendVec Δ.zero_le_T f τ := by
        simp only [forcingFStar, hmu_eq, Matrix.mulVec_add, Matrix.mulVec_sum]
      simp_rw [h1]
      rw [intervalIntegral.integral_add (μ := MeasureTheory.volume)
          (hcontSum.intervalIntegrable _ _) (hcontf.intervalIntegrable _ _),
        intervalIntegral_finset_sum_e Finset.univ (fun s _ ↦ hcontΦ s) _ _,
        ← cauchyVecOp_def]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← cauchyVecOp_def,
        ← cauchyOp_mulVec_const_e Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T (φ s))]
    have hprop_lam :
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) σ (Δ.left r) *ᵥ lamStar r =
        lamStar r +
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) σ *ᵥ lamStar r := by
      have hsub := linearPropagator_sub_one_eq_integral
        (continuous_extendMatrix Δ.zero_le_T A) (Δ.left r) σ
      have hmul := congr_arg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ lamStar r) hsub
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← cauchyOp_def] at hmul
      exact sub_eq_iff_eq_add'.mp hmul
    rw [hprop_l, hmul_int, hF_cauchy, hint_rep, hprop_lam]
    abel
  rw [glueContinuousMap_apply, gluePiecewise_def, closedFormSolution]
  split_ifs with htIco
  · dsimp only
    set hex := (Δ.existsUnique_mem_Ico htIco).exists
    let r := Classical.choose hex
    have hr_spec : t ∈ Set.Ico (Δ.left r) (Δ.right r) := Classical.choose_spec hex
    have hmem : t ∈ Set.Icc (Δ.left r) (Δ.right r) := ⟨hr_spec.1, hr_spec.2.le⟩
    rw [extendSubinterval_apply_mem r (uStar r) hmem]
    exact hbranch r t hmem
  · dsimp only
    have ht_eq : t = T := le_antisymm ht.2 (not_lt.mp fun hlt ↦ htIco ⟨ht.1, hlt⟩)
    have hm := Δ.hm
    let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hright_m' : Δ.right m' = T := by
      rw [Partition.right_def]
      have hsucc : m'.succ = ⟨Δ.m, Nat.lt_succ_self Δ.m⟩ := by
        ext; simp [m']; omega
      rw [hsucc, Δ.right_eq]
    have hmem_r : Δ.right m' ∈ Set.Icc (Δ.left m') (Δ.right m') :=
      Set.right_mem_Icc.mpr (Δ.left_le_right m')
    have hT_mem : T ∈ Set.Icc (Δ.left m') (Δ.right m') :=
      ⟨(Δ.left_le_right m').trans hright_m'.le, hright_m'.ge⟩
    have hres := hbranch m' T hT_mem
    have hsub : (⟨Δ.right m', hmem_r⟩ : Set.Icc (Δ.left m') (Δ.right m')) = ⟨T, hT_mem⟩ :=
      Subtype.ext hright_m'
    rwa [hsub]

end ExactAlgorithm

end Papers.arxiv_2309_15805
