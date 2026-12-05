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

public import Papers.arxiv_2309_15805.BVPDefs

import TauCeti.Analysis.Matrix.Normed

/-!
# Parameterization Reduction, Regular Partitions, and Lemma 2.1

Reduction of the degenerate-kernel multipoint boundary value problem (2.1)–(2.2) to the
finite-dimensional algebraic system `Q_*(Δ_m) λ = -F_*(Δ_m)` via the special Cauchy problem
(2.3)–(2.4):

1. **Interval variation-of-constants equivalence**: global differentiation and closed-interval
   uniqueness for `dy/dt = A(t) y + g(t)` in terms of `TauCeti.linearPropagator`.
2. **Special Cauchy problem equivalence and regular partitions**: equivalence between the special
   Cauchy problem (2.3)–(2.4) and the algebraic system `[I - G(Δ_m)] μ = V(Δ_m) λ + g(f, Δ_m)`
   (Equation (2.13)), proving `IsSpecialCauchyUniquelySolvable ↔ IsRegularPartition` and
   nonemptiness of the set `σ(k, [0, T])` of regular partitions for `T > 0`.
3. **Supremum matrix norm**: `matSupNorm` and `norm_apply_le_matSupNorm` on
   `C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)`.

## Main declarations

* `Papers.arxiv_2309_15805.hasDerivAt_linearPropagator_mulVec_add_integral`,
  `Papers.arxiv_2309_15805.eq_linearPropagator_mulVec_add_integral_of_Icc`:
  two-time Duhamel variation-of-constants formulas on `ℝ` and `[a, b]`.
* `Papers.arxiv_2309_15805.muOf`,
  `Papers.arxiv_2309_15805.isSpecialCauchySolution_iff_integral`,
  `Papers.arxiv_2309_15805.specialCauchyUniquelySolvable_iff_isRegularPartition`,
  `Papers.arxiv_2309_15805.exists_isRegularPartition`:
  equivalence of (2.3)–(2.4) with `[I - G(Δ_m)] μ = V(Δ_m) λ + g(f, Δ_m)` and existence of
  regular partitions `Δ_m ∈ σ(k, [0, T])`.
* `Papers.arxiv_2309_15805.matSupNorm`,
  `Papers.arxiv_2309_15805.norm_apply_le_matSupNorm`,
  `Papers.arxiv_2309_15805.matSupNorm_nonneg`:
  supremum `L∞`-operator norm on `C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)`.

## Source correspondence

- Section 2, Equations (2.7)–(2.13) (`main.tex`, lines 151–220):
  `Papers.arxiv_2309_15805.isSpecialCauchySolution_iff_integral`,
  `Papers.arxiv_2309_15805.specialCauchyUniquelySolvable_iff_isRegularPartition`,
  `Papers.arxiv_2309_15805.exists_isRegularPartition`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2309_15805

/-! ### Linear Integral Helpers and Interval Variation-of-Constants Formula -/

section VariationOfConstants

private theorem continuous_finset_sum_p {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def mulVecCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  M.mulVecLin.toContinuousLinearMap

private noncomputable def mulVecOpCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := mulVecCLM
      map_add' := fun M N ↦ by ext x i; simp [mulVecCLM]
      map_smul' := fun c M ↦ by ext x i; simp [mulVecCLM] }
    1
    (fun M ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦
        Matrix.linfty_opNorm_mulVec M x)

private noncomputable def mulVecRightCLM {n : ℕ} (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }

private noncomputable def mulLeftCLM {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ C * M
      map_add' := fun M N ↦ Matrix.mul_add C M N
      map_smul' := fun c M ↦ Matrix.mul_smul C c M }

private theorem continuous_linftyOp {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) :
    @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) M := by
  rwa [Matrix.linftyOpTopologicalSpace_eq]

private theorem integral_mulVec_const {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) (v : Fin n → ℝ) (a b : ℝ) :
    (∫ τ in a..b, M τ *ᵥ v) = (∫ τ in a..b, M τ) *ᵥ v := by
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  exact (mulVecRightCLM v).intervalIntegral_comp_comm
    ((continuous_linftyOp hM).intervalIntegrable a b)

private theorem const_mulVec_integral {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {g : ℝ → (Fin n → ℝ)} (hg : Continuous g) (a b : ℝ) :
    C *ᵥ (∫ τ in a..b, g τ) = ∫ τ in a..b, C *ᵥ g τ :=
  ((mulVecCLM C).intervalIntegral_comp_comm (hg.intervalIntegrable a b)).symm

private theorem const_mul_integral {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : Continuous M) (a b : ℝ) :
    C * (∫ τ in a..b, M τ) = ∫ τ in a..b, C * M τ := by
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  exact ((mulLeftCLM C).intervalIntegral_comp_comm
    ((continuous_linftyOp hM).intervalIntegrable a b)).symm

private theorem continuous_mulVecCLM {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) : Continuous (fun t ↦ mulVecCLM (A t)) :=
  (mulVecOpCLM n).continuous.comp (continuous_linftyOp hA)

private theorem hasDerivAt_mulVec_prod {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → (Fin n → ℝ)} {u' : Fin n → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ M τ *ᵥ u τ) (M' *ᵥ u t + M t *ᵥ u') t := by
  have hop : HasDerivAt (fun τ ↦ mulVecCLM (M τ)) (mulVecCLM M') t :=
    (mulVecOpCLM n).hasFDerivAt.comp_hasDerivAt t hM
  simpa [mulVecCLM] using hop.clm_apply hu

private theorem intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ τ in a..b, ∑ i ∈ s, f i τ) = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hsum_int : IntervalIntegrable (fun τ ↦ ∑ i ∈ s, f i τ) MeasureTheory.volume a b := by
      have : (fun τ ↦ ∑ i ∈ s, f i τ) = ∑ i ∈ s, f i := by ext τ; simp
      rw [this]
      exact IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem linearPropagator_mulVecCLM {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (t s : ℝ) (x₀ : Fin n → ℝ) :
    TauCeti.linearPropagator (fun τ ↦ mulVecCLM (A τ)) t s x₀ =
      TauCeti.linearPropagator A t s *ᵥ x₀ := by
  have hA' := continuous_linftyOp hA
  let w : ℝ → (Fin n → ℝ) := fun τ ↦ TauCeti.linearPropagator A τ s *ᵥ x₀
  have hw_deriv : ∀ τ : ℝ, HasDerivAt w (mulVecCLM (A τ) (w τ)) τ := by
    intro τ
    have hd := hasDerivAt_mulVec_prod
      (TauCeti.hasDerivAt_linearPropagator_left hA' τ s) (hasDerivAt_const τ x₀)
    refine hd.congr_deriv ?_
    ext i
    simp [w, mulVecCLM, Matrix.mulVec_mulVec]
  have heq := TauCeti.eq_linearPropagator_apply (continuous_mulVecCLM hA) hw_deriv t s
  simp only [w, TauCeti.linearPropagator_self hA' s, Matrix.one_mulVec] at heq
  exact heq.symm

/-- **Forward differentiation of the matrix-vector Duhamel integral on `ℝ`.** -/
theorem hasDerivAt_linearPropagator_mulVec_add_integral {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {g : ℝ → (Fin n → ℝ)} (hg : Continuous g) (t₀ : ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ TauCeti.linearPropagator A τ t₀ *ᵥ x₀ +
        ∫ s in t₀..τ, TauCeti.linearPropagator A τ s *ᵥ g s)
      (A t *ᵥ (TauCeti.linearPropagator A t t₀ *ᵥ x₀ +
        ∫ s in t₀..t, TauCeti.linearPropagator A t s *ᵥ g s) + g t) t := by
  have hfun :
      (fun τ ↦ TauCeti.linearPropagator A τ t₀ *ᵥ x₀ +
        ∫ s in t₀..τ, TauCeti.linearPropagator A τ s *ᵥ g s) =
      fun τ ↦ TauCeti.linearPropagator (fun σ ↦ mulVecCLM (A σ)) τ t₀ x₀ +
        ∫ s in t₀..τ, TauCeti.linearPropagator (fun σ ↦ mulVecCLM (A σ)) τ s (g s) := by
    ext τ
    simp_rw [linearPropagator_mulVecCLM hA]
  rw [hfun]
  have hclm :=
    TauCeti.hasDerivAt_linearPropagator_apply_add_integral (continuous_mulVecCLM hA) hg t₀ x₀ t
  refine hclm.congr_deriv ?_
  simp_rw [linearPropagator_mulVecCLM hA]
  rfl

/-- **Closed-interval uniqueness and Duhamel representation.** Any continuous curve
`w : ℝ → (Fin n → ℝ)` on `[a, b]` (`a < b`) solving `w' t = A t *ᵥ w t + g t` on `(a, b)`
equals `linearPropagator A t a *ᵥ w a + ∫ s in a..t, linearPropagator A t s *ᵥ g s` for all
`t ∈ [a, b]`. -/
theorem eq_linearPropagator_mulVec_add_integral_of_Icc {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {g : ℝ → (Fin n → ℝ)} (hg : Continuous g) {a b : ℝ} (_hab : a < b)
    {w : ℝ → (Fin n → ℝ)} (hwcont : ContinuousOn w (Set.Icc a b))
    (hwderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt w (A t *ᵥ w t + g t) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    w t = TauCeti.linearPropagator A t a *ᵥ w a +
      ∫ s in a..t, TauCeti.linearPropagator A t s *ᵥ g s := by
  have hA' := continuous_linftyOp hA
  rcases ht.1.eq_or_lt with rfl | hat
  · simp [TauCeti.linearPropagator_self hA' a]
  let v : ℝ → (Fin n → ℝ) := fun τ ↦
    TauCeti.linearPropagator A τ a *ᵥ w a + ∫ s in a..τ, TauCeti.linearPropagator A τ s *ᵥ g s
  have hvcont : Continuous v :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_linearPropagator_mulVec_add_integral hA hg a (w a) τ).continuousAt
  let z : ℝ → (Fin n → ℝ) := fun s ↦ TauCeti.linearPropagator A a s *ᵥ (w s - v s)
  have hzcont : ContinuousOn z (Set.Icc a b) := by
    have hprop : Continuous fun s : ℝ ↦
        TauCeti.linearPropagator (fun σ ↦ mulVecCLM (A σ)) a s :=
      (TauCeti.continuous_linearPropagator (continuous_mulVecCLM hA)).comp
        (continuous_const.prodMk continuous_id)
    have hzeq : z = fun s ↦
        TauCeti.linearPropagator (fun σ ↦ mulVecCLM (A σ)) a s (w s - v s) := by
      ext s
      simp_rw [z, linearPropagator_mulVecCLM hA]
    rw [hzeq]
    exact hprop.continuousOn.clm_apply (hwcont.sub hvcont.continuousOn)
  have hzderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt z 0 s := by
    intro s hs
    have hds : HasDerivAt (fun σ ↦ TauCeti.linearPropagator A a σ)
        (-(TauCeti.linearPropagator A a s * A s)) s :=
      TauCeti.hasDerivAt_linearPropagator_right hA' a s
    have hdiff : HasDerivAt (fun σ ↦ w σ - v σ) (A s *ᵥ (w s - v s)) s := by
      refine ((hwderiv s hs).sub
        (hasDerivAt_linearPropagator_mulVec_add_integral hA hg a (w a) s)).congr_deriv ?_
      rw [Matrix.mulVec_sub]
      abel
    have hprod := hasDerivAt_mulVec_prod hds hdiff
    refine hprod.congr_deriv ?_
    ext i
    simp [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le
    (ContinuousOn.mono hzcont (Set.Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hzderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hza : z a = 0 := by
    simp only [z, v, TauCeti.linearPropagator_self hA' a, Matrix.one_mulVec,
      intervalIntegral.integral_same, add_zero, sub_self, Matrix.mulVec_zero]
  rw [hza, sub_zero] at hftc
  have hmul : TauCeti.linearPropagator A t a *ᵥ z t = 0 := by rw [← hftc, Matrix.mulVec_zero]
  have hcancel : TauCeti.linearPropagator A t a *ᵥ z t = w t - v t := by
    simp only [z, Matrix.mulVec_mulVec,
      TauCeti.linearPropagator_mul_linearPropagator hA' t a t,
      TauCeti.linearPropagator_self hA' t, Matrix.one_mulVec]
  exact sub_eq_zero.mp (hcancel.symm.trans hmul)

end VariationOfConstants

/-! ### Special Cauchy Problem Equivalence and Existence of Regular Partitions -/

section SpecialCauchyEquivalence

/-- The auxiliary parameter vector `μ_j = ∑_{s=1}^m ∫_{t_{s-1}}^{t_s} ψ_j(τ)(u_s(τ) + λ_s) dτ`
introduced on lines 164–165 of `main.tex`. -/
noncomputable def muOf {n k : ℕ} {T : ℝ} (Δ : Partition T)
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (u : PiecewiseCont n Δ) (lam : Fin Δ.m → Fin n → ℝ) (j : Fin k) : Fin n → ℝ :=
  ∑ s : Fin Δ.m, ∫ τ in Δ.left s..Δ.right s,
    extendMatrix Δ.zero_le_T (ψ j) τ *ᵥ (extendSubinterval s (u s) τ + lam s)

theorem muOf_def {n k : ℕ} {T : ℝ} (Δ : Partition T)
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (u : PiecewiseCont n Δ) (lam : Fin Δ.m → Fin n → ℝ) (j : Fin k) :
    muOf Δ ψ u lam j =
      ∑ s : Fin Δ.m, ∫ τ in Δ.left s..Δ.right s,
        extendMatrix Δ.zero_le_T (ψ j) τ *ᵥ (extendSubinterval s (u s) τ + lam s) := by
  rw [muOf]

private theorem continuous_mulVec_of_continuous {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : Continuous M)
    {v : ℝ → (Fin n → ℝ)} (hv : Continuous v) :
    Continuous fun t ↦ M t *ᵥ v t :=
  ((mulVecOpCLM n).continuous.comp (continuous_linftyOp hM)).clm_apply hv

private theorem continuous_linearPropagator_left {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t : ℝ) :
    Continuous fun τ : ℝ ↦ TauCeti.linearPropagator A t τ :=
  (TauCeti.continuous_linearPropagator (continuous_linftyOp hA)).comp
    (continuous_const.prodMk continuous_id)

private theorem continuous_cauchyOp {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : Continuous P) (a : ℝ) :
    Continuous (cauchyOp hT A P a) := by
  have hcont_aP : Continuous fun τ ↦ TauCeti.linearPropagator (extendMatrix hT A) a τ * P τ :=
    (continuous_linearPropagator_left (continuous_extendMatrix hT A) a).mul hP
  have hfac : cauchyOp hT A P a = fun t : ℝ ↦
      TauCeti.linearPropagator (extendMatrix hT A) t a *
        ∫ τ in a..t, TauCeti.linearPropagator (extendMatrix hT A) a τ * P τ := by
    ext t
    have hint_eq : (∫ τ in a..t, TauCeti.linearPropagator (extendMatrix hT A) t τ * P τ) =
        ∫ τ in a..t,
          TauCeti.linearPropagator (extendMatrix hT A) t a *
            (TauCeti.linearPropagator (extendMatrix hT A) a τ * P τ) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
        Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
      have hA' : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
          (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) (extendMatrix hT A) := by
        rw [Matrix.linftyOpTopologicalSpace_eq]
        exact continuous_extendMatrix hT A
      rw [← Matrix.mul_assoc,
        TauCeti.linearPropagator_mul_linearPropagator hA' t a τ]
    rw [cauchyOp_def, const_mul_integral (TauCeti.linearPropagator (extendMatrix hT A) t a)
      hcont_aP, hint_eq]
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  have hA' : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) (extendMatrix hT A) := by
    rw [Matrix.linftyOpTopologicalSpace_eq]
    exact continuous_extendMatrix hT A
  have hP' : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) P := by
    rw [Matrix.linftyOpTopologicalSpace_eq]
    exact hP
  rw [hfac]
  exact ((TauCeti.continuous_linearPropagator hA').comp (continuous_id.prodMk continuous_const)).mul
    (intervalIntegral.continuous_primitive
      (fun u v ↦ ((continuous_linearPropagator_left (continuous_extendMatrix hT A) a).mul
        hP').intervalIntegrable u v) a)

private theorem continuous_cauchyVecOp {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    {g : ℝ → (Fin n → ℝ)} (hg : Continuous g) (a : ℝ) :
    Continuous (cauchyVecOp hT A g a) :=
  continuous_iff_continuousAt.mpr fun t ↦ by
    have hd := hasDerivAt_linearPropagator_mulVec_add_integral
      (continuous_extendMatrix hT A) hg a 0 t
    have heq : (fun τ ↦ TauCeti.linearPropagator (extendMatrix hT A) τ a *ᵥ 0 +
        ∫ s in a..τ, TauCeti.linearPropagator (extendMatrix hT A) τ s *ᵥ g s) =
        cauchyVecOp hT A g a := by
      ext τ
      rw [cauchyVecOp_def, Matrix.mulVec_zero, zero_add]
    rw [heq] at hd
    exact hd.continuousAt

private theorem cauchyOp_mulVec_const {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : Continuous P)
    (v : Fin n → ℝ) (a t : ℝ) :
    cauchyOp hT A P a t *ᵥ v = cauchyVecOp hT A (fun τ ↦ P τ *ᵥ v) a t := by
  have hcont : Continuous fun τ ↦ TauCeti.linearPropagator (extendMatrix hT A) t τ * P τ :=
    (continuous_linearPropagator_left (continuous_extendMatrix hT A) t).mul hP
  rw [cauchyOp_def, cauchyVecOp_def, ← integral_mulVec_const hcont v a t]
  simp_rw [Matrix.mulVec_mulVec]

private theorem continuous_extendSubinterval {n : ℕ} {T : ℝ} {Δ : Partition T} (r : Fin Δ.m)
    (ur : C(Set.Icc (Δ.left r) (Δ.right r), Fin n → ℝ)) :
    Continuous (extendSubinterval r ur) := by
  have heq : extendSubinterval r ur =
      fun t ↦ ur (Set.projIcc (Δ.left r) (Δ.right r) (Δ.left_le_right r) t) := by
    ext t
    rw [extendSubinterval_def]
  rw [heq]
  exact ur.continuous.comp continuous_projIcc

/-- **Integral representation (Equation (2.8)) of the special Cauchy problem (2.3)–(2.4).** -/
theorem isSpecialCauchySolution_iff_integral {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ))
    (lam : Fin Δ.m → Fin n → ℝ) (u : PiecewiseCont n Δ) :
    IsSpecialCauchySolution A φ ψ Δ f lam u ↔
      ∀ (r : Fin Δ.m) (t : ℝ) (ht : t ∈ Set.Icc (Δ.left r) (Δ.right r)),
        u r ⟨t, ht⟩ =
          (∑ j : Fin k,
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) t *ᵥ
              muOf Δ ψ u lam j) +
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) t *ᵥ lam r +
          cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) t := by
  let μ := muOf Δ ψ u lam
  let g_rhs : Fin Δ.m → ℝ → (Fin n → ℝ) := fun r t ↦
    extendMatrix Δ.zero_le_T A t *ᵥ lam r +
      (∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) t *ᵥ μ j) +
      extendVec Δ.zero_le_T f t
  have hg_cont (r : Fin Δ.m) : Continuous (g_rhs r) := by
    refine ((continuous_mulVec_of_continuous (continuous_extendMatrix Δ.zero_le_T A)
      continuous_const).add ?_).add (continuous_extendVec Δ.zero_le_T f)
    refine continuous_pi fun i ↦ ?_
    simp only [Finset.sum_apply]
    refine continuous_finset_sum_p Finset.univ fun j _ ↦ ?_
    exact (continuous_apply i).comp (continuous_mulVec_of_continuous
      (continuous_extendMatrix Δ.zero_le_T (φ j)) continuous_const)
  have hrhs_eq (r : Fin Δ.m) (t : ℝ) :
      extendMatrix Δ.zero_le_T A t *ᵥ (extendSubinterval r (u r) t + lam r) +
        (∑ s : Fin Δ.m, ∑ j : Fin k,
          ∫ τ in Δ.left s..Δ.right s,
            (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
              (extendSubinterval s (u s) τ + lam s)) +
        extendVec Δ.zero_le_T f t =
      extendMatrix Δ.zero_le_T A t *ᵥ extendSubinterval r (u r) t + g_rhs r t := by
    have hsum :
        (∑ s : Fin Δ.m, ∑ j : Fin k,
          ∫ τ in Δ.left s..Δ.right s,
            (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
              (extendSubinterval s (u s) τ + lam s)) =
        ∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) t *ᵥ μ j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [μ, muOf, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hint_cont : Continuous fun τ : ℝ ↦
          extendMatrix Δ.zero_le_T (ψ j) τ *ᵥ (extendSubinterval s (u s) τ + lam s) :=
        continuous_mulVec_of_continuous (continuous_extendMatrix Δ.zero_le_T (ψ j))
          ((continuous_extendSubinterval s (u s)).add continuous_const)
      rw [const_mulVec_integral (extendMatrix Δ.zero_le_T (φ j) t) hint_cont]
      simp_rw [Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_add, hsum]
    simp only [g_rhs]
    abel
  have hcauchy_eq (r : Fin Δ.m) (t : ℝ) :
      cauchyVecOp Δ.zero_le_T A (g_rhs r) (Δ.left r) t =
        (∑ j : Fin k,
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) t *ᵥ μ j) +
        cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) t *ᵥ lam r +
        cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) t := by
    rw [cauchyVecOp_def]
    have h1 : (fun τ ↦ TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ g_rhs r τ) =
        fun τ ↦
          (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            (extendMatrix Δ.zero_le_T A τ *ᵥ lam r) +
          ∑ j : Fin k, TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            (extendMatrix Δ.zero_le_T (φ j) τ *ᵥ μ j)) +
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            extendVec Δ.zero_le_T f τ := by
      ext τ
      simp only [g_rhs, Matrix.mulVec_add, Matrix.mulVec_sum]
    have hcontA : Continuous fun τ ↦
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
          (extendMatrix Δ.zero_le_T A τ *ᵥ lam r) :=
      continuous_mulVec_of_continuous
        (continuous_linearPropagator_left (continuous_extendMatrix Δ.zero_le_T A) t)
        (continuous_mulVec_of_continuous (continuous_extendMatrix Δ.zero_le_T A) continuous_const)
    have hcontΦ (j : Fin k) : Continuous fun τ ↦
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
          (extendMatrix Δ.zero_le_T (φ j) τ *ᵥ μ j) :=
      continuous_mulVec_of_continuous
        (continuous_linearPropagator_left (continuous_extendMatrix Δ.zero_le_T A) t)
        (continuous_mulVec_of_continuous (continuous_extendMatrix Δ.zero_le_T (φ j))
          continuous_const)
    have hcontf : Continuous fun τ ↦
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
          extendVec Δ.zero_le_T f τ :=
      continuous_mulVec_of_continuous
        (continuous_linearPropagator_left (continuous_extendMatrix Δ.zero_le_T A) t)
        (continuous_extendVec Δ.zero_le_T f)
    have hcontSum : Continuous fun τ ↦ ∑ j : Fin k,
        TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
          (extendMatrix Δ.zero_le_T (φ j) τ *ᵥ μ j) :=
      continuous_pi fun i ↦ by
        simp only [Finset.sum_apply]
        exact continuous_finset_sum_p Finset.univ fun j _ ↦
          (continuous_apply i).comp (hcontΦ j)
    have hadd1 :
        (∫ τ in Δ.left r..t,
          ((TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            (extendMatrix Δ.zero_le_T A τ *ᵥ lam r) +
          ∑ j : Fin k, TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            (extendMatrix Δ.zero_le_T (φ j) τ *ᵥ μ j)) +
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            extendVec Δ.zero_le_T f τ)) =
        (∫ τ in Δ.left r..t,
          (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            (extendMatrix Δ.zero_le_T A τ *ᵥ lam r) +
          ∑ j : Fin k, TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            (extendMatrix Δ.zero_le_T (φ j) τ *ᵥ μ j))) +
        ∫ τ in Δ.left r..t,
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            extendVec Δ.zero_le_T f τ :=
      intervalIntegral.integral_add
        ((hcontA.add hcontSum).intervalIntegrable _ _) (hcontf.intervalIntegrable _ _)
    have hadd2 :
        (∫ τ in Δ.left r..t,
          (TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            (extendMatrix Δ.zero_le_T A τ *ᵥ lam r) +
          ∑ j : Fin k, TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            (extendMatrix Δ.zero_le_T (φ j) τ *ᵥ μ j))) =
        (∫ τ in Δ.left r..t,
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            (extendMatrix Δ.zero_le_T A τ *ᵥ lam r)) +
        ∫ τ in Δ.left r..t,
          ∑ j : Fin k, TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) t τ *ᵥ
            (extendMatrix Δ.zero_le_T (φ j) τ *ᵥ μ j) :=
      intervalIntegral.integral_add
        (hcontA.intervalIntegrable _ _) (hcontSum.intervalIntegrable _ _)
    rw [h1, hadd1, hadd2,
      intervalIntegral_finset_sum Finset.univ fun j _ ↦ (hcontΦ j).intervalIntegrable _ _]
    rw [cauchyOp_mulVec_const Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T A) (lam r)]
    simp_rw [cauchyOp_mulVec_const Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T (φ _)),
      cauchyVecOp_def]
    abel
  rw [isSpecialCauchySolution_def]
  constructor
  · intro ⟨hu0, huderiv⟩ r t ht
    have heq := eq_linearPropagator_mulVec_add_integral_of_Icc
      (continuous_extendMatrix Δ.zero_le_T A) (hg_cont r) (Δ.left_lt_right r)
      (continuous_extendSubinterval r (u r)).continuousOn
      (fun s hs ↦ by simpa [hrhs_eq r s] using huderiv r s hs) ht
    rw [extendSubinterval_apply_mem r (u r) ht,
      extendSubinterval_apply_mem r (u r) (Set.left_mem_Icc.mpr (Δ.left_le_right r)),
      hu0 r, Matrix.mulVec_zero, zero_add] at heq
    rw [heq, ← cauchyVecOp_def, hcauchy_eq]
  · intro hint
    refine ⟨fun r ↦ ?_, fun r t ht ↦ ?_⟩
    · rw [hint r (Δ.left r) (Set.left_mem_Icc.mpr (Δ.left_le_right r))]
      simp [cauchyOp_def, cauchyVecOp_def]
    · have hfn : Set.EqOn (extendSubinterval r (u r))
          (fun τ ↦ TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ (Δ.left r) *ᵥ 0 +
            ∫ s in Δ.left r..τ,
              TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) τ s *ᵥ g_rhs r s)
          (Set.Ioo (Δ.left r) (Δ.right r)) := by
        intro τ hτ
        dsimp only
        have hτ' : τ ∈ Set.Icc (Δ.left r) (Δ.right r) := ⟨hτ.1.le, hτ.2.le⟩
        rw [extendSubinterval_apply_mem r (u r) hτ', hint r τ hτ', ← hcauchy_eq r τ,
          cauchyVecOp_def, Matrix.mulVec_zero, zero_add]
      have hd := (hasDerivAt_linearPropagator_mulVec_add_integral
        (continuous_extendMatrix Δ.zero_le_T A) (hg_cont r) (Δ.left r) 0 t).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hfn)
      refine hd.congr_deriv ?_
      have hft := hfn ht
      dsimp only at hft
      rw [hrhs_eq r t, ← hft]

private noncomputable def specialCauchyCandidate {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ))
    (lam : Fin Δ.m → Fin n → ℝ) (μ : Fin k → Fin n → ℝ) : PiecewiseCont n Δ :=
  fun r ↦
    ⟨fun t ↦
      (∑ j : Fin k,
        cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) t.1 *ᵥ μ j) +
      cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) t.1 *ᵥ lam r +
      cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) t.1,
    by
      have h1 : Continuous fun t : Set.Icc (Δ.left r) (Δ.right r) ↦
          ∑ j : Fin k,
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) t.1 *ᵥ μ j := by
        refine continuous_pi fun i : Fin n ↦ ?_
        simp only [Finset.sum_apply]
        refine continuous_finset_sum_p Finset.univ fun j _ ↦ ?_
        exact (continuous_apply i).comp ((continuous_mulVec_of_continuous
          (continuous_cauchyOp Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T (φ j))
            (Δ.left r))
          continuous_const).comp continuous_subtype_val)
      have h2 : Continuous fun t : Set.Icc (Δ.left r) (Δ.right r) ↦
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) t.1 *ᵥ lam r :=
        (continuous_mulVec_of_continuous
          (continuous_cauchyOp Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T A) (Δ.left r))
          continuous_const).comp continuous_subtype_val
      have h3 : Continuous fun t : Set.Icc (Δ.left r) (Δ.right r) ↦
          cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) t.1 :=
        (continuous_cauchyVecOp Δ.zero_le_T A (continuous_extendVec Δ.zero_le_T f)
          (Δ.left r)).comp continuous_subtype_val
      exact (h1.add h2).add h3⟩

private noncomputable def lamShift {n k : ℕ} {T : ℝ} (Δ : Partition T)
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (lam : Fin Δ.m → Fin n → ℝ) (j : Fin k) : Fin n → ℝ :=
  ∑ r : Fin Δ.m, (∫ τ in Δ.left r..Δ.right r, extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ lam r

private noncomputable def rhsK {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ))
    (lam : Fin Δ.m → Fin n → ℝ) (q : Fin k × Fin n) : ℝ :=
  (∑ r : Fin Δ.m, blockV A φ ψ Δ q.1 r *ᵥ lam r) q.2 + blockg A ψ Δ f q.1 q.2

private theorem muOf_specialCauchyCandidate {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ))
    (lam : Fin Δ.m → Fin n → ℝ) (μ : Fin k → Fin n → ℝ) (p : Fin k) :
    muOf Δ ψ (specialCauchyCandidate A φ Δ f lam μ) lam p =
      (∑ j : Fin k, blockG A φ ψ Δ p j *ᵥ μ j) +
      (∑ r : Fin Δ.m, (∫ τ in Δ.left r..Δ.right r,
        extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) *ᵥ lam r) +
      blockg A ψ Δ f p + lamShift Δ ψ lam p := by
  simp only [muOf, blockG_def, blockg_def, lamShift]
  have hterm (r : Fin Δ.m) :
      (∫ τ in Δ.left r..Δ.right r,
        extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
          (extendSubinterval r (specialCauchyCandidate A φ Δ f lam μ r) τ + lam r)) =
      (∑ j : Fin k, (∫ τ in Δ.left r..Δ.right r,
        extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) τ) *ᵥ μ j) +
      (∫ τ in Δ.left r..Δ.right r,
        extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) *ᵥ lam r +
      (∫ τ in Δ.left r..Δ.right r,
        extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
          cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ) +
      (∫ τ in Δ.left r..Δ.right r, extendMatrix Δ.zero_le_T (ψ p) τ) *ᵥ lam r := by
    have hcongr :
        (∫ τ in Δ.left r..Δ.right r,
          extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
            (extendSubinterval r (specialCauchyCandidate A φ Δ f lam μ r) τ + lam r)) =
        ∫ τ in Δ.left r..Δ.right r,
          ((∑ j : Fin k, (extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) τ) *ᵥ μ j) +
          (extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) *ᵥ lam r) +
          (extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
            cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ +
          extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ lam r) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le (Δ.left_le_right r)] at hτ
      rw [extendSubinterval_apply_mem r _ hτ]
      simp only [specialCauchyCandidate, ContinuousMap.coe_mk, Matrix.mulVec_add,
        Matrix.mulVec_sum, Matrix.mulVec_mulVec]
      abel
    have hcΦ (j : Fin k) : Continuous fun τ : ℝ ↦
        (extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) τ) *ᵥ μ j :=
      continuous_mulVec_of_continuous ((continuous_extendMatrix Δ.zero_le_T (ψ p)).mul
        (continuous_cauchyOp Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T (φ j))
          (Δ.left r))) continuous_const
    have hcSum : Continuous fun τ : ℝ ↦
        ∑ j : Fin k, (extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) τ) *ᵥ μ j :=
      continuous_pi fun i : Fin n ↦ by
        simp only [Finset.sum_apply]
        exact continuous_finset_sum_p Finset.univ fun j _ ↦ (continuous_apply i).comp (hcΦ j)
    have hcA : Continuous fun τ : ℝ ↦
        (extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) *ᵥ lam r :=
      continuous_mulVec_of_continuous ((continuous_extendMatrix Δ.zero_le_T (ψ p)).mul
        (continuous_cauchyOp Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T A) (Δ.left r)))
        continuous_const
    have hcf : Continuous fun τ : ℝ ↦
        extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
          cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ :=
      continuous_mulVec_of_continuous (continuous_extendMatrix Δ.zero_le_T (ψ p))
        (continuous_cauchyVecOp Δ.zero_le_T A (continuous_extendVec Δ.zero_le_T f) (Δ.left r))
    have hclam : Continuous fun τ : ℝ ↦ extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ lam r :=
      continuous_mulVec_of_continuous (continuous_extendMatrix Δ.zero_le_T (ψ p)) continuous_const
    have hcSumA : Continuous fun τ : ℝ ↦
        (∑ j : Fin k, (extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) τ) *ᵥ μ j) +
        (extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) *ᵥ lam r :=
      hcSum.add hcA
    have hcfLam : Continuous fun τ : ℝ ↦
        extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
          cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ +
        extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ lam r :=
      hcf.add hclam
    have hint1 := intervalIntegral.integral_add (μ := MeasureTheory.volume)
      (hcSumA.intervalIntegrable (Δ.left r) (Δ.right r))
      (hcfLam.intervalIntegrable (Δ.left r) (Δ.right r))
    have hint2 := intervalIntegral.integral_add (μ := MeasureTheory.volume)
      (hcSum.intervalIntegrable (Δ.left r) (Δ.right r))
      (hcA.intervalIntegrable (Δ.left r) (Δ.right r))
    have hint3 := intervalIntegral.integral_add (μ := MeasureTheory.volume)
      (hcf.intervalIntegrable (Δ.left r) (Δ.right r))
      (hclam.intervalIntegrable (Δ.left r) (Δ.right r))
    have hsum_int :
        (∫ τ in Δ.left r..Δ.right r,
          ∑ j : Fin k, (extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) τ) *ᵥ μ j) =
        ∑ j : Fin k, ∫ τ in Δ.left r..Δ.right r,
          (extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) τ) *ᵥ μ j :=
      intervalIntegral_finset_sum Finset.univ fun j _ ↦
        (hcΦ j).intervalIntegrable (Δ.left r) (Δ.right r)
    rw [hcongr, hint1, hint2, hint3, hsum_int]
    have hM1 (j : Fin k) := integral_mulVec_const ((continuous_extendMatrix Δ.zero_le_T (ψ p)).mul
      (continuous_cauchyOp Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T (φ j)) (Δ.left r)))
      (μ j) (Δ.left r) (Δ.right r)
    have hcontA : Continuous fun τ : ℝ ↦
        extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ :=
      (continuous_extendMatrix Δ.zero_le_T (ψ p)).mul
        (continuous_cauchyOp Δ.zero_le_T A (continuous_extendMatrix Δ.zero_le_T A) (Δ.left r))
    have hM2 := integral_mulVec_const hcontA (lam r) (Δ.left r) (Δ.right r)
    have hM3 := integral_mulVec_const (continuous_extendMatrix Δ.zero_le_T (ψ p))
      (lam r) (Δ.left r) (Δ.right r)
    have hsum1 :
        (∑ j : Fin k, ∫ τ in Δ.left r..Δ.right r,
          (extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) τ) *ᵥ μ j) =
        ∑ j : Fin k, (∫ τ in Δ.left r..Δ.right r,
          extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) τ) *ᵥ μ j :=
      Finset.sum_congr rfl fun j _ ↦ hM1 j
    rw [hsum1, hM2, hM3]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, Matrix.sum_mulVec]
  rw [Finset.sum_comm]

private theorem algebraic_system_iff_muOf {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ))
    (lam : Fin Δ.m → Fin n → ℝ) (ν : Fin k × Fin n → ℝ) :
    (1 - matrixG A φ ψ Δ) *ᵥ ν = rhsK A φ ψ Δ f lam ↔
      let μ : Fin k → Fin n → ℝ := fun j i ↦ ν (j, i) + lamShift Δ ψ lam j i
      μ = muOf Δ ψ (specialCauchyCandidate A φ Δ f lam μ) lam := by
  dsimp only
  set μ : Fin k → Fin n → ℝ := fun j i ↦ ν (j, i) + lamShift Δ ψ lam j i
  have hGmul (p : Fin k) :
      (fun i : Fin n ↦ (matrixG A φ ψ Δ *ᵥ ν) (p, i)) =
        ∑ j : Fin k, blockG A φ ψ Δ p j *ᵥ fun i ↦ ν (j, i) := by
    rw [matrixG_def]
    exact ofBlocks_mulVec_apply (blockG A φ ψ Δ) (fun j i ↦ ν (j, i)) p
  have hV_split (p : Fin k) :
      (∑ r : Fin Δ.m, blockV A φ ψ Δ p r *ᵥ lam r) =
        (∑ r : Fin Δ.m, (∫ τ in Δ.left r..Δ.right r,
          extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) *ᵥ lam r) +
        ∑ j : Fin k, blockG A φ ψ Δ p j *ᵥ lamShift Δ ψ lam j := by
    simp_rw [blockV_def, Matrix.add_mulVec, Finset.sum_add_distrib, Matrix.sum_mulVec]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [lamShift, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  have hshift_eq (p : Fin k) :
      (∑ j : Fin k, blockG A φ ψ Δ p j *ᵥ μ j) +
      (∑ r : Fin Δ.m, (∫ τ in Δ.left r..Δ.right r,
        extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) *ᵥ lam r) +
      blockg A ψ Δ f p + lamShift Δ ψ lam p - lamShift Δ ψ lam p =
      (∑ j : Fin k, blockG A φ ψ Δ p j *ᵥ fun i ↦ ν (j, i)) +
      (∑ r : Fin Δ.m, blockV A φ ψ Δ p r *ᵥ lam r) + blockg A ψ Δ f p := by
    have hμj (j : Fin k) : μ j = (fun i ↦ ν (j, i)) + lamShift Δ ψ lam j := rfl
    simp_rw [hμj, Matrix.mulVec_add, Finset.sum_add_distrib]
    rw [hV_split p]
    abel
  constructor
  · intro hsys
    ext p i
    have hpi := congr_fun hsys (p, i)
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, rhsK, Pi.sub_apply] at hpi
    have hGp : (matrixG A φ ψ Δ *ᵥ ν) (p, i) =
        (∑ j : Fin k, blockG A φ ψ Δ p j *ᵥ fun i ↦ ν (j, i)) i :=
      congr_fun (hGmul p) i
    have hsp := congr_fun (hshift_eq p) i
    simp only [Pi.sub_apply, Pi.add_apply] at hsp
    rw [muOf_specialCauchyCandidate]
    simp only [Pi.add_apply]
    dsimp only [μ] at hsp ⊢
    linarith
  · intro hmu
    ext ⟨p, i⟩
    have hpi := congr_fun (congr_fun hmu p) i
    rw [muOf_specialCauchyCandidate] at hpi
    simp only [Pi.add_apply] at hpi
    have hGp : (matrixG A φ ψ Δ *ᵥ ν) (p, i) =
        (∑ j : Fin k, blockG A φ ψ Δ p j *ᵥ fun i ↦ ν (j, i)) i :=
      congr_fun (hGmul p) i
    have hsp := congr_fun (hshift_eq p) i
    simp only [Pi.sub_apply, Pi.add_apply] at hsp
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, rhsK, Pi.sub_apply]
    dsimp only [μ] at hpi hsp
    linarith

/-- **Criterion for unique solvability of the special Cauchy problem (lines 217–218).**
The special Cauchy problem (2.3)–(2.4) is uniquely solvable for all `f` and `λ` if and only if
`Δ_m` is a regular partition (`I - G(Δ_m)` is invertible). -/
theorem specialCauchyUniquelySolvable_iff_isRegularPartition {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) :
    IsSpecialCauchyUniquelySolvable A φ ψ Δ ↔ IsRegularPartition A φ ψ Δ := by
  rw [isSpecialCauchyUniquelySolvable_def, isRegularPartition_def]
  have hbij (f : C(Set.Icc 0 T, Fin n → ℝ)) (lam : Fin Δ.m → Fin n → ℝ) :
      (∃! u : PiecewiseCont n Δ, IsSpecialCauchySolution A φ ψ Δ f lam u) ↔
        ∃! ν : Fin k × Fin n → ℝ, (1 - matrixG A φ ψ Δ) *ᵥ ν = rhsK A φ ψ Δ f lam := by
    constructor
    · rintro ⟨u, hu, hu_uniq⟩
      let ν₀ : Fin k × Fin n → ℝ := fun q ↦ muOf Δ ψ u lam q.1 q.2 - lamShift Δ ψ lam q.1 q.2
      have hu_eq : u = specialCauchyCandidate A φ Δ f lam (muOf Δ ψ u lam) := by
        ext r ⟨t, ht⟩ i
        exact congr_fun ((isSpecialCauchySolution_iff_integral A φ ψ Δ f lam u).mp hu r t ht) i
      have hν₀ : (1 - matrixG A φ ψ Δ) *ᵥ ν₀ = rhsK A φ ψ Δ f lam := by
        rw [algebraic_system_iff_muOf]
        dsimp only
        have hμeq : (fun j i ↦ ν₀ (j, i) + lamShift Δ ψ lam j i) = muOf Δ ψ u lam := by
          ext j i; simp [ν₀]
        rw [hμeq, ← hu_eq]
      refine ⟨ν₀, hν₀, fun ν hν ↦ ?_⟩
      dsimp only at hν
      rw [algebraic_system_iff_muOf] at hν
      dsimp only at hν
      let μ : Fin k → Fin n → ℝ := fun j i ↦ ν (j, i) + lamShift Δ ψ lam j i
      have hsol : IsSpecialCauchySolution A φ ψ Δ f lam (specialCauchyCandidate A φ Δ f lam μ) := by
        rw [isSpecialCauchySolution_iff_integral]
        intro r t ht
        rw [← hν]
        rfl
      have hcand_eq := hu_uniq _ hsol
      ext ⟨j, i⟩
      have hμ_eq : μ j i = muOf Δ ψ u lam j i := by
        calc μ j i = muOf Δ ψ (specialCauchyCandidate A φ Δ f lam μ) lam j i :=
              congr_fun (congr_fun hν j) i
          _ = muOf Δ ψ u lam j i := by rw [hcand_eq]
      dsimp only [μ, ν₀] at hμ_eq ⊢
      linarith
    · rintro ⟨ν₀, hν₀, hν_uniq⟩
      rw [algebraic_system_iff_muOf] at hν₀
      dsimp only at hν₀
      let μ₀ : Fin k → Fin n → ℝ := fun j i ↦ ν₀ (j, i) + lamShift Δ ψ lam j i
      refine ⟨specialCauchyCandidate A φ Δ f lam μ₀, ?_, fun u hu ↦ ?_⟩
      · dsimp only
        rw [isSpecialCauchySolution_iff_integral]
        intro r t ht
        rw [← hν₀]
        rfl
      · dsimp only at hu
        let ν : Fin k × Fin n → ℝ := fun q ↦ muOf Δ ψ u lam q.1 q.2 - lamShift Δ ψ lam q.1 q.2
        have hν : (1 - matrixG A φ ψ Δ) *ᵥ ν = rhsK A φ ψ Δ f lam := by
          rw [algebraic_system_iff_muOf]
          dsimp only
          have hμeq : (fun j i ↦ ν (j, i) + lamShift Δ ψ lam j i) = muOf Δ ψ u lam := by
            ext j i; simp [ν]
          have hu_eq : u = specialCauchyCandidate A φ Δ f lam (muOf Δ ψ u lam) := by
            ext r ⟨t, ht⟩ i
            exact congr_fun
              ((isSpecialCauchySolution_iff_integral A φ ψ Δ f lam u).mp hu r t ht) i
          rw [hμeq, ← hu_eq]
        have hν_eq := hν_uniq ν hν
        have hμ_eq : muOf Δ ψ u lam = μ₀ := by
          ext j i
          have hq := congr_fun hν_eq (j, i)
          dsimp only [ν, μ₀] at hq ⊢
          linarith
        ext r ⟨t, ht⟩ i
        exact (congr_fun
          ((isSpecialCauchySolution_iff_integral A φ ψ Δ f lam u).mp hu r t ht) i).trans
          (by rw [hμ_eq]; rfl)
  constructor
  · intro huniq
    set M := 1 - matrixG A φ ψ Δ
    have hker : ∀ ν : Fin k × Fin n → ℝ, M *ᵥ ν = 0 → ν = 0 := by
      obtain ⟨_, _, h0_uniq⟩ := (hbij 0 0).mp (huniq 0 0)
      have hrhs0 : rhsK A φ ψ Δ 0 0 = 0 := by
        ext ⟨p, i⟩
        simp [rhsK, blockg_def, cauchyVecOp_def, extendVec_def]
      rw [hrhs0] at h0_uniq
      intro ν hν
      exact (h0_uniq ν hν).trans (h0_uniq 0 (Matrix.mulVec_zero M)).symm
    have hinj : Function.Injective M.mulVecLin := by
      intro x y hxy
      rw [← sub_eq_zero]
      apply hker
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    have hbij_lin : Function.Bijective M.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective M.mulVecLin hbij_lin
    let N : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
      Matrix.of fun p q ↦ e.symm (Pi.single q (1 : ℝ)) p
    have hNM : N * M = 1 := by
      ext p q
      have hcol : e.symm (M *ᵥ Pi.single q (1 : ℝ)) p =
          (Pi.single q (1 : ℝ) : Fin k × Fin n → ℝ) p :=
        congr_fun (e.symm_apply_apply (Pi.single q (1 : ℝ))) p
      have hlin : e.symm (M *ᵥ Pi.single q (1 : ℝ)) =
          ∑ r : Fin k × Fin n, (M r q) • e.symm (Pi.single r (1 : ℝ)) := by
        have hdecomp : M *ᵥ Pi.single q (1 : ℝ) =
            ∑ r : Fin k × Fin n, (M r q) • Pi.single r (1 : ℝ) := by
          ext r
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
        rw [hdecomp, map_sum]
        simp_rw [map_smul]
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Pi.single_apply, eq_comm] at hcol
      rw [hcol, hlin, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [N, Matrix.of_apply, mul_comm]
    have hdet : IsUnit M.det := by
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
      have h1 : (N * M).det = (1 : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ).det := by rw [hNM]
      rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
      exact zero_ne_one h1
    exact (Matrix.isUnit_iff_isUnit_det M).mpr hdet
  · intro hreg f lam
    rw [hbij]
    set M := 1 - matrixG A φ ψ Δ
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hreg
    refine ⟨M⁻¹ *ᵥ rhsK A φ ψ Δ f lam, ?_, fun ν hν ↦ ?_⟩
    · dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
    · dsimp only at hν
      rw [← hν, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- Supremum `L∞`-operator norm `max_{t ∈ [0, T]} ‖M(t)‖` of a continuous matrix-valued function
`M : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)`. -/
noncomputable def matSupNorm {n : ℕ} {T : ℝ}
    (M : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  sSup (Set.range fun t : Set.Icc 0 T ↦ ‖M t‖)

private theorem continuous_linftyOpNorm_matrix {n : ℕ} :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖A‖) := by
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  have h1 : @Continuous (Matrix (Fin n) (Fin n) ℝ) ℝ
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) _ (fun A ↦ ‖A‖) :=
    continuous_norm
  rwa [Matrix.linftyOpTopologicalSpace_eq] at h1

theorem norm_apply_le_matSupNorm {n : ℕ} {T : ℝ}
    (M : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (t : Set.Icc 0 T) :
    ‖M t‖ ≤ matSupNorm M := by
  have hb : BddAbove (Set.range fun s : Set.Icc 0 T ↦ ‖M s‖) :=
    (isCompact_range (continuous_linftyOpNorm_matrix.comp M.continuous)).bddAbove
  exact le_csSup hb (Set.mem_range_self t)

theorem matSupNorm_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (M : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) :
    0 ≤ matSupNorm M :=
  (norm_nonneg _).trans (norm_apply_le_matSupNorm M ⟨0, Set.left_mem_Icc.mpr hT⟩)

/-- **Existence of regular partitions `Δ_m ∈ σ(k, [0, T])` (line 220).** For any `T > 0` and
continuous `A, φ_j, ψ_j` on `[0, T]`, a sufficiently fine uniform partition `Δ_m` satisfies
`‖G(Δ_m)‖ < 1`, hence `IsRegularPartition A φ ψ Δ_m`. -/
theorem exists_isRegularPartition {n k : ℕ} {T : ℝ} (hT : 0 < T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) :
    ∃ Δ : Partition T, IsRegularPartition A φ ψ Δ := by
  let Cψ : ℝ := ∑ p : Fin k, matSupNorm (ψ p)
  let Cφ : ℝ := ∑ l : Fin k, matSupNorm (φ l)
  have hCψ : 0 ≤ Cψ := Finset.sum_nonneg fun p _ ↦ matSupNorm_nonneg hT.le _
  have hCφ : 0 ≤ Cφ := Finset.sum_nonneg fun l _ ↦ matSupNorm_nonneg hT.le _
  let C : ℝ := T ^ 2 * Real.exp (matSupNorm A * T) * Cψ * Cφ
  have hC : 0 ≤ C := by positivity
  obtain ⟨m, hmC⟩ := exists_nat_gt C
  let m' := m + 1
  have hm' : 0 < m' := Nat.succ_pos m
  let Δ := Partition.uniform hT m' hm'
  refine ⟨Δ, ?_⟩
  rw [isRegularPartition_def]
  apply isUnit_one_sub_of_norm_lt_one_matrix
  have hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖extendMatrix Δ.zero_le_T A s‖ ≤ matSupNorm A := by
    intro s hs
    rw [extendMatrix_apply_mem Δ.zero_le_T A hs]
    exact norm_apply_le_matSupNorm A ⟨s, hs⟩
  have hG_bound : ‖matrixG A φ ψ Δ‖ ≤ C / (m' : ℝ) := by
    rw [matrixG_def]
    refine norm_blockMatrix_le _ (div_nonneg hC (Nat.cast_nonneg _)) fun p ↦ ?_
    have hpl (l : Fin k) : ‖blockG A φ ψ Δ p l‖ ≤
        T ^ 2 * Real.exp (matSupNorm A * T) * matSupNorm (ψ p) * matSupNorm (φ l) / (m' : ℝ) := by
      have hsub (r : Fin Δ.m) :
          ‖∫ τ in Δ.left r..Δ.right r,
            extendMatrix Δ.zero_le_T (ψ p) τ *
              cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ l)) (Δ.left r) τ‖ ≤
          (T / (m' : ℝ)) * (matSupNorm (ψ p) *
            (Real.exp (matSupNorm A * T) * (matSupNorm (φ l) * (T / (m' : ℝ))))) := by
        let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
          Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
        have hc : IntervalIntegrable
            (fun _ : ℝ ↦ matSupNorm (ψ p) *
              (Real.exp (matSupNorm A * T) * (matSupNorm (φ l) * (T / (m' : ℝ)))))
            MeasureTheory.volume (Δ.left r) (Δ.right r) := intervalIntegrable_const
        have hpt : ∀ τ ∈ Set.Ioc (Δ.left r) (Δ.right r),
            ‖extendMatrix Δ.zero_le_T (ψ p) τ *
              cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ l)) (Δ.left r) τ‖ ≤
            matSupNorm (ψ p) *
              (Real.exp (matSupNorm A * T) * (matSupNorm (φ l) * (T / (m' : ℝ)))) := by
          intro τ hτ
          have hτ_sub : τ ∈ Set.Icc (Δ.left r) (Δ.right r) := ⟨hτ.1.le, hτ.2⟩
          have hτ_Icc : τ ∈ Set.Icc 0 T := Δ.Icc_subset r hτ_sub
          have hψ_le : ‖extendMatrix Δ.zero_le_T (ψ p) τ‖ ≤ matSupNorm (ψ p) := by
            rw [extendMatrix_apply_mem Δ.zero_le_T (ψ p) hτ_Icc]
            exact norm_apply_le_matSupNorm (ψ p) ⟨τ, hτ_Icc⟩
          have hcauchy_le :
              ‖cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ l)) (Δ.left r) τ‖ ≤
                Real.exp (matSupNorm A * T) * (matSupNorm (φ l) * (T / (m' : ℝ))) := by
            rw [cauchyOp_def]
            have hA_sub : ∀ s ∈ Set.Icc (Δ.left r) (Δ.right r),
                ‖extendMatrix Δ.zero_le_T A s‖ ≤ matSupNorm A :=
              fun s hs ↦ hA_bound s (Δ.Icc_subset r hs)
            have h1 := norm_integral_linearPropagator_mul_le
              (continuous_extendMatrix Δ.zero_le_T A) (a := Δ.left r) (b := Δ.right r) hA_sub
              (continuous_extendMatrix Δ.zero_le_T (φ l)).continuousOn hτ_sub
            have hexp : Real.exp (matSupNorm A * (τ - Δ.left r)) ≤ Real.exp (matSupNorm A * T) := by
              refine Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left ?_ (matSupNorm_nonneg hT.le A))
              have := Δ.zero_le_left r
              linarith [hτ_Icc.2]
            have hintφ : (∫ σ in Δ.left r..τ, ‖extendMatrix Δ.zero_le_T (φ l) σ‖) ≤
                matSupNorm (φ l) * (T / (m' : ℝ)) := by
              have hle : (∫ σ in Δ.left r..τ, ‖extendMatrix Δ.zero_le_T (φ l) σ‖) ≤
                  (τ - Δ.left r) * matSupNorm (φ l) := by
                refine (intervalIntegral.integral_mono_on hτ.1.le
                  ((continuous_extendMatrix Δ.zero_le_T (φ l)).norm.intervalIntegrable _ _)
                  (intervalIntegrable_const (c := matSupNorm (φ l))) fun σ hσ ↦ ?_).trans_eq ?_
                · have hσ' := Δ.Icc_subset r (Set.Icc_subset_Icc_right hτ.2 hσ)
                  rw [extendMatrix_apply_mem Δ.zero_le_T (φ l) hσ']
                  exact norm_apply_le_matSupNorm (φ l) ⟨σ, hσ'⟩
                · rw [intervalIntegral.integral_const, smul_eq_mul]
              have hstep : τ - Δ.left r ≤ T / (m' : ℝ) := by
                have := Partition.uniform_step hT m' hm' r
                rw [Partition.step_def] at this
                linarith [hτ.2]
              calc (∫ σ in Δ.left r..τ, ‖extendMatrix Δ.zero_le_T (φ l) σ‖)
                  ≤ (τ - Δ.left r) * matSupNorm (φ l) := hle
                _ ≤ (T / (m' : ℝ)) * matSupNorm (φ l) :=
                    mul_le_mul_of_nonneg_right hstep (matSupNorm_nonneg hT.le _)
                _ = matSupNorm (φ l) * (T / (m' : ℝ)) := mul_comm _ _
            exact h1.trans (mul_le_mul hexp hintφ
              (intervalIntegral.integral_nonneg hτ.1.le fun _ _ ↦ norm_nonneg _)
              (Real.exp_pos _).le)
          exact (norm_mul_le _ _).trans (mul_le_mul hψ_le hcauchy_le
            (norm_nonneg _) (matSupNorm_nonneg hT.le _))
        refine (intervalIntegral.norm_integral_le_of_norm_le (Δ.left_le_right r)
          (.of_forall hpt) hc).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hstep := Partition.uniform_step hT m' hm' r
        rw [Partition.step_def] at hstep
        rw [hstep]
      calc ‖blockG A φ ψ Δ p l‖
          ≤ ∑ r : Fin Δ.m, ‖∫ τ in Δ.left r..Δ.right r,
              extendMatrix Δ.zero_le_T (ψ p) τ *
                cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ l)) (Δ.left r) τ‖ := by
            rw [blockG_def]
            exact norm_sum_le _ _
        _ ≤ ∑ _r : Fin Δ.m, (T / (m' : ℝ)) * (matSupNorm (ψ p) *
              (Real.exp (matSupNorm A * T) * (matSupNorm (φ l) * (T / (m' : ℝ))))) :=
            Finset.sum_le_sum fun r _ ↦ hsub r
        _ = T ^ 2 * Real.exp (matSupNorm A * T) * matSupNorm (ψ p) * matSupNorm (φ l) /
              (m' : ℝ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hm_eq : (Δ.m : ℝ) = (m' : ℝ) := by simp [Δ]
            have hm_ne : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm'.ne'
            rw [hm_eq]
            field_simp
    have hψ_le : matSupNorm (ψ p) ≤ Cψ :=
      Finset.single_le_sum (fun p' _ ↦ matSupNorm_nonneg hT.le (ψ p')) (Finset.mem_univ p)
    have hrow_eq :
        (∑ l : Fin k, ‖Matrix.of fun i j : Fin n ↦ ofBlocks (blockG A φ ψ Δ) (p, i) (l, j)‖) =
          ∑ l : Fin k, ‖blockG A φ ψ Δ p l‖ := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      ext i j
      rw [Matrix.of_apply, ofBlocks_apply]
    rw [hrow_eq]
    calc ∑ l : Fin k, ‖blockG A φ ψ Δ p l‖
        ≤ ∑ l : Fin k, T ^ 2 * Real.exp (matSupNorm A * T) * matSupNorm (ψ p) *
            matSupNorm (φ l) / (m' : ℝ) :=
          Finset.sum_le_sum fun l _ ↦ hpl l
      _ = (T ^ 2 * Real.exp (matSupNorm A * T) * matSupNorm (ψ p) / (m' : ℝ)) * Cφ := by
          dsimp only [Cφ]
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
      _ ≤ (T ^ 2 * Real.exp (matSupNorm A * T) * Cψ / (m' : ℝ)) * Cφ := by
          gcongr
      _ = C / (m' : ℝ) := by simp only [C]; ring
  have hm'_pos : (0 : ℝ) < m' := Nat.cast_pos.mpr hm'
  have hm'_gt : C < (m' : ℝ) := by
    have : (m : ℝ) ≤ (m' : ℝ) := by simp [m']
    linarith
  exact hG_bound.trans_lt ((div_lt_one hm'_pos).mpr hm'_gt)

end SpecialCauchyEquivalence

end Papers.arxiv_2309_15805
