module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang,
"Tail bounds for Multivariate Random Tensor Means", arXiv:2308.06478 (v1),
https://arxiv.org/abs/2308.06478. Original paper copyright (c) 2023 Shih-Yu Chang,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated, verified, and formalized in Lean 4 (with statement repairs documented in
README.md#formalization-notes); no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2308_06478.KarcherDifferentiability

import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Concrete Prederivative Theorems and Global Regularity of Karcher Means

Continuation of Section 4 of
Shih-Yu Chang, *Tail bounds for Multivariate Random Tensor Means* (`arXiv:2308.06478v1`):
- `HermUINorm`: the finite-dimensional real normed space obtained by equipping
  `selfAdjoint (Matrix n n ℂ)` with an arbitrary definite unitarily invariant norm `uiNorm ρ`.
- Concrete Lemma 3, concrete Lemma 4 (Eqs. 46–47), and concrete Theorem 2
  (Eqs. 70–72) in both operator norm and
  any definite unitarily invariant norm `uiNorm ρ`.
- Global $C^\infty$ and real-analytic regularity, RTT continuity (`TendstoInRTT`), and a
  non-commuting $2 \times 2$
  witness (`exists_noncomm_fin_two_karcherMean_contDiff`).

## Formalization Notes
As established in `Papers/arxiv_2308_06478/KarcherDifferentiability.lean`, the square-root
representability hypothesis of `arXiv:2308.06478v1`
cannot hold on any open neighborhood in $S_{\mathrm{PD}}$ for $n \ge 2$. The theorems below prove
Lemma 3, Lemma 4, Theorem 2, and global $C^\infty$/real-analytic regularity directly on
$S_{\mathrm{PD}}$ via the partial Fréchet derivative of `karcherMapHerm`.
See `README.md#formalization-notes`.
-/

public section
noncomputable section

open Finset Filter Matrix MeasureTheory NormedSpace Set TauCeti Topology
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace MatrixOrder

namespace Papers.arxiv_2308_06478

open scoped Matrix.Norms.L2Operator

/-! ### Hermitian Space Equipped with an Arbitrary Definite Unitarily Invariant Norm -/

section HermUINormSpace

variable {n : Type*} [Fintype n]

/-- Type synonym equipping `selfAdjoint (Matrix n n ℂ)` with the definite unitarily invariant norm
`uiNorm ρ`. -/
@[ext]
structure HermUINorm
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n)) where
  /-- Underlying Hermitian matrix in `selfAdjoint (Matrix n n ℂ)`. -/
  val : selfAdjoint (Matrix n n ℂ)

attribute [nolint defsWithUnderscore] HermUINorm.val

section HermUINormInstances

variable [DecidableEq n]
  {ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n)}

/-- `NormedAddCommGroup` structure on `HermUINorm ρ` for any definite unitarily invariant norm. -/
@[nolint defsWithUnderscore]
instance instNormedAddCommGroupHermUINorm [IsDefiniteUINorm ρ] :
    NormedAddCommGroup (HermUINorm ρ) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := HermUINorm.ext (add_assoc _ _ _)
  zero_add _ := HermUINorm.ext (zero_add _)
  add_zero _ := HermUINorm.ext (add_zero _)
  nsmul_zero _ := HermUINorm.ext (zero_smul _ _)
  nsmul_succ _ _ := HermUINorm.ext (succ_nsmul _ _)
  zsmul_zero' _ := HermUINorm.ext (zero_smul _ _)
  zsmul_succ' n x := HermUINorm.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := HermUINorm.ext (by
    change (Int.negSucc n) • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  sub_eq_add_neg _ _ := HermUINorm.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := HermUINorm.ext (neg_add_cancel _)
  add_comm _ _ := HermUINorm.ext (add_comm _ _)
  norm x := uiNorm ρ (x.val : Matrix n n ℂ)
  dist x y := uiNorm ρ ((x.val : Matrix n n ℂ) - (y.val : Matrix n n ℂ))
  dist_self x := by simp
  dist_comm x y := by rw [← uiNorm_neg, neg_sub]
  dist_triangle x y z := by
    simpa [sub_add_sub_cancel] using
      uiNorm_add_le ρ ((x.val : Matrix n n ℂ) - (y.val : Matrix n n ℂ))
        ((y.val : Matrix n n ℂ) - (z.val : Matrix n n ℂ))
  edist_dist _ _ := rfl
  dist_eq x y := by
    change uiNorm ρ ((x.val : Matrix n n ℂ) - (y.val : Matrix n n ℂ)) =
      uiNorm ρ (-(x.val : Matrix n n ℂ) + (y.val : Matrix n n ℂ))
    rw [← uiNorm_neg, neg_sub, sub_eq_add_neg, add_comm]
  eq_of_dist_eq_zero := fun {x y} h ↦
    HermUINorm.ext (Subtype.ext (sub_eq_zero.mp ((uiNorm_eq_zero_iff (n := n) ρ).mp h)))

@[simp] theorem hermUINorm_zero_val [IsDefiniteUINorm ρ] : ((0 : HermUINorm ρ).val) = 0 := by rfl
@[simp] theorem hermUINorm_add_val [IsDefiniteUINorm ρ] (x y : HermUINorm ρ) :
    (x + y).val = x.val + y.val := by rfl
@[simp] theorem hermUINorm_neg_val [IsDefiniteUINorm ρ] (x : HermUINorm ρ) :
    (-x).val = -x.val := by rfl
@[simp] theorem hermUINorm_sub_val [IsDefiniteUINorm ρ] (x y : HermUINorm ρ) :
    (x - y).val = x.val - y.val := by rfl

/-- Defining norm formula on `HermUINorm ρ`. -/
@[simp] theorem norm_hermUINorm [IsDefiniteUINorm ρ] (x : HermUINorm ρ) :
    ‖x‖ = uiNorm ρ (x.val : Matrix n n ℂ) := by rfl

/-- `NormedSpace ℝ` structure on `HermUINorm ρ`. -/
@[nolint defsWithUnderscore]
instance instNormedSpaceRealHermUINorm [IsDefiniteUINorm ρ] :
    NormedSpace ℝ (HermUINorm ρ) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := HermUINorm.ext (one_smul _ _)
  mul_smul _ _ _ := HermUINorm.ext (mul_smul _ _ _)
  smul_zero _ := HermUINorm.ext (smul_zero _)
  smul_add _ _ _ := HermUINorm.ext (smul_add _ _ _)
  add_smul _ _ _ := HermUINorm.ext (add_smul _ _ _)
  zero_smul _ := HermUINorm.ext (zero_smul _ _)
  norm_smul_le r x := by
    change uiNorm ρ ((r • x.val : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) ≤
      ‖r‖ * uiNorm ρ (x.val : Matrix n n ℂ)
    rw [show ((r • x.val : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
      (r : ℂ) • (x.val : Matrix n n ℂ) from RCLike.real_smul_eq_coe_smul r (x.val : Matrix n n ℂ),
      uiNorm_smul, Complex.norm_real]

@[simp] theorem hermUINorm_smul_val [IsDefiniteUINorm ρ] (r : ℝ) (x : HermUINorm ρ) :
    (r • x).val = r • x.val := by rfl

/-- Canonical continuous linear equivalence identifying `selfAdjoint (Matrix n n ℂ)` (with the
Euclidean operator norm) and `HermUINorm ρ` (with `uiNorm ρ`). -/
@[nolint defsWithUnderscore]
def hermUINormEquiv
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    [IsDefiniteUINorm ρ] :
    selfAdjoint (Matrix n n ℂ) ≃L[ℝ] HermUINorm ρ :=
  let h := IsDefiniteUINorm.exists_pos_norm_bounds (n := n) ρ
  let c₁ := h.choose
  let c₂ := h.choose_spec.choose
  have hc₁ : 0 < c₁ := h.choose_spec.choose_spec.1
  have hbounds := h.choose_spec.choose_spec.2.2
  let eLin : selfAdjoint (Matrix n n ℂ) ≃ₗ[ℝ] HermUINorm ρ :=
    { toFun := fun x ↦ ⟨x⟩
      invFun := fun x ↦ x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  { eLin with
    continuous_toFun :=
      (eLin.toLinearMap.mkContinuous c₂ fun x ↦ (hbounds (x : Matrix n n ℂ)).2).continuous
    continuous_invFun :=
      (eLin.symm.toLinearMap.mkContinuous c₁⁻¹ fun x ↦ by
        change ‖(x.val : Matrix n n ℂ)‖ ≤ c₁⁻¹ * uiNorm ρ (x.val : Matrix n n ℂ)
        rw [inv_mul_eq_div, le_div_iff₀' hc₁]
        exact (hbounds (x.val : Matrix n n ℂ)).1).continuous }

@[simp] theorem hermUINormEquiv_apply_val [IsDefiniteUINorm ρ]
    (x : selfAdjoint (Matrix n n ℂ)) : (hermUINormEquiv ρ x).val = x := by
  unfold hermUINormEquiv; rfl

@[simp] theorem hermUINormEquiv_symm_apply [IsDefiniteUINorm ρ]
    (x : HermUINorm ρ) : (hermUINormEquiv ρ).symm x = x.val := by
  unfold hermUINormEquiv; rfl

/-- `HermUINorm ρ` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalHermUINorm [IsDefiniteUINorm ρ] :
    FiniteDimensional ℝ (HermUINorm ρ) :=
  let : FiniteDimensional ℝ (selfAdjoint (Matrix n n ℂ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ)))
  Module.Finite.equiv (hermUINormEquiv ρ).toLinearEquiv

/-- `HermUINorm ρ` is a complete normed space. -/
instance instCompleteSpaceHermUINorm [IsDefiniteUINorm ρ] :
    CompleteSpace (HermUINorm ρ) :=
  FiniteDimensional.completeSpace ℝ (HermUINorm ρ)

/-- The partial Fréchet derivative $D_2 F_{\bm{w}}(\hat{\mathcal{A}},
\mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}))$ conjugated to the `uiNorm ρ`-normed Hermitian space
`HermUINorm ρ`. Its `surjectivityMeasure` is the exact $\rho$-norm surjectivity measure
$\gamma_\rho(D_2 F_{\bm{w}})$. -/
@[nolint defsWithUnderscore]
def fderiv_karcherMapHerm_uiNorm
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    [IsDefiniteUINorm ρ] {k : ℕ} (w : Fin k → ℝ)
    (Ahat : Fin k → selfAdjoint (Matrix n n ℂ)) :
    HermUINorm ρ →L[ℝ] HermUINorm ρ :=
  (hermUINormEquiv ρ).toContinuousLinearMap ∘L
    fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat) ∘L
    (hermUINormEquiv ρ).symm.toContinuousLinearMap

lemma fderiv_karcherMapHerm_uiNorm_apply
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    [IsDefiniteUINorm ρ] {k : ℕ} (w : Fin k → ℝ)
    (Ahat : Fin k → selfAdjoint (Matrix n n ℂ)) (X : HermUINorm ρ) :
    fderiv_karcherMapHerm_uiNorm ρ w Ahat X =
      hermUINormEquiv ρ (fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat)
        ((hermUINormEquiv ρ).symm X)) := by rfl

/-- For nonempty index type `n` and any definite unitarily invariant norm `ρ`, the $\rho$-norm
surjectivity measure $\gamma_\rho(D_2 F_{\bm{w}})$ at
$(\hat{\mathcal{A}}, \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}))$ is strictly positive. -/
theorem surjectivityMeasure_fderiv_karcherMapHerm_uiNorm_pos [Nonempty n]
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    [IsDefiniteUINorm ρ] {k : ℕ} {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)} (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef) :
    0 < surjectivityMeasure (fderiv_karcherMapHerm_uiNorm ρ w Ahat) := by
  let : Nontrivial (HermUINorm ρ) :=
    ⟨⟨0, ⟨1⟩, fun h01 ↦ zero_ne_one (congrArg (fun x : HermUINorm ρ ↦ (x.val : Matrix n n ℂ)) h01)⟩⟩
  let e : HermUINorm ρ ≃L[ℝ] HermUINorm ρ :=
    (hermUINormEquiv ρ).symm.trans ((fderivEquiv_karcherMapHerm hw hAhat).trans (hermUINormEquiv ρ))
  have he_coe : (e : HermUINorm ρ →L[ℝ] HermUINorm ρ) =
      fderiv_karcherMapHerm_uiNorm ρ w Ahat := by
    ext1 x
    simp only [e, fderiv_karcherMapHerm_uiNorm, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearMap.comp_apply]
    congr 1
    exact congrFun (congrArg DFunLike.coe (coe_fderivEquiv_karcherMapHerm hw hAhat)) _
  have h := surjectivityMeasure_pos_of_equiv e
  exact h.1.trans_le (he_coe ▸ h.2)

end HermUINormInstances
end HermUINormSpace

/-! ### Concrete Lemma 3, Concrete Lemma 4, and Concrete Theorem 2 -/

section ConcretePrederivativeTheorems

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

private lemma uiNorm_prederiv_rescale
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    [IsDefiniteUINorm ρ] {c₁ c₂ ε : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε : 0 < ε)
    (hbounds : ∀ M : Matrix n n ℂ, c₁ * ‖M‖ ≤ uiNorm ρ M ∧ uiNorm ρ M ≤ c₂ * ‖M‖)
    {ΔY ΔX : selfAdjoint (Matrix n n ℂ)}
    {T : selfAdjoint (Matrix n n ℂ) →L[ℝ] selfAdjoint (Matrix n n ℂ)}
    {B₀ : selfAdjoint (Matrix n n ℂ)} (hB₀_norm : ‖B₀‖ ≤ 1)
    (hpred : ΔY = T ΔX + (ε * (c₁ / c₂) * ‖ΔX‖) • B₀) :
    ∃ B : selfAdjoint (Matrix n n ℂ), uiNorm ρ (B : Matrix n n ℂ) ≤ 1 ∧
      (ΔY : Matrix n n ℂ) = (T ΔX : Matrix n n ℂ) +
        (ε * uiNorm ρ (ΔX : Matrix n n ℂ)) • (B : Matrix n n ℂ) := by
  by_cases hX0 : ΔX = 0
  · subst hX0; refine ⟨0, by simp, ?_⟩; simpa using congrArg Subtype.val hpred
  · have hρ_pos : 0 < uiNorm ρ (ΔX : Matrix n n ℂ) := lt_of_le_of_ne (uiNorm_nonneg ρ _)
      (Ne.symm ((uiNorm_eq_zero_iff (n := n) ρ).not.mpr fun h0 ↦ hX0 (Subtype.ext h0)))
    have hdenom_pos : 0 < ε * uiNorm ρ (ΔX : Matrix n n ℂ) := mul_pos hε hρ_pos
    set r : ℝ := (ε * (c₁ / c₂) * ‖ΔX‖) / (ε * uiNorm ρ (ΔX : Matrix n n ℂ))
    have hr_le : r ≤ c₂⁻¹ := by
      rw [div_le_iff₀ hdenom_pos]
      calc ε * (c₁ / c₂) * ‖ΔX‖ = c₂⁻¹ * (ε * (c₁ * ‖ΔX‖)) := by ring
        _ ≤ c₂⁻¹ * (ε * uiNorm ρ (ΔX : Matrix n n ℂ)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hbounds _).1 hε.le) (inv_nonneg.mpr hc₂.le)
    refine ⟨r • B₀, ?_, ?_⟩
    · rw [show ((r • B₀ : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
          (r : ℂ) • (B₀ : Matrix n n ℂ) from RCLike.real_smul_eq_coe_smul r (B₀ : Matrix n n ℂ),
        uiNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc r * uiNorm ρ (B₀ : Matrix n n ℂ) ≤ c₂⁻¹ * (c₂ * ‖B₀‖) :=
            mul_le_mul hr_le (hbounds _).2 (uiNorm_nonneg ρ _) (inv_nonneg.mpr hc₂.le)
        _ ≤ c₂⁻¹ * (c₂ * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hB₀_norm hc₂.le) (inv_nonneg.mpr hc₂.le)
        _ = 1 := by field_simp [hc₂.ne']
    · have hcoe := congrArg Subtype.val hpred; rw [AddSubgroup.coe_add] at hcoe; rw [hcoe]; congr 1
      change (ε * (c₁ / c₂) * ‖ΔX‖) • (B₀ : Matrix n n ℂ) =
        (ε * uiNorm ρ (ΔX : Matrix n n ℂ)) • (r • (B₀ : Matrix n n ℂ))
      rw [smul_smul, mul_div_cancel₀ _ hdenom_pos.ne']

private lemma hasStrictPrederivAt_of_contDiffOn {Λ E F : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Λ → E → F} {U : Set Λ} {D : Set E} {lam₀ : Λ} {x₀ : E}
    (hU : IsOpen U) (hlam₀ : lam₀ ∈ U) (hD : IsOpen D) (hx₀ : x₀ ∈ D)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ D)) :
    HasStrictPrederivAt f lam₀ x₀ D {fderiv ℝ (f lam₀) x₀} := by
  have hprod_open : IsOpen (U ×ˢ D) := hU.prod hD
  let D₂ : Λ × E → (E →L[ℝ] F) := fun p ↦
    (fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ Λ E)
  have hD₂_cont : ContinuousAt D₂ (lam₀, x₀) :=
    ((hf.continuousOn_fderiv_of_isOpen hprod_open le_rfl).continuousAt
      (hprod_open.mem_nhds ⟨hlam₀, hx₀⟩)).clm_comp continuousAt_const
  have hderiv : ∀ lam ∈ U, ∀ x ∈ D, HasFDerivAt (f lam) (D₂ (lam, x)) x := fun lam hlam x hx ↦
    (((hf.contDiffAt (hprod_open.mem_nhds ⟨hlam, hx⟩)).differentiableAt
      one_ne_zero).hasFDerivAt).comp x (hasFDerivAt_prodMk_right lam x)
  rw [(hderiv lam₀ hlam₀ x₀ hx₀).fderiv]
  exact hasStrictPrederivAt_singleton_of_continuousOn_fderiv hU hlam₀ hD hx₀ hderiv hD₂_cont

/-- **Concrete Lemma 3**:
the Karcher equation map $F_{\bm{w}}$ admits the singleton strict prederivative
$\{D_2 F_{\bm{w}}(\hat{\mathcal{A}}, \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}))\}$ on
`posDefHermSet n`. -/
theorem hasStrictPrederivAt_karcherMapHerm {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)} (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef) :
    HasStrictPrederivAt (karcherMapHerm w) Ahat (karcherMeanHerm w Ahat)
      (posDefHermSet n) {fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat)} :=
  hasStrictPrederivAt_of_contDiffOn (isOpen_posDefHermTupleSet n k)
    ((mem_posDefHermTupleSet_iff Ahat).mpr hAhat) (isOpen_posDefHermSet n)
    (karcherMeanHerm_mem_posDefHermSet hw hAhat)
    (contDiffOn_karcherMapHerm (n := n) (m := 1) w)

/-- **Concrete Lemma 3 in any definite unitarily invariant norm
$\|\cdot\|_\rho$**: on a neighborhood of
$(\hat{\mathcal{A}}, \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}))$,
$F_{\bm{w}}(\mathcal{A}, \mathcal{X}') - F_{\bm{w}}(\mathcal{A}, \mathcal{X}'') =
\acute{\mathcal{A}}(\mathcal{X}' - \mathcal{X}'') +
\varepsilon \|\mathcal{X}' - \mathcal{X}''\|_\rho \mathcal{B}$ with $\|\mathcal{B}\|_\rho \le 1$. -/
theorem karcherMap_strictPrederiv_uiNorm
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    [IsDefiniteUINorm ρ] {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)} (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set ((Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ)),
      IsOpen W ∧ (Ahat, karcherMeanHerm w Ahat) ∈ W ∧ W ⊆ univ ×ˢ posDefHermSet n ∧
      ∀ A X' X'', (A, X') ∈ W → (A, X'') ∈ W →
        ∃ B : selfAdjoint (Matrix n n ℂ), uiNorm ρ (B : Matrix n n ℂ) ≤ 1 ∧
          (karcherMapHerm w A X' : Matrix n n ℂ) - (karcherMapHerm w A X'' : Matrix n n ℂ) =
            ((fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat) (X' - X'')) :
              Matrix n n ℂ) +
              (ε * uiNorm ρ ((X' : Matrix n n ℂ) - (X'' : Matrix n n ℂ))) • (B : Matrix n n ℂ) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := IsDefiniteUINorm.exists_pos_norm_bounds (n := n) ρ
  have hpred_karcher := hasStrictPrederivAt_karcherMapHerm hw hAhat
  rw [hasStrictPrederivAt_def] at hpred_karcher
  obtain ⟨W, hW_open, hW_mem, hW_sub, hW_pred⟩ :=
    hpred_karcher (ε * (c₁ / c₂)) (by positivity)
  refine ⟨W, hW_open, hW_mem, hW_sub, fun A X' X'' hx' hx'' ↦ ?_⟩
  obtain ⟨L, hL_mem, B₀, hB₀_norm, hpred⟩ := hW_pred A X' X'' hx' hx''
  rw [mem_singleton_iff] at hL_mem; subst hL_mem
  exact uiNorm_prederiv_rescale (n := n) ρ hc₁ hc₂ hε hbounds hB₀_norm hpred

/-- **Concrete Lemma 4 (Eqs. 46–47)**:
for every $0 < \tau_1 < \tau_2 < \gamma(D_2 F_{\bm{w}}(\hat{\mathcal{A}},
\mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}})))$, there exist an open neighborhood $U$ of
$(\hat{\mathcal{A}}, \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}), 0)$ and $\varphi : U \to
S_{\mathrm{PD}}$ solving $F_{\bm{w}}(\underline{\mathcal{A}}, \varphi(\underline{\mathcal{A}},
\mathcal{X}, \mathcal{Y})) = \mathcal{Y}$ with $\|\mathcal{X} - \varphi(\underline{\mathcal{A}},
\mathcal{X}, \mathcal{Y})\| \le \|F_{\bm{w}}(\underline{\mathcal{A}}, \mathcal{X}) -
\mathcal{Y}\| / (\tau_2 - \tau_1)$. -/
theorem exists_implicit_sol_karcherMapHerm {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)}
    (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (hγ : τ₂ < surjectivityMeasure (fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat))) :
    ∃ U : Set ((Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ) ×
        selfAdjoint (Matrix n n ℂ)), IsOpen U ∧ (Ahat, karcherMeanHerm w Ahat, 0) ∈ U ∧
      ∃ φ : (Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ) ×
          selfAdjoint (Matrix n n ℂ) → selfAdjoint (Matrix n n ℂ),
        ∀ p ∈ U, φ p ∈ posDefHermSet n ∧ karcherMapHerm w p.1 (φ p) = p.2.2 ∧
          ‖p.2.1 - φ p‖ ≤ ‖karcherMapHerm w p.1 p.2.1 - p.2.2‖ / (τ₂ - τ₁) := by
  let : CompleteSpace (selfAdjoint (Matrix n n ℂ)) :=
    FiniteDimensional.completeSpace ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ))
  let : FiniteDimensional ℝ (selfAdjoint (Matrix n n ℂ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ)))
  obtain ⟨U, hU_open, hU_mem, φ, hφ⟩ := exists_implicit_sol_of_hasStrictPrederivAt
    (isOpen_posDefHermTupleSet n k) ((mem_posDefHermTupleSet_iff Ahat).mpr hAhat)
    (isOpen_posDefHermSet n) (karcherMeanHerm_mem_posDefHermSet hw hAhat)
    (contDiffOn_karcherMapHerm (n := n) (m := 0) w).continuousOn
    (Set.singleton_nonempty _) Bornology.isBounded_singleton (convex_singleton _)
    (hasStrictPrederivAt_karcherMapHerm hw hAhat) (by simpa using hτ₁) hτ (by simpa using hγ)
  rw [karcherMapHerm_karcherMeanHerm_eq_zero hw hAhat] at hU_mem; exact ⟨U, hU_open, hU_mem, φ, hφ⟩

/-- **Concrete Lemma 4 (Eqs. 46–47) in any
definite unitarily invariant norm $\|\cdot\|_\rho$**: for every
$0 < \tau_1 < \tau_2 < \gamma_\rho(D_2 F_{\bm{w}}(\hat{\mathcal{A}},
\mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}})))$, there exist an open neighborhood $U$ of
$(\hat{\mathcal{A}}, \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}), 0)$ and $\varphi : U \to
S_{\mathrm{PD}}$ solving $F_{\bm{w}}(\underline{\mathcal{A}}, \varphi(\underline{\mathcal{A}},
\mathcal{X}, \mathcal{Y})) = \mathcal{Y}$ with
$\|\mathcal{X} - \varphi(\underline{\mathcal{A}}, \mathcal{X}, \mathcal{Y})\|_\rho \le
\|F_{\bm{w}}(\underline{\mathcal{A}}, \mathcal{X}) - \mathcal{Y}\|_\rho / (\tau_2 - \tau_1)$. -/
theorem exists_implicit_sol_karcherMapHerm_uiNorm
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    [IsDefiniteUINorm ρ] {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)} (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (hγ : τ₂ < surjectivityMeasure (fderiv_karcherMapHerm_uiNorm ρ w Ahat)) :
    ∃ U : Set ((Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ) ×
        selfAdjoint (Matrix n n ℂ)), IsOpen U ∧ (Ahat, karcherMeanHerm w Ahat, 0) ∈ U ∧
      ∃ φ : (Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ) ×
          selfAdjoint (Matrix n n ℂ) → selfAdjoint (Matrix n n ℂ),
        ∀ p ∈ U, φ p ∈ posDefHermSet n ∧ karcherMapHerm w p.1 (φ p) = p.2.2 ∧
          uiNorm ρ ((p.2.1 : Matrix n n ℂ) - (φ p : Matrix n n ℂ)) ≤
            uiNorm ρ ((karcherMapHerm w p.1 p.2.1 : Matrix n n ℂ) - (p.2.2 : Matrix n n ℂ)) /
              (τ₂ - τ₁) := by
  let e := hermUINormEquiv ρ
  let fUI : (Fin k → selfAdjoint (Matrix n n ℂ)) → HermUINorm ρ → HermUINorm ρ :=
    fun A X ↦ e (karcherMapHerm w A (e.symm X))
  let DUI : Set (HermUINorm ρ) := e.symm ⁻¹' posDefHermSet n
  have hDUI_open : IsOpen DUI := (isOpen_posDefHermSet n).preimage e.symm.continuous
  have hx₀_DUI : e (karcherMeanHerm w Ahat) ∈ DUI := by
    simpa [DUI] using karcherMeanHerm_mem_posDefHermSet hw hAhat
  have hfUI_c1 : ContDiffOn ℝ 1 (Function.uncurry fUI) (posDefHermTupleSet n k ×ˢ DUI) := by
    have hcomp : Function.uncurry fUI =
        (fun y ↦ e.toContinuousLinearMap y) ∘ Function.uncurry (karcherMapHerm w) ∘
          (fun p ↦ (p.1, e.symm.toContinuousLinearMap p.2)) := rfl
    rw [hcomp]
    refine e.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((contDiffOn_karcherMapHerm (n := n) (m := 1) w).comp
        (contDiff_fst.prodMk
          (e.symm.toContinuousLinearMap.contDiff.comp contDiff_snd)).contDiffOn
        (fun p hp ↦ ⟨hp.1, hp.2⟩))
  have hfUI_fderiv :
      fderiv ℝ (fUI Ahat) (e (karcherMeanHerm w Ahat)) =
        fderiv_karcherMapHerm_uiNorm ρ w Ahat := by
    have hF_diff : DifferentiableAt ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat) := by
      have hdom : posDefHermTupleSet n k ×ˢ posDefHermSet n ∈
          𝓝 (Ahat, karcherMeanHerm w Ahat) :=
        ((isOpen_posDefHermTupleSet n k).prod (isOpen_posDefHermSet n)).mem_nhds
          ⟨(mem_posDefHermTupleSet_iff Ahat).mpr hAhat, karcherMeanHerm_mem_posDefHermSet hw hAhat⟩
      exact (((contDiffOn_karcherMapHerm (n := n) (m := 1) w).contDiffAt hdom).differentiableAt
        one_ne_zero).comp (karcherMeanHerm w Ahat)
        (hasFDerivAt_prodMk_right Ahat (karcherMeanHerm w Ahat)).differentiableAt
    have h1 : HasFDerivAt (fUI Ahat) (fderiv_karcherMapHerm_uiNorm ρ w Ahat)
        (e (karcherMeanHerm w Ahat)) := by
      have hF_at : HasFDerivAt (karcherMapHerm w Ahat)
          (fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat))
          (e.symm.toContinuousLinearMap (e (karcherMeanHerm w Ahat))) := by
        simpa [e] using hF_diff.hasFDerivAt
      have hcomp := (e.toContinuousLinearMap.hasFDerivAt
          (x := karcherMapHerm w Ahat
            (e.symm.toContinuousLinearMap (e (karcherMeanHerm w Ahat))))).comp
        (e (karcherMeanHerm w Ahat))
        (hF_at.comp (e (karcherMeanHerm w Ahat)) e.symm.toContinuousLinearMap.hasFDerivAt)
      simpa only [fUI, fderiv_karcherMapHerm_uiNorm, ContinuousLinearMap.comp_assoc,
        Function.comp_def, ContinuousLinearEquiv.coe_coe, e] using hcomp
    exact h1.fderiv
  have hpred : HasStrictPrederivAt fUI Ahat (e (karcherMeanHerm w Ahat)) DUI
      {fderiv_karcherMapHerm_uiNorm ρ w Ahat} := by
    rw [← hfUI_fderiv]
    exact hasStrictPrederivAt_of_contDiffOn (isOpen_posDefHermTupleSet n k)
      ((mem_posDefHermTupleSet_iff Ahat).mpr hAhat) hDUI_open hx₀_DUI hfUI_c1
  obtain ⟨U₀, hU₀_open, hU₀_mem, φ₀, hφ₀⟩ := exists_implicit_sol_of_hasStrictPrederivAt
    (isOpen_posDefHermTupleSet n k) ((mem_posDefHermTupleSet_iff Ahat).mpr hAhat)
    hDUI_open hx₀_DUI hfUI_c1.continuousOn
    (Set.singleton_nonempty _) Bornology.isBounded_singleton (convex_singleton _)
    hpred (by simpa using hτ₁) hτ (by simpa using hγ)
  let lift : (Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ) ×
      selfAdjoint (Matrix n n ℂ) →
      (Fin k → selfAdjoint (Matrix n n ℂ)) × HermUINorm ρ × HermUINorm ρ :=
    fun p ↦ (p.1, e p.2.1, e p.2.2)
  have hlift_cont : Continuous lift :=
    continuous_fst.prodMk ((e.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (e.continuous.comp (continuous_snd.comp continuous_snd)))
  refine ⟨lift ⁻¹' U₀, hU₀_open.preimage hlift_cont, ?_, fun p ↦ e.symm (φ₀ (lift p)),
    fun p hp ↦ ?_⟩
  · simpa [lift, fUI, karcherMapHerm_karcherMeanHerm_eq_zero hw hAhat, map_zero] using hU₀_mem
  · obtain ⟨hmem, heq, hineq⟩ := hφ₀ (lift p) hp
    refine ⟨hmem, ?_, ?_⟩
    · have := congrArg e.symm heq
      simpa [lift, fUI] using this
    · simpa [lift, fUI, norm_hermUINorm, e] using hineq

/-- **Concrete Theorem 2 (Eqs. 70–72)**:
there exist open neighborhoods $V$ of $(\hat{\mathcal{A}}, 0)$ and $W_0$ of
$(\hat{\mathcal{A}}, \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}))$ and a unique local implicit
function $\psi$ solving $F_{\bm{w}}(\underline{\mathcal{A}}, \psi(\underline{\mathcal{A}},
\mathcal{Y})) = \mathcal{Y}$ inside $W_0$, continuous in $\underline{\mathcal{A}}$ at
$\hat{\mathcal{A}}$, agreeing with $\mathfrak{G}_{\bm{w}}(\underline{\mathcal{A}})$ at
$\mathcal{Y} = 0$, and admitting the inverse prederivative
$\{D_2 F_{\bm{w}}(\hat{\mathcal{A}}, \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}))^{-1}\}$. -/
theorem exists_unique_implicit_karcherMapHerm {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)}
    (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef) :
    ∃ V : Set ((Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ)),
      IsOpen V ∧ (Ahat, 0) ∈ V ∧
      ∃ W₀ : Set ((Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ)),
        IsOpen W₀ ∧ (Ahat, karcherMeanHerm w Ahat) ∈ W₀ ∧
        ∃ ψ : (Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ) →
            selfAdjoint (Matrix n n ℂ),
          (∀ p ∈ V, (p.1, ψ p) ∈ W₀ ∧ ψ p ∈ posDefHermSet n ∧ karcherMapHerm w p.1 (ψ p) = p.2) ∧
          (∀ p ∈ V, ∀ X : selfAdjoint (Matrix n n ℂ),
            (p.1, X) ∈ W₀ → karcherMapHerm w p.1 X = p.2 → X = ψ p) ∧
          (∀ A ∈ posDefHermTupleSet n k, (A, 0) ∈ V → ψ (A, 0) = karcherMeanHerm w A) ∧
          ContinuousAt (fun A ↦ ψ (A, 0)) Ahat ∧
          ∀ ε > 0, ∃ Vε : Set ((Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ)),
            IsOpen Vε ∧ (Ahat, 0) ∈ Vε ∧ Vε ⊆ V ∧
            ∀ A Y' Y'', (A, Y') ∈ Vε → (A, Y'') ∈ Vε →
              ∃ B : selfAdjoint (Matrix n n ℂ), ‖B‖ ≤ 1 ∧ ψ (A, Y') - ψ (A, Y'') =
                (fderivEquiv_karcherMapHerm hw hAhat).symm (Y' - Y'') + (ε * ‖Y' - Y''‖) • B := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · refine ⟨univ, isOpen_univ, mem_univ _, univ, isOpen_univ, mem_univ _,
      fun _ ↦ 0,
      fun p _ ↦ ⟨mem_univ _, by
          rw [mem_posDefHermSet_iff]; dsimp only
          rw [Subsingleton.elim ((0 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) 1]
          exact PosDef.one,
        Subsingleton.elim _ _⟩,
      fun _ _ X _ _ ↦ Subsingleton.elim _ _,
      fun _ _ _ ↦ Subsingleton.elim _ _,
      continuousAt_const,
      fun _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, Subset.rfl, fun _ _ _ _ _ ↦
        ⟨0, by simp, Subsingleton.elim _ _⟩⟩⟩
  · let : CompleteSpace (selfAdjoint (Matrix n n ℂ)) :=
      FiniteDimensional.completeSpace ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ))
    let : FiniteDimensional ℝ (selfAdjoint (Matrix n n ℂ)) :=
      inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ)))
    have hβγ : noncompactMeasure
        ({fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat)} : Set _) <
        setSurjectivityMeasure
          ({fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat)} : Set _) := by
      simpa using surjectivityMeasure_fderiv_karcherMapHerm_pos hw hAhat
    obtain ⟨V, hV_open, hV_mem, W₀, hW₀_open, hW₀_mem, ψ, hψ_sol, hψ_uniq, hψ_cont, hψ_pred⟩ :=
      exists_unique_implicit_prederiv_of_hasStrictPrederivAt
        (isOpen_posDefHermTupleSet n k) ((mem_posDefHermTupleSet_iff Ahat).mpr hAhat)
        (isOpen_posDefHermSet n) (karcherMeanHerm_mem_posDefHermSet hw hAhat)
        (contDiffOn_karcherMapHerm (n := n) (m := 0) w).continuousOn
        (Set.singleton_nonempty _) Bornology.isBounded_singleton (convex_singleton _)
        (hasStrictPrederivAt_karcherMapHerm hw hAhat) hβγ
        (fun L (hL : L ∈ ({fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat)} : Set _)) ↦ by
          rw [mem_singleton_iff] at hL; subst hL; exact fderiv_karcherMapHerm_injective hw hAhat)
    rw [karcherMapHerm_karcherMeanHerm_eq_zero hw hAhat] at hV_mem hψ_cont hψ_pred
    refine ⟨V, hV_open, hV_mem, W₀, hW₀_open, hW₀_mem, ψ, hψ_sol, hψ_uniq,
      fun A hA hAV ↦ eq_karcherMeanHerm_of_karcherMapHerm_eq_zero hw
        ((mem_posDefHermTupleSet_iff A).mp hA) (hψ_sol (A, 0) hAV).2.1 (hψ_sol (A, 0) hAV).2.2,
      hψ_cont, fun ε hε ↦ ?_⟩
    obtain ⟨Vε, hVε_open, hVε_mem, hVε_sub, hVε_pred⟩ := hψ_pred ε hε
    refine ⟨Vε, hVε_open, hVε_mem, hVε_sub, fun A Y' Y'' hy' hy'' ↦ ?_⟩
    obtain ⟨e, he_mem, B, hB_le, hpred⟩ := hVε_pred A Y' Y'' hy' hy''
    rw [mem_singleton_iff] at he_mem
    have he_eq : e = fderivEquiv_karcherMapHerm hw hAhat := ContinuousLinearEquiv.coe_injective
      (he_mem.trans (coe_fderivEquiv_karcherMapHerm hw hAhat).symm)
    subst he_eq; exact ⟨B, hB_le, hpred⟩

/-- **Concrete Theorem 2 (Eqs. 70–72) in any definite
unitarily invariant norm $\|\cdot\|_\rho$**: local existence, uniqueness inside $W_0$, continuity
in $\underline{\mathcal{A}}$ at $\hat{\mathcal{A}}$, agreement with $\mathfrak{G}_{\bm{w}}$ at
$\mathcal{Y} = 0$, and the inverse prederivative bound with respect to `uiNorm ρ`. -/
theorem exists_unique_implicit_karcherMapHerm_uiNorm
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    [IsDefiniteUINorm ρ] {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)} (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef) :
    ∃ V : Set ((Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ)),
      IsOpen V ∧ (Ahat, 0) ∈ V ∧
      ∃ W₀ : Set ((Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ)),
        IsOpen W₀ ∧ (Ahat, karcherMeanHerm w Ahat) ∈ W₀ ∧
        ∃ ψ : (Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ) →
            selfAdjoint (Matrix n n ℂ),
          (∀ p ∈ V, (p.1, ψ p) ∈ W₀ ∧ ψ p ∈ posDefHermSet n ∧ karcherMapHerm w p.1 (ψ p) = p.2) ∧
          (∀ p ∈ V, ∀ X : selfAdjoint (Matrix n n ℂ),
            (p.1, X) ∈ W₀ → karcherMapHerm w p.1 X = p.2 → X = ψ p) ∧
          (∀ A ∈ posDefHermTupleSet n k, (A, 0) ∈ V → ψ (A, 0) = karcherMeanHerm w A) ∧
          ContinuousAt (fun A ↦ ψ (A, 0)) Ahat ∧
          ∀ ε > 0, ∃ Vε : Set ((Fin k → selfAdjoint (Matrix n n ℂ)) × selfAdjoint (Matrix n n ℂ)),
            IsOpen Vε ∧ (Ahat, 0) ∈ Vε ∧ Vε ⊆ V ∧ ∀ A Y' Y'', (A, Y') ∈ Vε → (A, Y'') ∈ Vε →
              ∃ B : selfAdjoint (Matrix n n ℂ), uiNorm ρ (B : Matrix n n ℂ) ≤ 1 ∧
                (ψ (A, Y') : Matrix n n ℂ) - (ψ (A, Y'') : Matrix n n ℂ) =
                  (((fderivEquiv_karcherMapHerm hw hAhat).symm (Y' - Y'')) : Matrix n n ℂ) +
                    (ε * uiNorm ρ ((Y' : Matrix n n ℂ) - (Y'' : Matrix n n ℂ))) •
                      (B : Matrix n n ℂ) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := IsDefiniteUINorm.exists_pos_norm_bounds (n := n) ρ
  obtain ⟨V, hV_open, hV_mem, W₀, hW₀_open, hW₀_mem, ψ, hψ_sol, hψ_uniq, hψ_karcher, hψ_cont,
    hψ_pred⟩ := exists_unique_implicit_karcherMapHerm hw hAhat
  refine ⟨V, hV_open, hV_mem, W₀, hW₀_open, hW₀_mem, ψ, hψ_sol, hψ_uniq, hψ_karcher, hψ_cont,
    fun ε hε ↦ ?_⟩
  obtain ⟨Vε, hVε_open, hVε_mem, hVε_sub, hVε_pred⟩ := hψ_pred (ε * (c₁ / c₂)) (by positivity)
  refine ⟨Vε, hVε_open, hVε_mem, hVε_sub, fun A Y' Y'' hy' hy'' ↦ ?_⟩
  obtain ⟨B₀, hB₀_norm, hpred⟩ := hVε_pred A Y' Y'' hy' hy''
  exact uiNorm_prederiv_rescale (n := n) ρ
    (T := (fderivEquiv_karcherMapHerm hw hAhat).symm.toContinuousLinearMap)
    (ΔY := ψ (A, Y') - ψ (A, Y'')) (ΔX := Y' - Y'') hc₁ hc₂ hε hbounds hB₀_norm hpred

end ConcretePrederivativeTheorems

/-! ### $C^\infty$ / Analytic Differentiability, Diagonal Format, and RTT Continuity -/

section SmoothnessAndRTT

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

private lemma karcherMean_const_one {w : Fin k → ℝ} (hw : IsProbabilityWeights w) :
    karcherMean w (fun _ : Fin k ↦ (1 : Matrix n n ℂ)) = 1 := by
  have _ : NeZero k := hw.neZero
  exact (isMultivarKuboAndoMean_karcherMean (n := n) hw).idempotent PosDef.one

private lemma contDiffOn_karcherMeanHerm_of_ne_zero {m : ℕ∞ω} (hm : m ≠ 0)
    {w : Fin k → ℝ} (hw : IsProbabilityWeights w) :
    ContDiffOn ℝ m (karcherMeanHerm w) (posDefHermTupleSet n k) := by
  let : CompleteSpace (selfAdjoint (Matrix n n ℂ)) :=
    FiniteDimensional.completeSpace ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ))
  intro Ahat hAhat_mem
  have hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef := (mem_posDefHermTupleSet_iff Ahat).mp hAhat_mem
  let Xhat := karcherMeanHerm w Ahat; let dom := posDefHermTupleSet n k ×ˢ posDefHermSet n
  have hdom_open : IsOpen dom := (isOpen_posDefHermTupleSet n k).prod (isOpen_posDefHermSet n)
  have hu_mem : (Ahat, Xhat) ∈ dom := ⟨hAhat_mem, karcherMeanHerm_mem_posDefHermSet hw hAhat⟩
  have hF_smooth : ContDiffOn ℝ m (Function.uncurry (karcherMapHerm w)) dom :=
    contDiffOn_karcherMapHerm (n := n) (m := m) w
  have hi : (fderiv ℝ (Function.uncurry (karcherMapHerm w)) (Ahat, Xhat) ∘L
      ContinuousLinearMap.inr ℝ (Fin k → selfAdjoint (Matrix n n ℂ))
        (selfAdjoint (Matrix n n ℂ))).IsInvertible := by
    have hF_c1 : ContDiffOn ℝ 1 (Function.uncurry (karcherMapHerm w)) dom :=
      contDiffOn_karcherMapHerm (n := n) (m := 1) w
    have h1 : HasFDerivAt (karcherMapHerm w Ahat)
        (fderiv ℝ (Function.uncurry (karcherMapHerm w)) (Ahat, Xhat) ∘L
          ContinuousLinearMap.inr ℝ (Fin k → selfAdjoint (Matrix n n ℂ))
            (selfAdjoint (Matrix n n ℂ))) Xhat :=
      (((hF_c1.contDiffAt (hdom_open.mem_nhds hu_mem)).differentiableAt
        one_ne_zero).hasFDerivAt).comp Xhat (hasFDerivAt_prodMk_right Ahat Xhat)
    rw [← h1.fderiv]
    exact ⟨fderivEquiv_karcherMapHerm hw hAhat, coe_fderivEquiv_karcherMapHerm hw hAhat⟩
  obtain ⟨U, hU_open, hAhat_U, hg_smooth⟩ :=
    hF_smooth.exists_isOpen_contDiffOn_implicitFunction hdom_open hu_mem hm hi
  let cdf := hF_smooth.contDiffAt (hdom_open.mem_nhds hu_mem); let g := cdf.implicitFunction hm hi
  have hev : ∀ᶠ A in 𝓝 Ahat, karcherMeanHerm w A = g A := by
    filter_upwards [cdf.eventually_apply_implicitFunction hm hi,
      (cdf.contDiffAt_implicitFunction hm hi).continuousAt.preimage_mem_nhds
        ((isOpen_posDefHermSet n).mem_nhds
          (by rw [cdf.implicitFunction_apply_self hm hi]; exact hu_mem.2)),
      (isOpen_posDefHermTupleSet n k).mem_nhds hAhat_mem] with A hFA hgA hA
    have hFA' : karcherMapHerm w A (g A) = 0 :=
      (show karcherMapHerm w A (g A) = karcherMapHerm w Ahat Xhat from hFA).trans
        (karcherMapHerm_karcherMeanHerm_eq_zero hw hAhat)
    exact (eq_karcherMeanHerm_of_karcherMapHerm_eq_zero hw
      ((mem_posDefHermTupleSet_iff A).mp hA) hgA hFA').symm
  exact ((hg_smooth.contDiffAt (hU_open.mem_nhds hAhat_U)).congr_of_eventuallyEq
    hev).contDiffWithinAt

/-- **Global $C^\infty$ and real-analytic differentiability of the Karcher mean**: for every
regularity order `m : ℕ∞ω` (including `⊤` and `ω`),
`karcherMeanHerm w` is `ContDiffOn ℝ m` on `posDefHermTupleSet n k`. -/
theorem contDiffOn_karcherMeanHerm {m : ℕ∞ω} {w : Fin k → ℝ} (hw : IsProbabilityWeights w) :
    ContDiffOn ℝ m (karcherMeanHerm w) (posDefHermTupleSet n k) := by
  by_cases hm : m = 0
  · subst hm; exact (contDiffOn_karcherMeanHerm_of_ne_zero (m := 1) one_ne_zero hw).of_le bot_le
  · exact contDiffOn_karcherMeanHerm_of_ne_zero hm hw

/-- **Continuity of the Karcher mean on the general positive definite cone**: `karcherMean w` is
continuous on
`{A : Fin k → Matrix n n ℂ | ∀ i, (A i).PosDef}`. -/
theorem continuousOn_karcherMean {w : Fin k → ℝ} (hw : IsProbabilityWeights w) :
    ContinuousOn (karcherMean w) {A : Fin k → Matrix n n ℂ | ∀ i, (A i).PosDef} := by
  let proj : (Fin k → Matrix n n ℂ) → (Fin k → selfAdjoint (Matrix n n ℂ)) :=
    fun A i ↦ selfAdjointPartL ℝ (Matrix n n ℂ) (A i)
  have hcoe_proj : ∀ (A : Fin k → Matrix n n ℂ) (_ : ∀ i, (A i).PosDef) (i : Fin k),
      (proj A i : Matrix n n ℂ) = A i := fun _ hA i ↦
    congrArg Subtype.val
      ((isHermitian_iff_isSelfAdjoint.mp (hA i).isHermitian).selfAdjointPart_apply ℝ)
  have hmaps : MapsTo proj {A : Fin k → Matrix n n ℂ | ∀ i, (A i).PosDef}
      (posDefHermTupleSet n k) :=
    fun A hA ↦ (mem_posDefHermTupleSet_iff (proj A)).mpr fun i ↦ by
      rw [hcoe_proj A hA i]; exact hA i
  refine ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtypeL.continuous.comp_continuousOn
      ((contDiffOn_karcherMeanHerm (n := n) (m := 0) hw).continuousOn.comp
        (continuous_pi fun i ↦ (selfAdjointPartL ℝ (Matrix n n ℂ)).continuous.comp
          (continuous_apply i)).continuousOn hmaps)).congr fun A hA ↦ ?_
  change karcherMean w A = (karcherMeanHerm w (proj A) : Matrix n n ℂ)
  rw [coe_karcherMeanHerm_of_posDef hw ((mem_posDefHermTupleSet_iff _).mp (hmaps hA))]
  congr 1; ext1 i; exact (hcoe_proj A hA i).symm

/-- **Diagonal format continuity and differentiability**:
around $(\mathcal{I}, \ldots, \mathcal{I})$, `karcherMeanHerm w` is `ContDiffAt ℝ m` for every
`m : ℕ∞ω` (including `⊤` and `ω`) and evaluates to $\mathcal{I}$. -/
theorem contDiffAt_karcherMeanHerm_diagonal {m : ℕ∞ω} {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) :
    ContDiffAt ℝ m (karcherMeanHerm w) (fun _ : Fin k ↦ (1 : selfAdjoint (Matrix n n ℂ))) ∧
      karcherMeanHerm w (fun _ : Fin k ↦ (1 : selfAdjoint (Matrix n n ℂ))) = 1 := by
  have h1_pd : ∀ _ : Fin k, ((1 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).PosDef :=
    fun _ ↦ PosDef.one
  have h1_mem : (fun _ : Fin k ↦ (1 : selfAdjoint (Matrix n n ℂ))) ∈ posDefHermTupleSet n k :=
    (mem_posDefHermTupleSet_iff _).mpr h1_pd
  refine ⟨(contDiffOn_karcherMeanHerm (n := n) (m := m) hw).contDiffAt
    ((isOpen_posDefHermTupleSet n k).mem_nhds h1_mem), ?_⟩
  ext1; rw [coe_karcherMeanHerm_of_posDef hw h1_pd]; exact karcherMean_const_one hw

/-- **RTT continuity of the multivariate Karcher mean**: if a
sequence of random positive definite tensor tuples converges almost surely to a positive definite
limit tuple and is uniformly bounded above in the Loewner order, then the Karcher means converge
in the Random Tensor Topology (`TendstoInRTT ρ`). -/
theorem tendstoInRTT_karcherMean_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ]
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    [IsDefiniteUINorm ρ] {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A_seq : ℕ → Ω → Fin k → Matrix n n ℂ} {A₀ : Ω → Fin k → Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (hA_meas : ∀ m i, AEMeasurable (fun x ↦ A_seq m x i) μ)
    (hA_pd : ∀ m, ∀ᵐ x ∂μ, ∀ i, (A_seq m x i).PosDef) (hA₀_pd : ∀ᵐ x ∂μ, ∀ i, (A₀ x i).PosDef)
    (hA_le : ∀ m, ∀ᵐ x ∂μ, ∀ i, A_seq m x i ≤ c • (1 : Matrix n n ℂ))
    (h_lim : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun m ↦ A_seq m x i) atTop (𝓝 (A₀ x i))) :
    TendstoInRTT ρ μ (fun m x ↦ karcherMean w (A_seq m x)) (fun x ↦ karcherMean w (A₀ x)) := by
  have _ : NeZero k := hw.neZero
  obtain ⟨_, C₂, _, hC₂_pos, hnorm_bounds⟩ := IsDefiniteUINorm.exists_pos_norm_bounds (n := n) ρ
  have hX_meas : ∀ m, AEMeasurable (fun x ↦ karcherMean w (A_seq m x)) μ := fun m ↦ by
    refine ((measurable_karcherMean_ite hw).comp_aemeasurable
      (AEMeasurable.of_eval (hA_meas m))).congr ?_
    filter_upwards [hA_pd m] with x hx; dsimp only [Function.comp_apply]; split_ifs; rfl
  let B_const : ℝ := C₂ * ‖c • (1 : Matrix n n ℂ)‖
  have hX_bound : ∀ m, ∀ᵐ x ∂μ, uiNorm ρ (karcherMean w (A_seq m x)) ≤ B_const := fun m ↦ by
    filter_upwards [hA_pd m, hA_le m] with x hx_pd hx_le
    have hM := isMultivarKuboAndoMean_karcherMean (n := n) hw
    have hG_pd : (karcherMean w (A_seq m x)).PosDef := hM.posDef hx_pd
    have hG_le : karcherMean w (A_seq m x) ≤ c • (1 : Matrix n n ℂ) := by
      have hmono := hM.mono hx_pd (fun _ : Fin k ↦ PosDef.one.smul hc) hx_le
      rwa [hM.smul_eq (fun _ ↦ PosDef.one) hc, karcherMean_const_one hw] at hmono
    have hop_le : ‖karcherMean w (A_seq m x)‖ ≤ ‖c • (1 : Matrix n n ℂ)‖ := by
      rcases isEmpty_or_nonempty n with hE | hNE
      · rw [Subsingleton.elim (karcherMean w (A_seq m x)) (c • 1)]
      · rw [hG_pd.posSemidef.l2_opNorm_eq_eigenvalues₀_zero,
          (PosDef.one.smul hc).posSemidef.l2_opNorm_eq_eigenvalues₀_zero,
          ← eigMax_eq_eigenvalues₀ hG_pd.isHermitian,
          ← eigMax_eq_eigenvalues₀ (PosDef.one.smul hc).isHermitian]
        exact eigMax_mono hG_pd.isHermitian hG_le
    exact (hnorm_bounds _).2.trans (mul_le_mul_of_nonneg_left hop_le hC₂_pos.le)
  have h_ae_lim : ∀ᵐ x ∂μ, Tendsto (fun m ↦ karcherMean w (A_seq m x)) atTop
      (𝓝 (karcherMean w (A₀ x))) := by
    filter_upwards [ae_all_iff.mpr hA_pd, hA₀_pd, h_lim] with x hx_pd hx₀_pd hx_lim
    exact ((continuousOn_karcherMean hw).continuousWithinAt hx₀_pd).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pi_nhds.mpr hx_lim) (Eventually.of_forall hx_pd))
  exact tendstoInRTT_of_ae_tendsto_of_le_bound ρ hX_meas (integrable_const B_const)
    hX_bound h_ae_lim

/-- **Non-commuting `2 × 2` witness**: for uniform weights
$w = (1/2, 1/2)$ and non-commuting positive definite $2 \times 2$ Hermitian matrices
$\hat{A}_0 = \mathrm{diag}(2, 1)$ and $\hat{A}_1 = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$,
the Karcher mean is smooth (`ContDiffAt ℝ ⊤`) and real-analytic (`ContDiffAt ℝ ω`), and the
partial derivative $D_2 F_{\bm{w}}(\hat{\mathcal{A}}, \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}))$
has strictly positive surjectivity measure. -/
theorem exists_noncomm_fin_two_karcherMean_contDiff :
    ∃ (w : Fin 2 → ℝ) (Ahat : Fin 2 → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      IsProbabilityWeights w ∧ (∀ i, (Ahat i : Matrix (Fin 2) (Fin 2) ℂ).PosDef) ∧
      (Ahat 0 : Matrix (Fin 2) (Fin 2) ℂ) * (Ahat 1 : Matrix (Fin 2) (Fin 2) ℂ) ≠
        (Ahat 1 : Matrix (Fin 2) (Fin 2) ℂ) * (Ahat 0 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ContDiffAt ℝ ⊤ (karcherMeanHerm w) Ahat ∧ ContDiffAt ℝ ω (karcherMeanHerm w) Ahat ∧
      0 < surjectivityMeasure (fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat)) := by
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hw : IsProbabilityWeights w := isProbabilityWeights_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [w], by simp [Fin.sum_univ_two, w]; norm_num⟩
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), 1]
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), 1], ![1, 2]]
  have hM₀_herm : M₀.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M₀]
  have hM₁_herm : M₁.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M₁]
  have hM₁_pd : M₁.PosDef := PosDef.of_dotProduct_mulVec_pos hM₁_herm fun x hx ↦ by
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    rw [Complex.lt_def]
    refine ⟨?_, ?_⟩
    · have hsum : (star x ⬝ᵥ M₁ *ᵥ x).re =
          ((x 0).re + (x 1).re) ^ 2 + ((x 0).im + (x 1).im) ^ 2 +
            Complex.normSq (x 0) + Complex.normSq (x 1) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, M₁,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.add_re, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; norm_num; ring
      rw [Complex.zero_re, hsum]
      have hpos : 0 < Complex.normSq (x 0) + Complex.normSq (x 1) := by
        rcases hne with h0 | h1
        · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (x 1)]
        · linarith [Complex.normSq_nonneg (x 0), Complex.normSq_pos.mpr h1]
      nlinarith [sq_nonneg ((x 0).re + (x 1).re), sq_nonneg ((x 0).im + (x 1).im)]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, M₁,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]; norm_num; ring
  let Ahat : Fin 2 → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) :=
    ![⟨M₀, isHermitian_iff_isSelfAdjoint.mp hM₀_herm⟩,
      ⟨M₁, isHermitian_iff_isSelfAdjoint.mp hM₁_herm⟩]
  have hAhat : ∀ i, (Ahat i : Matrix (Fin 2) (Fin 2) ℂ).PosDef := fun i ↦ by
    fin_cases i
    · exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact hM₁_pd
  have hopen := (isOpen_posDefHermTupleSet (Fin 2) 2).mem_nhds
    ((mem_posDefHermTupleSet_iff Ahat).mpr hAhat)
  refine ⟨w, Ahat, hw, hAhat, fun hcomm ↦ ?_,
    (contDiffOn_karcherMeanHerm (m := ⊤) hw).contDiffAt hopen,
    (contDiffOn_karcherMeanHerm (m := ω) hw).contDiffAt hopen,
    surjectivityMeasure_fderiv_karcherMapHerm_pos hw hAhat⟩
  have h01 := congrFun (congrFun hcomm 0) 1
  simp [Ahat, M₀, M₁, Matrix.mul_apply, Fin.sum_univ_two] at h01

end SmoothnessAndRTT

end Papers.arxiv_2308_06478
