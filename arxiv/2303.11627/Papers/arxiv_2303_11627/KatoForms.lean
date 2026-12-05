module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2303_11627.SectorialLoewner

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint

/-!
# Sesquilinear Form Extensions, Kato Representation, and Two-Sided Bounds

Formalizes the form extensions, canonical real/sectorial inverses (`realFormInv`,
`sectorialFormInv`), Kato's second representation theorem $R_W = S(I + iG)^{-1}S$, and two-sided
singular-value equivalences between $R_W$, $\mathfrak{Re}\,R_W$, and $R_H$ from Section 3.1 of
M. V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics than one of the power
type* (`arXiv:2303.11627v1`).

## Main declarations

- `extendedForm`, `realForm`, `imagForm`, `realFormInv`, `sectorialFormInv`.
- `isSectorialCLM_sectorialFormInv`, `exists_kato_representation_sectorialFormInv`.
- `realPart_sectorialFormInv_eq`, `singularValue_realPart_sectorialFormInv_equiv`.
- `singularValue_sectorialFormInv_lower`, `singularValue_sectorialFormInv_upper`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1–1487):
- Section 3.1 (lines 302–319, 408–418): Kato representation and two-sided bounds for $R_W$.

## Formalization Notes

None.
-/

open scoped InnerProductSpace NNReal ENNReal ComplexStarModule
open Filter Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 3. Form extension from `(H1)` and `(H2)`, Kato representation, and lower estimates -/

section FormExtensionAndKato

private theorem re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private theorem norm_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

private theorem im_inner_self_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) (x : E) : (⟪x, T x⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp <| by
    rw [inner_conj_symm, ← hT.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]

private theorem isPositive_sqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (P : E →L[ℂ] E) : (CFC.sqrt P).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg P)

private theorem sqrt_mul_sqrt_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {P : E →L[ℂ] E} (hP : P.IsPositive) :
    CFC.sqrt P * CFC.sqrt P = P :=
  CFC.sqrt_mul_sqrt_self P (ContinuousLinearMap.nonneg_iff_isPositive.mpr hP)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace V] in
private theorem denseRange_submodule_subtype {M : Submodule ℂ V} (hM : Dense (M : Set V)) :
    DenseRange M.subtype := by rwa [DenseRange, Submodule.coe_subtype, Subtype.range_coe]

private noncomputable def sesqAdjointAux (q : V →L⋆[ℂ] V →L[ℂ] ℂ) : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  (ContinuousLinearMap.compSL V ℂ ℂ (starRingEnd ℂ) (starRingEnd ℂ)
    (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).comp q.flip

omit [CompleteSpace V] in
private theorem sesqAdjointAux_apply (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (u v : V) :
    sesqAdjointAux q u v = starRingEnd ℂ (q v u) := rfl

private noncomputable def coerciveEquiv (q : V →L⋆[ℂ] V →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ v : V, c * ‖v‖ ^ 2 ≤ (q v v).re) : V ≃L[ℂ] V :=
  let A : V →L[ℂ] V := InnerProductSpace.continuousLinearMapOfBilin q
  have hU : IsUnit A := ContinuousLinearMap.isUnit_of_coercive A hc fun v ↦ by
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]; exact hq v
  { toFun := A
    map_add' := map_add A
    map_smul' := map_smul A
    invFun := (Ring.inverse A : V →L[ℂ] V)
    left_inv := fun v ↦ by
      change (Ring.inverse A * A) v = v
      rw [Ring.inverse_mul_cancel A hU, one_apply_eq_self]
    right_inv := fun v ↦ by
      change (A * Ring.inverse A) v = v
      rw [Ring.mul_inverse_cancel A hU, one_apply_eq_self]
    continuous_toFun := A.continuous
    continuous_invFun := (Ring.inverse A).continuous }

private noncomputable def sesqFormInvV (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ v : V, c * ‖v‖ ^ 2 ≤ (q v v).re) : H →L[ℂ] V :=
  ((coerciveEquiv q hc hq).symm : V →L[ℂ] V).comp
    ((InnerProductSpace.toDual ℂ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.toSesqForm ι))

omit [CompleteSpace H] in
private theorem apply_sesqFormInvV (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ v : V, c * ‖v‖ ^ 2 ≤ (q v v).re) (F : H) (v : V) :
    q (sesqFormInvV ι q hc hq F) v = ⟪F, ι v⟫_ℂ := by
  rw [← InnerProductSpace.continuousLinearMapOfBilin_apply q (sesqFormInvV ι q hc hq F) v]
  have h2 : InnerProductSpace.continuousLinearMapOfBilin q (sesqFormInvV ι q hc hq F) =
      (InnerProductSpace.toDual ℂ V).symm (ContinuousLinearMap.toSesqForm ι F) :=
    (coerciveEquiv q hc hq).apply_symm_apply _
  rw [h2, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.toSesqForm_apply_coe,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]

omit [CompleteSpace H] in
private theorem eq_sesqFormInvV (ι : V →L[ℂ] H) (q : V →L⋆[ℂ] V →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ v : V, c * ‖v‖ ^ 2 ≤ (q v v).re) {F : H} {u : V} (hu : ∀ v : V, q u v = ⟪F, ι v⟫_ℂ) :
    u = sesqFormInvV ι q hc hq F := by
  apply (coerciveEquiv q hc hq).injective
  refine ext_inner_right ℂ fun v ↦ ?_
  change ⟪InnerProductSpace.continuousLinearMapOfBilin q u, v⟫_ℂ =
    ⟪InnerProductSpace.continuousLinearMapOfBilin q (sesqFormInvV ι q hc hq F), v⟫_ℂ
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply,
    InnerProductSpace.continuousLinearMapOfBilin_apply, hu v, apply_sesqFormInvV]

private noncomputable def extendedFormRow (ι : V →L[ℂ] H) {M : Submodule ℂ V}
    (L : M →ₗ[ℂ] H) (g : M) : V →L[ℂ] ℂ :=
  ((innerₛₗ ℂ (ι g.1)).comp (L : M →ₗ[ℂ] H)).extendOfNorm M.subtype

omit [CompleteSpace V] [CompleteSpace H] in
private theorem extendedFormRow_apply_coe (ι : V →L[ℂ] H) {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (g f : M) :
    extendedFormRow ι L g f.1 = ⟪ι g.1, L f⟫_ℂ :=
  LinearMap.extendOfNorm_eq (denseRange_submodule_subtype hM)
    ⟨C₁ * ‖g.1‖, fun x ↦ by
      simpa only [LinearMap.comp_apply, innerₛₗ_apply_apply, Submodule.coe_subtype, mul_right_comm]
        using (satisfiesH2_iff.mp hL).2.2.1 x g⟩ f

omit [CompleteSpace V] [CompleteSpace H] in
private theorem norm_extendedFormRow_le (ι : V →L[ℂ] H) {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (g : M) :
    ‖extendedFormRow ι L g‖ ≤ C₁ * ‖g.1‖ := by
  obtain ⟨hC1, -, hbd, -⟩ := satisfiesH2_iff.mp hL
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    LinearMap.norm_extendOfNorm_apply_le (denseRange_submodule_subtype hM) (C₁ * ‖g.1‖) (fun x ↦ by
      simpa only [LinearMap.comp_apply, innerₛₗ_apply_apply, Submodule.coe_subtype, mul_right_comm]
        using hbd x g) v

private noncomputable def extendedFormPreMap (ι : V →L[ℂ] H) {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) :
    M →ₛₗ[starRingEnd ℂ] (V →L[ℂ] ℂ) where
  toFun := extendedFormRow ι L
  map_add' g₁ g₂ := by
    ext v
    refine (denseRange_submodule_subtype hM).induction ?_
      (isClosed_eq (extendedFormRow ι L (g₁ + g₂)).continuous
        (extendedFormRow ι L g₁ + extendedFormRow ι L g₂).continuous) v
    rintro _ ⟨f, rfl⟩
    simp only [Submodule.coe_subtype, add_apply, extendedFormRow_apply_coe ι hM hL,
      Submodule.coe_add, map_add, inner_add_left]
  map_smul' c g := by
    ext v
    refine (denseRange_submodule_subtype hM).induction ?_
      (isClosed_eq (extendedFormRow ι L (c • g)).continuous
        ((starRingEnd ℂ c • extendedFormRow ι L g).continuous)) v
    rintro _ ⟨f, rfl⟩
    simp only [Submodule.coe_subtype, smul_apply, extendedFormRow_apply_coe ι hM hL,
      Submodule.coe_smul, map_smul, inner_smul_left, smul_eq_mul]

/-- Continuous sesquilinear extension `V →L⋆[ℂ] V →L[ℂ] ℂ` of `(g, f) ↦ ⟪ι g, L f⟫_ℂ` under
hypothesis `(H2)`. -/
noncomputable def extendedForm (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    (L : M →ₗ[ℂ] H) {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  (extendedFormPreMap ι hM hL).extendOfNorm M.subtype

omit [CompleteSpace V] [CompleteSpace H] in
/-- Evaluation of `extendedForm` on elements of the dense domain `M`. -/
@[simp]
theorem extendedForm_apply_coe (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (g f : M) :
    extendedForm ι hM L hL g.1 f.1 = ⟪ι g.1, L f⟫_ℂ := by
  have h1 : extendedForm ι hM L hL g.1 = extendedFormRow ι L g :=
    LinearMap.extendOfNorm_eq (denseRange_submodule_subtype hM)
      ⟨C₁, fun x ↦ norm_extendedFormRow_le ι hM hL x⟩ g
  rw [h1, extendedFormRow_apply_coe ι hM hL]

omit [CompleteSpace V] [CompleteSpace H] in
/-- Boundedness of the extended sesquilinear form: `‖extendedForm g f‖ ≤ C₁ ‖f‖ ‖g‖`. -/
theorem norm_extendedForm_apply_le (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (g f : V) :
    ‖extendedForm ι hM L hL g f‖ ≤ C₁ * ‖f‖ * ‖g‖ := by
  have h1 : ‖extendedForm ι hM L hL g‖ ≤ C₁ * ‖g‖ :=
    LinearMap.norm_extendOfNorm_apply_le (denseRange_submodule_subtype hM) C₁
      (fun x ↦ norm_extendedFormRow_le ι hM hL x) g
  calc ‖extendedForm ι hM L hL g f‖ ≤ ‖extendedForm ι hM L hL g‖ * ‖f‖ :=
        (extendedForm ι hM L hL g).le_opNorm f
    _ ≤ (C₁ * ‖g‖) * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
    _ = C₁ * ‖f‖ * ‖g‖ := by ring

omit [CompleteSpace V] [CompleteSpace H] in
/-- Coercivity of the extended sesquilinear form on `V`: `C₂ ‖f‖² ≤ Re (extendedForm f f)`. -/
theorem coercive_extendedForm (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (f : V) :
    C₂ * ‖f‖ ^ 2 ≤ (extendedForm ι hM L hL f f).re := by
  refine (denseRange_submodule_subtype hM).induction ?_
    (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (Complex.continuous_re.comp ((extendedForm ι hM L hL).continuous.clm_apply continuous_id))) f
  rintro _ ⟨x, rfl⟩
  simpa only [Submodule.coe_subtype, extendedForm_apply_coe] using (satisfiesH2_iff.mp hL).2.2.2 x

/-- Hermitian real part `h(u, v) = ½ (q(u, v) + conj q(v, u))` of the extended form. -/
noncomputable def realForm (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    (L : M →ₗ[ℂ] H) {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  ((2 : ℂ)⁻¹) • (extendedForm ι hM L hL + sesqAdjointAux (extendedForm ι hM L hL))

/-- Hermitian imaginary part `t(u, v) = (2i)⁻¹ (q(u, v) - conj q(v, u))` of the extended form. -/
noncomputable def imagForm (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    (L : M →ₗ[ℂ] H) {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  ((2 * Complex.I : ℂ)⁻¹) • (extendedForm ι hM L hL - sesqAdjointAux (extendedForm ι hM L hL))

omit [CompleteSpace V] [CompleteSpace H] in
/-- Pointwise formula for `realForm`. -/
theorem realForm_apply (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (u v : V) :
    realForm ι hM L hL u v =
      ((2 : ℂ)⁻¹) * (extendedForm ι hM L hL u v + starRingEnd ℂ (extendedForm ι hM L hL v u)) := by
  rfl

omit [CompleteSpace V] [CompleteSpace H] in
/-- Pointwise formula for `imagForm`. -/
theorem imagForm_apply (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (u v : V) :
    imagForm ι hM L hL u v =
      ((2 * Complex.I : ℂ)⁻¹) *
        (extendedForm ι hM L hL u v - starRingEnd ℂ (extendedForm ι hM L hL v u)) := by
  rfl

omit [CompleteSpace V] [CompleteSpace H] in
/-- `realForm` is Hermitian. -/
theorem realForm_herm (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (u v : V) :
    starRingEnd ℂ (realForm ι hM L hL u v) = realForm ι hM L hL v u := by
  rw [realForm_apply, realForm_apply]
  simp only [map_mul, map_add, map_inv₀, map_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [add_comm]

omit [CompleteSpace V] [CompleteSpace H] in
/-- `imagForm` is Hermitian. -/
theorem imagForm_herm (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (u v : V) :
    starRingEnd ℂ (imagForm ι hM L hL u v) = imagForm ι hM L hL v u := by
  rw [imagForm_apply, imagForm_apply]
  simp only [map_mul, map_sub, map_inv₀, map_ofNat, Complex.conj_I, RingHomCompTriple.comp_apply,
    RingHom.id_apply]; ring

omit [CompleteSpace V] [CompleteSpace H] in
/-- Cartesian decomposition `realForm + i • imagForm = extendedForm`. -/
theorem realForm_add_I_smul_imagForm (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (u v : V) :
    realForm ι hM L hL u v + Complex.I * imagForm ι hM L hL u v = extendedForm ι hM L hL u v := by
  rw [realForm_apply, imagForm_apply, ← mul_assoc,
    show Complex.I * (2 * Complex.I : ℂ)⁻¹ = (2 : ℂ)⁻¹ by field_simp [Complex.I_ne_zero],
    ← mul_add]; ring

omit [CompleteSpace V] [CompleteSpace H] in
/-- Coercivity of `realForm`: `C₂ ‖v‖² ≤ Re (realForm v v)`. -/
theorem coercive_realForm (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (v : V) :
    C₂ * ‖v‖ ^ 2 ≤ (realForm ι hM L hL v v).re := by
  have hdiag : (realForm ι hM L hL v v).re = (extendedForm ι hM L hL v v).re := by
    rw [realForm_apply, show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
      Complex.add_re, Complex.conj_re]; ring
  rw [hdiag]; exact coercive_extendedForm ι hM hL v

omit [CompleteSpace V] [CompleteSpace H] in
/-- Boundedness of `realForm`: `‖realForm u v‖ ≤ C₁ ‖u‖ ‖v‖`. -/
theorem norm_realForm_apply_le (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (u v : V) :
    ‖realForm ι hM L hL u v‖ ≤ C₁ * ‖u‖ * ‖v‖ := by
  rw [realForm_apply, norm_mul, norm_inv, Complex.norm_ofNat]
  have h1 := norm_extendedForm_apply_le ι hM hL u v
  have h2 : ‖starRingEnd ℂ (extendedForm ι hM L hL v u)‖ ≤ C₁ * ‖u‖ * ‖v‖ := by
    rw [Complex.norm_conj]; exact norm_extendedForm_apply_le ι hM hL v u
  have hadd := norm_add_le (extendedForm ι hM L hL u v) (starRingEnd ℂ (extendedForm ι hM L hL v u))
  nlinarith

omit [CompleteSpace V] [CompleteSpace H] in
/-- Boundedness of `imagForm`: `‖imagForm u v‖ ≤ C₁ ‖u‖ ‖v‖`. -/
theorem norm_imagForm_apply_le (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (u v : V) :
    ‖imagForm ι hM L hL u v‖ ≤ C₁ * ‖u‖ * ‖v‖ := by
  rw [imagForm_apply, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have h1 := norm_extendedForm_apply_le ι hM hL u v
  have h2 : ‖starRingEnd ℂ (extendedForm ι hM L hL v u)‖ ≤ C₁ * ‖u‖ * ‖v‖ := by
    rw [Complex.norm_conj]; exact norm_extendedForm_apply_le ι hM hL v u
  have hsub := norm_sub_le (extendedForm ι hM L hL u v) (starRingEnd ℂ (extendedForm ι hM L hL v u))
  nlinarith

private noncomputable def realFormInvV (ι : V →L[ℂ] H) {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) (L : M →ₗ[ℂ] H) {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) :
    H →L[ℂ] V :=
  sesqFormInvV ι (realForm ι hM L hL) (satisfiesH2_iff.mp hL).2.1 (coercive_realForm ι hM hL)

omit [CompleteSpace H] in
private theorem apply_realFormInvV (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (F : H) (v : V) :
    realForm ι hM L hL v (realFormInvV ι hM L hL F) = ⟪ι v, F⟫_ℂ := by
  unfold realFormInvV; rw [← realForm_herm ι hM hL, apply_sesqFormInvV, inner_conj_symm]

/-- Canonical bounded inverse `R_H = H⁻¹` of the Hermitian real-part form `realForm`. -/
noncomputable def realFormInv (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    (L : M →ₗ[ℂ] H) {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) : H →L[ℂ] H :=
  ι.comp (realFormInvV ι hM L hL)

omit [CompleteSpace H] in
private theorem inner_realFormInv_eq (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (F G : H) :
    ⟪F, realFormInv ι hM L hL G⟫_ℂ =
      realForm ι hM L hL (realFormInvV ι hM L hL F) (realFormInvV ι hM L hL G) := by
  rw [realFormInv, ContinuousLinearMap.comp_apply, ← inner_conj_symm,
    ← apply_realFormInvV ι hM hL F, realForm_herm]

omit [CompleteSpace H] in
/-- `realFormInv` is positive on `H`. -/
theorem isPositive_realFormInv (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) :
    (realFormInv ι hM L hL).IsPositive := by
  refine ⟨fun F G ↦ ?_, fun F ↦ ?_⟩
  · rw [ContinuousLinearMap.coe_coe, ← inner_conj_symm, inner_realFormInv_eq, realForm_herm,
      ← inner_realFormInv_eq]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← inner_conj_symm,
      Complex.conj_re, inner_realFormInv_eq]
    exact (mul_nonneg (satisfiesH2_iff.mp hL).2.1.le (sq_nonneg _)).trans
      (coercive_realForm ι hM hL _)

omit [CompleteSpace H] in
/-- Under `(H1)` and `(H2)`, `realFormInv` is compact. -/
theorem isCompactOperator_realFormInv {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) : IsCompactOperator (realFormInv ι hM L hL) :=
  (isCompactEmbedding_iff.mp hι).2.2.comp_clm (realFormInvV ι hM L hL)

omit [CompleteSpace H] in
/-- Under `(H1)` and `(H2)`, `realFormInv` is injective. -/
theorem injective_realFormInv {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) : Function.Injective (realFormInv ι hM L hL) := by
  obtain ⟨hι_inj, hι_dense, -⟩ := isCompactEmbedding_iff.mp hι
  intro F₁ F₂ hF
  have hv0 : realFormInvV ι hM L hL (F₁ - F₂) = 0 := by
    apply hι_inj
    rw [map_zero, map_sub, map_sub]
    change realFormInv ι hM L hL F₁ - realFormInv ι hM L hL F₂ = 0
    exact sub_eq_zero.mpr hF
  have hall : ∀ v : V, ⟪ι v, F₁ - F₂⟫_ℂ = 0 := fun v ↦ by
    rw [← apply_realFormInvV ι hM hL (F₁ - F₂) v, hv0, map_zero]
  have h0 : ⟪F₁ - F₂, F₁ - F₂⟫_ℂ = 0 := by
    refine hι_dense.induction (P := fun x ↦ ⟪x, F₁ - F₂⟫_ℂ = 0) ?_
      (isClosed_eq ((continuous_id (X := H)).inner (𝕜 := ℂ) continuous_const) continuous_const)
      (F₁ - F₂)
    rintro _ ⟨v, rfl⟩; exact hall v
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

omit [CompleteSpace H] in
/-- Variational characterization of `realFormInv`: for every `F : H`, `R_H F = ι u` where
`u : V` solves `realForm v u = ⟪ι v, F⟫_ℂ` for all `v : V`. -/
theorem exists_realFormInv_preimage (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (F : H) :
    ∃ u : V, ι u = realFormInv ι hM L hL F ∧
      ∀ v : V, realForm ι hM L hL v u = ⟪ι v, F⟫_ℂ :=
  ⟨realFormInvV ι hM L hL F, rfl, fun v ↦ apply_realFormInvV ι hM hL F v⟩

omit [CompleteSpace V] [CompleteSpace H] in
private theorem coercive_extendedForm_sesqAdjoint (ι : V →L[ℂ] H) {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (v : V) :
    C₂ * ‖v‖ ^ 2 ≤ (sesqAdjointAux (extendedForm ι hM L hL) v v).re := by
  simpa [sesqAdjointAux_apply] using coercive_extendedForm ι hM hL v

private noncomputable def sectorialFormInvV (ι : V →L[ℂ] H) {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) (L : M →ₗ[ℂ] H) {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) :
    H →L[ℂ] V :=
  sesqFormInvV ι (sesqAdjointAux (extendedForm ι hM L hL)) (satisfiesH2_iff.mp hL).2.1
    (coercive_extendedForm_sesqAdjoint ι hM hL)

omit [CompleteSpace H] in
private theorem apply_sectorialFormInvV (ι : V →L[ℂ] H) {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂)
    (F : H) (v : V) :
    extendedForm ι hM L hL v (sectorialFormInvV ι hM L hL F) = ⟪ι v, F⟫_ℂ := by
  unfold sectorialFormInvV
  have h1 := apply_sesqFormInvV ι (sesqAdjointAux (extendedForm ι hM L hL))
    (satisfiesH2_iff.mp hL).2.1 (coercive_extendedForm_sesqAdjoint ι hM hL) F v
  simpa only [sesqAdjointAux_apply, RingHomCompTriple.comp_apply, RingHom.id_apply,
    inner_conj_symm] using congrArg (starRingEnd ℂ) h1

/-- Canonical bounded inverse `R_W = W⁻¹` of the m-sectorial operator associated to `(H1)` and
`(H2)`, constructed via complex Lax–Milgram on `extendedForm`. -/
noncomputable def sectorialFormInv (ι : V →L[ℂ] H) {M : Submodule ℂ V} (hM : Dense (M : Set V))
    (L : M →ₗ[ℂ] H) {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) : H →L[ℂ] H :=
  ι.comp (sectorialFormInvV ι hM L hL)

omit [CompleteSpace H] in
/-- Under `(H1)` and `(H2)`, `sectorialFormInv` is compact. -/
theorem isCompactOperator_sectorialFormInv {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) : IsCompactOperator (sectorialFormInv ι hM L hL) :=
  (isCompactEmbedding_iff.mp hι).2.2.comp_clm (sectorialFormInvV ι hM L hL)

omit [CompleteSpace H] in
/-- Under `(H2)`, `sectorialFormInv` is sectorial with semi-angle `arctan (C₁ / C₂)`. -/
theorem isSectorialCLM_sectorialFormInv (ι : V →L[ℂ] H) {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) :
    IsSectorialCLM (sectorialFormInv ι hM L hL) (Real.arctan (C₁ / C₂)) := by
  obtain ⟨hC1, hC2, -, -⟩ := satisfiesH2_iff.mp hL
  refine isSectorialCLM_iff.mpr
    ⟨Real.arctan_nonneg.mpr (div_nonneg hC1.le hC2.le), Real.arctan_lt_pi_div_two _, ?_⟩
  intro z hz
  obtain ⟨F, -, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
  set x := sectorialFormInvV ι hM L hL F
  have hinner :
      ⟪F, sectorialFormInv ι hM L hL F⟫_ℂ = starRingEnd ℂ (extendedForm ι hM L hL x x) := by
    rw [sectorialFormInv, ContinuousLinearMap.comp_apply, ← inner_conj_symm,
      apply_sectorialFormInvV ι hM hL F x]
  rw [mem_closedSector_iff_tan (Real.arctan_nonneg.mpr (div_nonneg hC1.le hC2.le))
      (Real.arctan_lt_pi_div_two _), hinner, Complex.conj_re, Complex.conj_im, abs_neg,
    Real.tan_arctan]
  have hcoer := coercive_extendedForm ι hM hL x
  refine ⟨(mul_nonneg hC2.le (sq_nonneg _)).trans hcoer, ?_⟩
  calc |(extendedForm ι hM L hL x x).im| ≤ ‖extendedForm ι hM L hL x x‖ := Complex.abs_im_le_norm _
    _ ≤ C₁ * ‖x‖ * ‖x‖ := norm_extendedForm_apply_le ι hM hL x x
    _ = (C₁ / C₂) * (C₂ * ‖x‖ ^ 2) := by field_simp [hC2.ne']
    _ ≤ (C₁ / C₂) * (extendedForm ι hM L hL x x).re :=
        mul_le_mul_of_nonneg_left hcoer (div_nonneg hC1.le hC2.le)

omit [CompleteSpace H] in
/-- Variational characterization of `sectorialFormInv`: for every `F : H`, `R_W F = ι u` where
`u : V` solves `extendedForm v u = ⟪ι v, F⟫_ℂ` for all `v : V`. -/
theorem exists_sectorialFormInv_preimage (ι : V →L[ℂ] H) {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂) (F : H) :
    ∃ u : V, ι u = sectorialFormInv ι hM L hL F ∧
      ∀ v : V, extendedForm ι hM L hL v u = ⟪ι v, F⟫_ℂ :=
  ⟨sectorialFormInvV ι hM L hL F, rfl, fun v ↦ apply_sectorialFormInvV ι hM hL F v⟩

private theorem exists_kato_factor_J {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) :
    ∃ (S : H →L[ℂ] H) (eJ : V ≃L[ℂ] H),
      IsCompactOperator S ∧ S.IsPositive ∧ S * S = realFormInv ι hM L hL ∧
      S ∘L (eJ : V →L[ℂ] H) = ι ∧
      (∀ u v : V, ⟪eJ u, eJ v⟫_ℂ = realForm ι hM L hL u v) ∧
      (∀ u : V, Real.sqrt C₂ * ‖u‖ ≤ ‖eJ u‖) := by
  obtain ⟨hC1, hC2, -, -⟩ := satisfiesH2_iff.mp hL
  obtain ⟨hι_inj, -, -⟩ := isCompactEmbedding_iff.mp hι
  obtain ⟨S, hS_comp, hS_pos, hS_sq⟩ := exists_compact_isPositive_sq_eq
    (isCompactOperator_realFormInv hι hM hL) (isPositive_realFormInv ι hM hL)
  let RHV : H →L[ℂ] V := realFormInvV ι hM L hL
  have hRHV_dense : DenseRange RHV := denseRange_of_range_orthogonal_eq_bot <| by
    rw [Submodule.eq_bot_iff]; intro y hy
    let eH := coerciveEquiv (realForm ι hM L hL) hC2 (coercive_realForm ι hM hL)
    let w : V := eH.symm y
    have hall : ∀ F : H, ⟪ι w, F⟫_ℂ = 0 := fun F ↦ by
      rw [← apply_realFormInvV ι hM hL F w,
        ← InnerProductSpace.continuousLinearMapOfBilin_apply (realForm ι hM L hL) w (RHV F)]
      change ⟪eH w, RHV F⟫_ℂ = 0
      rw [eH.apply_symm_apply, ← inner_conj_symm,
        (Submodule.mem_orthogonal _ _).mp hy (RHV F) ⟨F, rfl⟩, map_zero]
    have hw0 : w = 0 := hι_inj ((inner_self_eq_zero.mp (hall (ι w))).trans (map_zero ι).symm)
    simpa [w] using congrArg eH hw0
  have hS_norm_RHV : ∀ F : H, ‖S F‖ ≤ Real.sqrt C₁ * ‖RHV F‖ := fun F ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by
      rw [mul_pow, Real.sq_sqrt hC1.le, ← re_inner_sq_of_isSelfAdjoint hS_pos.isSelfAdjoint, hS_sq,
        inner_realFormInv_eq]
      exact (Complex.re_le_norm _).trans <| by
        simpa [sq, mul_assoc] using norm_realForm_apply_le ι hM hL (RHV F) (RHV F)
  let J : V →L[ℂ] H := S.factorThru RHV
  have hJ_RHV : ∀ F : H, J (RHV F) = S F := fun F ↦
    ContinuousLinearMap.factorThru_apply_apply ⟨Real.sqrt C₁, hS_norm_RHV⟩ F
  have hJ_inner : ∀ u v : V, ⟪J u, J v⟫_ℂ = realForm ι hM L hL u v := by
    have hrange : ∀ F₁ F₂ : H, ⟪J (RHV F₁), J (RHV F₂)⟫_ℂ = realForm ι hM L hL (RHV F₁) (RHV F₂) :=
      fun F₁ F₂ ↦ by
        rw [hJ_RHV, hJ_RHV, ← ContinuousLinearMap.adjoint_inner_right,
          hS_pos.isSelfAdjoint.adjoint_eq, ← mul_apply_eq_comp, hS_sq, inner_realFormInv_eq]
    intro u v
    refine hRHV_dense.induction ?_ (isClosed_eq (J.continuous.inner (𝕜 := ℂ) continuous_const)
      ((realForm ι hM L hL).continuous.clm_apply continuous_const)) u
    rintro _ ⟨F₁, rfl⟩
    refine hRHV_dense.induction ?_ (isClosed_eq (continuous_const.inner (𝕜 := ℂ) J.continuous)
      (realForm ι hM L hL (RHV F₁)).continuous) v
    rintro _ ⟨F₂, rfl⟩; exact hrange F₁ F₂
  have hSJ : S ∘L J = ι := by
    ext v
    refine hRHV_dense.induction ?_ (isClosed_eq (S.comp J).continuous ι.continuous) v
    rintro _ ⟨F, rfl⟩
    rw [ContinuousLinearMap.comp_apply, hJ_RHV, ← mul_apply_eq_comp, hS_sq, realFormInv,
      ContinuousLinearMap.comp_apply]
  have hJ_coer : ∀ u : V, Real.sqrt C₂ * ‖u‖ ≤ ‖J u‖ := fun u ↦
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp <| by
      rw [mul_pow, Real.sq_sqrt hC2.le, ← re_inner_self_eq_norm_sq (J u), hJ_inner]
      exact coercive_realForm ι hM hL u
  have hJ_inj : Function.Injective J := fun u₁ u₂ hJu ↦ by
    have h0 := hJ_coer (u₁ - u₂); rw [map_sub, hJu, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h0 (Real.sqrt_pos.mpr hC2)) (norm_nonneg _)))
  have hS_dense : DenseRange S := denseRange_of_range_orthogonal_eq_bot <| by
    rw [ContinuousLinearMap.orthogonal_range, hS_pos.isSelfAdjoint.adjoint_eq, LinearMap.ker_eq_bot]
    exact fun x₁ x₂ hSx ↦ injective_realFormInv hι hM hL <| by
      rw [← hS_sq, mul_apply_eq_comp, mul_apply_eq_comp]
      have hSx' : S x₁ = S x₂ := hSx
      rw [hSx']
  have hJ_closed : IsClosed (Set.range J) :=
    (J.isUniformEmbedding_of_bound (K := ⟨(Real.sqrt C₂)⁻¹, by positivity⟩) fun u ↦
      (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hC2)).mpr (hJ_coer u)).isComplete_range.isClosed
  have hJ_surj : Function.Surjective J := fun y ↦ by
    have hy : y ∈ closure (Set.range J) :=
      closure_mono (by rintro _ ⟨F, rfl⟩; exact ⟨RHV F, hJ_RHV F⟩) (hS_dense y)
    rwa [hJ_closed.closure_eq] at hy
  let eJ : V ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective J
    (LinearMap.ker_eq_bot.mpr hJ_inj) (LinearMap.range_eq_top.mpr hJ_surj)
  exact ⟨S, eJ, hS_comp, hS_pos, hS_sq, hSJ, hJ_inner, hJ_coer⟩

/-- Two-sided singular-value equivalence between `R_H` and the compact embedding `ι`:
`C₁⁻¹ s_n(ι)² ≤ s_n(R_H) ≤ C₂⁻¹ s_n(ι)²`. -/
theorem singularValue_realFormInv_equiv {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) (n : ℕ) :
    C₁⁻¹ * (ι.singularValue n : ℝ) ^ 2 ≤ ((realFormInv ι hM L hL).singularValue n : ℝ) ∧
      ((realFormInv ι hM L hL).singularValue n : ℝ) ≤ C₂⁻¹ * (ι.singularValue n : ℝ) ^ 2 := by
  obtain ⟨hC1, hC2, -, -⟩ := satisfiesH2_iff.mp hL
  obtain ⟨S, eJ, -, hS_pos, hS_sq, hSJ, hJ_inner, hJ_coer⟩ := exists_kato_factor_J hι hM hL
  let J : V →L[ℂ] H := (eJ : V →L[ℂ] H)
  let Jinv : H →L[ℂ] V := (eJ.symm : H →L[ℂ] V)
  have hJ_norm : ‖J‖ ≤ Real.sqrt C₁ :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by
        change ‖eJ u‖ ^ 2 ≤ (Real.sqrt C₁ * ‖u‖) ^ 2
        rw [mul_pow, Real.sq_sqrt hC1.le, ← re_inner_self_eq_norm_sq (eJ u), hJ_inner]
        exact (Complex.re_le_norm _).trans <| by
          simpa [sq, mul_assoc] using norm_realForm_apply_le ι hM hL u u
  have hJinv_norm : ‖Jinv‖ ≤ (Real.sqrt C₂)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      have h1 := hJ_coer (eJ.symm x)
      rw [eJ.apply_symm_apply x] at h1
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hC2)).mpr h1
  have hι_le : (ι.singularValue n : ℝ) ≤ Real.sqrt C₁ * (S.singularValue n : ℝ) := by
    have h1 : (ι.singularValue n : ℝ) ≤ (S.singularValue n : ℝ) * ‖J‖ := by
      rw [← hSJ]
      simpa [coe_nnNorm] using
        NNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_comp_le_right S J n)
    exact h1.trans
      ((mul_le_mul_of_nonneg_left hJ_norm (NNReal.coe_nonneg _)).trans_eq (mul_comm _ _))
  have hS_le : (S.singularValue n : ℝ) ≤ (Real.sqrt C₂)⁻¹ * (ι.singularValue n : ℝ) := by
    have hS_eq : ι ∘L Jinv = S := by
      ext x; rw [ContinuousLinearMap.comp_apply, ← hSJ, ContinuousLinearMap.comp_apply]
      exact congrArg S (eJ.apply_symm_apply x)
    have h1 : (S.singularValue n : ℝ) ≤ (ι.singularValue n : ℝ) * ‖Jinv‖ := by
      rw [← hS_eq]
      simpa [coe_nnNorm] using
        NNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_comp_le_right ι Jinv n)
    exact h1.trans
      ((mul_le_mul_of_nonneg_left hJinv_norm (NNReal.coe_nonneg _)).trans_eq (mul_comm _ _))
  have hRH_sv : ((realFormInv ι hM L hL).singularValue n : ℝ) = (S.singularValue n : ℝ) ^ 2 := by
    have hgram : S.adjoint ∘L S = realFormInv ι hM L hL := by
      rw [hS_pos.isSelfAdjoint.adjoint_eq]; exact hS_sq
    rw [← hgram, singularValue_adjoint_comp_self_eq]; norm_cast
  rw [hRH_sv]
  constructor
  · have hsq := pow_le_pow_left₀ (NNReal.coe_nonneg _) hι_le 2
    rw [mul_pow, Real.sq_sqrt hC1.le] at hsq
    exact (inv_mul_le_iff₀ hC1).mpr hsq
  · have hsq := pow_le_pow_left₀ (NNReal.coe_nonneg _) hS_le 2
    rw [mul_pow, inv_pow, Real.sq_sqrt hC2.le] at hsq
    exact hsq

/-- **Kato Second Representation Theorem for `R_W`**: under `(H1)` and `(H2)`, there exist a
compact positive square root `S` of `R_H` and a bounded self-adjoint operator `G` with
`‖G‖ ≤ C₁ / C₂` such that `1 + i G` is invertible and `R_W = S (1 + i G)⁻¹ S`. -/
theorem exists_kato_representation_sectorialFormInv {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) :
    ∃ (S G : H →L[ℂ] H), IsCompactOperator S ∧ S.IsPositive ∧
      S * S = realFormInv ι hM L hL ∧ IsSelfAdjoint G ∧ ‖G‖ ≤ C₁ / C₂ ∧
      IsUnit (1 + Complex.I • G) ∧
      sectorialFormInv ι hM L hL = S * Ring.inverse (1 + Complex.I • G) * S := by
  obtain ⟨hC1, hC2, -, -⟩ := satisfiesH2_iff.mp hL
  obtain ⟨S, eJ, hS_comp, hS_pos, hS_sq, hSJ, hJ_inner, hJ_coer⟩ :=
    exists_kato_factor_J hι hM hL
  let bIm : H →L⋆[ℂ] H →L[ℂ] ℂ :=
    (imagForm ι hM L hL).bilinearComp (eJ.symm : H →L[ℂ] V) (eJ.symm : H →L[ℂ] V)
  let G : H →L[ℂ] H := InnerProductSpace.continuousLinearMapOfBilin bIm
  have hG_apply : ∀ x y : H, ⟪G x, y⟫_ℂ = imagForm ι hM L hL (eJ.symm x) (eJ.symm y) :=
    fun x y ↦ InnerProductSpace.continuousLinearMapOfBilin_apply bIm x y
  have hG_sa : IsSelfAdjoint G := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; simp only [ContinuousLinearMap.coe_coe]
    rw [hG_apply, ← inner_conj_symm, hG_apply, imagForm_herm]
  have hG_norm : ‖G‖ ≤ C₁ / C₂ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC1.le hC2.le) fun x ↦ ?_
    by_cases hx : G x = 0
    · rw [hx, norm_zero]; positivity
    · have heJ_symm : ∀ z : H, ‖eJ.symm z‖ ≤ (Real.sqrt C₂)⁻¹ * ‖z‖ := fun z ↦ by
        have h1 := hJ_coer (eJ.symm z)
        have h2 : eJ (eJ.symm z) = z := eJ.apply_symm_apply z
        rw [h2] at h1; exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hC2)).mpr h1
      have hpos : 0 < ‖G x‖ := norm_pos_iff.mpr hx
      have h1 : ‖G x‖ ^ 2 ≤ (C₁ / C₂) * ‖x‖ * ‖G x‖ := calc
        ‖G x‖ ^ 2 = ‖⟪G x, G x⟫_ℂ‖ := (norm_inner_self_eq_norm_sq (G x)).symm
        _ = ‖imagForm ι hM L hL (eJ.symm x) (eJ.symm (G x))‖ := by rw [hG_apply]
        _ ≤ C₁ * ‖eJ.symm x‖ * ‖eJ.symm (G x)‖ := norm_imagForm_apply_le ι hM hL _ _
        _ ≤ C₁ * ((Real.sqrt C₂)⁻¹ * ‖x‖) * ((Real.sqrt C₂)⁻¹ * ‖G x‖) := by
            have hC1_nn := hC1.le; gcongr; exacts [heJ_symm x, heJ_symm (G x)]
        _ = C₁ * (((Real.sqrt C₂) ^ 2)⁻¹) * ‖x‖ * ‖G x‖ := by ring
        _ = (C₁ / C₂) * ‖x‖ * ‖G x‖ := by rw [Real.sq_sqrt hC2.le, div_eq_mul_inv]
      nlinarith
  have hU_unit : IsUnit ((1 : H →L[ℂ] H) + Complex.I • G) := by
    refine ContinuousLinearMap.isUnit_of_coercive _ one_pos fun x ↦ ?_
    rw [add_apply, one_apply_eq_self, smul_apply, inner_add_left, inner_smul_left, Complex.conj_I,
      map_add, one_mul, RCLike.re_to_complex, RCLike.re_to_complex, re_inner_self_eq_norm_sq]
    have him : (⟪G x, x⟫_ℂ).im = 0 := by
      rw [← inner_conj_symm, Complex.conj_im, im_inner_self_of_isSelfAdjoint hG_sa x, neg_zero]
    simp [Complex.mul_re, him]
  have hRW_eq : sectorialFormInv ι hM L hL = S * Ring.inverse (1 + Complex.I • G) * S := by
    ext F
    let z : H := Ring.inverse (1 + Complex.I • G) (S F)
    let u : V := eJ.symm z
    have hUz : ((1 : H →L[ℂ] H) + Complex.I • G) z = S F := by
      change (((1 : H →L[ℂ] H) + Complex.I • G) * Ring.inverse (1 + Complex.I • G)) (S F) = S F
      rw [Ring.mul_inverse_cancel _ hU_unit, one_apply_eq_self]
    have hu_eq : u = sectorialFormInvV ι hM L hL F := by
      refine eq_sesqFormInvV ι (sesqAdjointAux (extendedForm ι hM L hL)) hC2
        (coercive_extendedForm_sesqAdjoint ι hM hL) fun v ↦ ?_
      have hq : extendedForm ι hM L hL v u = ⟪ι v, F⟫_ℂ := by
        rw [← realForm_add_I_smul_imagForm ι hM hL v u, ← hJ_inner v u]
        have hJu : eJ u = z := eJ.apply_symm_apply z
        have hv' : eJ.symm (eJ v) = v := eJ.symm_apply_apply v
        have hIm_vu : imagForm ι hM L hL v u = ⟪eJ v, G z⟫_ℂ := by
          conv_lhs => rw [← hv']
          rw [← hG_apply (eJ v) z, ← hG_sa.adjoint_eq, ContinuousLinearMap.adjoint_inner_left,
            hG_sa.adjoint_eq]
        rw [hJu, hIm_vu, ← inner_smul_right, ← inner_add_right]
        have hsum : z + Complex.I • G z = S F := hUz
        rw [hsum]
        calc ⟪eJ v, S F⟫_ℂ
            = ⟪eJ v, S.adjoint F⟫_ℂ := by rw [hS_pos.isSelfAdjoint.adjoint_eq]
          _ = ⟪S (eJ v), F⟫_ℂ := ContinuousLinearMap.adjoint_inner_right S (eJ v) F
          _ = ⟪ι v, F⟫_ℂ := by rw [← hSJ, ContinuousLinearMap.comp_apply]; rfl
      simpa only [sesqAdjointAux_apply, inner_conj_symm] using congrArg (starRingEnd ℂ) hq
    rw [sectorialFormInv, ContinuousLinearMap.comp_apply, ← hu_eq, mul_apply_eq_comp,
      mul_apply_eq_comp]
    change ι u = S z; rw [← hSJ, ContinuousLinearMap.comp_apply]; congr 1
    exact eJ.apply_symm_apply z
  exact ⟨S, G, hS_comp, hS_pos, hS_sq, hG_sa, hG_norm, hU_unit, hRW_eq⟩

private theorem isUnit_one_add_mul_self_of_isSelfAdjoint {G : H →L[ℂ] H} (hG : IsSelfAdjoint G) :
    IsUnit ((1 : H →L[ℂ] H) + G * G) := by
  refine ContinuousLinearMap.isUnit_of_coercive _ one_pos fun x ↦ ?_
  rw [add_apply, one_apply_eq_self, inner_add_left, map_add, one_mul, RCLike.re_to_complex,
    RCLike.re_to_complex, re_inner_self_eq_norm_sq, ← inner_conj_symm, Complex.conj_re,
    re_inner_sq_of_isSelfAdjoint hG x]
  linarith [sq_nonneg ‖G x‖]

/-- Explicit representation of the Hermitian real part of `R_W`:
`Re(R_W) = S (1 + G²)⁻¹ S`. -/
theorem realPart_sectorialFormInv_eq {ι : V →L[ℂ] H} {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂)
    {S G : H →L[ℂ] H} (hS_pos : S.IsPositive) (hG_sa : IsSelfAdjoint G)
    (hU : IsUnit (1 + Complex.I • G))
    (hRW : sectorialFormInv ι hM L hL = S * Ring.inverse (1 + Complex.I • G) * S) :
    (ℜ (sectorialFormInv ι hM L hL) : H →L[ℂ] H) = S * Ring.inverse (1 + G * G) * S := by
  let U : H →L[ℂ] H := 1 + Complex.I • G
  let Uinv : H →L[ℂ] H := Ring.inverse U
  have hU_adj : U.adjoint = 1 - Complex.I • G := by
    simp only [U, map_add, ContinuousLinearMap.adjoint_one, map_smulₛₗ, Complex.conj_I,
      hG_sa.adjoint_eq, neg_smul, sub_eq_add_neg]
  have hUU : U * U.adjoint = 1 + G * G := by
    rw [hU_adj]
    simp only [U, add_mul, mul_sub, one_mul, mul_one, smul_add,
      smul_mul_assoc, mul_smul_comm]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]; module
  have hU_adjU : U.adjoint * U = 1 + G * G := by
    rw [hU_adj]
    simp only [U, sub_mul, mul_add, one_mul, mul_one, smul_sub,
      smul_mul_assoc, mul_smul_comm]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]; module
  have hUinv_adj_mul : Uinv.adjoint * U.adjoint = 1 := by
    have h1 := congrArg ContinuousLinearMap.adjoint (Ring.mul_inverse_cancel U hU)
    rw [ContinuousLinearMap.adjoint_one] at h1
    simpa only [← ContinuousLinearMap.star_eq_adjoint, star_mul] using h1
  have hmid : ((2 : ℂ)⁻¹) • (Uinv + Uinv.adjoint) = Ring.inverse (1 + G * G) := by
    have hmul : (((2 : ℂ)⁻¹) • (Uinv + Uinv.adjoint)) * (1 + G * G) = 1 := by
      rw [smul_mul_assoc, add_mul,
        show Uinv * (1 + G * G) = U.adjoint by
          rw [← hUU, ← mul_assoc, Ring.inverse_mul_cancel U hU, one_mul],
        show Uinv.adjoint * (1 + G * G) = U by rw [← hU_adjU, ← mul_assoc, hUinv_adj_mul, one_mul],
        hU_adj]
      ext x; simp only [U, smul_apply, add_apply, sub_apply, one_apply_eq_self]
      rw [sub_add_add_cancel, ← two_smul ℂ x, smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    have h3 := congrArg (· * Ring.inverse (1 + G * G)) hmul
    rwa [mul_assoc, Ring.mul_inverse_cancel _ (isUnit_one_add_mul_self_of_isSelfAdjoint hG_sa),
      mul_one, one_mul] at h3
  have hRW_adj : (sectorialFormInv ι hM L hL).adjoint = S * Uinv.adjoint * S := by
    rw [hRW]; change (S * Uinv * S).adjoint = _
    simp only [← ContinuousLinearMap.star_eq_adjoint, star_mul, hS_pos.isSelfAdjoint.star_eq,
      mul_assoc]
  rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, hRW_adj, hRW]
  ext x
  change ((2 : ℝ)⁻¹ : ℝ) • ((S * Uinv * S + S * Uinv.adjoint * S) x) =
    (S * Ring.inverse (1 + G * G) * S) x
  rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hmid_x := congrArg (fun T : H →L[ℂ] H ↦ T (S x)) hmid
  simp only [smul_apply, add_apply, mul_apply_eq_comp] at hmid_x ⊢
  rw [← map_add, ← map_smul, hmid_x]

/-- Two-sided singular-value equivalence between `ℜ(R_W)` and `R_H`:
`(1 + ‖G‖²)⁻¹ s_n(R_H) ≤ s_n(ℜ(R_W)) ≤ s_n(R_H)`. -/
theorem singularValue_realPart_sectorialFormInv_equiv {ι : V →L[ℂ] H} {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂)
    {S G : H →L[ℂ] H} (hS_pos : S.IsPositive) (hS_sq : S * S = realFormInv ι hM L hL)
    (hG_sa : IsSelfAdjoint G) (hU : IsUnit (1 + Complex.I • G))
    (hRW : sectorialFormInv ι hM L hL = S * Ring.inverse (1 + Complex.I • G) * S) (n : ℕ) :
    (1 + ‖G‖ ^ 2)⁻¹ * ((realFormInv ι hM L hL).singularValue n : ℝ) ≤
        ((ℜ (sectorialFormInv ι hM L hL) : H →L[ℂ] H).singularValue n : ℝ) ∧
      ((ℜ (sectorialFormInv ι hM L hL) : H →L[ℂ] H).singularValue n : ℝ) ≤
        ((realFormInv ι hM L hL).singularValue n : ℝ) := by
  let T : H →L[ℂ] H := 1 + G * G; let Tinv : H →L[ℂ] H := Ring.inverse T
  have hT_unit := isUnit_one_add_mul_self_of_isSelfAdjoint hG_sa
  have hT_pos : T.IsPositive := by
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_, fun x ↦ ?_⟩
    · simp only [T, IsSelfAdjoint, star_add, star_one, star_mul, hG_sa.star_eq]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, add_apply,
        one_apply_eq_self, inner_add_left, Complex.add_re, re_inner_self_eq_norm_sq,
        ← inner_conj_symm, Complex.conj_re, re_inner_sq_of_isSelfAdjoint hG_sa x]; positivity
  have hRe_eq := realPart_sectorialFormInv_eq hM hL hS_pos hG_sa hU hRW
  have hRe_pos := isPositive_realPart_of_isSectorialCLM (isSectorialCLM_sectorialFormInv ι hM hL)
  have hTinv_quad : ∀ x : H,
      (1 + ‖G‖ ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ (⟪x, Tinv x⟫_ℂ).re ∧ (⟪x, Tinv x⟫_ℂ).re ≤ ‖x‖ ^ 2 := fun x ↦ by
    let y : H := Tinv x
    have hTy : T y = x := by
      change (T * Tinv) x = x; rw [Ring.mul_inverse_cancel T hT_unit, one_apply_eq_self]
    have hinner : (⟪x, y⟫_ℂ).re = ‖y‖ ^ 2 + ‖G y‖ ^ 2 := by
      rw [← hTy, add_apply, one_apply_eq_self, inner_add_left, Complex.add_re,
        re_inner_self_eq_norm_sq, ← inner_conj_symm, Complex.conj_re,
        re_inner_sq_of_isSelfAdjoint hG_sa y]
    constructor
    · let R := CFC.sqrt T; have hR_pos := isPositive_sqrt T; have hR_sq := sqrt_mul_sqrt_eq hT_pos
      have hR_norm : ∀ z : H, ‖R z‖ ^ 2 ≤ (1 + ‖G‖ ^ 2) * ‖z‖ ^ 2 := fun z ↦ by
        rw [← re_inner_sq_of_isSelfAdjoint hR_pos.isSelfAdjoint, hR_sq, add_apply,
          one_apply_eq_self, inner_add_right, Complex.add_re, re_inner_self_eq_norm_sq,
          re_inner_sq_of_isSelfAdjoint hG_sa z]
        have h1 := G.le_opNorm z; nlinarith [norm_nonneg (G z), norm_nonneg G, norm_nonneg z]
      have hx_le : ‖x‖ ^ 2 ≤ (1 + ‖G‖ ^ 2) * (‖y‖ ^ 2 + ‖G y‖ ^ 2) := by
        have hRy_sq : ‖R y‖ ^ 2 = ‖y‖ ^ 2 + ‖G y‖ ^ 2 := by
          rw [← re_inner_sq_of_isSelfAdjoint hR_pos.isSelfAdjoint, hR_sq, hTy, ← Complex.conj_re,
            inner_conj_symm, hinner]
        rw [← hTy, ← hR_sq, mul_apply_eq_comp, ← hRy_sq]; exact hR_norm (R y)
      rw [hinner]; exact (inv_mul_le_iff₀ (by positivity)).mpr hx_le
    · have hcs : (‖y‖ ^ 2 + ‖G y‖ ^ 2) ^ 2 ≤ ‖x‖ ^ 2 * (‖y‖ ^ 2 + ‖G y‖ ^ 2) := calc
        (‖y‖ ^ 2 + ‖G y‖ ^ 2) ^ 2 = |(⟪x, y⟫_ℂ).re| ^ 2 := by rw [← hinner, sq_abs]
        _ ≤ (‖x‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
            ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y)) 2
        _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2
        _ ≤ ‖x‖ ^ 2 * (‖y‖ ^ 2 + ‖G y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖G y‖]) (sq_nonneg _)
      rw [hinner]
      by_cases hy0 : ‖y‖ ^ 2 + ‖G y‖ ^ 2 = 0
      · rw [hy0]; positivity
      · have hpos : 0 < ‖y‖ ^ 2 + ‖G y‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hy0)
        nlinarith
  have hquad_comp : ∀ z : H,
      (⟪z, (ℜ (sectorialFormInv ι hM L hL) : H →L[ℂ] H) z⟫_ℂ).re = (⟪S z, Tinv (S z)⟫_ℂ).re :=
    fun z ↦ by
      rw [hRe_eq, mul_apply_eq_comp, mul_apply_eq_comp, ← hS_pos.isSelfAdjoint.adjoint_eq,
        ContinuousLinearMap.adjoint_inner_right, hS_pos.isSelfAdjoint.adjoint_eq]
  have hRH_pos := isPositive_realFormInv ι hM hL
  constructor
  · let c : ℝ := (1 + ‖G‖ ^ 2)⁻¹; have hc_pos : 0 < c := by positivity
    let cRH : H →L[ℂ] H := (c : ℂ) • realFormInv ι hM L hL
    have hcRH_pos : cRH.IsPositive := by
      refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_, fun z ↦ ?_⟩
      · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ, Complex.conj_ofReal,
          hRH_pos.isSelfAdjoint.adjoint_eq]
      · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, smul_apply,
          inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
        exact mul_nonneg hc_pos.le (hRH_pos.re_inner_nonneg_left z)
    have hle := singularValue_le_of_isPositive_le hcRH_pos hRe_pos (fun z ↦ by
      rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul, ← hS_sq,
        re_inner_sq_of_isSelfAdjoint hS_pos.isSelfAdjoint, hquad_comp]
      exact (hTinv_quad (S z)).1) n
    have hsv_c : (cRH.singularValue n : ℝ) = c * ((realFormInv ι hM L hL).singularValue n : ℝ) := by
      change (((((c : ℂ) • realFormInv ι hM L hL).singularValue n) : ℝ)) = _
      rw [ContinuousLinearMap.singularValue_smul, NNReal.coe_mul, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
    rw [← hsv_c]; exact_mod_cast hle
  · exact_mod_cast singularValue_le_of_isPositive_le hRe_pos hRH_pos (fun z ↦ by
      rw [hquad_comp, ← hS_sq, re_inner_sq_of_isSelfAdjoint hS_pos.isSelfAdjoint]
      exact (hTinv_quad (S z)).2) n

/-- Lower singular-value estimate for `R_W` in terms of `R_H`:
`(1 + ‖G‖²)⁻¹ s_{2n}(R_H) ≤ s_n(R_W)`. -/
theorem singularValue_sectorialFormInv_lower {ι : V →L[ℂ] H} {M : Submodule ℂ V}
    (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} (hL : SatisfiesH2 ι L C₁ C₂)
    {S G : H →L[ℂ] H} (hS_pos : S.IsPositive) (hS_sq : S * S = realFormInv ι hM L hL)
    (hG_sa : IsSelfAdjoint G) (hU : IsUnit (1 + Complex.I • G))
    (hRW : sectorialFormInv ι hM L hL = S * Ring.inverse (1 + Complex.I • G) * S) (n : ℕ) :
    (1 + ‖G‖ ^ 2)⁻¹ * ((realFormInv ι hM L hL).singularValue (2 * n) : ℝ) ≤
      ((sectorialFormInv ι hM L hL).singularValue n : ℝ) := by
  refine (singularValue_realPart_sectorialFormInv_equiv hM hL hS_pos hS_sq hG_sa hU
    hRW (2 * n)).1.trans ?_
  have hr : ((2 : ℝ)⁻¹ : ℝ) •
        (sectorialFormInv ι hM L hL + (sectorialFormInv ι hM L hL).adjoint) =
      ((2 : ℂ)⁻¹) • (sectorialFormInv ι hM L hL + (sectorialFormInv ι hM L hL).adjoint) :=
    ContinuousLinearMap.ext fun x ↦ by
      change ((2 : ℝ)⁻¹ : ℝ) •
          ((sectorialFormInv ι hM L hL + (sectorialFormInv ι hM L hL).adjoint) x) =
        ((2 : ℂ)⁻¹) • ((sectorialFormInv ι hM L hL + (sectorialFormInv ι hM L hL).adjoint) x)
      rw [← Complex.coe_smul]; norm_num
  rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, hr,
    ContinuousLinearMap.singularValue_smul, NNReal.coe_mul, coe_nnNorm, norm_inv,
    Complex.norm_ofNat, two_mul]
  have hadd := ContinuousLinearMap.singularValue_add_index_le
    (sectorialFormInv ι hM L hL) (sectorialFormInv ι hM L hL).adjoint n n
  rw [ContinuousLinearMap.singularValue_adjoint] at hadd
  have hadd' : (((sectorialFormInv ι hM L hL +
      (sectorialFormInv ι hM L hL).adjoint).singularValue (n + n)) : ℝ) ≤
      ((sectorialFormInv ι hM L hL).singularValue n : ℝ) +
        ((sectorialFormInv ι hM L hL).singularValue n : ℝ) := by exact_mod_cast hadd
  linarith

/-- Upper singular-value estimate for `R_W` in terms of `R_H`: `s_{2n}(R_W) ≤ s_n(R_H)`. -/
theorem singularValue_sectorialFormInv_upper {ι : V →L[ℂ] H} (hι : IsCompactEmbedding ι)
    {M : Submodule ℂ V} (hM : Dense (M : Set V)) {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ}
    (hL : SatisfiesH2 ι L C₁ C₂) (n : ℕ) :
    ((sectorialFormInv ι hM L hL).singularValue (2 * n) : ℝ) ≤
      ((realFormInv ι hM L hL).singularValue n : ℝ) := by
  obtain ⟨S, G, -, hS_pos, hS_sq, hG_sa, -, hU, hRW⟩ :=
    exists_kato_representation_sectorialFormInv hι hM hL
  have hUinv_norm : ‖Ring.inverse ((1 : H →L[ℂ] H) + Complex.I • G)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; set y := Ring.inverse ((1 : H →L[ℂ] H) + Complex.I • G) x
    have hUy : ((1 : H →L[ℂ] H) + Complex.I • G) y = x := by
      change (((1 : H →L[ℂ] H) + Complex.I • G) * Ring.inverse (1 + Complex.I • G)) x = x
      rw [Ring.mul_inverse_cancel _ hU, one_apply_eq_self]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    have hnx : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖G y‖ ^ 2 := by
      rw [← hUy, add_apply, one_apply_eq_self, smul_apply, norm_add_sq (𝕜 := ℂ), norm_smul,
        Complex.norm_I, one_mul, inner_smul_right, RCLike.re_to_complex, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, im_inner_self_of_isSelfAdjoint hG_sa y,
        sub_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖G y‖]
  have hRW_comp : sectorialFormInv ι hM L hL =
      S ∘L (Ring.inverse ((1 : H →L[ℂ] H) + Complex.I • G) ∘L S) := by rw [hRW]; rfl
  rw [hRW_comp]
  exact (singularValue_sandwiched_le hS_pos hS_sq n).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hUinv_norm (NNReal.coe_nonneg _)

end FormExtensionAndKato

end

end Papers.arxiv_2303_11627
