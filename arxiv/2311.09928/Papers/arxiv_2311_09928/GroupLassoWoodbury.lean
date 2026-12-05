module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.GroupLassoSparsistency
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# KKT Smoothness and Woodbury / Range-Gram Inverse for Group-Lasso

Strict Fréchet differentiability of the restricted group-Lasso KKT map `F((λ, w), z)` and an
algebraic square-root-scaled Woodbury / range-Gram representation of `(∂_z F)⁻¹ Γ_I^*` and
`-(∂_z F)⁻¹ sign(z)` that extends continuously down to `λ = 0` without assuming injectivity of
`Γ_I`.

## Main declarations

- `kktMap`, `groupSignDeriv`, `kktFDeriv`: restricted group-Lasso KKT map and its Fréchet
  derivative, with `hasStrictFDerivAt_groupSignOn` and `hasStrictFDerivAt_kktMap`.
- `linearizedGroupOp_isInvertible`: invertibility of `∂_z F` for `λ > 0` under `(N)`.
- `sqrtBlockScale`, `invSqrtBlockScale`: blockwise `D_z^{1/2}` and `D_z^{-1/2}` scalings.
- `dwOp`, `dlamVec`, `kktSolFDeriv`: range-Gram Woodbury formulas for `∂_w g`, `∂_λ g`, and
  `Dg`, continuous at every `(z, λ)` with nonvanishing blocks, `(N)`, and `λ ≥ 0`.
- `linearizedGroupOp_comp_dwOp`, `linearizedGroupOp_dlamVec`,
  `kktSolFDeriv_eq_neg_inverse_comp_inl`: exact algebraic Woodbury identities.
- `continuousAt_dwOp`, `continuousAt_dlamVec`, `norm_kktSolFDeriv_sub_le`,
  `continuousAt_kktSolFDeriv`: joint continuity at every `(z, λ)` with `λ ≥ 0`.

## Source correspondence

- `arXiv:2311.09928`, Section 3 (`sections/sparsitency-group-lasso.tex`): KKT map `F` in the
  proof of Theorem 1 (`thm:group_IFT`, lines 155–174) and the algebraic Woodbury / limit
  analysis of the unnumbered derivative-limit lemma (lines 183–243), using the corrected
  square-root scaling `S_z = D_z^{1/2}` and projection factors `P_z`.
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

variable {ι : Type*} {n : ι → ℕ}

/-! ### Blockwise Embeddings and Sign Derivative -/

section SignDeriv

private lemma continuousAt_sum_finset {α β M : Type*} [TopologicalSpace β] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {x₀ : β} (s : Finset α) (f : α → β → M)
    (hf : ∀ a ∈ s, ContinuousAt (f a) x₀) : ContinuousAt (fun x ↦ ∑ a ∈ s, f a x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : β ↦ (0 : M)) x₀)
  | insert a t hat ih =>
    have hEq : (fun x ↦ ∑ b ∈ insert a t, f b x) = fun x ↦ f a x + ∑ b ∈ t, f b x := by
      funext x; exact Finset.sum_insert hat
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private noncomputable def groupSubEmbed (n : ι → ℕ) (I : Finset ι) (i : I) :
    EuclideanSpace ℝ (Fin (n i.1)) →L[ℝ] GroupSubspace n I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ by
        classical
        exact WithLp.toLp 2 (fun j : I ↦ if h : j = i then h ▸ x else 0)
      map_add' := fun x y ↦ by
        classical
        ext j k; by_cases h : j = i
        · subst h; simp
        · simp [h]
      map_smul' := fun c x ↦ by
        classical
        ext j k; by_cases h : j = i
        · subst h; simp
        · simp [h] }

private lemma groupSubEmbed_apply_same (I : Finset ι) (i : I)
    (x : EuclideanSpace ℝ (Fin (n i.1))) : groupSubEmbed n I i x i = x := by
  classical
  simp [groupSubEmbed]

private lemma groupSubEmbed_apply_ne (I : Finset ι) {i j : I} (h : j ≠ i)
    (x : EuclideanSpace ℝ (Fin (n i.1))) : groupSubEmbed n I i x j = 0 := by
  classical
  simp [groupSubEmbed, h]

private lemma groupBlock_sum_apply {I : Finset ι} (a : I → ℝ) (v : GroupSubspace n I) (i : I) :
    (∑ j : I, a j • ((groupSubEmbed n I j).comp (groupSubProj n I j))) v i = a i • v i := by
  classical
  rw [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [groupSubEmbed_apply_same]
  · intro j _ hji; simp [groupSubEmbed_apply_ne I (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Fréchet derivative `v ↦ (‖z_i‖⁻¹ Q_{z_i}^⊥ v_i)_{i ∈ I}` of `groupSignOn` at `z`. -/
noncomputable def groupSignDeriv {I : Finset ι} (z : GroupSubspace n I) :
    GroupSubspace n I →L[ℝ] GroupSubspace n I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : I ↦ (‖z i‖)⁻¹ • groupOrthProjPerp z v i)
      map_add' := fun u v ↦ by ext i k; simp [map_add, smul_add]
      map_smul' := fun c u ↦ by
        ext i k
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

@[simp]
lemma groupSignDeriv_apply {I : Finset ι} (z v : GroupSubspace n I) (i : I) :
    groupSignDeriv z v i = (‖z i‖)⁻¹ • groupOrthProjPerp z v i := by
  rfl

private lemma hasStrictFDerivAt_unitVec {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    HasStrictFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ (‖u‖)⁻¹ • u)
      ((‖y‖)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) +
        ((-(‖y‖ ^ 2)⁻¹ * (‖y‖)⁻¹) • innerSL ℝ y).smulRight y) y := by
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hnorm : HasStrictFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖)
      ((‖y‖)⁻¹ • innerSL ℝ y) y := by
    have h1 := (hasStrictFDerivAt_norm_sq y).sqrt (pow_ne_zero 2 (ne_of_gt hnorm_pos))
    have hfun : (fun u : EuclideanSpace ℝ (Fin m) ↦ √(‖u‖ ^ 2)) = fun u ↦ ‖u‖ := by
      funext u; exact Real.sqrt_sq (norm_nonneg u)
    rw [hfun] at h1
    convert h1 using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      Real.sqrt_sq (le_of_lt hnorm_pos)]
    field_simp [ne_of_gt hnorm_pos]
  have hinv : HasStrictFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ (‖u‖)⁻¹)
      ((-(‖y‖ ^ 2)⁻¹ * (‖y‖)⁻¹) • innerSL ℝ y) y := by
    have h1 := (hasStrictFDerivAt_inv (ne_of_gt hnorm_pos)).comp y hnorm
    convert h1 using 1
    ext v; simp [mul_comm, mul_left_comm]
  exact hinv.smul (hasStrictFDerivAt_id y)

/-- `groupSignOn` has strict Fréchet derivative `groupSignDeriv z` at every `z` whose blocks on
`I` are all nonzero. -/
theorem hasStrictFDerivAt_groupSignOn {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) : HasStrictFDerivAt groupSignOn (groupSignDeriv z) z := by
  rw [hasStrictFDerivAt_piLp]
  intro i
  have hzi : groupSubProj n I i z ≠ 0 := by simpa using hz i
  have hcomp := (hasStrictFDerivAt_unitVec hzi).comp z (groupSubProj n I i).hasStrictFDerivAt
  have hfun : (fun x : GroupSubspace n I ↦ groupSignOn x i) =
      fun x ↦ (‖groupSubProj n I i x‖)⁻¹ • groupSubProj n I i x := by
    funext x; simp [groupSignOn_apply]
  have hderiv : PiLp.proj 2 (fun j : I ↦ EuclideanSpace ℝ (Fin (n j.1))) i ∘L groupSignDeriv z =
      ((‖groupSubProj n I i z‖)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n i.1))) +
        ((-(‖groupSubProj n I i z‖ ^ 2)⁻¹ * (‖groupSubProj n I i z‖)⁻¹) •
          innerSL ℝ (groupSubProj n I i z)).smulRight (groupSubProj n I i z)).comp
        (groupSubProj n I i) := by
    ext v k
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      groupSubProj_apply, PiLp.proj_apply, groupSignDeriv_apply, groupOrthProjPerp_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hfun, hderiv]; exact hcomp

/-- `groupSignOn` is continuous at every `z` whose blocks on `I` are all nonzero. -/
theorem continuousAt_groupSignOn {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) : ContinuousAt groupSignOn z :=
  (hasStrictFDerivAt_groupSignOn hz).continuousAt

/-- The blockwise projection `z ↦ groupOrthProj z` is continuous at every `z` with nonzero
blocks on `I`. -/
theorem continuousAt_groupOrthProj {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) : ContinuousAt (groupOrthProj (n := n) (I := I)) z := by
  let term (i : I) (u : GroupSubspace n I) : GroupSubspace n I →L[ℝ] GroupSubspace n I :=
    (‖groupSubProj n I i u‖ ^ 2)⁻¹ •
      ((groupSubEmbed n I i).comp
        (((innerSL ℝ (groupSubProj n I i u)).smulRight (groupSubProj n I i u)).comp
          (groupSubProj n I i)))
  have hEq : (groupOrthProj (n := n) (I := I)) = fun u ↦ ∑ i : I, term i u := by
    funext u; ext v i k
    classical
    rw [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [term, groupSubEmbed_apply_same, smul_smul]
    · intro j _ hji; simp [term, groupSubEmbed_apply_ne I (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hEq]
  refine continuousAt_sum_finset Finset.univ term fun i _ ↦ ?_
  have hproj : ContinuousAt (groupSubProj n I i) z := (groupSubProj n I i).continuous.continuousAt
  have hscalar : ContinuousAt (fun u : GroupSubspace n I ↦ (‖groupSubProj n I i u‖ ^ 2)⁻¹) z :=
    (hproj.norm.pow 2).inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (by simpa using hz i)))
  have hrank : ContinuousAt (fun u : GroupSubspace n I ↦
      (innerSL ℝ (groupSubProj n I i u)).smulRight (groupSubProj n I i u)) z :=
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (n i.1)))
      (EuclideanSpace ℝ (Fin (n i.1)))).continuous.continuousAt.comp
      ((innerSL ℝ).continuous.continuousAt.comp hproj)).clm_apply hproj
  exact hscalar.smul (continuousAt_const.clm_comp (hrank.clm_comp continuousAt_const))

end SignDeriv

/-! ### Restricted Group-Lasso KKT Map and Its Strict Derivative -/

section KKTMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Restricted group-Lasso KKT map
`F((λ, w), z) = Γ_I^* Γ_I z - Γ_I^* Γ_I z^*_I - Γ_I^* w + λ sign(z)`. -/
noncomputable def kktMap [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (zStar : GroupSpace n) (p : (ℝ × H) × GroupSubspace n I) :
    GroupSubspace n I :=
  gramRestrict Γ I p.2 - gramRestrict Γ I (restrictToSupport I zStar) -
    (groupOpRestrict Γ I).adjoint p.1.2 + p.1.1 • groupSignOn p.2

lemma kktMap_def [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (zStar : GroupSpace n) (p : (ℝ × H) × GroupSubspace n I) :
    kktMap Γ I zStar p =
      gramRestrict Γ I p.2 - gramRestrict Γ I (restrictToSupport I zStar) -
        (groupOpRestrict Γ I).adjoint p.1.2 + p.1.1 • groupSignOn p.2 := by
  rfl

@[simp]
lemma kktMap_apply [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (zStar : GroupSpace n) (lam : ℝ) (w : H) (z : GroupSubspace n I) :
    kktMap Γ I zStar ((lam, w), z) =
      gramRestrict Γ I z - gramRestrict Γ I (restrictToSupport I zStar) -
        (groupOpRestrict Γ I).adjoint w + lam • groupSignOn z := by
  rfl

/-- Total Fréchet derivative of `kktMap Γ I zStar` at `((lam, w), z)`. -/
noncomputable def kktFDeriv (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) :
    ((ℝ × H) × GroupSubspace n I) →L[ℝ] GroupSubspace n I :=
  (linearizedGroupOp Γ I z lam).comp (ContinuousLinearMap.snd ℝ (ℝ × H) (GroupSubspace n I)) -
    ((groupOpRestrict Γ I).adjoint.comp (ContinuousLinearMap.snd ℝ ℝ H)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × H) (GroupSubspace n I)) +
    ((ContinuousLinearMap.fst ℝ ℝ H).comp
      (ContinuousLinearMap.fst ℝ (ℝ × H) (GroupSubspace n I))).smulRight (groupSignOn z)

@[simp]
lemma kktFDeriv_apply (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) (dlam : ℝ) (dw : H) (dz : GroupSubspace n I) :
    kktFDeriv Γ I z lam ((dlam, dw), dz) =
      linearizedGroupOp Γ I z lam dz - (groupOpRestrict Γ I).adjoint dw +
        dlam • groupSignOn z := by
  simp [kktFDeriv]

/-- The partial derivative of `kktMap` with respect to `z` is `linearizedGroupOp Γ I z lam`. -/
@[simp]
theorem kktFDeriv_comp_inr (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) :
    kktFDeriv Γ I z lam ∘L ContinuousLinearMap.inr ℝ (ℝ × H) (GroupSubspace n I) =
      linearizedGroupOp Γ I z lam := by
  apply ContinuousLinearMap.ext; intro dz
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  change kktFDeriv Γ I z lam ((0, 0), dz) = linearizedGroupOp Γ I z lam dz
  simp [kktFDeriv_apply]

/-- `kktMap Γ I zStar` has strict Fréchet derivative `kktFDeriv Γ I z lam` at `((lam, w), z)`
whenever every block `z i` is nonzero. -/
theorem hasStrictFDerivAt_kktMap [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι) (zStar : GroupSpace n)
    {lam : ℝ} {w : H} {z : GroupSubspace n I} (hz : ∀ i : I, z i ≠ 0) :
    HasStrictFDerivAt (kktMap Γ I zStar) (kktFDeriv Γ I z lam) ((lam, w), z) := by
  let p₀ : (ℝ × H) × GroupSubspace n I := ((lam, w), z)
  let L₁ := (gramRestrict Γ I).comp (ContinuousLinearMap.snd ℝ (ℝ × H) (GroupSubspace n I))
  let L₃ := ((groupOpRestrict Γ I).adjoint.comp (ContinuousLinearMap.snd ℝ ℝ H)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × H) (GroupSubspace n I))
  let Llam := (ContinuousLinearMap.fst ℝ ℝ H).comp
    (ContinuousLinearMap.fst ℝ (ℝ × H) (GroupSubspace n I))
  have hsign := (hasStrictFDerivAt_groupSignOn hz).comp p₀
    (ContinuousLinearMap.snd ℝ (ℝ × H) (GroupSubspace n I)).hasStrictFDerivAt
  have hsum := ((L₁.hasStrictFDerivAt (x := p₀)).sub
    (hasStrictFDerivAt_const (𝕜 := ℝ) (E := (ℝ × H) × GroupSubspace n I)
      (gramRestrict Γ I (restrictToSupport I zStar)) p₀)).sub
    (L₃.hasStrictFDerivAt (x := p₀)) |>.add ((Llam.hasStrictFDerivAt (x := p₀)).smul hsign)
  have hfun : kktMap Γ I zStar =
      ((⇑L₁ - fun _ ↦ gramRestrict Γ I (restrictToSupport I zStar)) - ⇑L₃) +
        ⇑Llam • fun p ↦
          groupSignOn (ContinuousLinearMap.snd ℝ (ℝ × H) (GroupSubspace n I) p) := by
    funext ⟨⟨a, b⟩, c⟩; rfl
  have hderiv : kktFDeriv Γ I z lam = L₁ - 0 - L₃ +
      (Llam p₀ •
          ((groupSignDeriv z).comp (ContinuousLinearMap.snd ℝ (ℝ × H) (GroupSubspace n I))) +
        Llam.smulRight
          (groupSignOn (ContinuousLinearMap.snd ℝ (ℝ × H) (GroupSubspace n I) p₀))) := by
    apply ContinuousLinearMap.ext
    rintro ⟨⟨dlam, dw⟩, dz⟩
    ext i k
    simp only [kktFDeriv_apply, linearizedGroupOp_apply, groupSignDeriv_apply, L₁, L₃, Llam, p₀,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul]
    ring
  rw [hfun, hderiv]; exact hsum

/-- `kktMap Γ I zStar` is continuous at `((lam, w), z)` whenever all blocks `z i` are nonzero. -/
theorem continuousAt_kktMap [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (zStar : GroupSpace n) {lam : ℝ} {w : H} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) : ContinuousAt (kktMap Γ I zStar) ((lam, w), z) :=
  (hasStrictFDerivAt_kktMap Γ I zStar hz).continuousAt

private lemma isInvertible_of_injective_finDim {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T : E →L[ℝ] E} (hT : Function.Injective T) :
    T.IsInvertible := by
  have hbij : Function.Bijective T.toLinearMap := ⟨hT, LinearMap.injective_iff_surjective.mp hT⟩
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = T := by ext x; rfl
  rw [← he]; exact ContinuousLinearMap.isInvertible_equiv

/-- Under `(N)` and nonvanishing blocks on `I`, `linearizedGroupOp Γ I z lam` is invertible for
every `lam > 0`. -/
theorem linearizedGroupOp_isInvertible [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {z : GroupSubspace n I}
    (hz_ne : ∀ i : I, z i ≠ 0) (hN : SatisfiesNullspaceCondition Γ I (extendByZero I z))
    {lam : ℝ} (hlam : 0 < lam) : (linearizedGroupOp Γ I z lam).IsInvertible :=
  isInvertible_of_injective_finDim (linearizedGroupOp_injective Γ hz_ne hN hlam)

end KKTMap

/-! ### Square-Root Block Scaling and Range-Gram Woodbury Operators -/

section WoodburyOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Square-root blockwise diagonal scaling `S_z v = (√‖z_i‖ · v_i)_{i ∈ I}`. -/
noncomputable def sqrtBlockScale {I : Finset ι} (z : GroupSubspace n I) :
    GroupSubspace n I →L[ℝ] GroupSubspace n I :=
  ∑ i : I, Real.sqrt ‖z i‖ • ((groupSubEmbed n I i).comp (groupSubProj n I i))

@[simp]
lemma sqrtBlockScale_apply {I : Finset ι} (z v : GroupSubspace n I) (i : I) :
    sqrtBlockScale z v i = Real.sqrt ‖z i‖ • v i :=
  groupBlock_sum_apply (fun j ↦ Real.sqrt ‖z j‖) v i

/-- Inverse square-root blockwise diagonal scaling `S_z⁻¹ v = ((√‖z_i‖)⁻¹ · v_i)_{i ∈ I}`. -/
noncomputable def invSqrtBlockScale {I : Finset ι} (z : GroupSubspace n I) :
    GroupSubspace n I →L[ℝ] GroupSubspace n I :=
  ∑ i : I, (Real.sqrt ‖z i‖)⁻¹ • ((groupSubEmbed n I i).comp (groupSubProj n I i))

@[simp]
lemma invSqrtBlockScale_apply {I : Finset ι} (z v : GroupSubspace n I) (i : I) :
    invSqrtBlockScale z v i = (Real.sqrt ‖z i‖)⁻¹ • v i :=
  groupBlock_sum_apply (fun j ↦ (Real.sqrt ‖z j‖)⁻¹) v i

/-- `z ↦ sqrtBlockScale z` is globally continuous in operator norm. -/
theorem continuous_sqrtBlockScale {I : Finset ι} :
    Continuous (sqrtBlockScale (n := n) (I := I)) := by
  have hEq : (sqrtBlockScale (n := n) (I := I)) = fun u : GroupSubspace n I ↦
      ∑ i : I, Real.sqrt ‖groupSubProj n I i u‖ •
        ((groupSubEmbed n I i).comp (groupSubProj n I i)) := by
    funext u; simp [sqrtBlockScale]
  rw [hEq, continuous_iff_continuousAt]
  intro z
  exact continuousAt_sum_finset Finset.univ
    (fun i (u : GroupSubspace n I) ↦
      Real.sqrt ‖groupSubProj n I i u‖ • ((groupSubEmbed n I i).comp (groupSubProj n I i)))
    fun i _ ↦ (Real.continuous_sqrt.comp (groupSubProj n I i).continuous.norm).continuousAt.smul
      continuousAt_const

/-- `sqrtBlockScale z` is self-adjoint on `GroupSubspace n I`. -/
theorem sqrtBlockScale_adjoint {I : Finset ι} (z : GroupSubspace n I) :
    (sqrtBlockScale z).adjoint = sqrtBlockScale z := by
  apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sqrtBlockScale_apply, inner_smul_left, inner_smul_right, conj_trivial]

/-- `invSqrtBlockScale z` is a left inverse to `sqrtBlockScale z` when all blocks are nonzero. -/
theorem invSqrtBlockScale_comp_sqrtBlockScale {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) :
    (invSqrtBlockScale z).comp (sqrtBlockScale z) =
      ContinuousLinearMap.id ℝ (GroupSubspace n I) := by
  ext v i k
  have hsqrt : Real.sqrt ‖z i‖ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hz i)))
  simp [smul_smul, inv_mul_cancel₀ hsqrt]

/-- `invSqrtBlockScale z` is a right inverse to `sqrtBlockScale z` when all blocks are nonzero. -/
theorem sqrtBlockScale_comp_invSqrtBlockScale {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) :
    (sqrtBlockScale z).comp (invSqrtBlockScale z) =
      ContinuousLinearMap.id ℝ (GroupSubspace n I) := by
  ext v i k
  have hsqrt : Real.sqrt ‖z i‖ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hz i)))
  simp [smul_smul, mul_inv_cancel₀ hsqrt]

private lemma sqrtBlockScale_comm_groupOrthProjPerp {I : Finset ι} (z v : GroupSubspace n I) :
    groupOrthProjPerp z (sqrtBlockScale z v) = sqrtBlockScale z (groupOrthProjPerp z v) := by
  ext i k
  simp only [groupOrthProjPerp_apply, sqrtBlockScale_apply, inner_smul_right, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private lemma invSqrtBlockScale_comm_groupOrthProjPerp {I : Finset ι} (z v : GroupSubspace n I) :
    groupOrthProjPerp z (invSqrtBlockScale z v) =
      invSqrtBlockScale z (groupOrthProjPerp z v) := by
  ext i k
  simp only [groupOrthProjPerp_apply, invSqrtBlockScale_apply, inner_smul_right, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Scaled restricted forward operator `B_z = Γ_I S_z`. -/
noncomputable def woodburyB (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) : GroupSubspace n I →L[ℝ] H :=
  (groupOpRestrict Γ I).comp (sqrtBlockScale z)

/-- Factorization `linearizedGroupOp Γ I z lam = S_z⁻¹ (B_z^* B_z + λ Q_z^⊥) S_z⁻¹`. -/
theorem linearizedGroupOp_eq_sqrtBlockScale_conj
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) (lam : ℝ) :
    linearizedGroupOp Γ I z lam =
      (invSqrtBlockScale z).comp
        ((((woodburyB Γ I z).adjoint.comp (woodburyB Γ I z)) +
          lam • groupOrthProjPerp z).comp (invSqrtBlockScale z)) := by
  ext v i k
  have h1 : (invSqrtBlockScale z).comp ((woodburyB Γ I z).adjoint.comp
      ((woodburyB Γ I z).comp (invSqrtBlockScale z))) = gramRestrict Γ I := by
    rw [woodburyB, ContinuousLinearMap.adjoint_comp, sqrtBlockScale_adjoint]
    calc
      (invSqrtBlockScale z).comp (((sqrtBlockScale z).comp (groupOpRestrict Γ I).adjoint).comp
          (((groupOpRestrict Γ I).comp (sqrtBlockScale z)).comp (invSqrtBlockScale z)))
          = ((invSqrtBlockScale z).comp (sqrtBlockScale z)).comp
              ((groupOpRestrict Γ I).adjoint.comp
                ((groupOpRestrict Γ I).comp
                  ((sqrtBlockScale z).comp (invSqrtBlockScale z)))) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = gramRestrict Γ I := by
        rw [invSqrtBlockScale_comp_sqrtBlockScale hz, sqrtBlockScale_comp_invSqrtBlockScale hz,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, gramRestrict_def]
  have h2 : (invSqrtBlockScale z (groupOrthProjPerp z (invSqrtBlockScale z v))) i =
      (‖z i‖)⁻¹ • groupOrthProjPerp z v i := by
    rw [invSqrtBlockScale_comm_groupOrthProjPerp, invSqrtBlockScale_apply,
      invSqrtBlockScale_apply, smul_smul, ← mul_inv, Real.mul_self_sqrt (norm_nonneg _)]
  have hgram : (invSqrtBlockScale z ((woodburyB Γ I z).adjoint
      (woodburyB Γ I z (invSqrtBlockScale z v)))) i = gramRestrict Γ I v i := by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun T : GroupSubspace n I →L[ℝ] GroupSubspace n I ↦ T v i) h1
  simp only [linearizedGroupOp_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, hgram, h2]

/-- Range-restricted Gram operator `M_z = W^* B_z B_z^* W` on `R = range(Γ_I)`. -/
noncomputable def woodburyM (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) :
    (groupOpRestrict Γ I).range →L[ℝ] (groupOpRestrict Γ I).range :=
  (groupOpRestrict Γ I).range.subtypeL.adjoint.comp
    ((woodburyB Γ I z).comp
      ((woodburyB Γ I z).adjoint.comp (groupOpRestrict Γ I).range.subtypeL))

private lemma range_subtypeL_adjoint_comp_self (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) :
    (groupOpRestrict Γ I).range.subtypeL.adjoint.comp (groupOpRestrict Γ I).range.subtypeL =
      ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range := by
  apply ContinuousLinearMap.ext; intro r; apply ext_inner_left ℝ; intro s
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.id_apply]
  rfl

private lemma range_proj_comp_woodburyB (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (z : GroupSubspace n I) :
    (groupOpRestrict Γ I).range.subtypeL.comp
      ((groupOpRestrict Γ I).range.subtypeL.adjoint.comp (woodburyB Γ I z)) =
      woodburyB Γ I z := by
  apply ContinuousLinearMap.ext; intro v
  let r : (groupOpRestrict Γ I).range := ⟨woodburyB Γ I z v, ⟨sqrtBlockScale z v, rfl⟩⟩
  have hr : (groupOpRestrict Γ I).range.subtypeL r = woodburyB Γ I z v := rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hr]
  simpa [ContinuousLinearMap.comp_apply] using congrArg (groupOpRestrict Γ I).range.subtypeL
    (congrArg (fun T ↦ T r) (range_subtypeL_adjoint_comp_self Γ I))

private lemma woodburyB_adjoint_comp_range_proj
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι) (z : GroupSubspace n I) :
    (woodburyB Γ I z).adjoint.comp
      ((groupOpRestrict Γ I).range.subtypeL.comp (groupOpRestrict Γ I).range.subtypeL.adjoint) =
      (woodburyB Γ I z).adjoint := by
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc] using
    congrArg ContinuousLinearMap.adjoint (range_proj_comp_woodburyB Γ I z)

private lemma inner_woodburyM_add_smul (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (z : GroupSubspace n I) (lam : ℝ) (r : (groupOpRestrict Γ I).range) :
    ⟪r, (woodburyM Γ I z + lam • ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range) r⟫ =
      ‖(woodburyB Γ I z).adjoint ((groupOpRestrict Γ I).range.subtypeL r)‖ ^ 2 +
        lam * ‖r‖ ^ 2 := by
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, woodburyM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

private lemma woodburyM_add_smul_adjoint (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (z : GroupSubspace n I) (lam : ℝ) :
    (woodburyM Γ I z + lam • ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range).adjoint =
      woodburyM Γ I z + lam • ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range := by
  simp only [woodburyM, map_add, map_smul, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.comp_assoc]

private lemma eq_zero_of_woodburyB_adjoint_subtypeL_eq_zero
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) {r : (groupOpRestrict Γ I).range}
    (hr : (woodburyB Γ I z).adjoint ((groupOpRestrict Γ I).range.subtypeL r) = 0) : r = 0 := by
  obtain ⟨u, hu⟩ := r.2
  have hBu : woodburyB Γ I z (invSqrtBlockScale z u) =
      (groupOpRestrict Γ I).range.subtypeL r := by
    rw [woodburyB, ContinuousLinearMap.comp_apply]
    have hsu := congrArg (fun T ↦ T u) (sqrtBlockScale_comp_invSqrtBlockScale hz)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hsu
    rw [hsu]; exact hu
  have hnorm : ‖(r : H)‖ ^ 2 = 0 := by
    have h1 : ‖(groupOpRestrict Γ I).range.subtypeL r‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← hBu, ← ContinuousLinearMap.adjoint_inner_left, hBu, hr,
        inner_zero_left]
    simpa [Submodule.subtypeL_apply] using h1
  exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- For all `lam ≥ 0` (including `lam = 0`) and `z` with nonzero blocks on `I`,
`M_z + lam • 1` is invertible on `range(Γ_I)`. -/
theorem woodburyM_add_smul_isInvertible (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {z : GroupSubspace n I} (hz : ∀ i : I, z i ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    (woodburyM Γ I z +
      lam • ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range).IsInvertible := by
  refine isInvertible_of_injective_finDim ?_
  rw [injective_iff_map_eq_zero]; intro r hr
  have hinner :
      ⟪r, (woodburyM Γ I z + lam • ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range) r⟫ = 0 :=
    by rw [hr, inner_zero_right]
  rw [inner_woodburyM_add_smul] at hinner
  have hsq : ‖(woodburyB Γ I z).adjoint ((groupOpRestrict Γ I).range.subtypeL r)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(woodburyB Γ I z).adjoint ((groupOpRestrict Γ I).range.subtypeL r)‖,
      sq_nonneg ‖r‖]
  exact eq_zero_of_woodburyB_adjoint_subtypeL_eq_zero Γ hz
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Range-Gram regularized pseudoinverse factor `K(z, λ) = B_z^* W (M_z + λ I)⁻¹ W^*`. -/
noncomputable def woodburyK (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) : H →L[ℝ] GroupSubspace n I :=
  (woodburyB Γ I z).adjoint.comp
    ((groupOpRestrict Γ I).range.subtypeL.comp
      (((woodburyM Γ I z +
        lam • ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range).inverse).comp
        (groupOpRestrict Γ I).range.subtypeL.adjoint))

/-- Complementary kernel factor `Q(z, λ) = I - K(z, λ) B_z`. -/
noncomputable def woodburyQ (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) : GroupSubspace n I →L[ℝ] GroupSubspace n I :=
  ContinuousLinearMap.id ℝ (GroupSubspace n I) - (woodburyK Γ I z lam).comp (woodburyB Γ I z)

/-- Woodbury Schur operator `T(z, λ) = I - P_z Q(z, λ) P_z`. -/
noncomputable def woodburyT (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) : GroupSubspace n I →L[ℝ] GroupSubspace n I :=
  ContinuousLinearMap.id ℝ (GroupSubspace n I) -
    (groupOrthProj z).comp ((woodburyQ Γ I z lam).comp (groupOrthProj z))

private lemma scaledGram_comp_woodburyK (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {z : GroupSubspace n I} (hz : ∀ i : I, z i ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((woodburyB Γ I z).adjoint.comp (woodburyB Γ I z) +
        lam • ContinuousLinearMap.id ℝ (GroupSubspace n I)).comp (woodburyK Γ I z lam) =
      (woodburyB Γ I z).adjoint := by
  let W := (groupOpRestrict Γ I).range.subtypeL
  let B := woodburyB Γ I z
  let Mlam := woodburyM Γ I z + lam • ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range
  have hstep1 : (B.adjoint.comp B).comp (B.adjoint.comp W) =
      (B.adjoint.comp W).comp (woodburyM Γ I z) := by
    calc
      (B.adjoint.comp B).comp (B.adjoint.comp W)
          = (B.adjoint.comp (W.comp W.adjoint)).comp (B.comp (B.adjoint.comp W)) := by
        rw [woodburyB_adjoint_comp_range_proj Γ I z, ContinuousLinearMap.comp_assoc]
      _ = (B.adjoint.comp W).comp (woodburyM Γ I z) := by
        simp only [woodburyM, B, W, ContinuousLinearMap.comp_assoc]
  have hstep2 : (B.adjoint.comp B + lam • ContinuousLinearMap.id ℝ (GroupSubspace n I)).comp
      (B.adjoint.comp W) = (B.adjoint.comp W).comp Mlam := by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hstep1,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  calc
    (B.adjoint.comp B + lam • ContinuousLinearMap.id ℝ (GroupSubspace n I)).comp
        (woodburyK Γ I z lam)
        = ((B.adjoint.comp B + lam • ContinuousLinearMap.id ℝ (GroupSubspace n I)).comp
            (B.adjoint.comp W)).comp (Mlam.inverse.comp W.adjoint) := by
      simp only [woodburyK, B, W, Mlam, ContinuousLinearMap.comp_assoc]
    _ = (B.adjoint.comp W).comp ((Mlam.comp Mlam.inverse).comp W.adjoint) := by
      rw [hstep2]; simp only [ContinuousLinearMap.comp_assoc]
    _ = B.adjoint.comp (W.comp W.adjoint) := by
      rw [(woodburyM_add_smul_isInvertible Γ hz hlam).self_comp_inverse,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
    _ = B.adjoint := woodburyB_adjoint_comp_range_proj Γ I z

private lemma scaledGram_comp_woodburyQ (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {z : GroupSubspace n I} (hz : ∀ i : I, z i ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((woodburyB Γ I z).adjoint.comp (woodburyB Γ I z) +
        lam • ContinuousLinearMap.id ℝ (GroupSubspace n I)).comp (woodburyQ Γ I z lam) =
      lam • ContinuousLinearMap.id ℝ (GroupSubspace n I) := by
  rw [woodburyQ, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    ← ContinuousLinearMap.comp_assoc, scaledGram_comp_woodburyK Γ hz hlam, add_sub_cancel_left]

/-- Under `(N)` and nonvanishing blocks on `I`, `woodburyT Γ I z lam` is invertible for ALL
`lam ≥ 0` (including `lam = 0`). -/
theorem woodburyT_isInvertible [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {z : GroupSubspace n I} (hz : ∀ i : I, z i ≠ 0)
    (hN : SatisfiesNullspaceCondition Γ I (extendByZero I z)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (woodburyT Γ I z lam).IsInvertible := by
  refine isInvertible_of_injective_finDim ?_
  rw [injective_iff_map_eq_zero]; intro v hv
  have hveq : v = groupOrthProj z (woodburyQ Γ I z lam (groupOrthProj z v)) :=
    sub_eq_zero.mp (by simpa [woodburyT] using hv)
  have hPv : groupOrthProj z v = v := by
    conv_lhs => rw [hveq]; rw [groupOrthProj_idem, ← hveq]
  have hQv : groupOrthProjPerp z v = 0 := by
    rw [groupOrthProjPerp_def, sub_apply, ContinuousLinearMap.id_apply, hPv, sub_self]
  let W := (groupOpRestrict Γ I).range.subtypeL
  let Mlam := woodburyM Γ I z + lam • ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range
  let u : (groupOpRestrict Γ I).range := W.adjoint (woodburyB Γ I z v)
  have hu_inner : ⟪u, Mlam.inverse u⟫ = 0 := by
    have hinner_eq : ⟪v, v⟫ = ⟪v, v⟫ - ⟪u, Mlam.inverse u⟫ := by
      calc
        ⟪v, v⟫ = ⟪v, groupOrthProj z (woodburyQ Γ I z lam (groupOrthProj z v))⟫ := by
          conv_rhs => rw [← hveq]
        _ = ⟪v, woodburyQ Γ I z lam v⟫ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, groupOrthProj_adjoint, hPv]
        _ = ⟪v, v⟫ - ⟪v, woodburyK Γ I z lam (woodburyB Γ I z v)⟫ := by
          rw [woodburyQ, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
            inner_sub_right]
        _ = ⟪v, v⟫ - ⟪u, Mlam.inverse u⟫ := by
          congr 1; simp only [woodburyK, ContinuousLinearMap.comp_apply, u, W, Mlam]
          rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left]
    linarith
  let r : (groupOpRestrict Γ I).range := Mlam.inverse u
  have hMr : Mlam r = u := (woodburyM_add_smul_isInvertible Γ hz hlam).self_apply_inverse u
  have hr_inner : ⟪r, Mlam r⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, woodburyM_add_smul_adjoint Γ I z lam, hMr]
    exact hu_inner
  rw [inner_woodburyM_add_smul] at hr_inner
  have hBr_zero : (woodburyB Γ I z).adjoint (W r) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖(woodburyB Γ I z).adjoint (W r)‖, sq_nonneg ‖r‖]))
  have hu0 : u = 0 := by
    rw [← hMr, eq_zero_of_woodburyB_adjoint_subtypeL_eq_zero Γ hz hBr_zero, map_zero]
  have hBv0 : woodburyB Γ I z v = 0 := by
    have hproj := congrArg (fun T ↦ T v) (range_proj_comp_woodburyB Γ I z)
    simp only [ContinuousLinearMap.comp_apply] at hproj
    rw [← hproj]; change W u = 0; rw [hu0, map_zero]
  have hN' := (satisfiesNullspaceCondition_iff Γ I (extendByZero I z)).mp hN
  rw [restrictToSupport_extendByZero] at hN'
  have hsv0 : sqrtBlockScale z v = 0 :=
    hN' (sqrtBlockScale z v) hBv0 (by rw [sqrtBlockScale_comm_groupOrthProjPerp, hQv, map_zero])
  have hinv := congrArg (fun T ↦ T v) (invSqrtBlockScale_comp_sqrtBlockScale hz)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hsv0, map_zero] at hinv
  exact hinv.symm

/-- Woodbury formula for `∂_w g(λ, w) = (∂_z F)⁻¹ Γ_I^*`, well-defined and continuous for all
`λ ≥ 0`. -/
noncomputable def dwOp (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) : H →L[ℝ] GroupSubspace n I :=
  (sqrtBlockScale z).comp
    ((ContinuousLinearMap.id ℝ (GroupSubspace n I) +
      (woodburyQ Γ I z lam).comp
        ((groupOrthProj z).comp
          (((woodburyT Γ I z lam).inverse).comp (groupOrthProj z)))).comp
      (woodburyK Γ I z lam))

/-- Woodbury formula for `∂_λ g(λ, w) = -(∂_z F)⁻¹ sign(z)`, expressed via the Moore–Penrose
pseudoinverse of `Γ_I^*` so that it extends continuously to `λ = 0`. -/
noncomputable def dlamVec (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) : GroupSubspace n I :=
  -(dwOp Γ I z lam
    (((groupOpRestrict Γ I).adjoint).moorePenrose
      (groupOpRestrict_adjoint_isClosed_range Γ I) (groupSignOn z)))

/-- Joint Fréchet derivative operator `(dλ, dw) ↦ dλ • dlamVec + dwOp dw` of the implicit KKT
solution map `g(λ, w)`. -/
noncomputable def kktSolFDeriv (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) : ℝ × H →L[ℝ] GroupSubspace n I :=
  (ContinuousLinearMap.fst ℝ ℝ H).smulRight (dlamVec Γ I z lam) +
    (dwOp Γ I z lam).comp (ContinuousLinearMap.snd ℝ ℝ H)

@[simp]
lemma kktSolFDeriv_apply (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (z : GroupSubspace n I) (lam : ℝ) (dlam : ℝ) (dw : H) :
    kktSolFDeriv Γ I z lam (dlam, dw) = dlam • dlamVec Γ I z lam + dwOp Γ I z lam dw := by
  rfl

/-- Exact algebraic Woodbury identity: `linearizedGroupOp Γ I z lam ∘L dwOp Γ I z lam = Γ_I^*`
for all `lam ≥ 0`, nonvanishing blocks on `I`, and `(N)`. -/
theorem linearizedGroupOp_comp_dwOp [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) (hN : SatisfiesNullspaceCondition Γ I (extendByZero I z))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (linearizedGroupOp Γ I z lam).comp (dwOp Γ I z lam) = (groupOpRestrict Γ I).adjoint := by
  let B := woodburyB Γ I z
  let P := groupOrthProj z
  let Q := woodburyQ Γ I z lam
  let T := woodburyT Γ I z lam
  let K := woodburyK Γ I z lam
  let A := B.adjoint.comp B + lam • ContinuousLinearMap.id ℝ (GroupSubspace n I)
  have hPP : P.comp P = P := by
    ext v i k
    simpa [P] using congrArg (fun u : GroupSubspace n I ↦ u i k) (groupOrthProj_idem z v)
  have hPT : P.comp T = P - P.comp (Q.comp P) := by
    rw [show T = ContinuousLinearMap.id ℝ _ - P.comp (Q.comp P) from rfl,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
      ← ContinuousLinearMap.comp_assoc, hPP]
  have hTTinv : T.comp T.inverse = ContinuousLinearMap.id ℝ (GroupSubspace n I) :=
    (woodburyT_isInvertible Γ hz hN hlam).self_comp_inverse
  have hAp : B.adjoint.comp B + lam • groupOrthProjPerp z = A - lam • P := by
    rw [groupOrthProjPerp_def, smul_sub, add_sub_assoc]
  have hmid : (A - lam • P).comp
      (ContinuousLinearMap.id ℝ (GroupSubspace n I) +
        Q.comp (P.comp (T.inverse.comp P))) = A := by
    have hterm3 : A.comp (Q.comp (P.comp (T.inverse.comp P))) =
        lam • (P.comp (T.inverse.comp P)) := by
      rw [← ContinuousLinearMap.comp_assoc, scaledGram_comp_woodburyQ Γ hz hlam,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
    have hterm4 : (lam • P).comp (Q.comp (P.comp (T.inverse.comp P))) =
        lam • ((P.comp (Q.comp P)).comp (T.inverse.comp P)) := by
      simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
    have hsub : P.comp (T.inverse.comp P) - (P.comp (Q.comp P)).comp (T.inverse.comp P) = P := by
      rw [← ContinuousLinearMap.sub_comp, ← hPT, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc T, hTTinv, ContinuousLinearMap.id_comp, hPP]
    have hcomb : lam • (P.comp (T.inverse.comp P)) -
        lam • ((P.comp (Q.comp P)).comp (T.inverse.comp P)) = lam • P :=
      (smul_sub lam _ _).symm.trans (congrArg (lam • ·) hsub)
    calc
      (A - lam • P).comp
          (ContinuousLinearMap.id ℝ (GroupSubspace n I) + Q.comp (P.comp (T.inverse.comp P)))
          = A - lam • P + (A.comp (Q.comp (P.comp (T.inverse.comp P))) -
              (lam • P).comp (Q.comp (P.comp (T.inverse.comp P)))) := by
        rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id,
          ContinuousLinearMap.sub_comp]
      _ = A := by rw [hterm3, hterm4, hcomb, sub_add_cancel]
  calc
    (linearizedGroupOp Γ I z lam).comp (dwOp Γ I z lam)
        = (invSqrtBlockScale z).comp
            (((A - lam • P).comp ((invSqrtBlockScale z).comp (sqrtBlockScale z))).comp
              ((ContinuousLinearMap.id ℝ (GroupSubspace n I) +
                Q.comp (P.comp (T.inverse.comp P))).comp K)) := by
      rw [linearizedGroupOp_eq_sqrtBlockScale_conj Γ hz lam, dwOp, hAp]
      simp only [A, B, P, Q, T, K, ContinuousLinearMap.comp_assoc]
    _ = (invSqrtBlockScale z).comp B.adjoint := by
      rw [invSqrtBlockScale_comp_sqrtBlockScale hz, ContinuousLinearMap.comp_id,
        ← ContinuousLinearMap.comp_assoc (A - lam • P), hmid,
        scaledGram_comp_woodburyK Γ hz hlam]
    _ = (groupOpRestrict Γ I).adjoint := by
      rw [show B = (groupOpRestrict Γ I).comp (sqrtBlockScale z) from rfl,
        ContinuousLinearMap.adjoint_comp, sqrtBlockScale_adjoint,
        ← ContinuousLinearMap.comp_assoc, invSqrtBlockScale_comp_sqrtBlockScale hz,
        ContinuousLinearMap.id_comp]

/-- Exact algebraic Woodbury identity for `dlamVec`: whenever `groupSignOn z ∈ range(Γ_I^*)`,
`linearizedGroupOp Γ I z lam (dlamVec Γ I z lam) = -groupSignOn z`. -/
theorem linearizedGroupOp_dlamVec [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) (hN : SatisfiesNullspaceCondition Γ I (extendByZero I z))
    {lam : ℝ} (hlam : 0 ≤ lam) (hmem : groupSignOn z ∈ (groupOpRestrict Γ I).adjoint.range) :
    linearizedGroupOp Γ I z lam (dlamVec Γ I z lam) = -groupSignOn z := by
  rw [dlamVec, map_neg]
  have hcomp := congrArg (fun T : H →L[ℝ] GroupSubspace n I ↦
    T (((groupOpRestrict Γ I).adjoint).moorePenrose
      (groupOpRestrict_adjoint_isClosed_range Γ I) (groupSignOn z)))
    (linearizedGroupOp_comp_dwOp Γ hz hN hlam)
  simp only [ContinuousLinearMap.comp_apply] at hcomp
  rw [hcomp, ContinuousLinearMap.apply_moorePenrose_of_mem_range _ _ hmem]

/-- Any KKT zero with `lam ≠ 0` automatically has `groupSignOn z ∈ range(Γ_I^*)`. -/
theorem groupSignOn_mem_range_adjoint_of_kktMap_eq_zero [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    {lam : ℝ} (hlam : lam ≠ 0) {w : H} {z : GroupSubspace n I}
    (hkkt : kktMap Γ I zStar ((lam, w), z) = 0) :
    groupSignOn z ∈ (groupOpRestrict Γ I).adjoint.range := by
  refine ⟨lam⁻¹ • (w + groupOpRestrict Γ I (restrictToSupport I zStar) -
      groupOpRestrict Γ I z), ?_⟩
  change (groupOpRestrict Γ I).adjoint
      (lam⁻¹ • (w + groupOpRestrict Γ I (restrictToSupport I zStar) -
        groupOpRestrict Γ I z)) = groupSignOn z
  have hlam_eq : (groupOpRestrict Γ I).adjoint
      (w + groupOpRestrict Γ I (restrictToSupport I zStar) - groupOpRestrict Γ I z) =
      lam • groupSignOn z := by
    rw [map_sub, map_add]
    have h0 : gramRestrict Γ I z - gramRestrict Γ I (restrictToSupport I zStar) -
        (groupOpRestrict Γ I).adjoint w + lam • groupSignOn z = 0 := hkkt
    rw [gramRestrict_apply, gramRestrict_apply] at h0
    ext i k
    have hk := congrArg (fun v : GroupSubspace n I ↦ v i k) h0
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hk ⊢
    linarith
  rw [map_smul, hlam_eq, smul_smul, inv_mul_cancel₀ hlam, one_smul]

/-- At any KKT zero with `lam > 0`, nonvanishing blocks on `I`, and `(N)`, the implicit-function
derivative formula `-(∂_z F)⁻¹ ∘ ∂_{(λ,w)} F` equals `kktSolFDeriv Γ I z lam`. -/
theorem kktSolFDeriv_eq_neg_inverse_comp_inl [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    {lam : ℝ} (hlam : 0 < lam) {w : H} {z : GroupSubspace n I} (hz : ∀ i : I, z i ≠ 0)
    (hN : SatisfiesNullspaceCondition Γ I (extendByZero I z))
    (hkkt : kktMap Γ I zStar ((lam, w), z) = 0) :
    -(kktFDeriv Γ I z lam ∘L ContinuousLinearMap.inr ℝ (ℝ × H) (GroupSubspace n I)).inverse ∘L
        (kktFDeriv Γ I z lam ∘L ContinuousLinearMap.inl ℝ (ℝ × H) (GroupSubspace n I)) =
      kktSolFDeriv Γ I z lam := by
  have hinv : (linearizedGroupOp Γ I z lam).IsInvertible :=
    linearizedGroupOp_isInvertible Γ hz hN hlam
  have hmem : groupSignOn z ∈ (groupOpRestrict Γ I).adjoint.range :=
    groupSignOn_mem_range_adjoint_of_kktMap_eq_zero Γ (ne_of_gt hlam) hkkt
  apply ContinuousLinearMap.ext; rintro ⟨dlam, dw⟩; apply hinv.injective
  rw [neg_apply, ContinuousLinearMap.comp_apply, map_neg, kktFDeriv_comp_inr,
    hinv.self_apply_inverse, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    kktFDeriv_apply, map_zero, zero_sub, kktSolFDeriv_apply, map_add, map_smul,
    linearizedGroupOp_dlamVec Γ hz hN (le_of_lt hlam) hmem]
  have hdw := congrArg (fun T : H →L[ℝ] GroupSubspace n I ↦ T dw)
    (linearizedGroupOp_comp_dwOp Γ hz hN (le_of_lt hlam))
  simp only [ContinuousLinearMap.comp_apply] at hdw
  rw [hdw, smul_neg]; abel

end WoodburyOperators

/-! ### Joint Continuity and Uniform Compact Bounds for `dwOp` and `dlamVec` -/

section WoodburyContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma continuousAt_clm_inverse_comp {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : X → E →L[ℝ] E} {x : X}
    (hf : ContinuousAt f x) (hinv : (f x).IsInvertible) :
    ContinuousAt (fun y ↦ (f y).inverse) x :=
  ((hinv.contDiffAt_map_inverse (n := (1 : ℕ∞))).continuousAt).comp (f := f) hf

omit [CompleteSpace H] in
private lemma continuous_woodburyB (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) : Continuous (woodburyB Γ I) := by
  unfold woodburyB
  exact continuous_const.clm_comp continuous_sqrtBlockScale

private lemma continuous_woodburyM (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) : Continuous (woodburyM Γ I) := by
  unfold woodburyM
  have hB : Continuous (woodburyB Γ I) := continuous_woodburyB Γ I
  have hBadj : Continuous (fun z : GroupSubspace n I ↦ (woodburyB Γ I z).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hB
  exact continuous_const.clm_comp (hB.clm_comp (hBadj.clm_comp continuous_const))

private lemma continuousAt_woodburyK (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {z : GroupSubspace n I} (hz : ∀ i : I, z i ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ woodburyK Γ I p.1 p.2) (z, lam) := by
  unfold woodburyK
  have hM : Continuous (fun p : GroupSubspace n I × ℝ ↦
      woodburyM Γ I p.1 + p.2 • ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range) :=
    ((continuous_woodburyM Γ I).comp continuous_fst).add (continuous_snd.smul continuous_const)
  have hRinv : ContinuousAt (fun p : GroupSubspace n I × ℝ ↦
      (woodburyM Γ I p.1 + p.2 • ContinuousLinearMap.id ℝ (groupOpRestrict Γ I).range).inverse)
      (z, lam) :=
    continuousAt_clm_inverse_comp hM.continuousAt (woodburyM_add_smul_isInvertible Γ hz hlam)
  have hBadj : ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ (woodburyB Γ I p.1).adjoint)
      (z, lam) :=
    (ContinuousLinearMap.adjoint.continuous.comp
      ((continuous_woodburyB Γ I).comp continuous_fst)).continuousAt
  exact hBadj.clm_comp (continuousAt_const.clm_comp (hRinv.clm_comp continuousAt_const))

private lemma continuousAt_woodburyQ (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {z : GroupSubspace n I} (hz : ∀ i : I, z i ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ woodburyQ Γ I p.1 p.2) (z, lam) := by
  unfold woodburyQ
  exact continuousAt_const.sub ((continuousAt_woodburyK Γ hz hlam).clm_comp
    ((continuous_woodburyB Γ I).comp continuous_fst).continuousAt)

/-- `(z, λ) ↦ dwOp Γ I z λ` is jointly continuous at every `(z, λ)` with nonvanishing blocks on
`I`, nullspace condition `(N)`, and `λ ≥ 0` (including `λ = 0`). -/
theorem continuousAt_dwOp [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {z : GroupSubspace n I} (hz : ∀ i : I, z i ≠ 0)
    (hN : SatisfiesNullspaceCondition Γ I (extendByZero I z)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ dwOp Γ I p.1 p.2) (z, lam) := by
  unfold dwOp
  have hP : ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ groupOrthProj p.1) (z, lam) :=
    (continuousAt_groupOrthProj hz).comp continuous_fst.continuousAt
  have hQ := continuousAt_woodburyQ Γ hz hlam
  have hK := continuousAt_woodburyK Γ hz hlam
  have hS : ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ sqrtBlockScale p.1) (z, lam) :=
    (continuous_sqrtBlockScale.comp continuous_fst).continuousAt
  have hT : ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ woodburyT Γ I p.1 p.2) (z, lam) := by
    unfold woodburyT
    exact continuousAt_const.sub (hP.clm_comp (hQ.clm_comp hP))
  have hTinv : ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ (woodburyT Γ I p.1 p.2).inverse)
      (z, lam) :=
    continuousAt_clm_inverse_comp hT (woodburyT_isInvertible Γ hz hN hlam)
  exact hS.clm_comp
    ((continuousAt_const.add (hQ.clm_comp (hP.clm_comp (hTinv.clm_comp hP)))).clm_comp hK)

/-- `(z, λ) ↦ dlamVec Γ I z λ` is jointly continuous at every `(z, λ)` with nonvanishing blocks
on `I`, nullspace condition `(N)`, and `λ ≥ 0` (including `λ = 0`). -/
theorem continuousAt_dlamVec [Fintype ι] (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {z : GroupSubspace n I} (hz : ∀ i : I, z i ≠ 0)
    (hN : SatisfiesNullspaceCondition Γ I (extendByZero I z)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ dlamVec Γ I p.1 p.2) (z, lam) := by
  unfold dlamVec
  let mp : GroupSubspace n I →L[ℝ] H :=
    ((groupOpRestrict Γ I).adjoint).moorePenrose (groupOpRestrict_adjoint_isClosed_range Γ I)
  have hvec : ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ mp (groupSignOn p.1)) (z, lam) :=
    mp.continuous.continuousAt.comp
      ((continuousAt_groupSignOn hz).comp continuous_fst.continuousAt)
  exact ((continuousAt_dwOp Γ hz hN hlam).clm_apply hvec).neg

/-- Operator-norm difference bound for `kktSolFDeriv` in terms of `dlamVec` and `dwOp`. -/
theorem norm_kktSolFDeriv_sub_le (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (z₁ z₂ : GroupSubspace n I) (lam₁ lam₂ : ℝ) :
    ‖kktSolFDeriv Γ I z₁ lam₁ - kktSolFDeriv Γ I z₂ lam₂‖ ≤
      ‖dlamVec Γ I z₁ lam₁ - dlamVec Γ I z₂ lam₂‖ + ‖dwOp Γ I z₁ lam₁ - dwOp Γ I z₂ lam₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨dlam, dw⟩ ↦ ?_
  have h1 : |dlam| ≤ ‖(dlam, dw)‖ := by
    simp [Real.norm_eq_abs]
  have h2 : ‖dw‖ ≤ ‖(dlam, dw)‖ := le_max_right ‖dlam‖ ‖dw‖
  have hdiff : (kktSolFDeriv Γ I z₁ lam₁ - kktSolFDeriv Γ I z₂ lam₂) (dlam, dw) =
      dlam • (dlamVec Γ I z₁ lam₁ - dlamVec Γ I z₂ lam₂) +
        (dwOp Γ I z₁ lam₁ - dwOp Γ I z₂ lam₂) dw := by
    simp only [sub_apply, kktSolFDeriv_apply, smul_sub]
    abel
  calc
    ‖(kktSolFDeriv Γ I z₁ lam₁ - kktSolFDeriv Γ I z₂ lam₂) (dlam, dw)‖
        = ‖dlam • (dlamVec Γ I z₁ lam₁ - dlamVec Γ I z₂ lam₂) +
            (dwOp Γ I z₁ lam₁ - dwOp Γ I z₂ lam₂) dw‖ := by rw [hdiff]
    _ ≤ ‖dlam • (dlamVec Γ I z₁ lam₁ - dlamVec Γ I z₂ lam₂)‖ +
          ‖(dwOp Γ I z₁ lam₁ - dwOp Γ I z₂ lam₂) dw‖ := norm_add_le _ _
    _ ≤ |dlam| * ‖dlamVec Γ I z₁ lam₁ - dlamVec Γ I z₂ lam₂‖ +
          ‖dwOp Γ I z₁ lam₁ - dwOp Γ I z₂ lam₂‖ * ‖dw‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(dlam, dw)‖ * ‖dlamVec Γ I z₁ lam₁ - dlamVec Γ I z₂ lam₂‖ +
          ‖dwOp Γ I z₁ lam₁ - dwOp Γ I z₂ lam₂‖ * ‖(dlam, dw)‖ := by gcongr
    _ = (‖dlamVec Γ I z₁ lam₁ - dlamVec Γ I z₂ lam₂‖ +
          ‖dwOp Γ I z₁ lam₁ - dwOp Γ I z₂ lam₂‖) * ‖(dlam, dw)‖ := by ring

/-- `(z, λ) ↦ kktSolFDeriv Γ I z λ` is jointly continuous at every `(z, λ)` with nonvanishing
blocks on `I`, nullspace condition `(N)`, and `λ ≥ 0` (including `λ = 0`). -/
theorem continuousAt_kktSolFDeriv [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) (hN : SatisfiesNullspaceCondition Γ I (extendByZero I z))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousAt (fun p : GroupSubspace n I × ℝ ↦ kktSolFDeriv Γ I p.1 p.2) (z, lam) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp (continuousAt_dlamVec Γ hz hN hlam)
    (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp (continuousAt_dwOp Γ hz hN hlam)
    (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩
  rw [dist_eq_norm]
  have hd1 : ‖dlamVec Γ I p.1 p.2 - dlamVec Γ I z lam‖ < ε / 2 := by
    simpa only [dist_eq_norm] using h1 (lt_of_lt_of_le hp (min_le_left _ _))
  have hd2 : ‖dwOp Γ I p.1 p.2 - dwOp Γ I z lam‖ < ε / 2 := by
    simpa only [dist_eq_norm] using h2 (lt_of_lt_of_le hp (min_le_right _ _))
  linarith [norm_kktSolFDeriv_sub_le Γ I p.1 z p.2 lam]

end WoodburyContinuity

end

end Papers.arxiv_2311_09928
