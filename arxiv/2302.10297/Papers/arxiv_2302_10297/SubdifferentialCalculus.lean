module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Bilal Moustaid, Mohamed Laghdir,
   Issam Dali, Ahmed Rikouane, "Sequential Henig proper optimality conditions for multiobjective
   fractional programming problems via sequential proper subdifferential calculus",
   arXiv:2302.10297, https://arxiv.org/abs/2302.10297. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Papers.arxiv_2302_10297.ConeScalarization
public import Papers.arxiv_2302_10297.ConjugateCalculus

/-!
# Sequential Henig Subdifferential Calculus for Sums and Compositions

This module formalizes Section 3 of Moustaid, Laghdir, Dali, and Rikouane
(`arXiv:2302.10297v1`): the `L²` product space `ProdL2 X Y = WithLp 2 (X × Y)`, its dual
decomposition `prodStrongDualEquiv`, preservation of reflexivity (`reflexive_prodL2`), the
auxiliary mappings `auxF`, `auxG`, `auxH` on `ProdL2 X Y`, the conjugate epigraph
characterizations of their scalarizations, and the sequential Henig proper subdifferential
calculus rule for `∑ i, f i + g ∘ h` on reflexive Banach spaces without constraint
qualifications.

## Main declarations

* `Papers.«arxiv-2302.10297».ProdL2`, `Papers.«arxiv-2302.10297».prodStrongDualEquiv`,
  `Papers.«arxiv-2302.10297».reflexive_prodL2`: `L²` product space, continuous linear dual
  decomposition `StrongDual ℝ (ProdL2 X Y) ≃L[ℝ] StrongDual ℝ X × StrongDual ℝ Y`, and
  reflexivity of `ProdL2 X Y`.
* `Papers.«arxiv-2302.10297».auxF`, `Papers.«arxiv-2302.10297».auxG`,
  `Papers.«arxiv-2302.10297».auxH`: auxiliary product mappings `F_i(x, y) = f_i(x)`,
  `G(x, y) = g(y)`, and `H(x, y) = δ^v_{epi h}(x, y)`, together with their properness, cone
  convexity, and strict-star cone lower semicontinuity.
* `Papers.«arxiv-2302.10297».auxF_conjEpigraph_iff`,
  `Papers.«arxiv-2302.10297».auxG_conjEpigraph_iff`,
  `Papers.«arxiv-2302.10297».auxH_conjEpigraph_iff`: conjugate epigraph formulas for the
  scalarizations of `auxF`, `auxG`, and `auxH`.
* `Papers.«arxiv-2302.10297».mem_henigSubdifferential_sum_add_vecComp_iff`,
  `Papers.«arxiv-2302.10297».mem_henigSubdifferential_sum_add_vecComp_iff_of_two_le`: sequential
  Henig proper subdifferential characterization of `∑ i, f i + vecComp g h` on reflexive Banach
  spaces.

## Source correspondence

Read against `Sequential_Henig_proper_optimality_conditions__1_.tex`
(`arXiv:2302.10297v1`, lines 261–387):

* Lines 262–266: `ProdL2`, `norm_prodL2_toLp`, `prodStrongDualEquiv`, `reflexive_prodL2`.
* Lines 271–288: `auxF`, `auxG`, `auxH`, and their properness, cone-convexity, and strict-star
  lower-semicontinuity properties.
* `\label{lemma1}` (lines 289–315): `auxF_conjEpigraph_iff`, `auxG_conjEpigraph_iff`,
  `auxH_conjEpigraph_iff`.
* `\label{theorem1}` (lines 319–387): `mem_henigSubdifferential_sum_add_vecComp_iff` and
  `mem_henigSubdifferential_sum_add_vecComp_iff_of_two_le`.
-/

namespace Papers.arxiv_2302_10297

open Set Topology Filter
open scoped Pointwise

public section

universe u v w

/-! ### `L²` product space, dual decomposition, and reflexivity -/
section ProdL2Space

/-- The `L²` product space `WithLp 2 (X × Y)` endowed with the norm
`‖(x, y)‖ = √(‖x‖ ^ 2 + ‖y‖ ^ 2)`. -/
abbrev ProdL2 (X : Type u) (Y : Type v) := WithLp 2 (X × Y)

/-- Explicit Euclidean product norm formula on `ProdL2 X Y`. -/
theorem norm_prodL2_toLp {X : Type u} {Y : Type v}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] (x : X) (y : Y) :
    ‖(WithLp.toLp 2 (x, y) : ProdL2 X Y)‖ = Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simpa using WithLp.prod_norm_eq_of_L2 (WithLp.toLp 2 (x, y) : ProdL2 X Y)

section DualEquiv

variable {X : Type u} {Y : Type v}
variable [SeminormedAddCommGroup X] [NormedSpace ℝ X]
variable [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma opNorm_comp_fstL_le (xStar : StrongDual ℝ X) :
    ‖xStar.comp (WithLp.fstL 2 ℝ X Y)‖ ≤ ‖xStar‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg xStar) fun z ↦ ?_
  have hfst : ‖WithLp.fstL 2 ℝ X Y z‖ ≤ ‖z‖ := by
    rw [WithLp.prod_norm_eq_of_L2 z]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  calc ‖xStar (WithLp.fstL 2 ℝ X Y z)‖
      ≤ ‖xStar‖ * ‖WithLp.fstL 2 ℝ X Y z‖ := xStar.le_opNorm _
    _ ≤ ‖xStar‖ * ‖z‖ := mul_le_mul_of_nonneg_left hfst (norm_nonneg xStar)

private lemma opNorm_comp_sndL_le (yStar : StrongDual ℝ Y) :
    ‖yStar.comp (WithLp.sndL 2 ℝ X Y)‖ ≤ ‖yStar‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg yStar) fun z ↦ ?_
  have hsnd : ‖WithLp.sndL 2 ℝ X Y z‖ ≤ ‖z‖ := by
    rw [WithLp.prod_norm_eq_of_L2 z]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  calc ‖yStar (WithLp.sndL 2 ℝ X Y z)‖
      ≤ ‖yStar‖ * ‖WithLp.sndL 2 ℝ X Y z‖ := yStar.le_opNorm _
    _ ≤ ‖yStar‖ * ‖z‖ := mul_le_mul_of_nonneg_left hsnd (norm_nonneg yStar)

private noncomputable def prodStrongDualForward :
    StrongDual ℝ (ProdL2 X Y) →L[ℝ] StrongDual ℝ X × StrongDual ℝ Y :=
  LinearMap.mkContinuous
    { toFun := fun ℓ ↦ (ℓ.comp (WithLp.inlL 2 ℝ X Y), ℓ.comp (WithLp.inrL 2 ℝ X Y))
      map_add' := fun ℓ₁ ℓ₂ ↦ by ext x <;> simp
      map_smul' := fun c ℓ ↦ by ext x <;> simp }
    1
    (fun ℓ ↦ by
      rw [one_mul, Prod.norm_def, max_le_iff]
      refine ⟨ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓ) fun x ↦ ?_,
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓ) fun y ↦ ?_⟩
      · calc ‖ℓ (WithLp.inlL 2 ℝ X Y x)‖ ≤ ‖ℓ‖ * ‖WithLp.inlL 2 ℝ X Y x‖ := ℓ.le_opNorm _
          _ = ‖ℓ‖ * ‖x‖ := by rw [WithLp.inlL_apply, WithLp.norm_toLp_fst]
      · calc ‖ℓ (WithLp.inrL 2 ℝ X Y y)‖ ≤ ‖ℓ‖ * ‖WithLp.inrL 2 ℝ X Y y‖ := ℓ.le_opNorm _
          _ = ‖ℓ‖ * ‖y‖ := by rw [WithLp.inrL_apply, WithLp.norm_toLp_snd])

private noncomputable def prodStrongDualInverse :
    StrongDual ℝ X × StrongDual ℝ Y →L[ℝ] StrongDual ℝ (ProdL2 X Y) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ p.1.comp (WithLp.fstL 2 ℝ X Y) + p.2.comp (WithLp.sndL 2 ℝ X Y)
      map_add' := fun p q ↦ by
        ext z
        simp only [Prod.fst_add, Prod.snd_add, add_apply, ContinuousLinearMap.comp_apply]; ring
      map_smul' := fun c p ↦ by
        ext z
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_apply, add_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul]
        ring }
    2
    (fun p ↦ by
      have h1 := opNorm_comp_fstL_le (Y := Y) p.1
      have h2 := opNorm_comp_sndL_le (X := X) p.2
      have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
      calc ‖p.1.comp (WithLp.fstL 2 ℝ X Y) + p.2.comp (WithLp.sndL 2 ℝ X Y)‖
          ≤ ‖p.1.comp (WithLp.fstL 2 ℝ X Y)‖ + ‖p.2.comp (WithLp.sndL 2 ℝ X Y)‖ := norm_add_le _ _
        _ ≤ ‖p.1‖ + ‖p.2‖ := add_le_add h1 h2
        _ ≤ 2 * ‖p‖ := by linarith)

/-- Continuous linear equivalence `StrongDual ℝ (ProdL2 X Y) ≃L[ℝ] StrongDual ℝ X × StrongDual ℝ Y`
decomposing each continuous linear functional on `ProdL2 X Y` into its restrictions to the two
factors. -/
noncomputable def prodStrongDualEquiv :
    StrongDual ℝ (ProdL2 X Y) ≃L[ℝ] StrongDual ℝ X × StrongDual ℝ Y where
  toLinearEquiv :=
    { toFun := fun ℓ ↦ (ℓ.comp (WithLp.inlL 2 ℝ X Y), ℓ.comp (WithLp.inrL 2 ℝ X Y))
      invFun := fun p ↦ p.1.comp (WithLp.fstL 2 ℝ X Y) + p.2.comp (WithLp.sndL 2 ℝ X Y)
      map_add' := fun ℓ₁ ℓ₂ ↦ by ext x <;> simp
      map_smul' := fun c ℓ ↦ by ext x <;> simp
      left_inv := fun ℓ ↦ by
        ext z
        have hz : WithLp.inlL 2 ℝ X Y (WithLp.fstL 2 ℝ X Y z) +
            WithLp.inrL 2 ℝ X Y (WithLp.sndL 2 ℝ X Y z) = z :=
          DFunLike.congr_fun (WithLp.inlL_comp_fstL_add_inrL_comp_sndL 2 ℝ X Y) z
        simp only [add_apply, ContinuousLinearMap.comp_apply, ← map_add, hz]
      right_inv := fun p ↦ by
        rcases p with ⟨xStar, yStar⟩
        ext x <;> simp }
  continuous_toFun := prodStrongDualForward.continuous
  continuous_invFun := prodStrongDualInverse.continuous

/-- Unfolding lemma for `prodStrongDualEquiv`. -/
theorem prodStrongDualEquiv_def (ℓ : StrongDual ℝ (ProdL2 X Y)) :
    prodStrongDualEquiv ℓ = (ℓ.comp (WithLp.inlL 2 ℝ X Y), ℓ.comp (WithLp.inrL 2 ℝ X Y)) := by
  unfold prodStrongDualEquiv
  rfl

/-- First component of `prodStrongDualEquiv ℓ`. -/
@[simp]
theorem prodStrongDualEquiv_apply_fst (ℓ : StrongDual ℝ (ProdL2 X Y)) :
    (prodStrongDualEquiv ℓ).1 = ℓ.comp (WithLp.inlL 2 ℝ X Y) := by
  unfold prodStrongDualEquiv
  rfl

/-- Second component of `prodStrongDualEquiv ℓ`. -/
@[simp]
theorem prodStrongDualEquiv_apply_snd (ℓ : StrongDual ℝ (ProdL2 X Y)) :
    (prodStrongDualEquiv ℓ).2 = ℓ.comp (WithLp.inrL 2 ℝ X Y) := by
  unfold prodStrongDualEquiv
  rfl

/-- Inverse formula for `prodStrongDualEquiv`. -/
@[simp]
theorem prodStrongDualEquiv_symm_apply (p : StrongDual ℝ X × StrongDual ℝ Y) :
    prodStrongDualEquiv.symm p =
      p.1.comp (WithLp.fstL 2 ℝ X Y) + p.2.comp (WithLp.sndL 2 ℝ X Y) := by
  unfold prodStrongDualEquiv
  rfl

/-- Pointwise evaluation of `prodStrongDualEquiv.symm (xStar, yStar)` on `ProdL2 X Y`. -/
theorem prodStrongDualEquiv_symm_apply_eval (p : StrongDual ℝ X × StrongDual ℝ Y)
    (z : ProdL2 X Y) :
    prodStrongDualEquiv.symm p z = p.1 (WithLp.ofLp z).1 + p.2 (WithLp.ofLp z).2 := by
  rw [prodStrongDualEquiv_symm_apply]
  rfl

/-- Operator norm bound for the first component of `prodStrongDualEquiv ℓ`. -/
theorem opNorm_prodStrongDualEquiv_fst_le (ℓ : StrongDual ℝ (ProdL2 X Y)) :
    ‖(prodStrongDualEquiv ℓ).1‖ ≤ ‖ℓ‖ := by
  rw [prodStrongDualEquiv_apply_fst]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓ) fun x ↦ ?_
  calc ‖ℓ (WithLp.inlL 2 ℝ X Y x)‖
      ≤ ‖ℓ‖ * ‖WithLp.inlL 2 ℝ X Y x‖ := ℓ.le_opNorm _
    _ = ‖ℓ‖ * ‖x‖ := by rw [WithLp.inlL_apply, WithLp.norm_toLp_fst]

/-- Operator norm bound for the second component of `prodStrongDualEquiv ℓ`. -/
theorem opNorm_prodStrongDualEquiv_snd_le (ℓ : StrongDual ℝ (ProdL2 X Y)) :
    ‖(prodStrongDualEquiv ℓ).2‖ ≤ ‖ℓ‖ := by
  rw [prodStrongDualEquiv_apply_snd]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓ) fun y ↦ ?_
  calc ‖ℓ (WithLp.inrL 2 ℝ X Y y)‖
      ≤ ‖ℓ‖ * ‖WithLp.inrL 2 ℝ X Y y‖ := ℓ.le_opNorm _
    _ = ‖ℓ‖ * ‖y‖ := by rw [WithLp.inrL_apply, WithLp.norm_toLp_snd]

/-- Operator norm bound for `prodStrongDualEquiv.symm (xStar, yStar)`. -/
theorem opNorm_prodStrongDualEquiv_symm_le (xStar : StrongDual ℝ X) (yStar : StrongDual ℝ Y) :
    ‖prodStrongDualEquiv.symm (xStar, yStar)‖ ≤ ‖xStar‖ + ‖yStar‖ := by
  rw [prodStrongDualEquiv_symm_apply]
  calc ‖xStar.comp (WithLp.fstL 2 ℝ X Y) + yStar.comp (WithLp.sndL 2 ℝ X Y)‖
      ≤ ‖xStar.comp (WithLp.fstL 2 ℝ X Y)‖ + ‖yStar.comp (WithLp.sndL 2 ℝ X Y)‖ :=
        norm_add_le _ _
    _ ≤ ‖xStar‖ + ‖yStar‖ :=
        add_le_add (opNorm_comp_fstL_le xStar) (opNorm_comp_sndL_le yStar)

end DualEquiv

/-- If `X` and `Y` are reflexive real normed spaces, then `ProdL2 X Y` is reflexive. -/
theorem reflexive_prodL2 {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ (ProdL2 X Y)) := by
  refine ⟨(NormedSpace.inclusionInDoubleDualLi ℝ (E := ProdL2 X Y)).injective, fun Φ ↦ ?_⟩
  let Φ₁ : StrongDual ℝ (StrongDual ℝ X) :=
    Φ.comp (prodStrongDualEquiv.symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ (StrongDual ℝ X) (StrongDual ℝ Y))
  let Φ₂ : StrongDual ℝ (StrongDual ℝ Y) :=
    Φ.comp (prodStrongDualEquiv.symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (StrongDual ℝ X) (StrongDual ℝ Y))
  obtain ⟨x, hx⟩ := hreflX.2 Φ₁
  obtain ⟨y, hy⟩ := hreflY.2 Φ₂
  refine ⟨WithLp.toLp 2 (x, y), ?_⟩
  ext ℓ
  have hℓ : ℓ = prodStrongDualEquiv.symm (prodStrongDualEquiv ℓ) :=
    (prodStrongDualEquiv.symm_apply_apply ℓ).symm
  have hsplit : prodStrongDualEquiv.symm (prodStrongDualEquiv ℓ) =
      prodStrongDualEquiv.symm ((prodStrongDualEquiv ℓ).1, 0) +
        prodStrongDualEquiv.symm (0, (prodStrongDualEquiv ℓ).2) := by
    ext z
    simp only [prodStrongDualEquiv_symm_apply_eval, prodStrongDualEquiv_apply_fst,
      prodStrongDualEquiv_apply_snd, add_apply, ContinuousLinearMap.comp_apply,
      WithLp.inlL_apply, WithLp.inrL_apply, zero_apply, add_zero, zero_add]
  have hx_eval : (prodStrongDualEquiv ℓ).1 x =
      Φ (prodStrongDualEquiv.symm ((prodStrongDualEquiv ℓ).1, 0)) := by
    have h1 := DFunLike.congr_fun hx (prodStrongDualEquiv ℓ).1
    simpa [Φ₁, NormedSpace.dual_def] using h1
  have hy_eval : (prodStrongDualEquiv ℓ).2 y =
      Φ (prodStrongDualEquiv.symm (0, (prodStrongDualEquiv ℓ).2)) := by
    have h2 := DFunLike.congr_fun hy (prodStrongDualEquiv ℓ).2
    simpa [Φ₂, NormedSpace.dual_def] using h2
  calc NormedSpace.inclusionInDoubleDual ℝ (ProdL2 X Y) (WithLp.toLp 2 (x, y)) ℓ
      = ℓ (WithLp.toLp 2 (x, y)) := rfl
    _ = prodStrongDualEquiv.symm (prodStrongDualEquiv ℓ) (WithLp.toLp 2 (x, y)) := by
        rw [← hℓ]
    _ = (prodStrongDualEquiv ℓ).1 x + (prodStrongDualEquiv ℓ).2 y := by
        rw [prodStrongDualEquiv_symm_apply_eval]
    _ = Φ (prodStrongDualEquiv.symm ((prodStrongDualEquiv ℓ).1, 0)) +
          Φ (prodStrongDualEquiv.symm (0, (prodStrongDualEquiv ℓ).2)) := by
        rw [hx_eval, hy_eval]
    _ = Φ (prodStrongDualEquiv.symm ((prodStrongDualEquiv ℓ).1, 0) +
          prodStrongDualEquiv.symm (0, (prodStrongDualEquiv ℓ).2)) := (map_add Φ _ _).symm
    _ = Φ ℓ := by rw [← hsplit, ← hℓ]

end ProdL2Space

/-! ### Auxiliary product mappings `auxF`, `auxG`, and `auxH` -/
section AuxiliaryMappings

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The first-coordinate lifting `F(x, y) := f(x)` of `f : X → WithTop Z` to `ProdL2 X Y`. -/
def auxF (f : X → WithTop Z) (p : ProdL2 X Y) : WithTop Z :=
  f (WithLp.ofLp p).1

/-- Unfolding lemma for `auxF`. -/
theorem auxF_def (f : X → WithTop Z) (p : ProdL2 X Y) :
    auxF f p = f (WithLp.ofLp p).1 := by
  unfold auxF
  rfl

/-- Evaluation of `auxF f` at `WithLp.toLp 2 (x, y)`. -/
@[simp]
theorem auxF_apply (f : X → WithTop Z) (x : X) (y : Y) :
    auxF f (WithLp.toLp 2 (x, y)) = f x := by
  unfold auxF
  rfl

/-- The second-coordinate lifting `G(x, y) := g(y)` of `g : Y → WithTop Z` to `ProdL2 X Y`. -/
def auxG (g : Y → WithTop Z) (p : ProdL2 X Y) : WithTop Z :=
  g (WithLp.ofLp p).2

/-- Unfolding lemma for `auxG`. -/
theorem auxG_def (g : Y → WithTop Z) (p : ProdL2 X Y) :
    auxG g p = g (WithLp.ofLp p).2 := by
  unfold auxG
  rfl

/-- Evaluation of `auxG g` at `WithLp.toLp 2 (x, y)`. -/
@[simp]
theorem auxG_apply (g : Y → WithTop Z) (x : X) (y : Y) :
    auxG g (WithLp.toLp 2 (x, y)) = g y := by
  unfold auxG
  rfl

/-- The epigraph vector-indicator mapping `H(x, y) := δ^v_{epi h}(x, y)` on `ProdL2 X Y`. -/
noncomputable def auxH [AddCommGroup Y] [Module ℝ Y] [Zero Z]
    (KY : PointedCone ℝ Y) (h : X → WithTop Y) (p : ProdL2 X Y) : WithTop Z :=
  vecIndicator (vecEpigraph KY h) (WithLp.ofLp p)

/-- Unfolding lemma for `auxH`. -/
theorem auxH_def [AddCommGroup Y] [Module ℝ Y] [Zero Z]
    (KY : PointedCone ℝ Y) (h : X → WithTop Y) (p : ProdL2 X Y) :
    (auxH KY h p : WithTop Z) = vecIndicator (vecEpigraph KY h) (WithLp.ofLp p) := by
  unfold auxH
  rfl

/-- Evaluation of `auxH KY h` at `WithLp.toLp 2 (x, y)`. -/
@[simp]
theorem auxH_apply [AddCommGroup Y] [Module ℝ Y] [Zero Z]
    (KY : PointedCone ℝ Y) (h : X → WithTop Y) (x : X) (y : Y) :
    (auxH KY h (WithLp.toLp 2 (x, y)) : WithTop Z) = vecIndicator (vecEpigraph KY h) (x, y) := by
  unfold auxH
  rfl

private lemma vecScalarize_comp {α : Type*} {β : Type*} {Z : Type w}
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (φ : β → WithTop Z) (u : α → β) (a : α) :
    vecScalarize zStar (fun x ↦ φ (u x)) a = vecScalarize zStar φ (u a) := by
  cases h : φ (u a) with
  | top =>
    rw [vecScalarize_apply_top zStar (fun x ↦ φ (u x)) h, vecScalarize_apply_top zStar φ h]
  | coe z =>
    rw [vecScalarize_apply_coe zStar (fun x ↦ φ (u x)) h, vecScalarize_apply_coe zStar φ h]

/-- Scalarization of `auxF f` evaluates `vecScalarize zStar f` on the first coordinate. -/
@[simp]
theorem vecScalarize_auxF [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (f : X → WithTop Z) (p : ProdL2 X Y) :
    vecScalarize zStar (auxF (Y := Y) f) p = vecScalarize zStar f (WithLp.ofLp p).1 := by
  unfold auxF
  exact vecScalarize_comp zStar f (fun q : ProdL2 X Y ↦ (WithLp.ofLp q).1) p

/-- Scalarization of `auxG g` evaluates `vecScalarize zStar g` on the second coordinate. -/
@[simp]
theorem vecScalarize_auxG [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (g : Y → WithTop Z) (p : ProdL2 X Y) :
    vecScalarize zStar (auxG (X := X) g) p = vecScalarize zStar g (WithLp.ofLp p).2 := by
  unfold auxG
  exact vecScalarize_comp zStar g (fun q : ProdL2 X Y ↦ (WithLp.ofLp q).2) p

/-- Scalarization of `auxH KY h` equals the extended-real indicator of `vecEpigraph KY h`. -/
@[simp]
theorem vecScalarize_auxH [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (KY : PointedCone ℝ Y) (h : X → WithTop Y) (p : ProdL2 X Y) :
    vecScalarize zStar (auxH (Z := Z) KY h) p =
      TauCeti.erealIndicator (vecEpigraph KY h) (WithLp.ofLp p) := by
  unfold auxH
  rw [vecScalarize_comp]
  exact congrFun (vecScalarize_vecIndicator zStar (vecEpigraph KY h)) (WithLp.ofLp p)

/-- Scalarization of `vecComp g h` at `x` when `h x = (y : WithTop Y)`. -/
@[simp]
theorem vecScalarize_vecComp_apply_coe [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (g : Y → WithTop Z) (h : X → WithTop Y)
    {x : X} {y : Y} (hx : h x = (y : WithTop Y)) :
    vecScalarize zStar (vecComp g h) x = vecScalarize zStar g y := by
  cases hg : g y with
  | top =>
    have hcomp : vecComp g h x = ⊤ := by rw [vecComp_apply_coe g h hx, hg]
    rw [vecScalarize_apply_top zStar (vecComp g h) hcomp, vecScalarize_apply_top zStar g hg]
  | coe z =>
    have hcomp : vecComp g h x = (z : WithTop Z) := by rw [vecComp_apply_coe g h hx, hg]
    rw [vecScalarize_apply_coe zStar (vecComp g h) hcomp, vecScalarize_apply_coe zStar g hg]

/-- Properness of `auxF f` when `f` is proper and `Y` is inhabited (`[Zero Y]`). -/
theorem isVecProper_auxF [Zero Y] {f : X → WithTop Z} (hf : IsVecProper f) :
    IsVecProper (auxF (Y := Y) f) := by
  rw [isVecProper_iff] at hf ⊢
  obtain ⟨x₀, hx₀⟩ := hf
  rw [mem_vecDom_iff] at hx₀
  refine ⟨WithLp.toLp 2 (x₀, 0), ?_⟩
  rwa [mem_vecDom_iff, auxF_apply]

/-- `KZ`-convexity of `auxF f` when `f` is `KZ`-convex. -/
theorem isConeConvex_auxF [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] {KZ : PointedCone ℝ Z} {f : X → WithTop Z}
    (hf : IsConeConvex KZ f) :
    IsConeConvex KZ (auxF (Y := Y) f) := by
  rw [isConeConvex_iff] at hf ⊢
  intro p₁ p₂ a b ha hb hab
  rw [auxF_def, auxF_def, auxF_def]
  exact hf ha hb hab

/-- Strict-star `KZ`-lower semicontinuity of `auxF f` when `f` is strict-star
`KZ`-lower semicontinuous. -/
theorem isStrictStarConeLsc_auxF [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    {KZ : PointedCone ℝ Z} {f : X → WithTop Z} (hf : IsStrictStarConeLsc KZ f) :
    IsStrictStarConeLsc KZ (auxF (Y := Y) f) := by
  rw [isStrictStarConeLsc_iff] at hf ⊢
  intro zStar hzStar
  have heq : vecScalarize zStar (auxF (Y := Y) f) =
      (vecScalarize zStar f) ∘ (fun p : ProdL2 X Y ↦ (WithLp.ofLp p).1) := by
    ext p
    exact vecScalarize_auxF zStar f p
  rw [heq]
  exact (hf zStar hzStar).comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 X Y))

/-- Properness of `auxG g` when `g` is proper and `X` is inhabited (`[Zero X]`). -/
theorem isVecProper_auxG [Zero X] {g : Y → WithTop Z} (hg : IsVecProper g) :
    IsVecProper (auxG (X := X) g) := by
  rw [isVecProper_iff] at hg ⊢
  obtain ⟨y₀, hy₀⟩ := hg
  rw [mem_vecDom_iff] at hy₀
  refine ⟨WithLp.toLp 2 (0, y₀), ?_⟩
  rwa [mem_vecDom_iff, auxG_apply]

/-- `KZ`-convexity of `auxG g` when `g` is `KZ`-convex. -/
theorem isConeConvex_auxG [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] {KZ : PointedCone ℝ Z} {g : Y → WithTop Z}
    (hg : IsConeConvex KZ g) :
    IsConeConvex KZ (auxG (X := X) g) := by
  rw [isConeConvex_iff] at hg ⊢
  intro p₁ p₂ a b ha hb hab
  rw [auxG_def, auxG_def, auxG_def]
  exact hg ha hb hab

/-- Strict-star `KZ`-lower semicontinuity of `auxG g` when `g` is strict-star
`KZ`-lower semicontinuous. -/
theorem isStrictStarConeLsc_auxG [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    {KZ : PointedCone ℝ Z} {g : Y → WithTop Z} (hg : IsStrictStarConeLsc KZ g) :
    IsStrictStarConeLsc KZ (auxG (X := X) g) := by
  rw [isStrictStarConeLsc_iff] at hg ⊢
  intro zStar hzStar
  have heq : vecScalarize zStar (auxG (X := X) g) =
      (vecScalarize zStar g) ∘ (fun p : ProdL2 X Y ↦ (WithLp.ofLp p).2) := by
    ext p
    exact vecScalarize_auxG zStar g p
  rw [heq]
  exact (hg zStar hzStar).comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 X Y))

/-- The cone epigraph `vecEpigraph KY h` is convex whenever `h` is `KY`-convex. -/
theorem convex_vecEpigraph [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {KY : PointedCone ℝ Y} {h : X → WithTop Y} (hh : IsConeConvex KY h) :
    Convex ℝ (vecEpigraph KY h) := by
  rw [isConeConvex_iff] at hh
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ a b ha hb hab
  simp only [mem_vecEpigraph_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨w₁, hw₁, hle₁⟩
  rcases hp₂ with ⟨w₂, hw₂, hle₂⟩
  have hcomb := hh (x₁ := x₁) (x₂ := x₂) ha hb hab
  rw [hw₁, hw₂, extConeSmul_coe, extConeSmul_coe, ← WithTop.coe_add] at hcomb
  cases hw : h (a • x₁ + b • x₂) with
  | top => simp [hw] at hcomb
  | coe w =>
    rw [hw, coe_extConeLe_coe_iff, coneLe_iff] at hcomb
    rw [coneLe_iff] at hle₁ hle₂
    refine ⟨w, rfl, ?_⟩
    rw [coneLe_iff]
    have hident : (a • y₁ + b • y₂) - w =
        a • (y₁ - w₁) + b • (y₂ - w₂) + ((a • w₁ + b • w₂) - w) := by
      simp only [smul_sub]
      abel
    simp only [Prod.snd_add, Prod.smul_snd]
    rw [hident]
    exact KY.add_mem (KY.add_mem (KY.smul_mem ha hle₁) (KY.smul_mem hb hle₂)) hcomb

/-- Properness of `auxH KY h` when `h` is proper. -/
theorem isVecProper_auxH [AddCommGroup Y] [Module ℝ Y] [Zero Z]
    {KY : PointedCone ℝ Y} {h : X → WithTop Y} (hh : IsVecProper h) :
    IsVecProper (auxH (Z := Z) KY h) := by
  rw [isVecProper_iff] at hh ⊢
  obtain ⟨x₀, hx₀⟩ := hh
  rw [mem_vecDom_iff] at hx₀
  obtain ⟨y₀, hy₀⟩ := WithTop.ne_top_iff_exists.mp hx₀
  refine ⟨WithLp.toLp 2 (x₀, y₀), ?_⟩
  have hmem : (x₀, y₀) ∈ vecEpigraph KY h := by
    rw [mem_vecEpigraph_iff]
    exact ⟨y₀, hy₀.symm, coneLe_refl KY y₀⟩
  rw [mem_vecDom_iff, auxH_apply, vecIndicator_of_mem hmem]
  exact WithTop.coe_ne_top

/-- `KZ`-convexity of `auxH KY h` when `h` is `KY`-convex. -/
theorem isConeConvex_auxH [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    (KY : PointedCone ℝ Y) (KZ : PointedCone ℝ Z) {h : X → WithTop Y}
    (hh : IsConeConvex KY h) :
    IsConeConvex KZ (auxH (Z := Z) KY h) := by
  have hconv_pre : Convex ℝ ((WithLp.ofLp : ProdL2 X Y → X × Y) ⁻¹' vecEpigraph KY h) :=
    (convex_vecEpigraph hh).linear_preimage (WithLp.linearEquiv 2 ℝ (X × Y)).toLinearMap
  have heq : auxH (Z := Z) KY h =
      vecIndicator ((WithLp.ofLp : ProdL2 X Y → X × Y) ⁻¹' vecEpigraph KY h) := by
    ext p
    rw [auxH_def (Z := Z)]
    by_cases hp : WithLp.ofLp p ∈ vecEpigraph KY h <;> simp [hp]
  rw [heq]
  exact isConeConvex_vecIndicator KZ hconv_pre

/-- Strict-star `KZ`-lower semicontinuity of `auxH KY h` when `h` is `KY`-epi-closed. -/
theorem isStrictStarConeLsc_auxH [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (KY : PointedCone ℝ Y) (KZ : PointedCone ℝ Z) {h : X → WithTop Y}
    (hh : IsConeEpiClosed KY h) :
    IsStrictStarConeLsc KZ (auxH (Z := Z) KY h) := by
  rw [isConeEpiClosed_iff] at hh
  rw [isStrictStarConeLsc_iff]
  intro zStar _
  have heq : vecScalarize zStar (auxH (Z := Z) KY h) =
      TauCeti.erealIndicator ((WithLp.ofLp : ProdL2 X Y → X × Y) ⁻¹' vecEpigraph KY h) := by
    ext p
    rw [vecScalarize_auxH]
    by_cases hp : WithLp.ofLp p ∈ vecEpigraph KY h <;> simp [hp]
  rw [heq, TauCeti.lowerSemicontinuous_erealIndicator_iff]
  exact hh.preimage (WithLp.prod_continuous_ofLp 2 X Y)

end AuxiliaryMappings

/-! ### Lemma 1 (`\label{lemma1}`): Conjugate epigraphs of scalarized auxiliary mappings -/
section AuxiliaryConjugateEpigraphs

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [SeminormedAddCommGroup X] [NormedSpace ℝ X]
variable [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]

private lemma prodStrongDualEquiv_eval (ℓ : StrongDual ℝ (ProdL2 X Y)) (p : ProdL2 X Y) :
    ℓ p = (prodStrongDualEquiv ℓ).1 (WithLp.ofLp p).1 +
      (prodStrongDualEquiv ℓ).2 (WithLp.ofLp p).2 := by
  have h : ℓ p = prodStrongDualEquiv.symm (prodStrongDualEquiv ℓ) p :=
    congrArg (fun φ ↦ φ p) (prodStrongDualEquiv.symm_apply_apply ℓ).symm
  rw [h, prodStrongDualEquiv_symm_apply_eval]

private lemma exists_pos_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {φ : StrongDual ℝ E} (h : φ ≠ 0) : ∃ v : E, 0 < φ v := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp h
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact ⟨-v, by rw [map_neg, neg_pos]; exact hlt⟩
  · exact ⟨v, hgt⟩

/-- Conjugate epigraph characterization for `vecScalarize zStar (auxF f)` (Lemma 1(i)). -/
theorem auxF_conjEpigraph_iff {f : X → WithTop Z} (hf : IsVecProper f)
    (zStar : StrongDual ℝ Z) (ℓ : StrongDual ℝ (ProdL2 X Y)) (s : ℝ) :
    (ℓ, s) ∈ conjEpigraph (vecScalarize zStar (auxF (Y := Y) f)) ↔
      ((prodStrongDualEquiv ℓ).1, s) ∈ conjEpigraph (vecScalarize zStar f) ∧
        (prodStrongDualEquiv ℓ).2 = 0 := by
  rw [isVecProper_iff] at hf
  obtain ⟨x₀, hx₀⟩ := hf
  rw [mem_vecDom_iff] at hx₀
  obtain ⟨z₀, hz₀⟩ := WithTop.ne_top_iff_exists.mp hx₀
  replace hz₀ := hz₀.symm
  rw [mem_conjEpigraph_iff, mem_conjEpigraph_iff]
  constructor
  · intro hle
    have hy0 : (prodStrongDualEquiv ℓ).2 = 0 := by
      by_contra hne
      obtain ⟨y₁, hy₁⟩ := exists_pos_of_ne_zero hne
      set t : ℝ := max 0 ((s + zStar z₀ - (prodStrongDualEquiv ℓ).1 x₀ + 1) /
        (prodStrongDualEquiv ℓ).2 y₁)
      have hsub := TauCeti.sub_le_fenchelConjugate
        (topDualPairing ℝ (ProdL2 X Y)).flip (vecScalarize zStar (auxF (Y := Y) f))
        (WithLp.toLp 2 (x₀, t • y₁)) ℓ
      have hℓ_eval : ℓ (WithLp.toLp 2 (x₀, t • y₁)) =
          (prodStrongDualEquiv ℓ).1 x₀ + t * (prodStrongDualEquiv ℓ).2 y₁ := by
        rw [prodStrongDualEquiv_eval]; simp [map_smul, smul_eq_mul]
      have hval : vecScalarize zStar (auxF (Y := Y) f) (WithLp.toLp 2 (x₀, t • y₁)) =
          (zStar z₀ : EReal) := by
        rw [vecScalarize_auxF, WithLp.ofLp_toLp, vecScalarize_apply_coe zStar f hz₀]
      rw [LinearMap.flip_apply, topDualPairing_apply, hℓ_eval, hval, ← EReal.coe_sub] at hsub
      have hle_real : (prodStrongDualEquiv ℓ).1 x₀ + t * (prodStrongDualEquiv ℓ).2 y₁ -
          zStar z₀ ≤ s := EReal.coe_le_coe_iff.mp (hsub.trans hle)
      have hprod := (div_le_iff₀ hy₁).mp (le_max_right 0
        ((s + zStar z₀ - (prodStrongDualEquiv ℓ).1 x₀ + 1) / (prodStrongDualEquiv ℓ).2 y₁))
      linarith
    refine ⟨?_, hy0⟩
    refine TauCeti.fenchelConjugate_le (topDualPairing ℝ X).flip fun x ↦ ?_
    have hsub := TauCeti.sub_le_fenchelConjugate
      (topDualPairing ℝ (ProdL2 X Y)).flip (vecScalarize zStar (auxF (Y := Y) f))
      (WithLp.toLp 2 (x, (0 : Y))) ℓ
    have hℓ_eval : ℓ (WithLp.toLp 2 (x, (0 : Y))) = (prodStrongDualEquiv ℓ).1 x := rfl
    rw [LinearMap.flip_apply, topDualPairing_apply, hℓ_eval, vecScalarize_auxF,
      WithLp.ofLp_toLp] at hsub
    exact hsub.trans hle
  · rintro ⟨hxle, hy0⟩
    refine TauCeti.fenchelConjugate_le (topDualPairing ℝ (ProdL2 X Y)).flip fun p ↦ ?_
    have hℓ_eval : ℓ p = (prodStrongDualEquiv ℓ).1 (WithLp.ofLp p).1 := by
      rw [prodStrongDualEquiv_eval, hy0]; simp
    have hsub := TauCeti.sub_le_fenchelConjugate
      (topDualPairing ℝ X).flip (vecScalarize zStar f) (WithLp.ofLp p).1
      (prodStrongDualEquiv ℓ).1
    rw [LinearMap.flip_apply, topDualPairing_apply, hℓ_eval, vecScalarize_auxF]
    exact hsub.trans hxle

/-- Conjugate epigraph characterization for `vecScalarize zStar (auxG g)` (Lemma 1(ii)). -/
theorem auxG_conjEpigraph_iff {g : Y → WithTop Z} (hg : IsVecProper g)
    (zStar : StrongDual ℝ Z) (ℓ : StrongDual ℝ (ProdL2 X Y)) (s : ℝ) :
    (ℓ, s) ∈ conjEpigraph (vecScalarize zStar (auxG (X := X) g)) ↔
      (prodStrongDualEquiv ℓ).1 = 0 ∧
        ((prodStrongDualEquiv ℓ).2, s) ∈ conjEpigraph (vecScalarize zStar g) := by
  rw [isVecProper_iff] at hg
  obtain ⟨y₀, hy₀⟩ := hg
  rw [mem_vecDom_iff] at hy₀
  obtain ⟨z₀, hz₀⟩ := WithTop.ne_top_iff_exists.mp hy₀
  replace hz₀ := hz₀.symm
  rw [mem_conjEpigraph_iff, mem_conjEpigraph_iff]
  constructor
  · intro hle
    have hx0 : (prodStrongDualEquiv ℓ).1 = 0 := by
      by_contra hne
      obtain ⟨x₁, hx₁⟩ := exists_pos_of_ne_zero hne
      set t : ℝ := max 0 ((s + zStar z₀ - (prodStrongDualEquiv ℓ).2 y₀ + 1) /
        (prodStrongDualEquiv ℓ).1 x₁)
      have hsub := TauCeti.sub_le_fenchelConjugate
        (topDualPairing ℝ (ProdL2 X Y)).flip (vecScalarize zStar (auxG (X := X) g))
        (WithLp.toLp 2 (t • x₁, y₀)) ℓ
      have hℓ_eval : ℓ (WithLp.toLp 2 (t • x₁, y₀)) =
          t * (prodStrongDualEquiv ℓ).1 x₁ + (prodStrongDualEquiv ℓ).2 y₀ := by
        rw [prodStrongDualEquiv_eval]; simp [map_smul, smul_eq_mul]
      have hval : vecScalarize zStar (auxG (X := X) g) (WithLp.toLp 2 (t • x₁, y₀)) =
          (zStar z₀ : EReal) := by
        rw [vecScalarize_auxG, WithLp.ofLp_toLp, vecScalarize_apply_coe zStar g hz₀]
      rw [LinearMap.flip_apply, topDualPairing_apply, hℓ_eval, hval, ← EReal.coe_sub] at hsub
      have hle_real : t * (prodStrongDualEquiv ℓ).1 x₁ + (prodStrongDualEquiv ℓ).2 y₀ -
          zStar z₀ ≤ s := EReal.coe_le_coe_iff.mp (hsub.trans hle)
      have hprod := (div_le_iff₀ hx₁).mp (le_max_right 0
        ((s + zStar z₀ - (prodStrongDualEquiv ℓ).2 y₀ + 1) / (prodStrongDualEquiv ℓ).1 x₁))
      linarith
    refine ⟨hx0, ?_⟩
    refine TauCeti.fenchelConjugate_le (topDualPairing ℝ Y).flip fun y ↦ ?_
    have hsub := TauCeti.sub_le_fenchelConjugate
      (topDualPairing ℝ (ProdL2 X Y)).flip (vecScalarize zStar (auxG (X := X) g))
      (WithLp.toLp 2 ((0 : X), y)) ℓ
    have hℓ_eval : ℓ (WithLp.toLp 2 ((0 : X), y)) = (prodStrongDualEquiv ℓ).2 y := rfl
    rw [LinearMap.flip_apply, topDualPairing_apply, hℓ_eval, vecScalarize_auxG,
      WithLp.ofLp_toLp] at hsub
    exact hsub.trans hle
  · rintro ⟨hx0, hyle⟩
    refine TauCeti.fenchelConjugate_le (topDualPairing ℝ (ProdL2 X Y)).flip fun p ↦ ?_
    have hℓ_eval : ℓ p = (prodStrongDualEquiv ℓ).2 (WithLp.ofLp p).2 := by
      rw [prodStrongDualEquiv_eval, hx0]; simp
    have hsub := TauCeti.sub_le_fenchelConjugate
      (topDualPairing ℝ Y).flip (vecScalarize zStar g) (WithLp.ofLp p).2
      (prodStrongDualEquiv ℓ).2
    rw [LinearMap.flip_apply, topDualPairing_apply, hℓ_eval, vecScalarize_auxG]
    exact hsub.trans hyle

/-- Conjugate epigraph characterization for `vecScalarize zStar (auxH KY h)` (Lemma 1(iii)). -/
theorem auxH_conjEpigraph_iff {KY : PointedCone ℝ Y} {h : X → WithTop Y} (hh : IsVecProper h)
    (zStar : StrongDual ℝ Z) (ℓ : StrongDual ℝ (ProdL2 X Y)) (s : ℝ) :
    (ℓ, s) ∈ conjEpigraph (vecScalarize zStar (auxH KY h)) ↔
      -(prodStrongDualEquiv ℓ).2 ∈ dualCone KY ∧
        ((prodStrongDualEquiv ℓ).1, s) ∈
          conjEpigraph (vecScalarize (-(prodStrongDualEquiv ℓ).2) h) := by
  rw [isVecProper_iff] at hh
  obtain ⟨x₀, hx₀⟩ := hh
  rw [mem_vecDom_iff] at hx₀
  obtain ⟨w₀, hw₀⟩ := WithTop.ne_top_iff_exists.mp hx₀
  replace hw₀ := hw₀.symm
  rw [mem_conjEpigraph_iff, mem_conjEpigraph_iff]
  constructor
  · intro hle
    have hy_cone : -(prodStrongDualEquiv ℓ).2 ∈ dualCone KY := by
      rw [mem_dualCone_iff]
      intro k hk
      by_contra hlt
      push Not at hlt
      have hk_pos : 0 < (prodStrongDualEquiv ℓ).2 k := by
        simpa using hlt
      set t : ℝ := max 0 ((s - (prodStrongDualEquiv ℓ).1 x₀ - (prodStrongDualEquiv ℓ).2 w₀ + 1) /
        (prodStrongDualEquiv ℓ).2 k)
      have ht_nonneg : 0 ≤ t := le_max_left _ _
      have hepi : (x₀, w₀ + t • k) ∈ vecEpigraph KY h :=
        mem_vecEpigraph_iff.2
          ⟨w₀, hw₀, by rw [coneLe_iff, add_sub_cancel_left]; exact KY.smul_mem ht_nonneg hk⟩
      have hsub := TauCeti.sub_le_fenchelConjugate
        (topDualPairing ℝ (ProdL2 X Y)).flip (vecScalarize zStar (auxH KY h))
        (WithLp.toLp 2 (x₀, w₀ + t • k)) ℓ
      have hℓ_eval : ℓ (WithLp.toLp 2 (x₀, w₀ + t • k)) =
          (prodStrongDualEquiv ℓ).1 x₀ + (prodStrongDualEquiv ℓ).2 w₀ +
            t * (prodStrongDualEquiv ℓ).2 k := by
        rw [prodStrongDualEquiv_eval]; simp only [map_add, map_smul, smul_eq_mul]; ring
      have hval : vecScalarize zStar (auxH KY h) (WithLp.toLp 2 (x₀, w₀ + t • k)) = 0 := by
        rw [vecScalarize_auxH, WithLp.ofLp_toLp, TauCeti.erealIndicator_of_mem hepi]
      rw [LinearMap.flip_apply, topDualPairing_apply, hℓ_eval, hval, sub_zero] at hsub
      have hle_real : (prodStrongDualEquiv ℓ).1 x₀ + (prodStrongDualEquiv ℓ).2 w₀ +
          t * (prodStrongDualEquiv ℓ).2 k ≤ s :=
        EReal.coe_le_coe_iff.mp (hsub.trans hle)
      have hprod := (div_le_iff₀ hk_pos).mp (le_max_right 0
        ((s - (prodStrongDualEquiv ℓ).1 x₀ - (prodStrongDualEquiv ℓ).2 w₀ + 1) /
          (prodStrongDualEquiv ℓ).2 k))
      linarith
    refine ⟨hy_cone, ?_⟩
    refine TauCeti.fenchelConjugate_le (topDualPairing ℝ X).flip fun x ↦ ?_
    cases hx : h x with
    | top => simp [hx]
    | coe w =>
      have hepi : (x, w) ∈ vecEpigraph KY h := mem_vecEpigraph_iff.2 ⟨w, hx, coneLe_refl KY w⟩
      have hsub := TauCeti.sub_le_fenchelConjugate
        (topDualPairing ℝ (ProdL2 X Y)).flip (vecScalarize zStar (auxH KY h))
        (WithLp.toLp 2 (x, w)) ℓ
      have hval : vecScalarize zStar (auxH KY h) (WithLp.toLp 2 (x, w)) = 0 := by
        rw [vecScalarize_auxH, WithLp.ofLp_toLp, TauCeti.erealIndicator_of_mem hepi]
      rw [LinearMap.flip_apply, topDualPairing_apply, prodStrongDualEquiv_eval, WithLp.ofLp_toLp,
        hval, sub_zero] at hsub
      rw [LinearMap.flip_apply, topDualPairing_apply, vecScalarize_apply_coe _ _ hx,
        ← EReal.coe_sub]
      have heq : (prodStrongDualEquiv ℓ).1 x - (-(prodStrongDualEquiv ℓ).2) w =
          (prodStrongDualEquiv ℓ).1 x + (prodStrongDualEquiv ℓ).2 w := by simp [sub_eq_add_neg]
      rw [heq]
      exact hsub.trans hle
  · rintro ⟨hy_cone, hxle⟩
    rw [mem_dualCone_iff] at hy_cone
    refine TauCeti.fenchelConjugate_le (topDualPairing ℝ (ProdL2 X Y)).flip fun p ↦ ?_
    by_cases hepi : WithLp.ofLp p ∈ vecEpigraph KY h
    · rw [mem_vecEpigraph_iff] at hepi
      rcases hepi with ⟨w, hw, hle_w⟩
      have hepi_mem : WithLp.ofLp p ∈ vecEpigraph KY h := mem_vecEpigraph_iff.2 ⟨w, hw, hle_w⟩
      rw [coneLe_iff] at hle_w
      have hnonneg : 0 ≤ (-(prodStrongDualEquiv ℓ).2) ((WithLp.ofLp p).2 - w) :=
        hy_cone _ hle_w
      simp only [neg_apply, map_sub, sub_nonneg] at hnonneg
      have hsub := TauCeti.sub_le_fenchelConjugate
        (topDualPairing ℝ X).flip (vecScalarize (-(prodStrongDualEquiv ℓ).2) h)
        (WithLp.ofLp p).1 (prodStrongDualEquiv ℓ).1
      rw [LinearMap.flip_apply, topDualPairing_apply,
        vecScalarize_apply_coe _ _ hw, ← EReal.coe_sub] at hsub
      have hval : vecScalarize zStar (auxH KY h) p = 0 := by
        rw [vecScalarize_auxH, TauCeti.erealIndicator_of_mem hepi_mem]
      rw [LinearMap.flip_apply, topDualPairing_apply, prodStrongDualEquiv_eval, hval, sub_zero]
      have hmono : (((prodStrongDualEquiv ℓ).1 (WithLp.ofLp p).1 +
          (prodStrongDualEquiv ℓ).2 (WithLp.ofLp p).2 : ℝ) : EReal) ≤
          (((prodStrongDualEquiv ℓ).1 (WithLp.ofLp p).1 -
            (-(prodStrongDualEquiv ℓ).2) w : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        simp only [neg_apply, sub_neg_eq_add]
        linarith
      exact hmono.trans (hsub.trans hxle)
    · have hval : vecScalarize zStar (auxH KY h) p = ⊤ := by
        rw [vecScalarize_auxH, TauCeti.erealIndicator_of_notMem hepi]
      rw [LinearMap.flip_apply, topDualPairing_apply, hval, EReal.sub_top]
      exact bot_le

end AuxiliaryConjugateEpigraphs

/-! ### Theorem 5 (`\label{theorem1}`): Sequential Henig subdifferential calculus -/
section SequentialSubdifferentialCalculus

private theorem isConeConvex_add {X : Type u} {Z : Type w}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    {KZ : PointedCone ℝ Z} {f₁ f₂ : X → WithTop Z}
    (hf₁ : IsConeConvex KZ f₁) (hf₂ : IsConeConvex KZ f₂) :
    IsConeConvex KZ (fun x ↦ f₁ x + f₂ x) := by
  rw [isConeConvex_iff] at hf₁ hf₂ ⊢
  intro x₁ x₂ a b ha hb hab
  have h1 := hf₁ (x₁ := x₁) (x₂ := x₂) ha hb hab
  have h2 := hf₂ (x₁ := x₁) (x₂ := x₂) ha hb hab
  have hsum := extConeLe_add h1 h2
  have hrearr : (extConeSmul a (f₁ x₁) + extConeSmul b (f₁ x₂)) +
      (extConeSmul a (f₂ x₁) + extConeSmul b (f₂ x₂)) =
      extConeSmul a (f₁ x₁ + f₂ x₁) + extConeSmul b (f₁ x₂ + f₂ x₂) := by
    rw [extConeSmul_add, extConeSmul_add]
    abel
  rwa [hrearr] at hsum

private theorem isConeConvex_sum {X : Type u} {Z : Type w}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    {KZ : PointedCone ℝ Z} {m : ℕ} {f : Fin m → X → WithTop Z}
    (hf : ∀ i, IsConeConvex KZ (f i)) :
    IsConeConvex KZ (fun x ↦ ∑ i, f i x) := by
  induction m with
  | zero =>
    rw [isConeConvex_iff]
    intro x₁ x₂ a b ha hb hab
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    change extConeLe KZ ((0 : Z) : WithTop Z)
      (extConeSmul a ((0 : Z) : WithTop Z) + extConeSmul b ((0 : Z) : WithTop Z))
    rw [extConeSmul_coe, extConeSmul_coe, ← WithTop.coe_add, coe_extConeLe_coe_iff]
    simp
  | succ k ih =>
    have heq : (fun x ↦ ∑ i : Fin (k + 1), f i x) =
        fun x ↦ (∑ i : Fin k, f i.castSucc x) + f (Fin.last k) x := by
      ext x
      exact Fin.sum_univ_castSucc (fun i ↦ f i x)
    rw [heq]
    exact isConeConvex_add (ih fun i ↦ hf i.castSucc) (hf (Fin.last k))

private theorem vecScalarize_add {X : Type u} {Z : Type w}
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (f₁ f₂ : X → WithTop Z) (x : X) :
    vecScalarize zStar (fun y ↦ f₁ y + f₂ y) x =
      vecScalarize zStar f₁ x + vecScalarize zStar f₂ x := by
  cases hx₁ : f₁ x with
  | top =>
    have htop : (fun y ↦ f₁ y + f₂ y) x = ⊤ := by simp [hx₁]
    rw [vecScalarize_apply_top zStar (fun y ↦ f₁ y + f₂ y) htop,
      vecScalarize_apply_top zStar f₁ hx₁,
      EReal.top_add_of_ne_bot (vecScalarize_ne_bot zStar f₂ x)]
  | coe z₁ =>
    cases hx₂ : f₂ x with
    | top =>
      have htop : (fun y ↦ f₁ y + f₂ y) x = ⊤ := by simp [hx₁, hx₂]
      rw [vecScalarize_apply_top zStar (fun y ↦ f₁ y + f₂ y) htop,
        vecScalarize_apply_top zStar f₂ hx₂,
        EReal.add_top_of_ne_bot (vecScalarize_ne_bot zStar f₁ x)]
    | coe z₂ =>
      have hcoe : (fun y ↦ f₁ y + f₂ y) x = ((z₁ + z₂ : Z) : WithTop Z) := by
        simp [hx₁, hx₂, ← WithTop.coe_add]
      rw [vecScalarize_apply_coe zStar (fun y ↦ f₁ y + f₂ y) hcoe,
        vecScalarize_apply_coe zStar f₁ hx₁,
        vecScalarize_apply_coe zStar f₂ hx₂, map_add, EReal.coe_add]

private theorem vecScalarize_sum {X : Type u} {Z : Type w}
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) {m : ℕ} (f : Fin m → X → WithTop Z) (x : X) :
    vecScalarize zStar (fun y ↦ ∑ i, f i y) x = ∑ i, vecScalarize zStar (f i) x := by
  induction m with
  | zero =>
    have hzero : (fun y ↦ ∑ i : Fin 0, f i y) = fun _ ↦ ((0 : Z) : WithTop Z) := by
      ext y
      simp
    rw [hzero, vecScalarize_apply_coe zStar (fun _ ↦ ((0 : Z) : WithTop Z)) rfl]
    simp
  | succ k ih =>
    simp only [Fin.sum_univ_castSucc]
    rw [vecScalarize_add, ih (fun i ↦ f i.castSucc)]

private lemma coe_finset_sum_ereal {α : Type*} (s : Finset α) (u : α → ℝ) :
    (∑ i ∈ s, (u i : EReal)) = ((∑ i ∈ s, u i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private theorem isProper_vecScalarize {X : Type u} {Z : Type w}
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) {f : X → WithTop Z} (hf : IsVecProper f) :
    TauCeti.IsProper (vecScalarize zStar f) := by
  rw [isVecProper_iff] at hf
  obtain ⟨x₀, hx₀⟩ := hf
  rw [mem_vecDom_iff] at hx₀
  exact TauCeti.isProper_iff.2
    ⟨vecScalarize_ne_bot zStar f, x₀, by rwa [ne_eq, vecScalarize_eq_top_iff]⟩

private theorem convex_epigraph_vecScalarize {X : Type u} {Z : Type w}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    {KZ : PointedCone ℝ Z} {zStar : StrongDual ℝ Z} (hzStar : zStar ∈ dualCone KZ)
    {f : X → WithTop Z} (hf : IsConeConvex KZ f) :
    Convex ℝ {p : X × ℝ | vecScalarize zStar f p.1 ≤ (p.2 : EReal)} := by
  rw [mem_dualCone_iff] at hzStar
  rw [isConeConvex_iff] at hf
  rintro ⟨x₁, t₁⟩ hp₁ ⟨x₂, t₂⟩ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  cases hx₁ : f x₁ with
  | top =>
    rw [vecScalarize_apply_top zStar f hx₁] at hp₁
    exact False.elim (EReal.coe_ne_top t₁ (top_le_iff.1 hp₁))
  | coe w₁ =>
    cases hx₂ : f x₂ with
    | top =>
      rw [vecScalarize_apply_top zStar f hx₂] at hp₂
      exact False.elim (EReal.coe_ne_top t₂ (top_le_iff.1 hp₂))
    | coe w₂ =>
      rw [vecScalarize_apply_coe zStar f hx₁, EReal.coe_le_coe_iff] at hp₁
      rw [vecScalarize_apply_coe zStar f hx₂, EReal.coe_le_coe_iff] at hp₂
      have hcomb := hf (x₁ := x₁) (x₂ := x₂) ha hb hab
      rw [hx₁, hx₂, extConeSmul_coe, extConeSmul_coe, ← WithTop.coe_add] at hcomb
      cases hx : f (a • x₁ + b • x₂) with
      | top => simp [hx] at hcomb
      | coe w =>
        rw [hx, coe_extConeLe_coe_iff, coneLe_iff] at hcomb
        have hnonneg := hzStar _ hcomb
        simp only [map_sub, map_add, map_smul, smul_eq_mul, sub_nonneg] at hnonneg
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [vecScalarize_apply_coe zStar f hx, EReal.coe_le_coe_iff]
        nlinarith

private theorem vecScalarize_le_of_extConeLe {X : Type u} {Z : Type w}
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    {KZ : PointedCone ℝ Z} {zStar : StrongDual ℝ Z} (hzStar : zStar ∈ dualCone KZ)
    {f₁ f₂ : X → WithTop Z} {x₁ x₂ : X} (hle : extConeLe KZ (f₁ x₁) (f₂ x₂)) :
    vecScalarize zStar f₁ x₁ ≤ vecScalarize zStar f₂ x₂ := by
  rw [mem_dualCone_iff] at hzStar
  cases hx₂ : f₂ x₂ with
  | top => simp [hx₂]
  | coe w₂ =>
    rw [hx₂] at hle
    cases hx₁ : f₁ x₁ with
    | top => simp [hx₁] at hle
    | coe w₁ =>
      rw [hx₁, coe_extConeLe_coe_iff, coneLe_iff] at hle
      have hnonneg := hzStar _ hle
      simp only [map_sub, sub_nonneg] at hnonneg
      rw [vecScalarize_apply_coe zStar f₁ hx₁, vecScalarize_apply_coe zStar f₂ hx₂,
        EReal.coe_le_coe_iff]
      exact hnonneg

private theorem mem_subdifferential_iff_mem_conjEpigraph {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {φ : E → EReal} {p₀ : E} {r₀ : ℝ} (hr₀ : φ p₀ = (r₀ : EReal)) (ℓ : StrongDual ℝ E) :
    ℓ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip φ p₀ ↔
      (ℓ, ℓ p₀ - r₀) ∈ conjEpigraph φ := by
  refine ⟨fun h ↦ mem_conjEpigraph_of_mem_subdifferential h hr₀, fun h ↦ ?_⟩
  rw [mem_subdifferential_iff_fenchelConjugate_add_eq, hr₀]
  rw [mem_conjEpigraph_iff, EReal.coe_sub] at h
  have hge := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ E).flip φ p₀ ℓ
  rw [LinearMap.flip_apply, topDualPairing_apply, hr₀] at hge
  have hsub_add : (ℓ p₀ : EReal) - (r₀ : EReal) + (r₀ : EReal) = (ℓ p₀ : EReal) :=
    EReal.sub_add_cancel
  have hle' : TauCeti.fenchelConjugate (topDualPairing ℝ E).flip φ ℓ + (r₀ : EReal) ≤
      (ℓ p₀ : EReal) :=
    (add_le_add_left h (r₀ : EReal)).trans_eq hsub_add
  have hge' : (ℓ p₀ : EReal) ≤
      TauCeti.fenchelConjugate (topDualPairing ℝ E).flip φ ℓ + (r₀ : EReal) :=
    hsub_add.symm.trans_le (add_le_add_left hge (r₀ : EReal))
  exact le_antisymm hle' hge'

private noncomputable def tripleProdFn {β : Type*} {m : ℕ}
    (F : Fin m → β) (G H : β) (j : Fin (m + 2)) : β :=
  if h1 : j.val < m then F ⟨j.val, h1⟩
  else if j.val = m then G else H

private lemma tripleProdFn_castSucc {β : Type*} {m : ℕ}
    (F : Fin m → β) (G H : β) (i : Fin m) :
    tripleProdFn F G H i.castSucc.castSucc = F i := by
  unfold tripleProdFn; simp [i.isLt]

private lemma tripleProdFn_last_castSucc {β : Type*} {m : ℕ}
    (F : Fin m → β) (G H : β) :
    tripleProdFn F G H (Fin.last m).castSucc = G := by
  unfold tripleProdFn; simp

private lemma tripleProdFn_last {β : Type*} {m : ℕ}
    (F : Fin m → β) (G H : β) :
    tripleProdFn F G H (Fin.last (m + 1)) = H := by
  unfold tripleProdFn; simp

private theorem subdifferential_sum_add_vecComp_iff_prod {X : Type u} {Y : Type v} {Z : Type w}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    {KZ : PointedCone ℝ Z} {KY : PointedCone ℝ Y} {m : ℕ}
    {f : Fin m → X → WithTop Z} {g : Y → WithTop Z} {h : X → WithTop Y}
    (hg_mono : IsConeMonotone KY KZ g)
    {zStar : StrongDual ℝ Z} (hzStar : zStar ∈ dualCone KZ)
    {xBar : X} {yBar : Y} (hyBar : h xBar = (yBar : WithTop Y))
    (A : X →L[ℝ] Z) :
    zStar.comp A ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip
        (vecScalarize zStar (fun x ↦ ∑ i, f i x + vecComp g h x)) xBar ↔
      prodStrongDualEquiv.symm (zStar.comp A, 0) ∈
        TauCeti.subdifferential (topDualPairing ℝ (ProdL2 X Y)).flip
          (fun p ↦ ∑ i, vecScalarize zStar (auxF (Y := Y) (f i)) p +
            vecScalarize zStar (auxG (X := X) g) p +
            vecScalarize zStar (auxH (Z := Z) KY h) p)
          (WithLp.toLp 2 (xBar, yBar)) := by
  rw [isConeMonotone_iff] at hg_mono
  have hepiBar : (xBar, yBar) ∈ vecEpigraph KY h := by
    rw [mem_vecEpigraph_iff]
    exact ⟨yBar, hyBar, coneLe_refl KY yBar⟩
  have hvalBar :
      (∑ i, vecScalarize zStar (auxF (Y := Y) (f i)) (WithLp.toLp 2 (xBar, yBar)) +
        vecScalarize zStar (auxG (X := X) g) (WithLp.toLp 2 (xBar, yBar)) +
        vecScalarize zStar (auxH (Z := Z) KY h) (WithLp.toLp 2 (xBar, yBar))) =
      vecScalarize zStar (fun x ↦ ∑ i, f i x + vecComp g h x) xBar := by
    rw [vecScalarize_add, vecScalarize_sum]
    have hH0 : vecScalarize zStar (auxH (Z := Z) KY h) (WithLp.toLp 2 (xBar, yBar)) = 0 := by
      rw [vecScalarize_auxH, WithLp.ofLp_toLp, TauCeti.erealIndicator_of_mem hepiBar]
    have hG0 : vecScalarize zStar (auxG (X := X) g) (WithLp.toLp 2 (xBar, yBar)) =
        vecScalarize zStar (vecComp g h) xBar := by
      rw [vecScalarize_vecComp_apply_coe zStar g h hyBar, vecScalarize_auxG, WithLp.ofLp_toLp]
    rw [hH0, add_zero, hG0]
    simp
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff, hvalBar]
  simp only [LinearMap.flip_apply, topDualPairing_apply, ContinuousLinearMap.comp_apply,
    prodStrongDualEquiv_symm_apply_eval, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    zero_apply, add_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨hbot, htop, hle⟩
    refine ⟨hbot, htop, fun p ↦ ?_⟩
    by_cases hepi : WithLp.ofLp p ∈ vecEpigraph KY h
    · rw [mem_vecEpigraph_iff] at hepi
      rcases hepi with ⟨y', hy', hle_y'⟩
      have hepi_mem : WithLp.ofLp p ∈ vecEpigraph KY h := by
        rw [mem_vecEpigraph_iff]
        exact ⟨y', hy', hle_y'⟩
      have hH0 : vecScalarize zStar (auxH (Z := Z) KY h) p = 0 := by
        rw [vecScalarize_auxH, TauCeti.erealIndicator_of_mem hepi_mem]
      have hG_ge : vecScalarize zStar (vecComp g h) (WithLp.ofLp p).1 ≤
          vecScalarize zStar (auxG (X := X) g) p := by
        rw [vecScalarize_vecComp_apply_coe zStar g h hy', vecScalarize_auxG]
        exact vecScalarize_le_of_extConeLe hzStar (hg_mono hle_y')
      have hsum_eq : ∑ i, vecScalarize zStar (auxF (Y := Y) (f i)) p =
          ∑ i, vecScalarize zStar (f i) (WithLp.ofLp p).1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact vecScalarize_auxF zStar (f i) p
      have hle_p := hle (WithLp.ofLp p).1
      rw [vecScalarize_add zStar (fun y ↦ ∑ i, f i y) (vecComp g h) (WithLp.ofLp p).1,
        vecScalarize_sum zStar f (WithLp.ofLp p).1] at hle_p
      rw [hH0, add_zero, hsum_eq]
      exact hle_p.trans (add_le_add_right hG_ge (∑ i, vecScalarize zStar (f i) (WithLp.ofLp p).1))
    · have hHtop : vecScalarize zStar (auxH (Z := Z) KY h) p = ⊤ := by
        rw [vecScalarize_auxH, TauCeti.erealIndicator_of_notMem hepi]
      have hne_bot :
          ∑ i, vecScalarize zStar (auxF (Y := Y) (f i)) p +
            vecScalarize zStar (auxG (X := X) g) p ≠ ⊥ := by
        refine EReal.add_ne_bot_iff.2 ⟨?_, ?_⟩
        · have heq : ∑ i, vecScalarize zStar (auxF (Y := Y) (f i)) p =
              vecScalarize zStar (fun x ↦ ∑ i, f i x) (WithLp.ofLp p).1 := by
            rw [vecScalarize_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact vecScalarize_auxF zStar (f i) p
          rw [heq]
          exact vecScalarize_ne_bot zStar _ _
        · rw [vecScalarize_auxG]
          exact vecScalarize_ne_bot zStar g (WithLp.ofLp p).2
      rw [hHtop, EReal.add_top_of_ne_bot hne_bot]
      exact le_top
  · rintro ⟨hbot, htop, hle⟩
    refine ⟨hbot, htop, fun x ↦ ?_⟩
    cases hx : h x with
    | top =>
      have htop_comp : vecScalarize zStar (vecComp g h) x = ⊤ :=
        vecScalarize_apply_top zStar (vecComp g h) (vecComp_apply_top g h hx)
      have hrhs_top :
          vecScalarize zStar (fun y ↦ ∑ i, f i y + vecComp g h y) x = ⊤ := by
        rw [vecScalarize_add, htop_comp,
          EReal.add_top_of_ne_bot (vecScalarize_ne_bot zStar (fun y ↦ ∑ i, f i y) x)]
      rw [hrhs_top]
      exact le_top
    | coe y =>
      have hepi : (x, y) ∈ vecEpigraph KY h := by
        rw [mem_vecEpigraph_iff]
        exact ⟨y, hx, coneLe_refl KY y⟩
      have hH0 : vecScalarize zStar (auxH (Z := Z) KY h) (WithLp.toLp 2 (x, y)) = 0 := by
        rw [vecScalarize_auxH, WithLp.ofLp_toLp, TauCeti.erealIndicator_of_mem hepi]
      have hle_xy := hle (WithLp.toLp 2 (x, y))
      rw [hH0, add_zero] at hle_xy
      have hrhs_eq :
          vecScalarize zStar (fun z ↦ ∑ i, f i z + vecComp g h z) x =
            ∑ i, vecScalarize zStar (auxF (Y := Y) (f i)) (WithLp.toLp 2 (x, y)) +
              vecScalarize zStar (auxG (X := X) g) (WithLp.toLp 2 (x, y)) := by
        rw [vecScalarize_add, vecScalarize_sum, vecScalarize_vecComp_apply_coe zStar g h hx,
          vecScalarize_auxG, WithLp.ofLp_toLp]
        simp
      rw [hrhs_eq]
      simpa using hle_xy

private lemma mem_finset_sum_fin_iff {α : Type*} [AddCommMonoid α] {m : ℕ}
    (S : Fin m → Set α) (x : α) :
    x ∈ ∑ j, S j ↔ ∃ w : Fin m → α, (∀ j, w j ∈ S j) ∧ ∑ j, w j = x := by
  induction m generalizing x with
  | zero => simp [eq_comm]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Set.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨w', hw', rfl⟩ := (ih (fun i ↦ S i.castSucc) a).1 ha
      exact ⟨Fin.lastCases b w', Fin.lastCases (by simpa using hb) (fun i ↦ by simpa using hw' i),
        by simp [Fin.sum_univ_castSucc]⟩
    · rintro ⟨w, hw, rfl⟩
      rw [Fin.sum_univ_castSucc]
      exact ⟨∑ i, w (Fin.castSucc i),
        (ih (fun i ↦ S (Fin.castSucc i)) _).2
          ⟨fun i ↦ w (Fin.castSucc i), fun i ↦ hw (Fin.castSucc i), rfl⟩,
        w (Fin.last k), hw (Fin.last k), rfl⟩

private lemma sum_prod_mk {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α) (g : ι → β) :
    (∑ i ∈ s, (f i, g i)) = (∑ i ∈ s, f i, ∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem conjEpigraph_sum_prodL2 {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {k : ℕ} (hk : 1 ≤ k) (ψ : Fin k → ProdL2 X Y → EReal)
    (hprop : ∀ j, TauCeti.IsProper (ψ j))
    (hconv : ∀ j, Convex ℝ {q : ProdL2 X Y × ℝ | ψ j q.1 ≤ (q.2 : EReal)})
    (hlsc : ∀ j, LowerSemicontinuous (ψ j))
    (hdom : ∃ p₀, ∀ j, ψ j p₀ ≠ ⊤) :
    conjEpigraph (∑ j, ψ j) = closure (∑ j, conjEpigraph (ψ j)) := by
  have hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ (ProdL2 X Y)) :=
    reflexive_prodL2 hreflX hreflY
  convert conjEpigraph_sum_eq_closure_of_reflexive hrefl hk ψ hprop hconv hlsc hdom

/-- **Sequential Henig subdifferential calculus rule** on reflexive Banach spaces: for `1 ≤ m`,
proper `KZ`-convex strict-star `KZ`-lower semicontinuous mappings `f i : X → WithTop Z`, a proper
`KZ`-convex strict-star `KZ`-lower semicontinuous `(KY, KZ)`-monotone mapping `g : Y → WithTop Z`,
a proper `KY`-convex `KY`-epi-closed mapping `h : X → WithTop Y`, and
`xBar ∈ (⋂ i, vecDom (f i)) ∩ vecDom h ∩ {x | ∃ y, h x = y ∧ y ∈ vecDom g}`, a continuous
linear operator `A : X →L[ℝ] Z` belongs to
`henigSubdifferential KZ (fun x ↦ ∑ i, f i x + vecComp g h x) xBar`
if and only if there exist `zStar ∈ strictDualCone KZ` and sequences in the conjugate epigraphs
of `vecScalarize zStar (f i)`, `vecScalarize zStar g`, and `vecScalarize (-vStar n) h` with
`-vStar n ∈ dualCone KY` satisfying the asymptotic subdifferential and value limits. -/
theorem mem_henigSubdifferential_sum_add_vecComp_iff
    {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {KZ : PointedCone ℝ Z} (hKZ : IsNontrivialCone KZ)
    {KY : PointedCone ℝ Y}
    {m : ℕ} (hm : 1 ≤ m)
    {f : Fin m → X → WithTop Z}
    (hf_prop : ∀ i, IsVecProper (f i))
    (hf_conv : ∀ i, IsConeConvex KZ (f i))
    (hf_lsc : ∀ i, IsStrictStarConeLsc KZ (f i))
    {g : Y → WithTop Z}
    (hg_prop : IsVecProper g)
    (hg_conv : IsConeConvex KZ g)
    (hg_lsc : IsStrictStarConeLsc KZ g)
    (hg_mono : IsConeMonotone KY KZ g)
    {h : X → WithTop Y}
    (hh_prop : IsVecProper h)
    (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h)
    {xBar : X}
    (hxBar : xBar ∈ (⋂ i, vecDom (f i)) ∩ vecDom h ∩
      {x | ∃ y : Y, h x = (y : WithTop Y) ∧ y ∈ vecDom g})
    (A : X →L[ℝ] Z) :
    A ∈ henigSubdifferential KZ (fun x ↦ ∑ i, f i x + vecComp g h x) xBar ↔
      ∃ (zStar : StrongDual ℝ Z)
        (xStar : Fin m → ℕ → StrongDual ℝ X)
        (r : Fin m → ℕ → ℝ)
        (yStar : ℕ → StrongDual ℝ Y)
        (s : ℕ → ℝ)
        (vStar : ℕ → StrongDual ℝ Y)
        (uStar : ℕ → StrongDual ℝ X)
        (t : ℕ → ℝ),
        zStar ∈ strictDualCone KZ ∧
        (∀ i n, (xStar i n, r i n) ∈ conjEpigraph (vecScalarize zStar (f i))) ∧
        (∀ n, (yStar n, s n) ∈ conjEpigraph (vecScalarize zStar g)) ∧
        (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ n, (uStar n, t n) ∈ conjEpigraph (vecScalarize (-vStar n) h)) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + uStar n) atTop (𝓝 (zStar.comp A)) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑ i, r i n + s n + t n) atTop
          (𝓝 (zStar (A xBar) - ∑ i, (vecScalarize zStar (f i) xBar).toReal -
            (vecScalarize zStar (vecComp g h) xBar).toReal)) := by
  have _ := hm
  obtain ⟨⟨hxBar_f, _⟩, yBar, hyBar, hyBar_g⟩ := hxBar
  rw [mem_iInter] at hxBar_f
  rw [mem_vecDom_iff] at hyBar_g
  obtain ⟨gyBar, hgyBar⟩ := WithTop.ne_top_iff_exists.mp hyBar_g
  replace hgyBar := hgyBar.symm
  have hcompBar : vecComp g h xBar = (gyBar : WithTop Z) := by
    rw [vecComp_apply_coe g h hyBar, hgyBar]
  have hdom_sum : xBar ∈ vecDom (fun x ↦ ∑ i, f i x + vecComp g h x) := by
    have hsum_top : (∑ i, f i xBar) ≠ ⊤ := by
      clear * - hxBar_f
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        exact WithTop.add_ne_top.2
          ⟨ih (fun i ↦ hxBar_f i.castSucc), (mem_vecDom_iff).1 (hxBar_f (Fin.last k))⟩
    rw [mem_vecDom_iff, WithTop.add_ne_top]
    exact ⟨hsum_top, by simp [hcompBar]⟩
  have hconv_obj : IsConeConvex KZ (fun x ↦ ∑ i, f i x + vecComp g h x) :=
    isConeConvex_add (isConeConvex_sum hf_conv) (isConeConvex_vecComp hg_conv hg_mono hh_conv)
  rw [henigSubdifferential_eq_biUnion_strictDualCone hKZ hconv_obj hdom_sum, mem_iUnion]
  refine exists_congr fun zStar ↦ ?_
  simp only [mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  by_cases hzStar : zStar ∈ strictDualCone KZ
  · simp only [hzStar, true_and]
    have hzStar_dual : zStar ∈ dualCone KZ := strictDualCone_subset_dualCone KZ hzStar
    rw [subdifferential_sum_add_vecComp_iff_prod hg_mono hzStar_dual hyBar A]
    obtain ⟨ψ, hψ_def⟩ : ∃ ψ : Fin (m + 2) → ProdL2 X Y → EReal,
        ψ = tripleProdFn (fun i ↦ vecScalarize zStar (auxF (Y := Y) (f i)))
          (vecScalarize zStar (auxG (X := X) g))
          (vecScalarize zStar (auxH (Z := Z) KY h)) := ⟨_, rfl⟩
    have hψ_last : ψ (Fin.last (m + 1)) = vecScalarize zStar (auxH (Z := Z) KY h) := by
      rw [hψ_def, tripleProdFn_last]
    have hψ_last_castSucc : ψ (Fin.last m).castSucc = vecScalarize zStar (auxG (X := X) g) := by
      rw [hψ_def, tripleProdFn_last_castSucc]
    have hψ_castSucc : ∀ i : Fin m, ψ i.castSucc.castSucc =
        vecScalarize zStar (auxF (Y := Y) (f i)) := fun i ↦ by
      rw [hψ_def, tripleProdFn_castSucc]
    have hψ_sum : ∑ j, ψ j = fun p ↦
        ∑ i, vecScalarize zStar (auxF (Y := Y) (f i)) p +
          vecScalarize zStar (auxG (X := X) g) p +
          vecScalarize zStar (auxH (Z := Z) KY h) p := by
      ext p
      simp only [Finset.sum_apply, Fin.sum_univ_castSucc, hψ_castSucc, hψ_last_castSucc, hψ_last]
    obtain ⟨pBar, hpBar⟩ : ∃ pBar : ProdL2 X Y, pBar = WithLp.toLp 2 (xBar, yBar) := ⟨_, rfl⟩
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ,
        r₀ = ∑ i, (vecScalarize zStar (f i) xBar).toReal +
          (vecScalarize zStar (vecComp g h) xBar).toReal :=
      ⟨_, rfl⟩
    have hr₀_eq : (∑ j, ψ j) pBar = (r₀ : EReal) := by
      rw [hψ_sum, hpBar, hr₀]
      have hepiBar : (xBar, yBar) ∈ vecEpigraph KY h :=
        mem_vecEpigraph_iff.2 ⟨yBar, hyBar, coneLe_refl KY yBar⟩
      have hH0 : vecScalarize zStar (auxH (Z := Z) KY h) (WithLp.toLp 2 (xBar, yBar)) = 0 := by
        rw [vecScalarize_auxH, WithLp.ofLp_toLp, TauCeti.erealIndicator_of_mem hepiBar]
      have hG_eq : vecScalarize zStar (auxG (X := X) g) (WithLp.toLp 2 (xBar, yBar)) =
          ((vecScalarize zStar (vecComp g h) xBar).toReal : EReal) := by
        rw [vecScalarize_auxG, WithLp.ofLp_toLp, vecScalarize_apply_coe zStar g hgyBar,
          vecScalarize_apply_coe zStar (vecComp g h) hcompBar, EReal.toReal_coe]
      have hF_eq : ∑ i, vecScalarize zStar (auxF (Y := Y) (f i)) (WithLp.toLp 2 (xBar, yBar)) =
          ((∑ i, (vecScalarize zStar (f i) xBar).toReal : ℝ) : EReal) := by
        rw [← coe_finset_sum_ereal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        obtain ⟨zi, hzi⟩ := WithTop.ne_top_iff_exists.mp ((mem_vecDom_iff).1 (hxBar_f i))
        replace hzi := hzi.symm
        rw [vecScalarize_auxF, WithLp.ofLp_toLp, vecScalarize_apply_coe zStar (f i) hzi,
          EReal.toReal_coe]
      dsimp only
      rw [hH0, add_zero, hG_eq, hF_eq, ← EReal.coe_add]
    rw [← hpBar, ← hψ_sum, mem_subdifferential_iff_mem_conjEpigraph hr₀_eq]
    have hprop_ψ : ∀ j, TauCeti.IsProper (ψ j) := by
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_)
      · rw [hψ_last]
        exact isProper_vecScalarize zStar (isVecProper_auxH (Z := Z) hh_prop)
      · rw [hψ_last_castSucc]
        exact isProper_vecScalarize zStar (isVecProper_auxG hg_prop)
      · rw [hψ_castSucc]
        exact isProper_vecScalarize zStar (isVecProper_auxF (hf_prop i))
    have hconv_ψ : ∀ j, Convex ℝ {q : ProdL2 X Y × ℝ | ψ j q.1 ≤ (q.2 : EReal)} := by
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_)
      · rw [hψ_last]
        exact convex_epigraph_vecScalarize hzStar_dual (isConeConvex_auxH (Z := Z) KY KZ hh_conv)
      · rw [hψ_last_castSucc]
        exact convex_epigraph_vecScalarize hzStar_dual (isConeConvex_auxG hg_conv)
      · rw [hψ_castSucc]
        exact convex_epigraph_vecScalarize hzStar_dual (isConeConvex_auxF (hf_conv i))
    have hlsc_ψ : ∀ j, LowerSemicontinuous (ψ j) := by
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_)
      · rw [hψ_last]
        exact (isStrictStarConeLsc_iff KZ _).1
          (isStrictStarConeLsc_auxH (Z := Z) KY KZ hh_epi) zStar hzStar
      · rw [hψ_last_castSucc]
        exact (isStrictStarConeLsc_iff KZ _).1
          (isStrictStarConeLsc_auxG hg_lsc) zStar hzStar
      · rw [hψ_castSucc]
        exact (isStrictStarConeLsc_iff KZ _).1
          (isStrictStarConeLsc_auxF (hf_lsc i)) zStar hzStar
    have hdom_ψ : ∃ p₀, ∀ j, ψ j p₀ ≠ ⊤ := by
      refine ⟨pBar, Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_)⟩
      · have hepiBar : (xBar, yBar) ∈ vecEpigraph KY h :=
          mem_vecEpigraph_iff.2 ⟨yBar, hyBar, coneLe_refl KY yBar⟩
        rw [hψ_last, hpBar, vecScalarize_auxH]
        simp [TauCeti.erealIndicator_of_mem hepiBar]
      · rw [hψ_last_castSucc, hpBar, vecScalarize_auxG, vecScalarize_apply_coe zStar g hgyBar]
        simp
      · rw [hψ_castSucc, hpBar, vecScalarize_auxF, ne_eq, vecScalarize_eq_top_iff]
        exact (mem_vecDom_iff).1 (hxBar_f i)
    rw [conjEpigraph_sum_prodL2 hreflX hreflY (by omega) ψ hprop_ψ hconv_ψ hlsc_ψ hdom_ψ,
      mem_closure_iff_seq_limit]
    obtain ⟨ℓA, hℓA⟩ : ∃ ℓA : StrongDual ℝ (ProdL2 X Y),
        ℓA = prodStrongDualEquiv.symm (zStar.comp A, 0) := ⟨_, rfl⟩
    have htarget : ℓA pBar - r₀ =
        zStar (A xBar) - ∑ i, (vecScalarize zStar (f i) xBar).toReal -
          (vecScalarize zStar (vecComp g h) xBar).toReal := by
      have hℓA_pBar : ℓA pBar = zStar (A xBar) := by simp [hℓA, hpBar]
      rw [hℓA_pBar, hr₀]; ring
    rw [← hℓA, htarget]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq_mem, hq_lim⟩
      have hdecomp : ∀ n, ∃ w : Fin (m + 2) → StrongDual ℝ (ProdL2 X Y) × ℝ,
          (∀ j, w j ∈ conjEpigraph (ψ j)) ∧ ∑ j, w j = q n := fun n ↦
        (mem_finset_sum_fin_iff (fun j ↦ conjEpigraph (ψ j)) (q n)).1 (hq_mem n)
      classical
      choose w hw_epi hw_sum using hdecomp
      have hh_pair := fun n ↦
        (auxH_conjEpigraph_iff hh_prop zStar _ _).1 (hψ_last ▸ hw_epi n (Fin.last (m + 1)))
      refine ⟨fun i n ↦ (prodStrongDualEquiv (w n i.castSucc.castSucc).1).1,
        fun i n ↦ (w n i.castSucc.castSucc).2,
        fun n ↦ (prodStrongDualEquiv (w n (Fin.last m).castSucc).1).2,
        fun n ↦ (w n (Fin.last m).castSucc).2,
        fun n ↦ (prodStrongDualEquiv (w n (Fin.last (m + 1))).1).2,
        fun n ↦ (prodStrongDualEquiv (w n (Fin.last (m + 1))).1).1,
        fun n ↦ (w n (Fin.last (m + 1))).2,
        ?_, ?_, fun n ↦ (hh_pair n).1, fun n ↦ (hh_pair n).2, ?_, ?_, ?_⟩
      · intro i n
        have hi := hw_epi n i.castSucc.castSucc
        rw [hψ_castSucc] at hi
        exact ((auxF_conjEpigraph_iff (hf_prop i) zStar _ _).1 hi).1
      · intro n
        have hg_epi := hw_epi n (Fin.last m).castSucc
        rw [hψ_last_castSucc] at hg_epi
        exact ((auxG_conjEpigraph_iff hg_prop zStar _ _).1 hg_epi).2
      · have hlim1 : Tendsto (fun n ↦ (prodStrongDualEquiv (q n).1).1) atTop
            (𝓝 (prodStrongDualEquiv ℓA).1) :=
          ((continuous_fst.comp prodStrongDualEquiv.continuous).comp continuous_fst).tendsto
            _ |>.comp hq_lim
        have hlim1' : Tendsto (fun n ↦ (prodStrongDualEquiv (q n).1).1) atTop
            (𝓝 (zStar.comp A)) := by
          have h0 : (prodStrongDualEquiv ℓA).1 = zStar.comp A := by
            rw [hℓA, prodStrongDualEquiv.apply_symm_apply]
          rwa [h0] at hlim1
        refine hlim1'.congr fun n ↦ ?_
        have hq1 : (q n).1 = ∑ j, (w n j).1 := by
          have hw_eq : w n = fun j ↦ ((w n j).1, (w n j).2) := rfl
          have h := congrArg Prod.fst (hw_sum n)
          rw [hw_eq, sum_prod_mk] at h
          exact h.symm
        have hsum_fst : (prodStrongDualEquiv (q n).1).1 =
            ∑ i : Fin m, (prodStrongDualEquiv (w n i.castSucc.castSucc).1).1 +
              (prodStrongDualEquiv (w n (Fin.last m).castSucc).1).1 +
              (prodStrongDualEquiv (w n (Fin.last (m + 1))).1).1 := by
          rw [hq1, Fin.sum_univ_castSucc (fun j ↦ (w n j).1),
            Fin.sum_univ_castSucc (fun j ↦ (w n (Fin.castSucc j)).1),
            map_add, map_add, map_sum, Prod.fst_add, Prod.fst_add]
          have hpair_sum :
              (fun i : Fin m ↦ prodStrongDualEquiv (w n i.castSucc.castSucc).1) =
              fun i : Fin m ↦ ((prodStrongDualEquiv (w n i.castSucc.castSucc).1).1,
                (prodStrongDualEquiv (w n i.castSucc.castSucc).1).2) := rfl
          rw [hpair_sum, sum_prod_mk]
        have hg_epi := hw_epi n (Fin.last m).castSucc
        rw [hψ_last_castSucc] at hg_epi
        have hxG0 := ((auxG_conjEpigraph_iff hg_prop zStar _ _).1 hg_epi).1
        rw [hsum_fst, hxG0, add_zero]
      · have hlim2 : Tendsto (fun n ↦ (prodStrongDualEquiv (q n).1).2) atTop
            (𝓝 (prodStrongDualEquiv ℓA).2) :=
          ((continuous_snd.comp prodStrongDualEquiv.continuous).comp continuous_fst).tendsto
            _ |>.comp hq_lim
        have hlim2' : Tendsto (fun n ↦ (prodStrongDualEquiv (q n).1).2) atTop (𝓝 0) := by
          have h0 : (prodStrongDualEquiv ℓA).2 = 0 := by
            rw [hℓA, prodStrongDualEquiv.apply_symm_apply]
          rwa [h0] at hlim2
        refine hlim2'.congr fun n ↦ ?_
        have hq1 : (q n).1 = ∑ j, (w n j).1 := by
          have hw_eq : w n = fun j ↦ ((w n j).1, (w n j).2) := rfl
          have h := congrArg Prod.fst (hw_sum n)
          rw [hw_eq, sum_prod_mk] at h
          exact h.symm
        have hsum_snd : (prodStrongDualEquiv (q n).1).2 =
            ∑ i : Fin m, (prodStrongDualEquiv (w n i.castSucc.castSucc).1).2 +
              (prodStrongDualEquiv (w n (Fin.last m).castSucc).1).2 +
              (prodStrongDualEquiv (w n (Fin.last (m + 1))).1).2 := by
          rw [hq1, Fin.sum_univ_castSucc (fun j ↦ (w n j).1),
            Fin.sum_univ_castSucc (fun j ↦ (w n (Fin.castSucc j)).1),
            map_add, map_add, map_sum, Prod.snd_add, Prod.snd_add]
          have hpair_sum :
              (fun i : Fin m ↦ prodStrongDualEquiv (w n i.castSucc.castSucc).1) =
              fun i : Fin m ↦ ((prodStrongDualEquiv (w n i.castSucc.castSucc).1).1,
                (prodStrongDualEquiv (w n i.castSucc.castSucc).1).2) := rfl
          rw [hpair_sum, sum_prod_mk]
        have hyF0 : ∀ i : Fin m, (prodStrongDualEquiv (w n i.castSucc.castSucc).1).2 = 0 := by
          intro i
          have hi := hw_epi n i.castSucc.castSucc
          rw [hψ_castSucc] at hi
          exact ((auxF_conjEpigraph_iff (hf_prop i) zStar _ _).1 hi).2
        rw [hsum_snd, Finset.sum_eq_zero (fun i _ ↦ hyF0 i), zero_add]
      · have hlim3 : Tendsto (fun n ↦ (q n).2) atTop
            (𝓝 (zStar (A xBar) - ∑ i, (vecScalarize zStar (f i) xBar).toReal -
              (vecScalarize zStar (vecComp g h) xBar).toReal)) :=
          continuous_snd.tendsto _ |>.comp hq_lim
        refine hlim3.congr fun n ↦ ?_
        have hq2 : (q n).2 = ∑ j, (w n j).2 := by
          have hw_eq : w n = fun j ↦ ((w n j).1, (w n j).2) := rfl
          have h := congrArg Prod.snd (hw_sum n)
          rw [hw_eq, sum_prod_mk] at h
          exact h.symm
        rw [hq2, Fin.sum_univ_castSucc (fun j ↦ (w n j).2),
          Fin.sum_univ_castSucc (fun j ↦ (w n (Fin.castSucc j)).2)]
    · rintro ⟨xStar, r, yStar, s, vStar, uStar, t, hx_epi, hy_epi, hv_cone, hu_epi,
        hlim_x, hlim_y, hlim_r⟩
      let q : ℕ → StrongDual ℝ (ProdL2 X Y) × ℝ := fun n ↦
        (∑ i, prodStrongDualEquiv.symm (xStar i n, 0) +
          prodStrongDualEquiv.symm (0, yStar n) +
          prodStrongDualEquiv.symm (uStar n, vStar n),
        ∑ i, r i n + s n + t n)
      refine ⟨q, fun n ↦ ?_, ?_⟩
      · rw [mem_finset_sum_fin_iff]
        refine ⟨tripleProdFn
          (fun i ↦ (prodStrongDualEquiv.symm (xStar i n, 0), r i n))
          (prodStrongDualEquiv.symm (0, yStar n), s n)
          (prodStrongDualEquiv.symm (uStar n, vStar n), t n), ?_, ?_⟩
        · refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_)
          · rw [hψ_last, auxH_conjEpigraph_iff hh_prop, tripleProdFn_last,
              prodStrongDualEquiv.apply_symm_apply]
            exact ⟨hv_cone n, hu_epi n⟩
          · rw [hψ_last_castSucc, auxG_conjEpigraph_iff hg_prop, tripleProdFn_last_castSucc,
              prodStrongDualEquiv.apply_symm_apply]
            exact ⟨rfl, hy_epi n⟩
          · rw [hψ_castSucc, auxF_conjEpigraph_iff (hf_prop i), tripleProdFn_castSucc,
              prodStrongDualEquiv.apply_symm_apply]
            exact ⟨hx_epi i n, rfl⟩
        · simp only [Fin.sum_univ_castSucc, tripleProdFn_castSucc,
            tripleProdFn_last_castSucc, tripleProdFn_last, sum_prod_mk, Prod.mk_add_mk]
          rfl
      · refine Tendsto.prodMk_nhds ?_ hlim_r
        have hpair : Tendsto (fun n ↦ (∑ i, xStar i n + uStar n, yStar n + vStar n)) atTop
            (𝓝 (zStar.comp A, 0)) := hlim_x.prodMk_nhds hlim_y
        have hsymm := prodStrongDualEquiv.symm.continuous.tendsto _ |>.comp hpair
        rw [hℓA]
        refine hsymm.congr fun n ↦ ?_
        have hsum_symm : ∑ i, prodStrongDualEquiv.symm (xStar i n, (0 : StrongDual ℝ Y)) =
            prodStrongDualEquiv.symm (∑ i, xStar i n, 0) := by
          rw [← map_sum, sum_prod_mk, Finset.sum_const_zero]
        simp only [Function.comp_apply, hsum_symm, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  · simp [hzStar]

/-- Corollary of `mem_henigSubdifferential_sum_add_vecComp_iff` for `2 ≤ m` objective summands. -/
theorem mem_henigSubdifferential_sum_add_vecComp_iff_of_two_le
    {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hreflX : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hreflY : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {KZ : PointedCone ℝ Z} (hKZ : IsNontrivialCone KZ)
    {KY : PointedCone ℝ Y}
    {m : ℕ} (hm : 2 ≤ m)
    {f : Fin m → X → WithTop Z}
    (hf_prop : ∀ i, IsVecProper (f i))
    (hf_conv : ∀ i, IsConeConvex KZ (f i))
    (hf_lsc : ∀ i, IsStrictStarConeLsc KZ (f i))
    {g : Y → WithTop Z}
    (hg_prop : IsVecProper g)
    (hg_conv : IsConeConvex KZ g)
    (hg_lsc : IsStrictStarConeLsc KZ g)
    (hg_mono : IsConeMonotone KY KZ g)
    {h : X → WithTop Y}
    (hh_prop : IsVecProper h)
    (hh_conv : IsConeConvex KY h)
    (hh_epi : IsConeEpiClosed KY h)
    {xBar : X}
    (hxBar : xBar ∈ (⋂ i, vecDom (f i)) ∩ vecDom h ∩
      {x | ∃ y : Y, h x = (y : WithTop Y) ∧ y ∈ vecDom g})
    (A : X →L[ℝ] Z) :
    A ∈ henigSubdifferential KZ (fun x ↦ ∑ i, f i x + vecComp g h x) xBar ↔
      ∃ (zStar : StrongDual ℝ Z)
        (xStar : Fin m → ℕ → StrongDual ℝ X)
        (r : Fin m → ℕ → ℝ)
        (yStar : ℕ → StrongDual ℝ Y)
        (s : ℕ → ℝ)
        (vStar : ℕ → StrongDual ℝ Y)
        (uStar : ℕ → StrongDual ℝ X)
        (t : ℕ → ℝ),
        zStar ∈ strictDualCone KZ ∧
        (∀ i n, (xStar i n, r i n) ∈ conjEpigraph (vecScalarize zStar (f i))) ∧
        (∀ n, (yStar n, s n) ∈ conjEpigraph (vecScalarize zStar g)) ∧
        (∀ n, -vStar n ∈ dualCone KY) ∧
        (∀ n, (uStar n, t n) ∈ conjEpigraph (vecScalarize (-vStar n) h)) ∧
        Tendsto (fun n ↦ ∑ i, xStar i n + uStar n) atTop (𝓝 (zStar.comp A)) ∧
        Tendsto (fun n ↦ yStar n + vStar n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑ i, r i n + s n + t n) atTop
          (𝓝 (zStar (A xBar) - ∑ i, (vecScalarize zStar (f i) xBar).toReal -
            (vecScalarize zStar (vecComp g h) xBar).toReal)) :=
  mem_henigSubdifferential_sum_add_vecComp_iff hreflX hreflY hKZ (Nat.le_of_succ_le hm)
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hg_mono hh_prop hh_conv hh_epi hxBar A

end SequentialSubdifferentialCalculus

end

end Papers.arxiv_2302_10297
