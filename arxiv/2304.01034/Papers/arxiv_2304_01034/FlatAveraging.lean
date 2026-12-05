module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Tan, Ming Xu, "Cyclic Finser metrics on
   homogeneous spaces", arXiv:2304.01034, https://arxiv.org/abs/2304.01034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01034.FlatRegularity

import PaperLib.Geometry.Finsler.SecondMoment
import PaperLib.Geometry.Lie.HermitianLieAlgebra.FlatMetric

/-!
# Binet--Legendre Averaging for Flat Finsler Lie Algebras

Averaging argument for flat left-invariant Minkowski norms with constant Berwald connection on a
finite-dimensional real Lie algebra (`arXiv:2304.01034`, Section 3). Under standard Lean axioms,
we prove:

1. A finite-dimensional real metric Lie algebra with vanishing radial curvature `R(u, y) y = 0`
   is flat (`LieAlgebra.IsFlatMetricLieAlgebra`).
2. When `berwaldConnLie F` is constant (`= U`) on `𝔤 \ {0}` and `riemannCurvature F y = 0` for
   all `y ≠ 0`, the one-parameter groups `t ↦ exp (t • U l)` preserve `F`, hence preserve the
   second-moment (Binet--Legendre) inner product `B` induced by `F`. Consequently `U` is the
   metric Levi-Civita connection of `(𝔤, B)`, `(𝔤, B)` is flat, and Milnor's theorem yields that
   the derived ideal `[𝔤, 𝔤]` (`LieAlgebra.derivedSeries ℝ 𝔤 1`) is Abelian.

## Main results

* `Papers.arxiv_2304_01034.isLieAbelian_derivedSeries_one_of_berwaldConnLie_const`: abelianness
  of `LieAlgebra.derivedSeries ℝ 𝔤 1` for a flat left-invariant Minkowski norm with constant
  Berwald connection on `𝔤 \ {0}`.

## Source correspondence

* Section 3 (`arXiv:2304.01034`, Theorem 1.3 `\label{main-thm-2}`, Claim I): reduction to a flat
  left-invariant Riemannian metric via the Binet--Legendre second-moment inner product and Milnor's
  flat metric Lie algebra theorem.
-/

namespace Papers.arxiv_2304_01034

public section

open Filter Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Algebraic Curvature Vanishing from Radial Flatness -/

section CurvaturePolarization

private lemma metricCurvature_add_second {L : Type*} [PaperLib.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (X Y₁ Y₂ Z : L) :
    LieAlgebra.metricCurvature X (Y₁ + Y₂) Z =
      LieAlgebra.metricCurvature X Y₁ Z + LieAlgebra.metricCurvature X Y₂ Z := by
  rw [LieAlgebra.metricCurvature_swap X (Y₁ + Y₂), LieAlgebra.metricCurvature_add_first,
    LieAlgebra.metricCurvature_swap Y₁ X, LieAlgebra.metricCurvature_swap Y₂ X]
  abel

private lemma metricCurvature_add_third {L : Type*} [PaperLib.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (X Y Z₁ Z₂ : L) :
    LieAlgebra.metricCurvature X Y (Z₁ + Z₂) =
      LieAlgebra.metricCurvature X Y Z₁ + LieAlgebra.metricCurvature X Y Z₂ := by
  simp only [LieAlgebra.metricCurvature_def, LieAlgebra.metricLeviCivita_add_right]
  abel

private lemma isFlatMetricLieAlgebra_of_metricCurvature_apply_self {L : Type*}
    [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h0 : ∀ u y : L, LieAlgebra.metricCurvature u y y = 0) :
    PaperLib.LieAlgebra.IsFlatMetricLieAlgebra L := by
  let R : L → L → L → L → ℝ := fun a b c d ↦ ⟪LieAlgebra.metricCurvature a b c, d⟫
  have hskew12 : ∀ a b c d : L, R a b c d = -R b a c d := fun a b c d ↦ by
    simp only [R, LieAlgebra.metricCurvature_swap a b, inner_neg_left]
  have hskew34 : ∀ a b c d : L, R a b c d = -R a b d c :=
    LieAlgebra.inner_metricCurvature_swap_right
  have hpairs : ∀ a b c d : L, R a b c d = R c d a b :=
    LieAlgebra.inner_metricCurvature_swap_pairs
  have hdiag_y : ∀ x y : L, R x y y x = 0 := fun x y ↦ by
    simp only [R, h0 x y, inner_zero_left]
  have h14_eq : ∀ x y z : L, R x y z x = 0 := fun x y z ↦ by
    have hpol : R x (y + z) (y + z) x = 0 := hdiag_y x (y + z)
    have hexp : R x (y + z) (y + z) x =
        R x y y x + R x y z x + R x z y x + R x z z x := by
      simp only [R, metricCurvature_add_second, metricCurvature_add_third, inner_add_left]
      ring
    have hswap : R x z y x = R x y z x := by
      calc R x z y x = R y x x z := hpairs x z y x
        _ = -R x y x z := hskew12 y x x z
        _ = R x y z x := by rw [hskew34 x y x z, neg_neg]
    rw [hexp, hdiag_y x y, hdiag_y x z, hswap] at hpol
    linarith
  have hskew14 : ∀ a b c d : L, R a b c d = -R d b c a := fun a b c d ↦ by
    have hpol : R (a + d) b c (a + d) = 0 := h14_eq (a + d) b c
    have hexp : R (a + d) b c (a + d) =
        R a b c a + R a b c d + R d b c a + R d b c d := by
      simp only [R, LieAlgebra.metricCurvature_add_first, inner_add_left, inner_add_right]
      ring
    rw [hexp, h14_eq a b c, h14_eq d b c] at hpol
    linarith
  have hskew23 : ∀ a b c d : L, R a c b d = -R a b c d := fun a b c d ↦ by
    calc R a c b d = -R d c b a := hskew14 a c b d
      _ = R c d b a := by rw [hskew12 d c b a, neg_neg]
      _ = R b a c d := hpairs c d b a
      _ = -R a b c d := hskew12 b a c d
  rw [PaperLib.LieAlgebra.isFlatMetricLieAlgebra_iff]
  intro y z w
  refine ext_inner_right ℝ fun x ↦ ?_
  have hbi : R y z w x + R z w y x + R w y z x = 0 := by
    simpa only [R, inner_add_left, inner_zero_left] using
      congrArg (fun q ↦ ⟪q, x⟫) (LieAlgebra.metricCurvature_cyclic_eq_zero y z w)
  have h1 : R z w y x = R y z w x := by
    calc R z w y x = -R z y w x := hskew23 z y w x
      _ = R y z w x := by rw [hskew12 z y w x, neg_neg]
  have h2 : R w y z x = R y z w x := by
    calc R w y z x = -R y w z x := hskew12 w y z x
      _ = R y z w x := by rw [hskew23 y z w x, neg_neg]
  rw [h1, h2] at hbi
  have hx0 : R y z w x = 0 := by linarith
  simpa only [R, inner_zero_left] using hx0

end CurvaturePolarization

/-! ### 2. Averaged Inner Product Reduction on a Private Lie Algebra Wrapper -/

section AveragedMetricReduction

private structure AveragedLie (𝔤 : Type*) where
  val : 𝔤

private lemma AveragedLie.ext {𝔤 : Type*} {x y : AveragedLie 𝔤} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private lemma isLieAbelian_derivedSeries_one_of_bilinForm
    {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤]
    (B : LinearMap.BilinForm ℝ 𝔤) (hB_symm : B.IsSymm)
    (hB_pos : ∀ x : 𝔤, x ≠ 0 → 0 < B x x)
    (U : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hU_tor : ∀ x y : 𝔤, U x y - U y x = ⁅x, y⁆)
    (hU_met : ∀ x y z : 𝔤, B (U x y) z + B y (U x z) = 0)
    (hU_curv : ∀ u y : 𝔤, U u (U y y) - U y (U u y) - U ⁅u, y⁆ y = 0) :
    IsLieAbelian (LieAlgebra.derivedSeries ℝ 𝔤 1) := by
  let instAdd : AddCommGroup (AveragedLie 𝔤) :=
    { add := fun x y ↦ ⟨x.val + y.val⟩
      add_assoc := fun x y z ↦ AveragedLie.ext (add_assoc _ _ _)
      zero := ⟨0⟩
      zero_add := fun x ↦ AveragedLie.ext (zero_add _)
      add_zero := fun x ↦ AveragedLie.ext (add_zero _)
      nsmul := fun n x ↦ ⟨n • x.val⟩
      nsmul_zero := fun x ↦ AveragedLie.ext (zero_smul _ _)
      nsmul_succ := fun n x ↦ AveragedLie.ext (succ_nsmul _ _)
      neg := fun x ↦ ⟨-x.val⟩
      sub := fun x y ↦ ⟨x.val - y.val⟩
      sub_eq_add_neg := fun x y ↦ AveragedLie.ext (sub_eq_add_neg _ _)
      zsmul := fun z x ↦ ⟨z • x.val⟩
      zsmul_zero' := fun x ↦ AveragedLie.ext (zero_smul _ _)
      zsmul_succ' := fun n x ↦ AveragedLie.ext (SubNegMonoid.zsmul_succ' _ _)
      zsmul_neg' := fun n x ↦ AveragedLie.ext (SubNegMonoid.zsmul_neg' _ _)
      neg_add_cancel := fun x ↦ AveragedLie.ext (neg_add_cancel _)
      add_comm := fun x y ↦ AveragedLie.ext (add_comm _ _) }
  let instMod : Module ℝ (AveragedLie 𝔤) :=
    { smul := fun c x ↦ ⟨c • x.val⟩
      one_smul := fun x ↦ AveragedLie.ext (one_smul _ _)
      mul_smul := fun a b x ↦ AveragedLie.ext (mul_smul _ _ _)
      smul_zero := fun a ↦ AveragedLie.ext (smul_zero _)
      smul_add := fun a x y ↦ AveragedLie.ext (smul_add _ _ _)
      add_smul := fun a b x ↦ AveragedLie.ext (add_smul _ _ _)
      zero_smul := fun x ↦ AveragedLie.ext (zero_smul _ _) }
  let core : InnerProductSpace.Core ℝ (AveragedLie 𝔤) :=
    { inner := fun x y ↦ B x.val y.val
      conj_inner_symm := fun x y ↦ by simpa using hB_symm.eq y.val x.val
      re_inner_nonneg := fun x ↦ by
        by_cases hx : x.val = 0
        · simp [hx]
        · exact (hB_pos x.val hx).le
      add_left := fun x y z ↦ by
        change B (x.val + y.val) z.val = B x.val z.val + B y.val z.val
        simp only [map_add, LinearMap.add_apply]
      smul_left := fun x y r ↦ by
        change B (r • x.val) y.val = (starRingEnd ℝ) r * B x.val y.val
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
      definite := fun x hx ↦ by
        by_cases h0 : x.val = 0
        · exact AveragedLie.ext h0
        · exact absurd hx (hB_pos x.val h0).ne' }
  let instNACG : NormedAddCommGroup (AveragedLie 𝔤) := core.toNormedAddCommGroup
  let instNS : NormedSpace ℝ (AveragedLie 𝔤) :=
    @InnerProductSpace.Core.toNormedSpace ℝ (AveragedLie 𝔤) _ instAdd instMod core.toCore
  let φLin : AveragedLie 𝔤 ≃ₗ[ℝ] 𝔤 :=
    { toFun := AveragedLie.val
      invFun := AveragedLie.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let instFD : FiniteDimensional ℝ (AveragedLie 𝔤) :=
    Module.Finite.equiv φLin.symm
  let instBr : Bracket (AveragedLie 𝔤) (AveragedLie 𝔤) := ⟨fun x y ↦ ⟨⁅x.val, y.val⁆⟩⟩
  let brBilin : AveragedLie 𝔤 →ₗ[ℝ] AveragedLie 𝔤 →ₗ[ℝ] AveragedLie 𝔤 :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨⁅x.val, y.val⁆⟩
          map_add' := fun y₁ y₂ ↦ AveragedLie.ext (lie_add _ _ _)
          map_smul' := fun c y ↦ AveragedLie.ext (lie_smul _ _ _) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ AveragedLie.ext (add_lie _ _ _)
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ AveragedLie.ext (smul_lie _ _ _) }
  let instNLR : PaperLib.NormedLieRing (AveragedLie 𝔤) :=
    PaperLib.NormedLieRing.mk (toNormedAddCommGroup := instNACG) (toBracket := instBr)
      (fun x y z ↦ AveragedLie.ext (add_lie _ _ _))
      (fun x y z ↦ AveragedLie.ext (lie_add _ _ _))
      (fun x ↦ AveragedLie.ext (lie_self _))
      (fun x y z ↦ AveragedLie.ext (leibniz_lie _ _ _))
      (PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional brBilin)
  let instNLA : PaperLib.NormedLieAlgebra ℝ (AveragedLie 𝔤) :=
    PaperLib.NormedLieAlgebra.mk (toNormedSpace := instNS)
      (fun t x y ↦ AveragedLie.ext (lie_smul t x.val y.val))
  let instInner : Inner ℝ (AveragedLie 𝔤) := core.toInner
  let instIPS : InnerProductSpace ℝ (AveragedLie 𝔤) :=
    @InnerProductSpace.ofCore ℝ (AveragedLie 𝔤) _ instAdd instMod core.toCore
  let instIPLA : LieAlgebra.InnerProductLieAlgebra ℝ (AveragedLie 𝔤) :=
    { toNormedLieAlgebra := instNLA
      toInner := instInner
      norm_sq_eq_re_inner := instIPS.norm_sq_eq_re_inner
      conj_inner_symm := core.conj_inner_symm
      add_left := core.add_left
      smul_left := core.smul_left }
  let φ : AveragedLie 𝔤 ≃ₗ⁅ℝ⁆ 𝔤 :=
    { toFun := AveragedLie.val
      invFun := AveragedLie.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  let U' : AveragedLie 𝔤 → AveragedLie 𝔤 → AveragedLie 𝔤 := fun x y ↦ ⟨U x.val y.val⟩
  have hU'_eq : ∀ x y : AveragedLie 𝔤, U' x y = LieAlgebra.metricLeviCivita x y :=
    LieAlgebra.eq_metricLeviCivita_of_torsionFree_of_metricCompatible U'
      (fun x y ↦ AveragedLie.ext (hU_tor x.val y.val))
      (fun x y z ↦ hU_met x.val y.val z.val)
  have hcurv : ∀ u y : AveragedLie 𝔤, LieAlgebra.metricCurvature u y y = 0 := fun u y ↦ by
    rw [LieAlgebra.metricCurvature_def, ← hU'_eq y y, ← hU'_eq u (U' y y), ← hU'_eq u y,
      ← hU'_eq y (U' u y), ← hU'_eq ⁅u, y⁆ y]
    exact AveragedLie.ext (hU_curv u.val y.val)
  have hflat : PaperLib.LieAlgebra.IsFlatMetricLieAlgebra (AveragedLie 𝔤) :=
    isFlatMetricLieAlgebra_of_metricCurvature_apply_self hcurv
  have hAb : IsLieAbelian (LieAlgebra.derivedSeries ℝ (AveragedLie 𝔤) 1) :=
    hflat.isLieAbelian_derivedSeries_one
  have hbot : LieAlgebra.derivedSeries ℝ (AveragedLie 𝔤) 2 = ⊥ :=
    (LieAlgebra.abelian_iff_derived_succ_eq_bot (⊤ : LieIdeal ℝ (AveragedLie 𝔤)) 1).mp hAb
  have hbot2 : LieAlgebra.derivedSeries ℝ 𝔤 2 = ⊥ := by
    rw [← LieIdeal.derivedSeries_map_eq (R := ℝ) (f := φ.toLieHom) 2 φ.surjective, hbot,
      LieIdeal.map_eq_bot_iff]
    exact bot_le
  exact (LieAlgebra.abelian_iff_derived_succ_eq_bot (⊤ : LieIdeal ℝ 𝔤) 1).mpr hbot2

end AveragedMetricReduction

/-! ### 3. Main Theorem: Abelianness of `[𝔤, 𝔤]` under Constant Flat Berwald Connection -/

section MainTheorem

private noncomputable def expCLMEquiv {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (A : 𝔤 →L[ℝ] 𝔤) (t : ℝ) : 𝔤 ≃L[ℝ] 𝔤 :=
  let toCLM : 𝔤 →L[ℝ] 𝔤 := NormedSpace.exp (t • A)
  let invCLM : 𝔤 →L[ℝ] 𝔤 := NormedSpace.exp (-(t • A))
  have hrad : ∀ C : 𝔤 →L[ℝ] 𝔤,
      C ∈ Metric.eball (0 : 𝔤 →L[ℝ] 𝔤) (NormedSpace.expSeries ℝ (𝔤 →L[ℝ] 𝔤)).radius :=
    fun _ ↦ (NormedSpace.expSeries_radius_eq_top ℝ (𝔤 →L[ℝ] 𝔤)).symm ▸ edist_lt_top _ _
  have hleft : invCLM.comp toCLM = ContinuousLinearMap.id ℝ 𝔤 := by
    change NormedSpace.exp (-(t • A)) * NormedSpace.exp (t • A) = 1
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (Commute.refl (t • A)).neg_left (hrad _) (hrad _),
      neg_add_cancel, NormedSpace.exp_zero]
  have hright : toCLM.comp invCLM = ContinuousLinearMap.id ℝ 𝔤 := by
    change NormedSpace.exp (t • A) * NormedSpace.exp (-(t • A)) = 1
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (Commute.refl (t • A)).neg_right (hrad _) (hrad _),
      add_neg_cancel, NormedSpace.exp_zero]
  { toFun := toCLM
    invFun := invCLM
    map_add' := map_add toCLM
    map_smul' := map_smul toCLM
    left_inv := fun x ↦ DFunLike.congr_fun hleft x
    right_inv := fun x ↦ DFunLike.congr_fun hright x
    continuous_toFun := toCLM.continuous
    continuous_invFun := invCLM.continuous }

private lemma expCLMEquiv_apply {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (A : 𝔤 →L[ℝ] 𝔤) (t : ℝ) (x : 𝔤) :
    expCLMEquiv A t x = NormedSpace.exp (t • A) x := rfl

private lemma expCLMEquiv_zero {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (A : 𝔤 →L[ℝ] 𝔤) (x : 𝔤) :
    expCLMEquiv A 0 x = x := by
  rw [expCLMEquiv_apply, zero_smul, NormedSpace.exp_zero]
  rfl

private lemma hasDerivAt_expCLMEquiv {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (A : 𝔤 →L[ℝ] 𝔤) (x : 𝔤) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ expCLMEquiv A r x) (A (expCLMEquiv A s x)) s := by
  have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
      (A * NormedSpace.exp (s • A)) s :=
    hasDerivAt_exp_smul_const' A s
  let ev : (𝔤 →L[ℝ] 𝔤) →L[ℝ] 𝔤 := ContinuousLinearMap.apply ℝ 𝔤 x
  have hcomp := ev.hasFDerivAt.comp_hasDerivAt s hexp
  simpa only [Function.comp_def, ev, ContinuousLinearMap.apply_apply,
    mul_apply_eq_comp, expCLMEquiv_apply] using hcomp

/-- **Flat Berwald-Connection Averaging Theorem.** On a finite-dimensional real normed Lie algebra
equipped with a left-invariant Minkowski norm `F` whose Riemann curvature vanishes on `𝔤 \ {0}`
and whose Berwald connection `berwaldConnLie F` is constant on `𝔤 \ {0}`, the derived ideal
`[𝔤, 𝔤]` (`LieAlgebra.derivedSeries ℝ 𝔤 1`) is Abelian. -/
theorem isLieAbelian_derivedSeries_one_of_berwaldConnLie_const
    {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0)
    (U : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤) (hU : ∀ y : 𝔤, y ≠ 0 → berwaldConnLie F y = U) :
    IsLieAbelian (LieAlgebra.derivedSeries ℝ 𝔤 1) := by
  rcases subsingleton_or_nontrivial 𝔤 with hsub | hnt
  · refine ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  · let n := Module.finrank ℝ 𝔤
    let b := Module.finBasis ℝ 𝔤
    let e0 : 𝔤 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
    let e : 𝔤 ≃L[ℝ] EuclideanSpace ℝ (Fin n) := e0.toContinuousLinearEquiv
    let F₀ : EuclideanSpace ℝ (Fin n) → ℝ := F ∘ e.symm
    have hF₀_cont : Continuous F₀ := (isMinkowskiNorm_continuous hF).comp e.symm.continuous
    have hF₀_hom : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        0 ≤ t → F₀ (t • x) = t * F₀ x := fun t x ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp [F₀, hF.map_zero]
      · simp only [F₀, Function.comp_apply, map_smul, hF.smul_pos ht_pos]
    have hF₀_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < F₀ x := fun x hx ↦
      hF.pos_of_ne_zero fun h0 ↦ hx (e.symm.injective (by simpa using h0))
    let B₀ := PaperLib.FinslerGeometry.secondMomentBilinForm F₀ hF₀_cont hF₀_hom
    let B : LinearMap.BilinForm ℝ 𝔤 := B₀.compl₁₂ e.toLinearMap e.toLinearMap
    have hB_symm : B.IsSymm := ⟨fun u v ↦
      PaperLib.FinslerGeometry.isSymm_secondMomentBilinForm F₀ hF₀_cont hF₀_hom (e u) (e v)⟩
    have hB_pos : ∀ x : 𝔤, x ≠ 0 → 0 < B x x := fun x hx ↦
      PaperLib.FinslerGeometry.posDef_secondMomentBilinForm hF₀_cont hF₀_hom hF₀_pos
        fun h0 ↦ hx (e.injective (by simpa using h0))
    let B_clm : 𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ LinearMap.toContinuousLinearMap (B x)
          map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add]
          map_smul' := fun c x ↦ by ext y; simp [map_smul] }
    have hB_clm_apply : ∀ x y : 𝔤, B_clm x y = B x y := fun _ _ ↦ rfl
    have hU_pres_F : ∀ (l : 𝔤) (t : ℝ) (y : 𝔤), F (expCLMEquiv (U l) t y) = F y := by
      intro l t y
      by_cases hy : y = 0
      · subst hy
        simp
      · have hΦ_ne : ∀ s : ℝ, expCLMEquiv (U l) s y ≠ 0 := fun s hs ↦
          hy ((expCLMEquiv (U l) s).injective (by simpa using hs))
        have hderiv : ∀ s : ℝ,
            HasDerivAt (fun r : ℝ ↦ FinslerGeometry.halfSq F (expCLMEquiv (U l) r y)) 0 s := by
          intro s
          let z : 𝔤 := expCLMEquiv (U l) s y
          have hz : z ≠ 0 := hΦ_ne s
          have hdiff : DifferentiableAt ℝ (FinslerGeometry.halfSq F) z :=
            (hF.contDiffAt_halfSq hz).differentiableAt (by simp)
          have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_expCLMEquiv (U l) y s)
          have hval : fderiv ℝ (FinslerGeometry.halfSq F) z (U l z) = 0 := by
            rw [← hF.fundamentalTensor_apply_self_right hz (U l z)]
            have hUz : U l z = connectionCLM F z l := by
              rw [← berwaldConnLie_apply_self_right hF hz l, hU z hz]
            rw [hUz, hF.fundamentalTensor_symm hz,
              fundamentalTensor_connectionCLM_self_left hF hz l]
          simpa only [Function.comp_def, z, hval] using hcomp
        have hconst := is_const_of_deriv_eq_zero
          (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
        rw [expCLMEquiv_zero, FinslerGeometry.halfSq_apply, FinslerGeometry.halfSq_apply] at hconst
        have hsq : F (expCLMEquiv (U l) t y) ^ 2 = F y ^ 2 := by linarith
        exact (sq_eq_sq₀ (hF.nonneg _) (hF.nonneg _)).mp hsq
    have hU_met : ∀ l u v : 𝔤, B (U l u) v + B u (U l v) = 0 := by
      intro l u v
      have hB_pres : ∀ t : ℝ, B (expCLMEquiv (U l) t u) (expCLMEquiv (U l) t v) = B u v := by
        intro t
        let T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
          (e.symm.trans (expCLMEquiv (U l) t)).trans e
        have hT : ∀ x : EuclideanSpace ℝ (Fin n), F₀ (T x) = F₀ x := fun x ↦ by
          simp only [F₀, Function.comp_apply, T, ContinuousLinearEquiv.trans_apply,
            ContinuousLinearEquiv.symm_apply_apply]
          exact hU_pres_F l t (e.symm x)
        have heq := PaperLib.FinslerGeometry.secondMomentBilinForm_comp_eq
          hF₀_cont hF₀_hom hF₀_pos T hT (e u) (e v)
        change B₀ (e (expCLMEquiv (U l) t u)) (e (expCLMEquiv (U l) t v)) = B₀ (e u) (e v)
        simpa only [T, ContinuousLinearEquiv.trans_apply,
          ContinuousLinearEquiv.symm_apply_apply] using heq
      have hu_d : HasDerivAt (fun r : ℝ ↦ expCLMEquiv (U l) r u) (U l u) 0 := by
        simpa only [expCLMEquiv_zero] using hasDerivAt_expCLMEquiv (U l) u 0
      have hv_d : HasDerivAt (fun r : ℝ ↦ expCLMEquiv (U l) r v) (U l v) 0 := by
        simpa only [expCLMEquiv_zero] using hasDerivAt_expCLMEquiv (U l) v 0
      have hBu_d : HasDerivAt (fun r : ℝ ↦ B_clm (expCLMEquiv (U l) r u)) (B_clm (U l u)) 0 :=
        B_clm.hasFDerivAt.comp_hasDerivAt 0 hu_d
      have hBuv_d :
          HasDerivAt (fun r : ℝ ↦ B_clm (expCLMEquiv (U l) r u) (expCLMEquiv (U l) r v))
            (B_clm (U l u) v + B_clm u (U l v)) 0 := by
        simpa only [expCLMEquiv_zero] using hBu_d.clm_apply hv_d
      have hconst_d :
          HasDerivAt (fun r : ℝ ↦ B_clm (expCLMEquiv (U l) r u) (expCLMEquiv (U l) r v)) 0 0 := by
        simpa only [hB_clm_apply, hB_pres] using hasDerivAt_const (0 : ℝ) (B u v)
      simpa only [hB_clm_apply] using hBuv_d.unique hconst_d
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : 𝔤)
    have hU_tor : ∀ x y : 𝔤, U x y - U y x = ⁅x, y⁆ := fun x y ↦ by
      have hs := berwaldConnLie_sub_swap hF hy₀ x y
      rwa [hU y₀ hy₀] at hs
    have hU_curv : ∀ u y : 𝔤, U u (U y y) - U y (U u y) - U ⁅u, y⁆ y = 0 := fun u y ↦ by
      by_cases hy : y = 0
      · subst hy
        simp only [map_zero, lie_zero, sub_self]
      · have hrf := congrArg (fun f : 𝔤 →ₗ[ℝ] 𝔤 ↦ f u) (hflat y hy)
        rw [LinearMap.zero_apply, riemannCurvature_eq_of_berwaldConnLie_const hF U hU hy u] at hrf
        exact hrf
    exact isLieAbelian_derivedSeries_one_of_bilinForm B hB_symm hB_pos U hU_tor hU_met hU_curv

end MainTheorem

end

end Papers.arxiv_2304_01034
