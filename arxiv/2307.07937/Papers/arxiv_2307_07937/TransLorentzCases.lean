module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Yuri Nikolayevsky, Joseph A.
   Wolf, Shaoxiang Zhang, "Pseudo-Riemannian geodesic orbit nilmanifolds of signature
   $\boldsymbol{(n-2,2)}$", arXiv:2307.07937, https://arxiv.org/abs/2307.07937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07937.TransLorentzSetup

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trans-Lorentz Derived Algebra: Elimination of Cases (i) and (ii) (Subsection 2.2)

Formalizes the elimination of maximal abelian subalgebra Cases (i) (`\mathfrak{u}_1`) and (ii)
(`\mathfrak{u}_2`) in Subsection 2.2 (`ss:tld`, lines 505–550) of Chen–Nikolayevsky–Wolf–Zhang
(`arXiv:2307.07937`) under standard Lean axioms, reducing the non-2-step case to Case (iii)
(`eq:phiY3` + `eq:UV`) with non-proportional maps $U, V : \mathfrak{v} \to \mathbb{R}^{m-4}$.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)

attribute [local instance 100] LieRing.ofAssociativeRing

section SetupHelpers

private abbrev der1 (N : Type*) [LieRing N] [LieAlgebra ℝ N] : Submodule ℝ N :=
  LieAlgebra.derivedSeries ℝ N 1

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

private abbrev vSub (B : BilinForm ℝ N) : Submodule ℝ N := B.orthogonal (der1 N)
private abbrev cSub (B : BilinForm ℝ N) : Submodule ℝ N := vSub B ⊓ transporter (der1 N) ⊥
private abbrev cPerpSub (B : BilinForm ℝ N) : Submodule ℝ N := vSub B ⊓ B.orthogonal (cSub B)

private theorem exists_apply_ne_zero {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {f : V →ₗ[ℝ] W} (hf : f ≠ 0) : ∃ x, f x ≠ 0 :=
  not_forall.mp fun h ↦ hf (LinearMap.ext h)

private theorem mem_sup_of_isCompl {V : Type*} [AddCommGroup V] [Module ℝ V]
    {U W : Submodule ℝ V} (h : IsCompl U W) (x : V) : ∃ u ∈ U, ∃ w ∈ W, u + w = x :=
  Submodule.mem_sup.mp (by rw [h.sup_eq_top]; trivial)

private theorem lie_mem_derived_one (x y : N) : ⁅x, y⁆ ∈ der1 N := by
  change ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℝ N 1
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]; exact LieSubmodule.lie_mem_lie trivial trivial

private def adDerivedHom : N →ₗ⁅ℝ⁆ Module.End ℝ (der1 N) where
  toLinearMap :=
    { toFun := fun T ↦
        { toFun := fun x ↦ ⟨⁅T, x.1⁆, lie_mem_derived_one T x.1⟩
          map_add' := fun _ _ ↦ Subtype.ext (lie_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (lie_smul _ _ _) }
      map_add' := fun _ _ ↦ by ext x; exact add_lie _ _ x.1
      map_smul' := fun _ _ ↦ by ext x; exact smul_lie _ _ x.1 }
  map_lie' {T₁ T₂} := by
    ext x; change ⁅⁅T₁, T₂⁆, x.1⁆ = ⁅T₁, ⁅T₂, x.1⁆⁆ - ⁅T₂, ⁅T₁, x.1⁆⁆; rw [lie_lie]

private theorem adDerivedHom_coe (T : N) (x : der1 N) : (adDerivedHom T x).1 = ⁅T, x.1⁆ := rfl

private theorem adDerivedHom_isNilpotent [LieRing.IsNilpotent N] (T : N) :
    IsNilpotent (adDerivedHom (N := N) T) := by
  obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent (R := ℝ) (L := N) (M := N) T
  have hpow (m) (x : der1 N) :
      ((adDerivedHom T ^ m) x).1 = ((LieModule.toEnd ℝ N N T) ^ m) x.1 := by
    induction m with | zero => rfl | succ _ ih =>
      simp only [pow_succ', mul_apply_eq_comp]; exact congrArg (⁅T, ·⁆) ih
  exact ⟨k, LinearMap.ext fun x ↦ Subtype.ext <| by rw [hpow k x, hk]; rfl⟩

private def bracketBilinDual (B : BilinForm ℝ N) (x y : N) : N →ₗ[ℝ] ℝ where
  toFun T := B ⁅T, x⁆ y
  map_add' _ _ := by simp only [add_lie, map_add, LinearMap.add_apply]
  map_smul' _ _ := by simp only [smul_lie, map_smul, LinearMap.smul_apply, RingHom.id_apply]

private theorem bracketBilinDual_lie (B : BilinForm ℝ N) (x : der1 N) (y T₁ T₂ : N) :
    bracketBilinDual B x.1 y ⁅T₁, T₂⁆ =
      B (adDerivedHom T₁ (adDerivedHom T₂ x) - adDerivedHom T₂ (adDerivedHom T₁ x)).1 y := by
  change B ⁅⁅T₁, T₂⁆, x.1⁆ y = _; rw [← adDerivedHom_coe, LieHom.map_lie]; rfl

private theorem isDefinite_restrict_submodule [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    {V W : Submodule ℝ N} (hdef : IsDefinite (B.restrict V)) (hWV : W ≤ V) :
    IsDefinite (B.restrict W) := by
  obtain ⟨hSymmV, _, _⟩ := isDefinite_iff.mp hdef
  have hSymmW : (B.restrict W).IsSymm := ⟨fun x y ↦ hSymmV.eq ⟨x.1, hWV x.2⟩ ⟨y.1, hWV y.2⟩⟩
  have hinj {x : W} (hx : x ≠ 0) : (⟨x.1, hWV x.2⟩ : V) ≠ 0 :=
    fun h ↦ hx (Subtype.ext (congrArg (fun z : V ↦ z.1) h))
  rcases hdef.posDef_or_negPosDef with hpd | hnd
  · exact ((isRiemannianMetric_iff_posDef hSymmW).mpr fun x hx ↦ hpd _ (hinj hx)).isDefinite
  · obtain ⟨_, hnd', hneg'⟩ := isRiemannianMetric_iff.mp <|
      (isRiemannianMetric_iff_posDef hSymmW.neg).mpr fun x hx ↦ hnd _ (hinj hx)
    rw [LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg] at hneg'
    exact isDefinite_iff.mpr ⟨hSymmW, ⟨fun x hx ↦ hnd'.1 x fun y ↦ neg_eq_zero.mpr (hx y),
      fun y hy ↦ hnd'.2 y fun x ↦ neg_eq_zero.mpr (hy x)⟩, Or.inr hneg'⟩

private theorem isAdInvariant_c_subspaces {B : BilinForm ℝ N}
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B) :
    IsAdInvariant h (vSub B) ∧ IsAdInvariant h (cSub B) ∧ IsAdInvariant h (cPerpSub B) :=
  have hv := isAdInvariant_orthogonal hh (isAdInvariant_derivedSeries_one (N := N) h)
  have hc := isAdInvariant_inf hv (isAdInvariant_centralizer (isAdInvariant_derivedSeries_one h))
  ⟨hv, hc, isAdInvariant_inf hv (isAdInvariant_orthogonal hh hc)⟩

private theorem isSkew_B_apply_self {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    {A : LieDerivation ℝ N N} (hA : A ∈ h) (x : N) : B (A x) x = 0 := by
  have h2 := (LieDerivation.isBilinSkew_iff.mp
    (LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA))) x x
  rw [hSymm.eq x (A x)] at h2; linarith

private theorem linearMap_eq_zero_on_derived (f : N →ₗ[ℝ] ℝ) (hbr : ∀ a b : N, f ⁅a, b⁆ = 0)
    {X : N} (hX : X ∈ der1 N) : f X = 0 := by
  have hle : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤ LinearMap.ker f := by
    rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩; exact hbr a b
  exact hle hX

private theorem forall_of_witt_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    {e₁ e₂ em₁ em : V} {d : ℕ} {eMid : Fin d → V}
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤) (S : Submodule ℝ V)
    (h1 : e₁ ∈ S) (h2 : e₂ ∈ S) (hm1 : em₁ ∈ S) (hm : em ∈ S) (hmid : ∀ i, eMid i ∈ S)
    (Z : V) : Z ∈ S :=
  (by rw [← hSpan, Submodule.span_le]; rintro _ ((rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) <;>
    first | exact h1 | exact h2 | exact hm1 | exact hm | exact hmid i : ⊤ ≤ S) trivial

private theorem sum_orthonormal_apply {B : BilinForm ℝ N} {W : Submodule ℝ N} {d : ℕ}
    {e : Fin d → W} (he : ∀ i j, B (e i).1 (e j).1 = if i = j then 1 else 0)
    (w : Fin d → ℝ) (i : Fin d) : B (∑ j, w j • (e j).1) (e i).1 = w i := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, he]; simp

private theorem sum_orthonormal_normSq {B : BilinForm ℝ N} {W : Submodule ℝ N} {d : ℕ}
    {e : Fin d → W} (he : ∀ i j, B (e i).1 (e j).1 = if i = j then 1 else 0)
    (w : Fin d → ℝ) : B (∑ i, w i • (e i).1) (∑ j, w j • (e j).1) = ∑ i, w i ^ 2 := by
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, smul_eq_mul, sum_orthonormal_apply he, sq]

private theorem finrank_comap_subtype_eq {W U : Submodule ℝ N} (hUW : U ≤ W) :
    Module.finrank ℝ (U.comap W.subtype) = Module.finrank ℝ U := by
  rw [← Submodule.finrank_map_subtype_eq W (U.comap W.subtype),
    Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hUW]

private theorem finrank_compl_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {U W : Submodule ℝ V} (h : IsCompl U W) :
    Module.finrank ℝ U + Module.finrank ℝ W = Module.finrank ℝ V := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [h.sup_eq_top, h.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1; exact h1.symm

private theorem lieSpan_ortho_eq_top [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd' : (B.restrict (der1 N)).Nondegenerate) :
    LieSubalgebra.lieSpan ℝ N (vSub B : Set N) = ⊤ :=
  lieSpan_eq_top_of_sup_derivedSeries_eq_top <| by
    rw [sup_comm]
    exact (B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hnd').sup_eq_top

private theorem isCompl_comap_inf_orthogonal [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm) {W U : Submodule ℝ N} (hdefW : IsDefinite (B.restrict W)) (hUW : U ≤ W) :
    IsCompl (U.comap W.subtype) ((W ⊓ B.orthogonal U).comap W.subtype) := by
  have hdefU := isDefinite_restrict_submodule hdefW hUW
  have hnd : ((B.restrict W).restrict (U.comap W.subtype)).Nondegenerate := by
    rw [BilinForm.nondegenerate_iff_ker_eq_bot, eq_bot_iff]; rintro ⟨⟨x, hxW⟩, hxU⟩ hxker
    exact (Submodule.mem_bot ℝ).mpr <| Subtype.ext <| Subtype.ext <| by_contra fun hx0 ↦
      hdefU.apply_self_ne_zero (v := (⟨x, hxU⟩ : U)) (fun h ↦ hx0 (congrArg (fun z : U ↦ z.1) h))
        (LinearMap.congr_fun hxker ⟨⟨x, hxW⟩, hxU⟩)
  have hcompl := (B.restrict W).isCompl_orthogonal_of_restrict_nondegenerate
    (hSymm.restrict W).isRefl hnd
  rwa [show (B.restrict W).orthogonal (U.comap W.subtype) = (W ⊓ B.orthogonal U).comap W.subtype by
    ext ⟨y, hyW⟩; simp only [BilinForm.mem_orthogonal_iff, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun hy ↦ ⟨hyW, B.mem_orthogonal_iff.mpr fun z hz ↦ hy ⟨z, hUW hz⟩ hz⟩,
      fun ⟨_, hyO⟩ ⟨z, _⟩ hzc ↦ (B.mem_orthogonal_iff.mp hyO) z hzc⟩] at hcompl

end SetupHelpers

section HouseholderHelper

private theorem exists_householder_linearMap {d : ℕ} (k0 : Fin d) {w0 : Fin d → ℝ} (hw0 : w0 ≠ 0) :
    ∃ (H : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (r : ℝ), r ≠ 0 ∧
      (∀ x y, ∑ i, H x i * H y i = ∑ i, x i * y i) ∧
      (∀ i j, H (Pi.single i 1) j = H (Pi.single j 1) i) ∧ H w0 = Pi.single k0 r := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
  have hnormSq_pos : 0 < ∑ i, w0 i ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  let rN := Real.sqrt (∑ i, w0 i ^ 2); have hr_pos : 0 < rN := Real.sqrt_pos.mpr hnormSq_pos
  let sgn : ℝ := if 0 ≤ w0 k0 then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by simp only [sgn]; split_ifs <;> norm_num
  let u0 : Fin d → ℝ := fun i ↦ w0 i + (sgn * rN) * (if i = k0 then 1 else 0)
  have hsum_w : (∑ i, w0 i ^ 2) = rN ^ 2 := (Real.sq_sqrt hnormSq_pos.le).symm
  let den : ℝ := ∑ i, u0 i ^ 2
  have hu0_sq : den = 2 * rN * (rN + sgn * w0 k0) := by
    have h1 (i) : u0 i ^ 2 = w0 i ^ 2 + 2 * (sgn * rN) * (if i = k0 then w0 i else 0) +
        (sgn * rN) ^ 2 * (if i = k0 then 1 else 0) := by simp only [u0]; split_ifs <;> ring
    simp only [den, h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hsum_w]; linear_combination rN ^ 2 * hsgn_sq
  have hnonneg : 0 ≤ sgn * w0 k0 := by simp only [sgn]; split_ifs <;> linarith
  have hden_ne : den ≠ 0 := by rw [hu0_sq]; nlinarith
  let hfun (x : Fin d → ℝ) (i : Fin d) := x i - (2 * (∑ j, x j * u0 j) / den) * u0 i
  let H : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := hfun
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [hfun, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [hfun, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
          RingHom.id_apply]; ring }
  refine ⟨H, -(sgn * rN), fun h ↦ by nlinarith [mul_self_pos.mpr hr_pos.ne', hsgn_sq],
    fun x y ↦ ?_, fun i j ↦ ?_, ?_⟩
  · have hexp (i) : hfun x i * hfun y i = x i * y i - (2 * (∑ j, x j * u0 j) / den) * (u0 i * y i) -
        (2 * (∑ j, y j * u0 j) / den) * (x i * u0 i) +
        (2 * (∑ j, x j * u0 j) / den) * (2 * (∑ j, y j * u0 j) / den) * u0 i ^ 2 := by
      dsimp only [hfun]; ring
    change ∑ i, hfun x i * hfun y i = _
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show (∑ i, u0 i * y i) = ∑ i, y i * u0 i from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      show (∑ i, u0 i ^ 2) = den from rfl]; field_simp [hden_ne]; ring
  · have hdot (a : Fin d) : (∑ k, (Pi.single a (1 : ℝ) : Fin d → ℝ) k * u0 k) = u0 a := by
      simp [Pi.single_apply]
    change hfun _ j = hfun _ i; dsimp only [hfun]; rw [hdot i, hdot j, Pi.single_apply,
      Pi.single_apply]; by_cases hij : i = j <;> [subst hij; simp only [hij, ↓reduceIte,
      Ne.symm hij]] <;> ring
  · have hdot : (∑ j, w0 j * u0 j) = rN * (rN + sgn * w0 k0) := by
      have hexp (j) : w0 j * u0 j =
          w0 j ^ 2 + (sgn * rN) * (if j = k0 then w0 j else 0) := by
            simp only [u0]; split_ifs <;> ring
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hsum_w]; ring
    ext i; change hfun w0 i = _
    dsimp only [hfun]; rw [show 2 * (∑ j, w0 j * u0 j) / den = 1 by
      rw [hdot, hu0_sq]; field_simp [hr_pos.ne', (by linarith : rN + sgn * w0 k0 ≠ 0)], one_mul]
    simp only [u0, Pi.single_apply]; split_ifs <;> ring

end HouseholderHelper


/-! ### Section 3: Elimination of Cases (i) and (ii) and Reduction to Case (iii) -/

section CasesOneTwoThree

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

private theorem ker_inf_le_ker_of_wedgeOne_wedgeTwoOneZero {V : Type*} [AddCommGroup V]
    [Module ℝ V] {γ α f : Module.Dual ℝ V} (hne : wedgeOne γ α ≠ 0)
    (h : WedgeTwoOneZero (wedgeOne γ α) f) :
    LinearMap.ker γ ⊓ LinearMap.ker α ≤ LinearMap.ker f := by
  obtain ⟨y, hy⟩ := exists_apply_ne_zero hne; obtain ⟨z, hyz⟩ := exists_apply_ne_zero hy
  intro x ⟨hxγ, hxα⟩; have h0 := wedgeTwoOneZero_iff.mp h y z x
  simp only [wedgeOne_apply, show γ x = 0 from hxγ, show α x = 0 from hxα,
    mul_zero, zero_mul, sub_self, add_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by simpa only [wedgeOne_apply] using hyz)

private theorem finrank_le_inf_ker_add_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (f : Module.Dual ℝ V) :
    Module.finrank ℝ W ≤ Module.finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ V) + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ W.subtype)
  have hrange : Module.finrank ℝ (LinearMap.range (f ∘ₗ W.subtype)) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (f ∘ₗ W.subtype))
  have hmap : Submodule.map W.subtype (LinearMap.ker (f ∘ₗ W.subtype)) = W ⊓ LinearMap.ker f := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨⟨y, hyW⟩, hyf, hyx⟩ ↦ ⟨hyx ▸ hyW, hyx ▸ hyf⟩, fun ⟨hxW, hxf⟩ ↦ ⟨⟨x, hxW⟩, hxf, rfl⟩⟩
  rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker (f ∘ₗ W.subtype)), hmap] at hrn; omega

private theorem finrank_inf_ker_eq_sub_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {W : Submodule ℝ V} {f : Module.Dual ℝ V}
    (hnot : ¬ W ≤ LinearMap.ker f) :
    Module.finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ V) + 1 = Module.finrank ℝ W := by
  have hle := finrank_le_inf_ker_add_one W f
  have hlt : Module.finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ V) < Module.finrank ℝ W :=
    Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne inf_le_left fun heq ↦
      hnot (heq ▸ inf_le_right)
  omega

private theorem cPerp_ne_bot_of_not_atMostTwoStep [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (hTL : IsTransLorentzMetric (B.restrict (der1 N)))
    (hdim : 4 ≤ Module.finrank ℝ (der1 N)) (hdef : IsDefinite (B.restrict (vSub B)))
    (hStep : ¬ (IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2)) : cPerpSub B ≠ ⊥ := by
  let n' := der1 N; let v := vSub B; let c := cSub B; let cPerp := cPerpSub B; intro hbot
  have hcompl_v := isCompl_comap_inf_orthogonal hSymm hdef (inf_le_left : c ≤ v)
  have hcp_v : cPerp.comap v.subtype = ⊥ := eq_bot_iff.mpr fun ⟨y, _⟩ hy ↦ by
    have hy' : y ∈ cPerpSub B := hy; rw [hbot, Submodule.mem_bot] at hy'; exact Subtype.ext hy'
  have hc_top : c.comap v.subtype = ⊤ := by
    have := hcompl_v.sup_eq_top; rwa [hcp_v, sup_bot_eq] at this
  have hcompl_n' := B.isCompl_orthogonal_of_restrict_nondegenerate
    hSymm.isRefl (isTransLorentzMetric_iff.mp hTL).2.1
  have hab_n' := lemma_tlrn'_abelian hSymm hh hGO hTL hdim
  apply hStep; rw [isLieAbelian_or_nilpotencyLength_eq_two_iff, lowerCentralSeries_two_eq_bot_iff]
  intro T x y; have hxy : ⁅x, y⁆ ∈ n' := lie_mem_derived_one x y
  obtain ⟨X, hX, Y, hY, rfl⟩ := mem_sup_of_isCompl hcompl_n' T
  rw [add_lie, hab_n' X hX ⁅x, y⁆ hxy, zero_add]
  have hYc : Y ∈ c := show (⟨Y, hY⟩ : v) ∈ c.comap v.subtype from by rw [hc_top]; trivial
  exact (Submodule.mem_bot ℝ).mp (mem_transporter_iff.mp hYc.2 ⁅x, y⁆ hxy)

private def omegaBilin (B : BilinForm ℝ N) (z : N) : BilinForm ℝ (vSub B) :=
  LinearMap.mk₂ ℝ (fun Y₁ Y₂ ↦ B ⁅Y₁.1, Y₂.1⁆ z)
    (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
    (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])

private theorem omegaBilin_isAlt (B : BilinForm ℝ N) (z : N) : (omegaBilin B z).IsAlt :=
  fun Y ↦ by change B ⁅Y.1, Y.1⁆ z = 0; rw [lie_self, map_zero, LinearMap.zero_apply]

private theorem omega_one_ne_zero [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (hTL : IsTransLorentzMetric (B.restrict (der1 N)))
    (hdim : 4 ≤ Module.finrank ℝ (der1 N)) {e₁ em₁ : der1 N} (h1m1 : B e₁.1 em₁.1 = 1)
    (hem1 : ∀ Y : vSub B, ⁅Y.1, em₁.1⁆ = 0) : omegaBilin B em₁.1 ≠ 0 := by
  have hnd' := (isTransLorentzMetric_iff.mp hTL).2.1
  have hcompl := B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hnd'
  have hab_n' := lemma_tlrn'_abelian hSymm hh hGO hTL hdim
  have hTem1 (T : N) : ⁅T, em₁.1⁆ = 0 := by
    obtain ⟨X, hX, Y, hY, rfl⟩ := mem_sup_of_isCompl hcompl T
    rw [add_lie, hab_n' X hX em₁.1 em₁.2, hem1 ⟨Y, hY⟩, add_zero]
  intro hzero
  have hcomm0 (T₁ T₂ : N) : B ⁅T₁, T₂⁆ em₁.1 = 0 := by
    obtain ⟨X₁, hX₁, Y₁, hY₁, rfl⟩ := mem_sup_of_isCompl hcompl T₁
    obtain ⟨X₂, hX₂, Y₂, hY₂, rfl⟩ := mem_sup_of_isCompl hcompl T₂
    have hskew1 : B ⁅Y₁, X₂⁆ em₁.1 = 0 := by
      have hs := geodesicOrbit_derived_skew hSymm hnd' hh hGO Y₁ hX₂ em₁.2
      rwa [hTem1 Y₁, map_zero, add_zero] at hs
    have hskew2 : B ⁅X₁, Y₂⁆ em₁.1 = 0 := by
      have hs := geodesicOrbit_derived_skew hSymm hnd' hh hGO Y₂ hX₁ em₁.2
      rw [hTem1 Y₂, map_zero, add_zero] at hs
      rw [← lie_skew X₁ Y₂, map_neg, LinearMap.neg_apply, hs, neg_zero]
    have hYY : B ⁅Y₁, Y₂⁆ em₁.1 = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun hzero ⟨Y₁, hY₁⟩) ⟨Y₂, hY₂⟩
    rw [add_lie, lie_add, lie_add, hab_n' X₁ hX₁ X₂ hX₂, zero_add]
    simp only [map_add, LinearMap.add_apply, hskew1, hskew2, hYY, add_zero]
  have h1 := linearMap_eq_zero_on_derived ((B.flip em₁.1) : N →ₗ[ℝ] ℝ) hcomm0 e₁.2
  change B e₁.1 em₁.1 = 0 at h1; linarith

private theorem wedgeTwoOneZero_of_bracket_smul [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd' : (B.restrict (der1 N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) {em₁ Z : der1 N} {f : Module.Dual ℝ (vSub B)}
    {s : ℝ} (hs : s ≠ 0) (hact : ∀ Y : vSub B, ⁅Y.1, Z.1⁆ = (s * f Y) • em₁.1) :
    WedgeTwoOneZero (omegaBilin B em₁.1) f := by
  rw [wedgeTwoOneZero_iff]; intro Y₁ Y₂ Y₃
  have hjac : ⁅Y₃.1, ⁅Y₁.1, Y₂.1⁆⁆ + ⁅Y₁.1, ⁅Y₂.1, Y₃.1⁆⁆ + ⁅Y₂.1, ⁅Y₃.1, Y₁.1⁆⁆ = 0 := by
    rw [add_assoc, add_comm]; exact lie_jacobi Y₁.1 Y₂.1 Y₃.1
  have hstep (A B' C : vSub B) :
      B ⁅C.1, ⁅A.1, B'.1⁆⁆ Z.1 = -s * (omegaBilin B em₁.1 A B' * f C) := by
    have hsk := geodesicOrbit_derived_skew hSymm hnd' hh hGO C.1
      (lie_mem_derived_one A.1 B'.1) Z.2
    rw [hact C, map_smul, smul_eq_mul] at hsk
    change B ⁅C.1, ⁅A.1, B'.1⁆⁆ Z.1 = -s * (B ⁅A.1, B'.1⁆ em₁.1 * f C); linarith
  have hB0 : B (⁅Y₃.1, ⁅Y₁.1, Y₂.1⁆⁆ + ⁅Y₁.1, ⁅Y₂.1, Y₃.1⁆⁆ + ⁅Y₂.1, ⁅Y₃.1, Y₁.1⁆⁆) Z.1 = 0 := by
    rw [hjac, map_zero, LinearMap.zero_apply]
  simp only [map_add, LinearMap.add_apply, hstep] at hB0
  exact (mul_eq_zero.mp (by linarith : (-s) * (omegaBilin B em₁.1 Y₁ Y₂ * f Y₃ +
    omegaBilin B em₁.1 Y₂ Y₃ * f Y₁ + omegaBilin B em₁.1 Y₃ Y₁ * f Y₂) = 0)).resolve_left
    (neg_ne_zero.mpr hs)

private theorem c_mem_of_witt_vanish {B : BilinForm ℝ N} {e₁ e₂ em₁ em : der1 N}
    {eMid : Fin (Module.finrank ℝ (der1 N) - 4) → der1 N}
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    {Y : vSub B} (h1 : ⁅Y.1, e₁.1⁆ = 0) (h2 : ⁅Y.1, e₂.1⁆ = 0)
    (hm1 : ⁅Y.1, em₁.1⁆ = 0) (hm : ⁅Y.1, em.1⁆ = 0) (hmid : ∀ i, ⁅Y.1, (eMid i).1⁆ = 0) :
    Y.1 ∈ cSub B := ⟨Y.2, mem_transporter_iff.mpr fun X hX ↦ (Submodule.mem_bot ℝ).mpr <|
    congrArg Subtype.val <| forall_of_witt_span hSpan
      (LinearMap.ker (adDerivedHom (N := N) Y.1)) (Subtype.ext h1) (Subtype.ext h2)
      (Subtype.ext hm1) (Subtype.ext hm) (fun i ↦ Subtype.ext (hmid i)) ⟨X, hX⟩⟩

private theorem omega_vanish_on_c_of_wedge [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd' : (B.restrict (der1 N)).Nondegenerate)
    (hdef : IsDefinite (B.restrict (vSub B)))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) {em₁ : der1 N} {f : Module.Dual ℝ (vSub B)}
    (hf_c : ∀ Y : vSub B, Y.1 ∈ cSub B → f Y = 0) (hf_ne : f ≠ 0)
    (hw : WedgeTwoOneZero (omegaBilin B em₁.1) f) :
    ∀ Y₁ Y₂ : vSub B, Y₁.1 ∈ cSub B → omegaBilin B em₁.1 Y₁ Y₂ = 0 := by
  let v := vSub B; let c := cSub B; let cPerp := cPerpSub B
  have hinv_cPerp := (isAdInvariant_c_subspaces hh).2.2
  obtain ⟨Y₀, hY₀⟩ := exists_apply_ne_zero hf_ne
  have hcompl := isCompl_comap_inf_orthogonal hSymm hdef (inf_le_left : c ≤ v)
  intro Y₁ Y₂ hY₁; obtain ⟨A, hA, P, hP, rfl⟩ := mem_sup_of_isCompl hcompl Y₂; rw [map_add]
  have hP0 : omegaBilin B em₁.1 Y₁ P = 0 := by
    have h1_orth : Y₁.1 ∈ v ⊓ B.orthogonal cPerp := ⟨Y₁.2, B.mem_orthogonal_iff.mpr fun w hw ↦
      hSymm.eq Y₁.1 w ▸ (B.mem_orthogonal_iff.mp hw.2) Y₁.1 hY₁⟩
    change B ⁅Y₁.1, P.1⁆ em₁.1 = 0
    have hcomm : ⁅P.1, Y₁.1⁆ = 0 :=
      lemma_csperp_ortho_comm hSymm hnd' hdef hh hGO le_rfl hinv_cPerp hP h1_orth
    rw [← lie_skew Y₁.1 P.1, hcomm, neg_zero, map_zero, LinearMap.zero_apply]
  have hA0 : omegaBilin B em₁.1 Y₁ A = 0 := by
    have h0 := wedgeTwoOneZero_iff.mp hw Y₁ A Y₀
    rw [hf_c Y₁ hY₁, hf_c A hA, mul_zero, mul_zero, add_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hY₀
  rw [hA0, hP0, add_zero]

private theorem contra_of_ker_two_le_c [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (hTL : IsTransLorentzMetric (B.restrict (der1 N)))
    (hdim : 4 ≤ Module.finrank ℝ (der1 N)) (hdef : IsDefinite (B.restrict (vSub B)))
    (hStep : ¬ (IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2))
    {em₁ Z : der1 N} (hω_ne : omegaBilin B em₁.1 ≠ 0)
    {γ f : Module.Dual ℝ (vSub B)} (hf_ne : f ≠ 0) (hf_c : ∀ Y : vSub B, Y.1 ∈ cSub B → f Y = 0)
    (hwf : WedgeTwoOneZero (omegaBilin B em₁.1) f) {s : ℝ} (hs : s ≠ 0)
    (hYZ : ∀ Y : vSub B, ⁅Y.1, Z.1⁆ = (s * f Y) • em₁.1)
    (hK_le_c : LinearMap.ker γ ⊓ LinearMap.ker f ≤ (cSub B).comap (vSub B).subtype) : False := by
  let v := vSub B; let c := cSub B; let cPerp := cPerpSub B
  have hnd' := (isTransLorentzMetric_iff.mp hTL).2.1
  have hinv_cPerp := (isAdInvariant_c_subspaces hh).2.2
  have hcP_ne := cPerp_ne_bot_of_not_atMostTwoStep hSymm hh hGO hTL hdim hdef hStep
  have hcompl_v := isCompl_comap_inf_orthogonal hSymm hdef (inf_le_left : c ≤ v)
  have hdim_cP2 : Module.finrank ℝ cPerp = 2 := by
    have h1 := finrank_le_inf_ker_add_one (⊤ : Submodule ℝ v) γ; rw [top_inf_eq, finrank_top] at h1
    have h2 := finrank_le_inf_ker_add_one (LinearMap.ker γ : Submodule ℝ v) f
    have hmono : Module.finrank ℝ (LinearMap.ker γ ⊓ LinearMap.ker f : Submodule ℝ v) ≤
        Module.finrank ℝ (c.comap v.subtype) := Submodule.finrank_mono hK_le_c
    have hsum : Module.finrank ℝ (c.comap v.subtype) + Module.finrank ℝ (cPerp.comap v.subtype) =
        Module.finrank ℝ v := finrank_compl_sum hcompl_v
    have hdim_cP_eq : Module.finrank ℝ (cPerp.comap v.subtype) = Module.finrank ℝ cPerp :=
      finrank_comap_subtype_eq (W := v) (U := cPerp) inf_le_left
    have hpos : 0 < Module.finrank ℝ cPerp :=
      Nat.pos_of_ne_zero fun h0 ↦ hcP_ne (Submodule.finrank_eq_zero.mp h0)
    have hne1 : Module.finrank ℝ cPerp ≠ 1 := fun h1' ↦
      lemma_csperp_no_one_dim hSymm hnd' hdef hh hGO le_rfl hinv_cPerp h1'
    omega
  have hω_c0 := omega_vanish_on_c_of_wedge hSymm hnd' hdef hh hGO hf_c hf_ne hwf
  have hω_alt := omegaBilin_isAlt B em₁.1
  obtain ⟨Y₁, hY₁, Y₂, hY₂, hω12⟩ : ∃ Y₁ : v, Y₁.1 ∈ cPerp ∧ ∃ Y₂ : v, Y₂.1 ∈ cPerp ∧
      omegaBilin B em₁.1 Y₁ Y₂ ≠ 0 := by
    by_contra hall; push Not at hall; apply hω_ne; refine LinearMap.ext₂ fun A P ↦ ?_
    obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ := mem_sup_of_isCompl hcompl_v A
    obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := mem_sup_of_isCompl hcompl_v P
    have hP₁A₂ : omegaBilin B em₁.1 A₂ P₁ = 0 := by
      have hsk := hω_alt.neg_eq A₂ P₁; have h0 := hω_c0 P₁ A₂ hP₁; linarith
    simp [map_add, hω_c0 A₁ P₁ hA₁, hω_c0 A₁ P₂ hA₁, hP₁A₂, hall A₂ hA₂ P₂ hP₂]
  obtain ⟨Y₃, hY₃, hfY₃⟩ : ∃ Y₃ : v, Y₃.1 ∈ cPerp ∧ f Y₃ ≠ 0 := by
    by_contra hall; push Not at hall; apply hf_ne; refine LinearMap.ext fun Y ↦ ?_
    obtain ⟨A, hA, P, hP, rfl⟩ := mem_sup_of_isCompl hcompl_v Y
    simp [map_add, hf_c A hA, hall P hP]
  have hcent :=
    lemma_csperp_two_dim_center hSymm hnd' hdef hh hGO le_rfl hinv_cPerp hdim_cP2 hY₁ hY₂ Y₃.1
  have hsk :=
    geodesicOrbit_derived_skew hSymm hnd' hh hGO Y₃.1 (lie_mem_derived_one Y₁.1 Y₂.1) Z.2
  rw [hcent, map_zero, LinearMap.zero_apply, zero_add, hYZ Y₃, map_smul, smul_eq_mul] at hsk
  exact hω12 ((mul_eq_zero.mp hsk).resolve_left (mul_ne_zero hs hfY₃))

private theorem coeff_c_vanish_of_bracket_smul {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {e₁ em₁ Z : der1 N} (h1m1 : B e₁.1 em₁.1 = 1) {f : Module.Dual ℝ (vSub B)}
    {s : ℝ} (hs : s ≠ 0) (hact : ∀ Y : vSub B, ⁅Y.1, Z.1⁆ = (s * f Y) • em₁.1)
    (Y : vSub B) (hY : Y.1 ∈ cSub B) : f Y = 0 := by
  have hB : B ⁅Y.1, Z.1⁆ e₁.1 = 0 := by
    rw [(Submodule.mem_bot ℝ).mp (mem_transporter_iff.mp hY.2 Z.1 Z.2), map_zero]; rfl
  rw [hact Y, map_smul, LinearMap.smul_apply, smul_eq_mul, hSymm.eq em₁.1 e₁.1, h1m1,
    mul_one] at hB
  exact (mul_eq_zero.mp hB).resolve_left hs

/-- Elimination of Case (i) (`it:ug1`, `main.tex` L517–521): if $V = 0$ on $\mathfrak{v}$
(i.e. $\phi(\mathfrak{n}) \le \mathfrak{u}_1$), then $\mathfrak{n}$ cannot be $> 2$-step
nilpotent. -/
theorem transLorentz_case1_false [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hTL : IsTransLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hdim : 4 ≤ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hdef : IsDefinite (B.restrict
      (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    (hStep : ¬ (IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2))
    {e₁ e₂ em₁ em : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)}
    {eMid : Fin (Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) - 4) →
      (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)}
    (h1m1 : B e₁.1 em₁.1 = 1)
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    {α β : Module.Dual ℝ (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))}
    {U : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) →ₗ[ℝ]
      (Fin (Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) - 4) → ℝ)}
    (hAct : ∀ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ⁅Y.1, e₁.1⁆ = α Y • e₂.1 + (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = β Y • em₁.1 ∧
      (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧
      ⁅Y.1, em.1⁆ = (-α Y) • em₁.1) : False := by
  let v := vSub B; let c := cSub B; have hnd' := (isTransLorentzMetric_iff.mp hTL).2.1
  have hcP_ne := cPerp_ne_bot_of_not_atMostTwoStep hSymm hh hGO hTL hdim hdef hStep
  have hω₁_ne := omega_one_ne_zero hSymm hh hGO hTL hdim h1m1 (fun Y ↦ (hAct Y).2.2.2.1)
  let Ui : Fin (Module.finrank ℝ (der1 N) - 4) → Module.Dual ℝ v :=
    fun i ↦ (LinearMap.proj i).comp U
  have hact_m (Y : v) : ⁅Y.1, em.1⁆ = (-1 * α Y) • em₁.1 := by
    rw [neg_one_mul]; exact (hAct Y).2.2.2.2
  have hact_2 (Y : v) : ⁅Y.1, e₂.1⁆ = (1 * β Y) • em₁.1 := by rw [one_mul]; exact (hAct Y).2.1
  have hact_mid (i) (Y : v) : ⁅Y.1, (eMid i).1⁆ = (-1 * Ui i Y) • em₁.1 := by
    change ⁅Y.1, (eMid i).1⁆ = (-1 * U Y i) • em₁.1; rw [neg_one_mul]; exact (hAct Y).2.2.1 i
  have hwα := wedgeTwoOneZero_of_bracket_smul hSymm hnd' hh hGO (by norm_num) hact_m
  have hwβ := wedgeTwoOneZero_of_bracket_smul hSymm hnd' hh hGO one_ne_zero hact_2
  have hwU (i) := wedgeTwoOneZero_of_bracket_smul hSymm hnd' hh hGO (by norm_num) (hact_mid i)
  have hker_le_c (Y : v) (hα : α Y = 0) (hβ : β Y = 0) (hU : ∀ i, Ui i Y = 0) : Y.1 ∈ c :=
    c_mem_of_witt_vanish hSpan (by rw [(hAct Y).1, hα, hβ, Finset.sum_eq_zero fun i _ ↦ by
            rw [show U Y i = 0 from hU i, zero_smul]]; simp)
      (by rw [(hAct Y).2.1, hβ, zero_smul]) (hAct Y).2.2.2.1
      (by rw [(hAct Y).2.2.2.2, hα, neg_zero, zero_smul])
      (fun i ↦ by rw [(hAct Y).2.2.1 i, show U Y i = 0 from hU i, neg_zero, zero_smul])
  have hex_f0 : ∃ (f₀ : Module.Dual ℝ v) (Z : der1 N) (s : ℝ), s ≠ 0 ∧
      (∀ Y : v, ⁅Y.1, Z.1⁆ = (s * f₀ Y) • em₁.1) ∧
      f₀ ≠ 0 ∧ (∀ Y : v, Y.1 ∈ c → f₀ Y = 0) ∧ WedgeTwoOneZero (omegaBilin B em₁.1) f₀ := by
    by_cases hα0 : α ≠ 0
    · exact ⟨α, em, -1, by norm_num, hact_m, hα0,
        coeff_c_vanish_of_bracket_smul hSymm h1m1 (by norm_num) hact_m, hwα⟩
    · by_cases hβ0 : β ≠ 0
      · exact ⟨β, e₂, 1, one_ne_zero, hact_2, hβ0,
          coeff_c_vanish_of_bracket_smul hSymm h1m1 one_ne_zero hact_2, hwβ⟩
      · push Not at hα0 hβ0; by_cases hU0 : ∃ i, Ui i ≠ 0
        · obtain ⟨i, hi⟩ := hU0
          exact ⟨Ui i, eMid i, -1, by norm_num, hact_mid i, hi,
            coeff_c_vanish_of_bracket_smul hSymm h1m1 (by norm_num) (hact_mid i), hwU i⟩
        · push Not at hU0; exfalso
          obtain ⟨y, hyP, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcP_ne
          have hyc : y ∈ c := hker_le_c ⟨y, hyP.1⟩ (by rw [hα0]; rfl) (by rw [hβ0]; rfl)
            fun i ↦ by rw [hU0 i]; rfl
          exact hdef.apply_self_ne_zero (v := (⟨y, hyP.1⟩ : v))
            (fun heq ↦ hy0 (congrArg Subtype.val heq)) ((B.mem_orthogonal_iff.mp hyP.2) y hyc)
  obtain ⟨f₀, Z, s, hs, hYZ, hf₀_ne, hf₀_c, hwf₀⟩ := hex_f0
  obtain ⟨γ, hω_eq⟩ := cartan_lemma_one (omegaBilin_isAlt B em₁.1) hf₀_ne hwf₀
  have hω_ne' : wedgeOne γ f₀ ≠ 0 := by rwa [← hω_eq]
  refine contra_of_ker_two_le_c hSymm hh hGO hTL hdim hdef hStep hω₁_ne hf₀_ne hf₀_c hwf₀
    hs hYZ fun Y hY ↦ hker_le_c Y
      (ker_inf_le_ker_of_wedgeOne_wedgeTwoOneZero hω_ne' (hω_eq ▸ hwα) hY)
      (ker_inf_le_ker_of_wedgeOne_wedgeTwoOneZero hω_ne' (hω_eq ▸ hwβ) hY)
      fun i ↦ ker_inf_le_ker_of_wedgeOne_wedgeTwoOneZero hω_ne' (hω_eq ▸ hwU i) hY

private theorem case2_E2_eq_span {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {e₁ e₂ em₁ em : der1 N} {eMid : Fin (Module.finrank ℝ (der1 N) - 4) → der1 N}
    (h1m1 : B e₁.1 em₁.1 = 1) (h2m : B e₂.1 em.1 = 1) (hm11 : B em₁.1 em₁.1 = 0)
    (hmm : B em.1 em.1 = 0) (h1m : B e₁.1 em.1 = 0) (h2m1 : B e₂.1 em₁.1 = 0)
    (hm1m : B em₁.1 em.1 = 0)
    (hMidOrth : ∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
      B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0)
    (hMidON : ∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0)
    {M₂ : Submodule ℝ N} (hem1 : em₁.1 ∈ M₂) (hem : em.1 ∈ M₂)
    (hM₂ : M₂ ≤ Submodule.span ℝ ({em₁.1, em.1} ∪ Set.range fun i ↦ (eMid i).1)) :
    M₂ ⊓ B.orthogonal M₂ = Submodule.span ℝ ({em₁.1, em.1} : Set N) := by
  let E₂ : Submodule ℝ N := Submodule.span ℝ ({em₁.1, em.1} : Set N)
  refine le_antisymm ?_ (Submodule.span_le.mpr <| by
    rintro x (rfl | rfl) <;> refine ⟨by assumption, B.mem_orthogonal_iff.mpr fun z hz ↦ ?_⟩ <;>
      [rw [hSymm.eq z em₁.1]; rw [hSymm.eq z em.1]]
    · refine Submodule.span_induction (p := fun w _ ↦ B em₁.1 w = 0) ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) (hM₂ hz)
      rintro w ((rfl | rfl) | ⟨i, rfl⟩); exacts [hm11, hm1m, (hMidOrth i).2.2.1]
    · refine Submodule.span_induction (p := fun w _ ↦ B em.1 w = 0) ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) (hM₂ hz)
      rintro w ((rfl | rfl) | ⟨i, rfl⟩)
      exacts [hSymm.eq em.1 em₁.1 ▸ hm1m, hmm, (hMidOrth i).2.2.2])
  intro z ⟨hzM₂, hzO⟩; let S := Submodule.span ℝ (Set.range fun i ↦ (eMid i).1)
  have hmem : z - B e₂.1 z • em.1 - B e₁.1 z • em₁.1 ∈ S := by
    refine Submodule.span_induction (p := fun w _ ↦ w - B e₂.1 w • em.1 - B e₁.1 w • em₁.1 ∈ S)
      ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        convert S.add_mem ha hb using 1; simp only [map_add, add_smul]; abel)
      (fun r _ _ ha ↦ by
        convert S.smul_mem r ha using 1; simp only [map_smul, smul_eq_mul]; module) (hM₂ hzM₂)
    rintro w ((rfl | rfl) | ⟨i, rfl⟩)
    · rw [h1m1, h2m1, zero_smul, one_smul, sub_zero, sub_self]; exact S.zero_mem
    · rw [h1m, h2m, one_smul, zero_smul, sub_zero, sub_self]; exact S.zero_mem
    · rw [(hMidOrth i).1, (hMidOrth i).2.1, zero_smul, zero_smul, sub_zero, sub_zero]
      exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hz_eq : z = (∑ i, d i • (eMid i).1) + B e₂.1 z • em.1 + B e₁.1 z • em₁.1 := by rw [hd]; abel
  have hz_sum0 : B (∑ i, d i • (eMid i).1) (∑ j, d j • (eMid j).1) = 0 := by
    have hBzz := hSymm.eq z _ ▸ (B.mem_orthogonal_iff.mp hzO) _
      (hd ▸ M₂.sub_mem (M₂.sub_mem hzM₂ (M₂.smul_mem _ hem)) (M₂.smul_mem _ hem1))
    have ho1 : B em.1 (∑ j, d j • (eMid j).1) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, (hMidOrth j).2.2.2,
        smul_zero]
    have ho2 : B em₁.1 (∑ j, d j • (eMid j).1) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, (hMidOrth j).2.2.1,
        smul_zero]
    conv_lhs at hBzz => rw [hz_eq]
    rwa [map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, ho1, ho2, smul_zero, smul_zero, add_zero,
      add_zero] at hBzz
  have hd0 (i) : d i = 0 := sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    sq_nonneg _).mp ((sum_orthonormal_normSq hMidON d).symm ▸ hz_sum0) i (Finset.mem_univ i)
  rw [hz_eq, Finset.sum_eq_zero fun i _ ↦ by rw [hd0 i, zero_smul], zero_add]
  exact E₂.add_mem (E₂.smul_mem _ (Submodule.subset_span (by simp)))
    (E₂.smul_mem _ (Submodule.subset_span (by simp)))

/-- Elimination of Case (ii) (`it:ug2`, `main.tex` L523–539): if $\alpha \ne 0$, $\mu \ne 0$,
and on $\mathfrak{v}$ the action has the $\mathfrak{u}_2$ normal form, then $\mathfrak{n}$ cannot
be $> 2$-step nilpotent. -/
theorem transLorentz_case2_false [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hTL : IsTransLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hdim : 4 ≤ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hdef : IsDefinite (B.restrict
      (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    (hStep : ¬ (IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2))
    {e₁ e₂ em₁ em : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)}
    {eMid : Fin (Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) - 4) →
      (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)}
    (h1m1 : B e₁.1 em₁.1 = 1) (h2m : B e₂.1 em.1 = 1)
    (hm11 : B em₁.1 em₁.1 = 0) (hmm : B em.1 em.1 = 0)
    (h1m : B e₁.1 em.1 = 0) (h2m1 : B e₂.1 em₁.1 = 0) (hm1m : B em₁.1 em.1 = 0)
    (hMidOrth : ∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
      B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0)
    (hMidON : ∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0)
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    {k0 : Fin (Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) - 4)}
    {α β : Module.Dual ℝ (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))}
    {W : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) →ₗ[ℝ]
      (Fin (Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) - 4) → ℝ)}
    {lam0 μ : ℝ} (hα : α ≠ 0) (hμ : μ ≠ 0) (hWk0 : ∀ Y, W Y k0 = 0)
    (hAct : ∀ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ⁅Y.1, e₁.1⁆ = α Y • e₂.1 + (lam0 * α Y) • (eMid k0).1 +
        (∑ i, W Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = (μ * α Y) • (eMid k0).1 + β Y • em₁.1 ∧
      ⁅Y.1, (eMid k0).1⁆ = (-(lam0 * α Y)) • em₁.1 + (-(μ * α Y)) • em.1 ∧
      (∀ i, i ≠ k0 → ⁅Y.1, (eMid i).1⁆ = (-W Y i) • em₁.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧
      ⁅Y.1, em.1⁆ = (-α Y) • em₁.1) : False := by
  let n' := der1 N; let v := vSub B; let c := cSub B; let cPerp := cPerpSub B
  have hnd' := (isTransLorentzMetric_iff.mp hTL).2.1
  have hinv_n' := isAdInvariant_derivedSeries_one (N := N) h
  have ⟨hinv_v, _, hinv_cPerp⟩ := isAdInvariant_c_subspaces (N := N) (B := B) hh
  have hω₁_ne := omega_one_ne_zero hSymm hh hGO hTL hdim h1m1 (fun Y ↦ (hAct Y).2.2.2.2.1)
  have hact_m (Y : v) : ⁅Y.1, em.1⁆ = (-1 * α Y) • em₁.1 := by
    rw [neg_one_mul]; exact (hAct Y).2.2.2.2.2
  have hwα := wedgeTwoOneZero_of_bracket_smul hSymm hnd' hh hGO (by norm_num) hact_m
  have hα_c := coeff_c_vanish_of_bracket_smul hSymm h1m1 (by norm_num) hact_m
  obtain ⟨γ, hω_eq⟩ := cartan_lemma_one (omegaBilin_isAlt B em₁.1) hα hwα
  have hω_ne' : wedgeOne γ α ≠ 0 := by rwa [← hω_eq]
  let Wi : Fin (Module.finrank ℝ n' - 4) → Module.Dual ℝ v := fun i ↦ (LinearMap.proj i).comp W
  have hW_ker (i) : LinearMap.ker γ ⊓ LinearMap.ker α ≤ LinearMap.ker (Wi i) := fun Y hY ↦ by
    by_cases hik : i = k0; · rw [hik]; exact hWk0 Y
    have hact_i (Z : v) : ⁅Z.1, (eMid i).1⁆ = (-1 * Wi i Z) • em₁.1 := by
      change ⁅Z.1, (eMid i).1⁆ = (-1 * W Z i) • em₁.1; rw [neg_one_mul]
      exact (hAct Z).2.2.2.1 i hik
    exact ker_inf_le_ker_of_wedgeOne_wedgeTwoOneZero hω_ne'
      (hω_eq ▸ wedgeTwoOneZero_of_bracket_smul hSymm hnd' hh hGO (by norm_num) hact_i) hY
  have hcompl_v := isCompl_comap_inf_orthogonal hSymm hdef (inf_le_left : c ≤ v)
  let P_v := cPerp.comap v.subtype; let C_v := c.comap v.subtype
  have hK_vanish (Y : v) (hαY : α Y = 0) (hβY : β Y = 0) (hWY : ∀ i, W Y i = 0) : Y.1 ∈ c :=
    c_mem_of_witt_vanish hSpan
      (by rw [(hAct Y).1, hαY, hβY, Finset.sum_eq_zero fun i _ ↦ by rw [hWY i, zero_smul]]; simp)
      (by rw [(hAct Y).2.1, hαY, hβY]; simp) (hAct Y).2.2.2.2.1
      (by rw [(hAct Y).2.2.2.2.2, hαY, neg_zero, zero_smul]) fun i ↦ by
        by_cases hik : i = k0
        · rw [hik, (hAct Y).2.2.1, hαY]; simp
        · rw [(hAct Y).2.2.2.1 i hik, hWY i, neg_zero, zero_smul]
  by_cases hβ_le : LinearMap.ker γ ⊓ LinearMap.ker α ≤ LinearMap.ker β
  · exact contra_of_ker_two_le_c hSymm hh hGO hTL hdim hdef hStep hω₁_ne hα hα_c hwα
      (by norm_num : (-1 : ℝ) ≠ 0) hact_m fun Y hY ↦ hK_vanish Y hY.2 (hβ_le hY) (hW_ker · hY)
  let K3 : Submodule ℝ v := LinearMap.ker γ ⊓ LinearMap.ker α ⊓ LinearMap.ker β
  let S₁ := Submodule.span ℝ ({e₂.1, em₁.1, em.1} ∪ Set.range fun i ↦ (eMid i).1)
  let S₂ := Submodule.span ℝ ({em₁.1, em.1} ∪ Set.range fun i ↦ (eMid i).1)
  let M₁ := bracketSubmodule v n'; let M₂ := bracketSubmodule v M₁
  have hinv_M₂ := isAdInvariant_bracket hinv_v (isAdInvariant_bracket hinv_v hinv_n')
  have sp2 {x : N} (hx : x ∈ ({em₁.1, em.1} ∪ Set.range fun i ↦ (eMid i).1)) : x ∈ S₂ :=
    Submodule.subset_span hx
  have hS₂_act (Y : v) : ⁅Y.1, e₂.1⁆ ∈ S₂ ∧ ⁅Y.1, em₁.1⁆ ∈ S₂ ∧ ⁅Y.1, em.1⁆ ∈ S₂ ∧
      ∀ i, ⁅Y.1, (eMid i).1⁆ ∈ S₂ :=
    ⟨(hAct Y).2.1 ▸ S₂.add_mem (S₂.smul_mem _ (sp2 (Or.inr ⟨k0, rfl⟩))) (S₂.smul_mem _ (sp2
        (by simp))), (hAct Y).2.2.2.2.1 ▸ S₂.zero_mem,
      (hAct Y).2.2.2.2.2 ▸ S₂.smul_mem _ (sp2 (by simp)), fun i ↦ by
        by_cases hik : i = k0
        · rw [hik, (hAct Y).2.2.1]
          exact S₂.add_mem (S₂.smul_mem _ (sp2 (by simp))) (S₂.smul_mem _ (sp2 (by simp)))
        · rw [(hAct Y).2.2.2.1 i hik]; exact S₂.smul_mem _ (sp2 (by simp))⟩
  have hM₁_le_S₁ : M₁ ≤ S₁ := by
    rw [show M₁ = bracketSubmodule v n' from rfl, bracketSubmodule_def, Submodule.span_le]
    rintro _ ⟨Y, hYv, X, hXn, rfl⟩
    have hS₂₁ : S₂ ≤ S₁ := Submodule.span_mono <| Set.union_subset
      (Set.insert_subset_iff.mpr ⟨Or.inl (by simp),
        Set.singleton_subset_iff.mpr (Or.inl (by simp))⟩)
      (Set.range_subset_iff.mpr fun i ↦ Or.inr ⟨i, rfl⟩)
    refine forall_of_witt_span hSpan ((S₁.comap n'.subtype).comap (adDerivedHom (N := N) Y))
      (by change ⁅Y, e₁.1⁆ ∈ S₁; rw [(hAct ⟨Y, hYv⟩).1]
          exact S₁.add_mem (S₁.add_mem (S₁.add_mem (S₁.smul_mem _ (Submodule.subset_span (by simp)))
            (S₁.smul_mem _ (Submodule.subset_span (Or.inr ⟨k0, rfl⟩)))) (S₁.sum_mem fun j _ ↦
            S₁.smul_mem _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))))
            (S₁.smul_mem _ (Submodule.subset_span (by simp))))
      (hS₂₁ (hS₂_act ⟨Y, hYv⟩).1) (hS₂₁ (hS₂_act ⟨Y, hYv⟩).2.1)
      (hS₂₁ (hS₂_act ⟨Y, hYv⟩).2.2.1) (fun i ↦ hS₂₁ ((hS₂_act ⟨Y, hYv⟩).2.2.2 i)) ⟨X, hXn⟩
  have hM₂_le_S₂ : M₂ ≤ S₂ := by
    rw [show M₂ = bracketSubmodule v M₁ from rfl, bracketSubmodule_def, Submodule.span_le]
    rintro _ ⟨Y, hYv, X, hXM₁, rfl⟩
    refine Submodule.span_induction (p := fun Z _ ↦ ⁅Y, Z⁆ ∈ S₂) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [lie_add]; exact S₂.add_mem ha hb)
      (fun r _ _ ha ↦ by rw [lie_smul]; exact S₂.smul_mem r ha) (hM₁_le_S₁ hXM₁)
    rintro z ((rfl | rfl | rfl) | ⟨i, rfl⟩)
    exacts [(hS₂_act ⟨Y, hYv⟩).1, (hS₂_act ⟨Y, hYv⟩).2.1, (hS₂_act ⟨Y, hYv⟩).2.2.1,
      (hS₂_act ⟨Y, hYv⟩).2.2.2 i]
  obtain ⟨Yα, hYα⟩ := exists_apply_ne_zero hα
  have hem1_M₂ : em₁.1 ∈ M₂ := by
    have h2_eq : ⁅Yα.1, ⁅Yα.1, (eMid k0).1⁆⁆ = (μ * α Yα * α Yα) • em₁.1 := by
      rw [(hAct Yα).2.2.1, lie_add, lie_smul, lie_smul, (hAct Yα).2.2.2.2.1,
        (hAct Yα).2.2.2.2.2, smul_zero, zero_add]; module
    rw [← inv_smul_smul₀ (mul_ne_zero (mul_ne_zero hμ hYα) hYα) em₁.1, ← h2_eq]
    exact M₂.smul_mem _ (lie_mem_bracketSubmodule Yα.2 (lie_mem_bracketSubmodule Yα.2 (eMid k0).2))
  have hem_M₂ : em.1 ∈ M₂ := by
    have h3_eq : ⁅Yα.1, ⁅Yα.1, e₂.1⁆⁆ - (-(μ * α Yα * lam0 * α Yα)) • em₁.1 =
        (-(μ * α Yα * μ * α Yα)) • em.1 := by
      rw [(hAct Yα).2.1, lie_add, lie_smul, lie_smul, (hAct Yα).2.2.1,
        (hAct Yα).2.2.2.2.1, smul_zero, add_zero, smul_add, smul_smul, smul_smul]; module
    rw [← inv_smul_smul₀ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hμ hYα) hμ)
      hYα)) em.1, ← h3_eq]
    exact M₂.smul_mem _ (M₂.sub_mem
      (lie_mem_bracketSubmodule Yα.2 (lie_mem_bracketSubmodule Yα.2 e₂.2)) (M₂.smul_mem _ hem1_M₂))
  let E₂ : Submodule ℝ N := Submodule.span ℝ ({em₁.1, em.1} : Set N)
  have hinv_E₂ : IsAdInvariant h E₂ := by
    change IsAdInvariant h (Submodule.span ℝ ({em₁.1, em.1} : Set N))
    rw [← case2_E2_eq_span hSymm h1m1 h2m hm11 hmm h1m h2m1 hm1m hMidOrth hMidON
      hem1_M₂ hem_M₂ hM₂_le_S₂]
    exact isAdInvariant_inf hinv_M₂ (isAdInvariant_orthogonal hh hinv_M₂)
  let L : Submodule ℝ N := cPerp ⊓ transporter n' E₂
  have hinv_L := isAdInvariant_inf hinv_cPerp (isAdInvariant_transporter hinv_n' hinv_E₂)
  have hBE2 (i z) (hz : z ∈ E₂) : B z (eMid i).1 = 0 :=
    (Submodule.span_le (p := LinearMap.ker (B.flip (eMid i).1 : N →ₗ[ℝ] ℝ))).mpr
      (by rintro w (rfl | rfl); exacts [(hMidOrth i).2.2.1, (hMidOrth i).2.2.2]) hz
  have hL_eq_ker (Y : v) : Y.1 ∈ L ↔ Y.1 ∈ cPerp ∧ α Y = 0 ∧ ∀ i, W Y i = 0 := by
    refine ⟨fun ⟨hYcP, hYT⟩ ↦ ?_, fun ⟨hYcP, hαY, hWY⟩ ↦
      ⟨hYcP, mem_transporter_iff.mpr fun X hXn ↦ ?_⟩⟩
    · have hαY : α Y = 0 := by
        have hk0 := hBE2 k0 _ (mem_transporter_iff.mp hYT e₂.1 e₂.2)
        have h1k : B (eMid k0).1 (eMid k0).1 = 1 := by simpa only [↓reduceIte] using hMidON k0 k0
        rw [(hAct Y).2.1, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, h1k, (hMidOrth k0).2.2.1] at hk0
        exact (mul_eq_zero.mp (by linarith)).resolve_left hμ
      refine ⟨hYcP, hαY, fun i ↦ ?_⟩; by_cases hik : i = k0; · rw [hik]; exact hWk0 Y
      have h0 := hBE2 i _ (mem_transporter_iff.mp hYT e₁.1 e₁.2)
      have hk0i : B (eMid k0).1 (eMid i).1 = 0 := by
        have h := hMidON k0 i; rwa [ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hik] at h
      rw [(hAct Y).1, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        (hMidOrth i).2.1, hk0i, sum_orthonormal_apply hMidON (W Y) i, (hMidOrth i).2.2.2] at h0
      linarith
    · exact forall_of_witt_span hSpan ((E₂.comap n'.subtype).comap (adDerivedHom (N := N) Y.1))
        (by change ⁅Y.1, e₁.1⁆ ∈ E₂; rw [(hAct Y).1, hαY, Finset.sum_eq_zero fun j _ ↦ by
              rw [hWY j, zero_smul]]; simp only [mul_zero, zero_smul, zero_add, add_zero]
            exact E₂.smul_mem _ (Submodule.subset_span (by simp)))
        (by change ⁅Y.1, e₂.1⁆ ∈ E₂; rw [(hAct Y).2.1, hαY, mul_zero, zero_smul, zero_add]
            exact E₂.smul_mem _ (Submodule.subset_span (by simp)))
        (by change ⁅Y.1, em₁.1⁆ ∈ E₂; rw [(hAct Y).2.2.2.2.1]; exact E₂.zero_mem)
        (by change ⁅Y.1, em.1⁆ ∈ E₂; rw [(hAct Y).2.2.2.2.2, hαY, neg_zero, zero_smul]
            exact E₂.zero_mem)
        (fun i ↦ by change ⁅Y.1, (eMid i).1⁆ ∈ E₂; by_cases hik : i = k0
                    · rw [hik, (hAct Y).2.2.1, hαY]; simp [E₂.zero_mem]
                    · rw [(hAct Y).2.2.2.1 i hik, hWY i]; simp [E₂.zero_mem]) ⟨X, hXn⟩
  have hω_c0 := omega_vanish_on_c_of_wedge hSymm hnd' hdef hh hGO hα_c hα hwα
  have hCv_eq_K3 : C_v = K3 := le_antisymm (fun A hA ↦ by
    have hAγ : γ A = 0 := by
      have h0 := hω_eq ▸ hω_c0 A Yα hA; rw [wedgeOne_apply, hα_c A hA, mul_zero, sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hYα
    have hAβ : β A = 0 := by
      have hB : B ⁅A.1, e₂.1⁆ e₁.1 = 0 := by
        have h0 := (Submodule.mem_bot ℝ).mp (mem_transporter_iff.mp hA.2 e₂.1 e₂.2)
        change ⁅A.1, e₂.1⁆ = 0 at h0; rw [h0, map_zero]; rfl
      rw [(hAct A).2.1, hα_c A hA, mul_zero, zero_smul, zero_add, map_smul, LinearMap.smul_apply,
        smul_eq_mul, hSymm.eq em₁.1 e₁.1, h1m1, mul_one] at hB; exact hB
    exact ⟨⟨hAγ, hα_c A hA⟩, hAβ⟩) fun Y ⟨⟨hYγ, hYα⟩, hYβ⟩ ↦
      hK_vanish Y hYα hYβ (hW_ker · ⟨hYγ, hYα⟩)
  have hdim_cP_eq3 : Module.finrank ℝ P_v = 3 := by
    have h1 := finrank_inf_ker_eq_sub_one (W := (⊤ : Submodule ℝ v)) (f := γ) fun hle ↦ hω_ne' <|
      LinearMap.ext₂ fun x y ↦ by simp [wedgeOne_apply, show γ x = 0 from hle trivial,
        show γ y = 0 from hle trivial]
    rw [top_inf_eq] at h1
    have h2 := finrank_inf_ker_eq_sub_one (W := LinearMap.ker γ) (f := α) fun hle ↦ hω_ne' <|
      LinearMap.ext₂ fun x z ↦ by
        have hm := hle (by change γ (γ z • x - γ x • z) = 0; simp [map_sub, map_smul, mul_comm])
        simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at hm
        change wedgeOne γ α x z = 0; rw [wedgeOne_apply]; linarith
    have h3 : Module.finrank ℝ (LinearMap.ker γ ⊓ LinearMap.ker α : Submodule ℝ v) ≤
        Module.finrank ℝ K3 + 1 := finrank_le_inf_ker_add_one _ β
    obtain ⟨Y₀, hY₀_K, hY₀_β⟩ : ∃ Y₀ : v, Y₀ ∈ LinearMap.ker γ ⊓ LinearMap.ker α ∧ β Y₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hβ_le fun Y hY ↦ hall Y hY
    have hK3_lt : Module.finrank ℝ K3 <
        Module.finrank ℝ (LinearMap.ker γ ⊓ LinearMap.ker α : Submodule ℝ v) :=
      Submodule.finrank_lt_finrank_of_lt <|
        lt_of_le_of_ne inf_le_left fun heq ↦ hY₀_β (show Y₀ ∈ K3 from heq ▸ hY₀_K).2
    have hKC : Module.finrank ℝ K3 = Module.finrank ℝ C_v := by rw [hCv_eq_K3]
    have hsum_CP : Module.finrank ℝ C_v + Module.finrank ℝ P_v = Module.finrank ℝ v :=
      finrank_compl_sum hcompl_v
    have h2' : Module.finrank ℝ (LinearMap.ker γ : Submodule ℝ v) + 1 = Module.finrank ℝ v := by
      simpa only [finrank_top] using h1
    have hK3_eq : Module.finrank ℝ K3 + 1 =
        Module.finrank ℝ (LinearMap.ker γ ⊓ LinearMap.ker α : Submodule ℝ v) := by omega
    linarith [h2, h2', hK3_eq, hKC, hsum_CP]
  let L_v : Submodule ℝ v := L.comap v.subtype
  have hL_dim_eq : Module.finrank ℝ L_v = Module.finrank ℝ L :=
    finrank_comap_subtype_eq (W := v) (U := L) (inf_le_left.trans inf_le_left)
  have hL_pos : 1 ≤ Module.finrank ℝ L := by
    have h1 := finrank_le_inf_ker_add_one P_v γ
    have h2 := finrank_le_inf_ker_add_one (P_v ⊓ LinearMap.ker γ) α
    have hle : P_v ⊓ (LinearMap.ker γ ⊓ LinearMap.ker α) ≤ L_v := fun Y ⟨hYP, hYγ, hYα⟩ ↦ by
      change Y.1 ∈ L; exact (hL_eq_ker Y).mpr ⟨hYP, hYα, fun i ↦ hW_ker i ⟨hYγ, hYα⟩⟩
    have hmono := Submodule.finrank_mono hle; rw [inf_assoc] at h2; omega
  have hL_le_2 : Module.finrank ℝ L ≤ 2 := by
    have hdim_Pα : Module.finrank ℝ (P_v ⊓ LinearMap.ker α : Submodule ℝ v) + 1 =
        Module.finrank ℝ P_v := finrank_inf_ker_eq_sub_one (W := P_v) (f := α) fun hle ↦ hα <|
      LinearMap.ext fun Y ↦ by
        obtain ⟨A, hA, P, hP, rfl⟩ := mem_sup_of_isCompl hcompl_v Y
        change α (A + P) = 0; rw [map_add, hα_c A hA, hle hP, add_zero]
    have hmono : Module.finrank ℝ L_v ≤
        Module.finrank ℝ (P_v ⊓ LinearMap.ker α : Submodule ℝ v) :=
      Submodule.finrank_mono fun Y hYL ↦ ⟨((hL_eq_ker Y).mp hYL).1, ((hL_eq_ker Y).mp hYL).2.1⟩
    omega
  rcases (by omega : Module.finrank ℝ L = 1 ∨ Module.finrank ℝ L = 2) with h1 | h2
  · exact lemma_csperp_no_one_dim hSymm hnd' hdef hh hGO inf_le_left hinv_L h1
  · let L' : Submodule ℝ N := cPerp ⊓ B.orthogonal L
    have hinv_L' := isAdInvariant_inf hinv_cPerp (isAdInvariant_orthogonal hh hinv_L)
    have hcompl_L := isCompl_comap_inf_orthogonal hSymm hdef (inf_le_left.trans inf_le_left : L ≤ v)
    let L'_v : Submodule ℝ v := L'.comap v.subtype
    have hL_le_cP : L_v ≤ P_v := fun Y hY ↦ (hL_eq_ker Y).mp hY |>.1
    have hsup_P : L_v ⊔ L'_v = P_v := le_antisymm (sup_le hL_le_cP fun Y hY ↦ hY.1) fun Y hYP ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_isCompl hcompl_L Y
      have hbP : b ∈ P_v :=
        (show Y - a = b by rw [← hab, add_sub_cancel_left]) ▸ P_v.sub_mem hYP (hL_le_cP ha)
      rw [← hab]; exact Submodule.add_mem_sup ha ⟨hbP, hb.2⟩
    have hinf_P : L_v ⊓ L'_v = ⊥ := eq_bot_iff.mpr fun Y ⟨hYL, hYL'⟩ ↦ by
      have hbot := hcompl_L.inf_eq_bot; rw [eq_bot_iff] at hbot; exact hbot ⟨hYL, ⟨Y.2, hYL'.2⟩⟩
    have hdim_sumL : Module.finrank ℝ L_v + Module.finrank ℝ L'_v = Module.finrank ℝ P_v := by
      have := Submodule.finrank_sup_add_finrank_inf_eq L_v L'_v
      rw [hsup_P, hinf_P, finrank_bot, add_zero] at this; exact this.symm
    have hL'_dim_eq : Module.finrank ℝ L'_v = Module.finrank ℝ L' :=
      finrank_comap_subtype_eq (W := v) (U := L') (inf_le_left.trans inf_le_left)
    have hL'_1 : Module.finrank ℝ L' = 1 := by omega
    exact lemma_csperp_no_one_dim hSymm hnd' hdef hh hGO inf_le_left hinv_L' hL'_1

private theorem householder_witt_basis {B : BilinForm ℝ N} {n' : Submodule ℝ N}
    {e₁ e₂ em₁ em : n'} {d : ℕ} {eMid : Fin d → n'}
    (hMidOrth : ∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
      B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0)
    (hMidON : ∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0)
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    (H : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hH_orth : ∀ x y, ∑ i, H x i * H y i = ∑ i, x i * y i)
    (hHsym : ∀ i j, H (Pi.single i 1) j = H (Pi.single j 1) i) :
    let eMid' : Fin d → n' := fun i ↦ ∑ j, H (Pi.single i 1) j • eMid j
    (∀ i, B e₁.1 (eMid' i).1 = 0 ∧ B e₂.1 (eMid' i).1 = 0 ∧
        B em₁.1 (eMid' i).1 = 0 ∧ B em.1 (eMid' i).1 = 0) ∧
      (∀ i j, B (eMid' i).1 (eMid' j).1 = if i = j then 1 else 0) ∧
      Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid') = ⊤ ∧
      (∀ z i, (∑ j, H (Pi.single i 1) j * z j) = H z i) ∧
      (∀ z, (∑ i, H z i • (eMid' i).1) = ∑ j, z j • (eMid j).1) := by
  intro eMid'
  have heMid'_ON (i j) : B (eMid' i).1 (eMid' j).1 = if i = j then 1 else 0 := by
    simp only [eMid', Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hMidON, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hsum : (∑ a, (Pi.single i (1 : ℝ) : Fin d → ℝ) a *
        (Pi.single j (1 : ℝ) : Fin d → ℝ) a) = if i = j then 1 else 0 := by
      simp [Pi.single_apply, eq_comm]
    rw [← hsum, ← hH_orth (Pi.single i 1) (Pi.single j 1)]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have heMid'_orth (i) : B e₁.1 (eMid' i).1 = 0 ∧ B e₂.1 (eMid' i).1 = 0 ∧
      B em₁.1 (eMid' i).1 = 0 ∧ B em.1 (eMid' i).1 = 0 := by
    simp only [eMid', Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, smul_eq_mul]
    exact ⟨Finset.sum_eq_zero fun j _ ↦ by rw [(hMidOrth j).1, mul_zero],
      Finset.sum_eq_zero fun j _ ↦ by rw [(hMidOrth j).2.1, mul_zero],
      Finset.sum_eq_zero fun j _ ↦ by rw [(hMidOrth j).2.2.1, mul_zero],
      Finset.sum_eq_zero fun j _ ↦ by rw [(hMidOrth j).2.2.2, mul_zero]⟩
  have heMid_recover (j) : eMid j = ∑ i, H (Pi.single i 1) j • eMid' i := by
    have hsum : (∑ i, H (Pi.single i 1) j • eMid' i) =
        ∑ b, (∑ i, H (Pi.single j 1) i * H (Pi.single i 1) b) • eMid b := by
      simp_rw [eMid', Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hHsym i j]
    have hcoeff (b) : (∑ i, H (Pi.single j 1) i * H (Pi.single i 1) b) =
        if b = j then 1 else 0 := by
      simp_rw [fun i ↦ hHsym i b, hH_orth (Pi.single j 1) (Pi.single b 1), Pi.single_apply]
      simp [eq_comm]
    rw [hsum]; simp [hcoeff]
  have hSpan' : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid') = ⊤ := eq_top_iff.mpr <|
    fun x _ ↦ forall_of_witt_span hSpan _ (Submodule.subset_span (Or.inl (by simp)))
      (Submodule.subset_span (Or.inl (by simp))) (Submodule.subset_span (Or.inl (by simp)))
      (Submodule.subset_span (Or.inl (by simp))) (fun j ↦ heMid_recover j ▸ Submodule.sum_mem _
        fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))) x
  have hH_dot_eval (z : Fin d → ℝ) (i) : (∑ j, H (Pi.single i 1) j * z j) = H z i := by
    conv_rhs => rw [show z = ∑ j, z j • Pi.single j (1 : ℝ) from
      funext fun k ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
    simp_rw [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hHsym]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrot_sum (z : Fin d → ℝ) : (∑ i, H z i • (eMid' i).1) = ∑ j, z j • (eMid j).1 := by
    have hsum : (∑ j, z j • eMid j) = ∑ i, H z i • eMid' i := by
      conv_lhs => arg 2; ext j; rw [heMid_recover j, Finset.smul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [smul_smul, mul_comm (z _), ← Finset.sum_smul, hH_dot_eval]
    simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val hsum).symm
  exact ⟨heMid'_orth, heMid'_ON, hSpan', hH_dot_eval, hrot_sum⟩

private theorem alpha_eq_zero_of_triangular [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (hTL : IsTransLorentzMetric (B.restrict (der1 N)))
    (hdim : 4 ≤ Module.finrank ℝ (der1 N)) (hdef : IsDefinite (B.restrict (vSub B)))
    (hStep : ¬ (IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2))
    {e₁ e₂ em₁ em : der1 N} {eMid : Fin (Module.finrank ℝ (der1 N) - 4) → der1 N}
    (h1m1 : B e₁.1 em₁.1 = 1) (h2m : B e₂.1 em.1 = 1) (hm11 : B em₁.1 em₁.1 = 0)
    (hmm : B em.1 em.1 = 0) (h1m : B e₁.1 em.1 = 0) (h2m1 : B e₂.1 em₁.1 = 0)
    (hm1m : B em₁.1 em.1 = 0)
    (hMidOrth : ∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
      B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0)
    (hMidON : ∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0)
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    {α β : Module.Dual ℝ (vSub B)} {U V : vSub B →ₗ[ℝ] (Fin (Module.finrank ℝ (der1 N) - 4) → ℝ)}
    (hActY : ∀ Y : vSub B,
      ⁅Y.1, e₁.1⁆ = α Y • e₂.1 + (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
      (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧ ⁅Y.1, em.1⁆ = (-α Y) • em₁.1)
    (hαV : ∀ Y₁ Y₂ : vSub B, ∀ i, α Y₂ * V Y₁ i = α Y₁ * V Y₂ i)
    (hUV : ∀ Y₁ Y₂ : vSub B, ∑ i, U Y₁ i * V Y₂ i = ∑ i, U Y₂ i * V Y₁ i) : α = 0 := by
  let v := vSub B; by_contra hα_ne; by_cases hV0 : V = 0
  · refine transLorentz_case1_false hSymm hh hGO hTL hdim hdef hStep h1m1 hSpan (α := α)
      (β := β) (U := U) fun Y ↦ ?_
    obtain ⟨h1, h2, hmid, hm1, hm⟩ := hActY Y; have hVY (i) : V Y i = 0 := by rw [hV0]; rfl
    have hsumV : (∑ i, V Y i • (eMid i).1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hVY i, zero_smul]
    exact ⟨h1, by rw [h2, hsumV, zero_add], fun i ↦ by
      rw [hmid i, hVY i, neg_zero, zero_smul, add_zero], hm1, hm⟩
  obtain ⟨Y₀, hY₀_α⟩ := exists_apply_ne_zero hα_ne; obtain ⟨Y₁, hY₁_V⟩ := exists_apply_ne_zero hV0
  have hVY₀_ne : V Y₀ ≠ 0 := fun h0 ↦ hY₁_V <| funext fun i ↦ by
    have h := hαV Y₁ Y₀ i; rw [h0, Pi.zero_apply, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hY₀_α
  have hm4_pos : 0 < Module.finrank ℝ (der1 N) - 4 := by
    by_contra h0
    exact hVY₀_ne (funext fun i ↦ Fin.elim0 ((by omega : Module.finrank ℝ (der1 N) - 4 = 0) ▸ i))
  let k0 : Fin (Module.finrank ℝ (der1 N) - 4) := ⟨0, hm4_pos⟩
  obtain ⟨H, r₀, hr₀_ne, hH_orth, hHsym, hHw0⟩ := exists_householder_linearMap k0 hVY₀_ne
  let eMid' : Fin (Module.finrank ℝ (der1 N) - 4) → der1 N :=
    fun i ↦ ∑ j, H (Pi.single i 1) j • eMid j
  obtain ⟨heMid'_orth, heMid'_ON, hSpan', hH_dot_eval, hrot_sum⟩ :=
    householder_witt_basis hMidOrth hMidON hSpan H hH_orth hHsym
  let U' := H.comp U; let V' := H.comp V; let μ : ℝ := r₀ / α Y₀
  have hμ_ne : μ ≠ 0 := div_ne_zero hr₀_ne hY₀_α
  have hV'_eq (Y : v) (i) : V' Y i = if i = k0 then μ * α Y else 0 := by
    have hVY : V Y = (α Y / α Y₀) • V Y₀ := by
      ext j; have h := hαV Y Y₀ j; simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hY₀_α]; linarith
    change H (V Y) i = _; rw [hVY, map_smul, Pi.smul_apply, hHw0, smul_eq_mul, Pi.single_apply]
    split_ifs
    · dsimp only [μ]; field_simp [hY₀_α]
    · ring
  let lam0 : ℝ := U' Y₀ k0 / α Y₀
  have hU'_k0 (Y : v) : U' Y k0 = lam0 * α Y := by
    have h1 : ∑ i, U' Y i * V' Y₀ i = ∑ i, U' Y₀ i * V' Y i := by
      change ∑ i, H (U Y) i * H (V Y₀) i = ∑ i, H (U Y₀) i * H (V Y) i
      rw [hH_orth, hH_orth]; exact hUV Y Y₀
    simp only [hV'_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    have := mul_left_cancel₀ hμ_ne (by linarith : μ * (U' Y k0 * α Y₀) = μ * (U' Y₀ k0 * α Y))
    dsimp only [lam0]; field_simp [hY₀_α]; linarith
  let W : v →ₗ[ℝ] (Fin (Module.finrank ℝ (der1 N) - 4) → ℝ) :=
    { toFun := fun Y i ↦ if i = k0 then 0 else U' Y i
      map_add' := fun _ _ ↦ funext fun i ↦ by simp only [Pi.add_apply, map_add]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, map_smul]; split_ifs <;> simp }
  refine transLorentz_case2_false hSymm hh hGO hTL hdim hdef hStep h1m1 h2m hm11 hmm h1m h2m1
    hm1m heMid'_orth heMid'_ON hSpan' (k0 := k0) (α := α) (β := β) (W := W) (lam0 := lam0)
    (μ := μ) hα_ne hμ_ne (fun Y ↦ by
      dsimp only [W, LinearMap.coe_mk, AddHom.coe_mk]; simp only [↓reduceIte]) fun Y ↦ ?_
  obtain ⟨h1, h2, hmid, hm1, hm⟩ := hActY Y
  have hsumU : (∑ i, U Y i • (eMid i).1) =
      (lam0 * α Y) • (eMid' k0).1 + ∑ i, W Y i • (eMid' i).1 := by
    rw [← hrot_sum (U Y)]; change (∑ i, U' Y i • (eMid' i).1) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hU'_k0 Y]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
  have hsumV : (∑ i, V Y i • (eMid i).1) = (μ * α Y) • (eMid' k0).1 := by
    rw [← hrot_sum (V Y)]; change (∑ i, V' Y i • (eMid' i).1) = _
    simp only [hV'_eq, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heMid'_act (i) : ⁅Y.1, (eMid' i).1⁆ = (-U' Y i) • em₁.1 + (-V' Y i) • em.1 := by
    simp only [eMid', Submodule.coe_sum, SetLike.val_smul, lie_sum, lie_smul, hmid]
    simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
    have hd {z : N} (w : Fin _ → ℝ) : (∑ j, H (Pi.single i 1) j * (-w j)) • z = (-H w i) • z := by
      rw [← hH_dot_eval w i, ← Finset.sum_neg_distrib, Finset.sum_congr rfl fun _ _ ↦ mul_neg _ _]
    exact congrArg₂ (· + ·) (hd (U Y)) (hd (V Y))
  refine ⟨by rw [h1, hsumU]; abel, by rw [h2, hsumV],
    by rw [heMid'_act k0, hU'_k0 Y, hV'_eq Y k0]; simp only [↓reduceIte], fun i hi ↦ ?_, hm1, hm⟩
  rw [heMid'_act i, hV'_eq Y i, ite_eq_right_iff.mpr fun h ↦ absurd h hi, neg_zero, zero_smul,
    add_zero]; change _ = (-if i = k0 then 0 else U' Y i) • em₁.1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]

private theorem nonprop_of_case3 [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (hTL : IsTransLorentzMetric (B.restrict (der1 N)))
    (hdim : 4 ≤ Module.finrank ℝ (der1 N)) (hdef : IsDefinite (B.restrict (vSub B)))
    (hStep : ¬ (IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2))
    {e₁ e₂ em₁ em : der1 N} {eMid : Fin (Module.finrank ℝ (der1 N) - 4) → der1 N}
    (h1m1 : B e₁.1 em₁.1 = 1) (h2m : B e₂.1 em.1 = 1) (h1m : B e₁.1 em.1 = 0)
    (h2m1 : B e₂.1 em₁.1 = 0) (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    {β : Module.Dual ℝ (vSub B)} {U V : vSub B →ₗ[ℝ] (Fin (Module.finrank ℝ (der1 N) - 4) → ℝ)}
    (hAct0 : ∀ Y : vSub B, ⁅Y.1, e₁.1⁆ = (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
      (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧ ⁅Y.1, em.1⁆ = 0)
    {c₁ c₂ : ℝ} (hcomb : c₁ • U + c₂ • V = 0) : c₁ = 0 ∧ c₂ = 0 := by
  let n' := der1 N; let v := vSub B; by_contra hnot
  have hr2_pos : 0 < c₁ ^ 2 + c₂ ^ 2 := by
    by_cases hc1 : c₁ = 0
    · nlinarith [sq_pos_of_ne_zero fun hc2 ↦ hnot ⟨hc1, hc2⟩]
    · nlinarith [sq_pos_of_ne_zero hc1]
  let r := Real.sqrt (c₁ ^ 2 + c₂ ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  let a : ℝ := c₁ / r; let b : ℝ := c₂ / r
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hr2 : r ^ 2 = c₁ ^ 2 + c₂ ^ 2 := Real.sq_sqrt hr2_pos.le
    dsimp only [a, b]; field_simp [hr_pos.ne']; linarith
  let e₁' := b • e₁ - a • e₂; let e₂' := a • e₁ + b • e₂
  let em₁' := b • em₁ - a • em; let em' := a • em₁ + b • em
  have h1m1' : B e₁'.1 em₁'.1 = 1 := by
    simp only [e₁', em₁', Submodule.coe_sub, SetLike.val_smul, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h1m1, h1m, h2m1, h2m]; linear_combination hab
  have hSpan' : Submodule.span ℝ ({e₁', e₂', em₁', em'} ∪ Set.range eMid) = ⊤ :=
    eq_top_iff.mpr <| by
    let S' : Submodule ℝ n' := Submodule.span ℝ ({e₁', e₂', em₁', em'} ∪ Set.range eMid)
    have hinv (x y x' y' : n') (hx' : x' = b • x - a • y) (hy' : y' = a • x + b • y)
        (hmx : x' ∈ S') (hmy : y' ∈ S') : x ∈ S' ∧ y ∈ S' := by
      have hx : x = b • x' + a • y' := by
        rw [hx', hy', show b • (b • x - a • y) + a • (a • x + b • y) = (a ^ 2 + b ^ 2) • x by
          module, hab, one_smul]
      have hy : y = (-a) • x' + b • y' := by
        rw [hx', hy', show (-a) • (b • x - a • y) + b • (a • x + b • y) = (a ^ 2 + b ^ 2) • y by
          module, hab, one_smul]
      exact ⟨hx ▸ S'.add_mem (S'.smul_mem _ hmx) (S'.smul_mem _ hmy),
        hy ▸ S'.add_mem (S'.smul_mem _ hmx) (S'.smul_mem _ hmy)⟩
    obtain ⟨he1m, he2m⟩ := hinv e₁ e₂ e₁' e₂' rfl rfl (Submodule.subset_span (Or.inl (Or.inl rfl)))
      (Submodule.subset_span (Or.inl (Or.inr (Or.inl rfl))))
    obtain ⟨hem1m, hemm⟩ := hinv em₁ em em₁' em' rfl rfl
      (Submodule.subset_span (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
      (Submodule.subset_span (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
    exact fun z _ ↦ forall_of_witt_span hSpan S' he1m he2m hem1m hemm
      (fun i ↦ Submodule.subset_span (Or.inr ⟨i, rfl⟩)) z
  let U' : v →ₗ[ℝ] (Fin (Module.finrank ℝ n' - 4) → ℝ) := b • U + (-a) • V
  have hV'0 (Y : v) (i) : a * U Y i + b * V Y i = 0 := by
    have hi := congrFun (LinearMap.congr_fun hcomb Y) i
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply] at hi
    dsimp only [a, b]; field_simp [hr_pos.ne']; linarith
  refine transLorentz_case1_false hSymm hh hGO hTL hdim hdef hStep h1m1' hSpan'
    (α := 0) (β := β) (U := U') fun Y ↦ ?_
  obtain ⟨h1, h2, hmid, hm1, hm⟩ := hAct0 Y; refine ⟨?_, ?_, fun i ↦ ?_, ?_, ?_⟩
  · simp only [e₁', em', U', Submodule.coe_sub, Submodule.coe_add, SetLike.val_smul, lie_sub,
      lie_smul, h1, h2, LinearMap.zero_apply, zero_smul, zero_add, LinearMap.add_apply,
      LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]; simp_rw [smul_smul]
    have hsums : (∑ x, (b * U Y x) • (eMid x).1) - (∑ x, (a * V Y x) • (eMid x).1) =
        ∑ i, (b * U Y i + -a * V Y i) • (eMid i).1 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_eq_add_neg, ← neg_smul, ← add_smul, neg_mul]
    rw [← hsums]; module
  · simp only [e₂', em₁', Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul, lie_add,
      lie_smul, h1, h2]
    have hsum0 : a • (∑ i, U Y i • (eMid i).1) + b • (∑ i, V Y i • (eMid i).1) = 0 := by
      simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← add_smul, hV'0 Y i, zero_smul]
    calc a • ((∑ i, U Y i • (eMid i).1) + -β Y • em.1) +
          b • ((∑ i, V Y i • (eMid i).1) + β Y • em₁.1)
        = (a • (∑ i, U Y i • (eMid i).1) + b • (∑ i, V Y i • (eMid i).1)) +
          β Y • (b • em₁.1 - a • em.1) := by module
      _ = β Y • (b • em₁.1 - a • em.1) := by rw [hsum0, zero_add]
  · simp only [em₁', U', Submodule.coe_sub, SetLike.val_smul, hmid i, LinearMap.add_apply,
      LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set t := b * U Y i + -a * V Y i
    have h1' : -U Y i = -t * b := by
      rw [show -U Y i = -((a ^ 2 + b ^ 2) * U Y i) + a * (a * U Y i + b * V Y i) by
        rw [hab, hV'0 Y i]; ring]; dsimp only [t]; ring
    have h2' : -V Y i = t * a := by
      rw [show -V Y i = -((a ^ 2 + b ^ 2) * V Y i) + b * (a * U Y i + b * V Y i) by
        rw [hab, hV'0 Y i]; ring]; dsimp only [t]; ring
    rw [h1', h2', mul_smul, mul_smul, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  · change ⁅Y.1, b • em₁.1 - a • em.1⁆ = 0; rw [lie_sub, lie_smul, lie_smul, hm1, hm]; simp
  · change ⁅Y.1, a • em₁.1 + b • em.1⁆ = -((0 : Module.Dual ℝ v) Y) • (b • em₁.1 - a • em.1)
    rw [lie_add, lie_smul, lie_smul, hm1, hm]; simp

/-- Public handoff theorem (`main.tex` L541–550, L570): when $m = \dim \mathfrak{n}' \ge 4$ and
$\mathfrak{n}$ is not abelian or $2$-step nilpotent, we are in Case (iii) (`eq:phiY3` + `eq:UV`)
with non-proportional $U, V : \mathfrak{v} \to \mathbb{R}^{m-4}$. -/
theorem transLorentz_exists_case3_data [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hTL : IsTransLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hdim : 4 ≤ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hdef : IsDefinite (B.restrict
      (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    (hStep : ¬ (IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2)) :
    ∃ (e₁ e₂ em₁ em : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
      (eMid : Fin (Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) - 4) →
        (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)),
      B e₁.1 e₁.1 = 0 ∧ B e₂.1 e₂.1 = 0 ∧ B em₁.1 em₁.1 = 0 ∧ B em.1 em.1 = 0 ∧
      B e₁.1 e₂.1 = 0 ∧ B e₁.1 em.1 = 0 ∧ B e₂.1 em₁.1 = 0 ∧ B em₁.1 em.1 = 0 ∧
      B e₁.1 em₁.1 = 1 ∧ B e₂.1 em.1 = 1 ∧
      (∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
            B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0) ∧
      (∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0) ∧
      Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤ ∧
      ∃ (β : Module.Dual ℝ (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
        (U V : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) →ₗ[ℝ]
          (Fin (Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) - 4) → ℝ)),
        (∀ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
          ⁅Y.1, e₁.1⁆ = (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
          ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
          (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
          ⁅Y.1, em₁.1⁆ = 0 ∧
          ⁅Y.1, em.1⁆ = 0) ∧
        (∀ Y₁ Y₂ : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
          ∑ i, U Y₁ i * V Y₂ i = ∑ i, U Y₂ i * V Y₁ i) ∧
        (∀ c₁ c₂ : ℝ, c₁ • U + c₂ • V = 0 → c₁ = 0 ∧ c₂ = 0) := by
  let n' := der1 N; let v := vSub B; have hnd' := (isTransLorentzMetric_iff.mp hTL).2.1
  obtain ⟨e₁, e₂, em₁, em, eMid, h11, h22, hm11, hmm, h12, h1m, h2m1, hm1m, h1m1, h2m,
    hMidOrth, hMidON, hSpan, hAct⟩ := exists_transLorentz_triangular_basis hTL hdim
      (adDerivedHom (N := N)).range (fun _ ⟨T, hT⟩ ↦ hT ▸ adDerivedHom_isNilpotent T)
      fun _ ⟨T, hT⟩ x y ↦ hT ▸ geodesicOrbit_derived_skew hSymm hnd' hh hGO T x.2 y.2
  have hb1m1 : B e₁.1 em₁.1 = 1 := h1m1; have hb2m : B e₂.1 em.1 = 1 := h2m
  have hbmm : B em.1 em.1 = 0 := hmm; have hb1m : B e₁.1 em.1 = 0 := h1m
  have hmo1 (i) : B e₁.1 (eMid i).1 = 0 := (hMidOrth i).1
  have hmo2 (i) : B e₂.1 (eMid i).1 = 0 := (hMidOrth i).2.1
  have hmomp (i) : B em₁.1 (eMid i).1 = 0 := (hMidOrth i).2.2.1
  have hmom (i) : B em.1 (eMid i).1 = 0 := (hMidOrth i).2.2.2
  let mkD (a b : der1 N) : Module.Dual ℝ v :=
    { toFun := fun Y ↦ B ⁅Y.1, a.1⁆ b.1
      map_add' := fun _ _ ↦ by simp [add_lie], map_smul' := fun _ _ ↦ by simp [smul_lie] }
  let mkL (z : der1 N) : v →ₗ[ℝ] (Fin (Module.finrank ℝ n' - 4) → ℝ) :=
    { toFun := fun Y i ↦ B ⁅Y.1, z.1⁆ (eMid i).1
      map_add' := fun _ _ ↦ by ext i; simp [add_lie],
      map_smul' := fun _ _ ↦ by ext i; simp [smul_lie] }
  let α := mkD e₁ em; let β := mkD e₂ e₁; let U := mkL e₁; let V := mkL e₂
  have hsum_mid := sum_orthonormal_apply hMidON
  have hActY (Y : v) : ⁅Y.1, e₁.1⁆ = α Y • e₂.1 + (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
      (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧ ⁅Y.1, em.1⁆ = (-α Y) • em₁.1 := by
    obtain ⟨α', β', u', v', h1, h2, hmid, hm1, hm⟩ := hAct (adDerivedHom Y.1) ⟨Y.1, rfl⟩
    have h1' : ⁅Y.1, e₁.1⁆ = α' • e₂.1 + (∑ i, u' i • (eMid i).1) + (-β') • em.1 := by
      rw [← adDerivedHom_coe]; simpa only [Submodule.coe_add, SetLike.val_smul,
        Submodule.coe_sum] using congrArg Subtype.val h1
    have h2' : ⁅Y.1, e₂.1⁆ = (∑ i, v' i • (eMid i).1) + β' • em₁.1 := by
      rw [← adDerivedHom_coe]; simpa only [Submodule.coe_add, SetLike.val_smul,
        Submodule.coe_sum] using congrArg Subtype.val h2
    have hmid' (i) : ⁅Y.1, (eMid i).1⁆ = (-u' i) • em₁.1 + (-v' i) • em.1 := by
      rw [← adDerivedHom_coe]
      simpa only [Submodule.coe_add, SetLike.val_smul] using congrArg Subtype.val (hmid i)
    have hm' : ⁅Y.1, em.1⁆ = (-α') • em₁.1 := by
      rw [← adDerivedHom_coe]; simpa only [SetLike.val_smul] using congrArg Subtype.val hm
    have hα_eq : α Y = α' := by
      change B ⁅Y.1, e₁.1⁆ em.1 = α'
      have ho : B (∑ i, u' i • (eMid i).1) em.1 = 0 := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hSymm.eq, hmom, mul_zero]
      simp only [h1', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hb2m, ho, hbmm]; ring
    have hβ_eq : β Y = β' := by
      change B ⁅Y.1, e₂.1⁆ e₁.1 = β'
      have ho : B (∑ i, v' i • (eMid i).1) e₁.1 = 0 := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hSymm.eq, hmo1, mul_zero]
      simp only [h2', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        ho, hSymm.eq em₁.1 e₁.1, hb1m1]; ring
    have hU_eq : U Y = u' := funext fun i ↦ by
      change B ⁅Y.1, e₁.1⁆ (eMid i).1 = u' i
      simp only [h1', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hmo2, hsum_mid, hmom]; ring
    have hV_eq : V Y = v' := funext fun i ↦ by
      change B ⁅Y.1, e₂.1⁆ (eMid i).1 = v' i
      simp only [h2', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hsum_mid, hmomp]; ring
    rw [hα_eq, hβ_eq, hU_eq, hV_eq]; exact ⟨h1', h2', hmid', congrArg Subtype.val hm1, hm'⟩
  have hab_n' := lemma_tlrn'_abelian hSymm hh hGO hTL hdim
  have hcomm_v (Y₁ Y₂ : v) (Z : n') : ⁅Y₁.1, ⁅Y₂.1, Z.1⁆⁆ = ⁅Y₂.1, ⁅Y₁.1, Z.1⁆⁆ := by
    rw [← sub_eq_zero, ← lie_lie]; exact hab_n' ⁅Y₁.1, Y₂.1⁆ (lie_mem_derived_one Y₁.1 Y₂.1) Z.1 Z.2
  have hαV (Y₁ Y₂ : v) (i) : α Y₂ * V Y₁ i = α Y₁ * V Y₂ i := by
    have heval (A B' : v) : B ⁅A.1, ⁅B'.1, e₁.1⁆⁆ (eMid i).1 = α B' * V A i := by
      rw [(hActY B').1, lie_add, lie_add, lie_smul, lie_smul, lie_sum]
      simp_rw [lie_smul, (hActY A).2.1, (hActY A).2.2.1, (hActY A).2.2.2.2]
      have h0 : B (∑ x, U B' x • (-U A x • em₁.1 + -V A x • em.1)) (eMid i).1 = 0 := by
        simp only [map_sum, map_smul, map_add, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.add_apply, hmomp, hmom, smul_zero, add_zero, Finset.sum_const_zero]
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h0, add_zero,
        map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply, hsum_mid]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hmomp]; ring
    rw [← heval Y₁ Y₂, ← heval Y₂ Y₁, hcomm_v Y₁ Y₂ e₁]
  have hUV (Y₁ Y₂ : v) : ∑ i, U Y₁ i * V Y₂ i = ∑ i, U Y₂ i * V Y₁ i := by
    have heval (A B' : v) : B ⁅A.1, ⁅B'.1, e₂.1⁆⁆ e₁.1 = -(∑ i, U A i * V B' i) := by
      rw [(hActY B').2.1, lie_add, lie_sum, lie_smul, (hActY A).2.2.2.1, smul_zero, add_zero]
      simp_rw [lie_smul, (hActY A).2.2.1]
      simp only [map_sum, map_smul, map_add, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.add_apply, smul_eq_mul, hSymm.eq em₁.1 e₁.1, hSymm.eq em.1 e₁.1, hb1m1, hb1m,
        mul_one, mul_zero, add_zero, mul_neg, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    have hB : B ⁅Y₁.1, ⁅Y₂.1, e₂.1⁆⁆ e₁.1 = B ⁅Y₂.1, ⁅Y₁.1, e₂.1⁆⁆ e₁.1 := by rw [hcomm_v Y₁ Y₂ e₂]
    rw [heval Y₁ Y₂, heval Y₂ Y₁] at hB; linarith
  have hα0 := alpha_eq_zero_of_triangular hSymm hh hGO hTL hdim hdef hStep h1m1 h2m hm11 hmm
    h1m h2m1 hm1m hMidOrth hMidON hSpan hActY hαV hUV
  have hAct0 (Y : v) : ⁅Y.1, e₁.1⁆ = (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
      (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧ ⁅Y.1, em.1⁆ = 0 := by
    obtain ⟨h1, h2, hmid, hm1, hm⟩ := hActY Y; have hαY : α Y = 0 := by rw [hα0]; rfl
    rw [hαY, zero_smul, zero_add] at h1; rw [hαY, neg_zero, zero_smul] at hm
    exact ⟨h1, h2, hmid, hm1, hm⟩
  exact ⟨e₁, e₂, em₁, em, eMid, h11, h22, hm11, hmm, h12, h1m, h2m1, hm1m, h1m1, h2m,
    hMidOrth, hMidON, hSpan, β, U, V, hAct0, hUV, fun c₁ c₂ hcomb ↦ nonprop_of_case3 hSymm hh hGO
      hTL hdim hdef hStep h1m1 h2m h1m h2m1 hSpan hAct0 hcomb⟩

end CasesOneTwoThree

end Papers.arxiv_2307_07937
