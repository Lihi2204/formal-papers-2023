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

public import Papers.arxiv_2307_07937.Defs
public import Papers.arxiv_2307_07937.SkewTriangularLorentz
public import Papers.arxiv_2307_07937.SkewTriangularTransLorentz
public import Papers.arxiv_2307_07937.CartanLemma

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trans-Lorentz Derived Algebra Setup (Subsection 2.2)

Formalizes Subsection 2.2 (`ss:tld`, lines 418–550) of Chen–Nikolayevsky–Wolf–Zhang
(`arXiv:2307.07937`) under standard Lean axioms for a finite-dimensional real nilpotent geodesic
orbit Lie algebra $(\mathfrak{n}, B, \mathfrak{h})$ whose derived algebra
$\mathfrak{n}' = [\mathfrak{n}, \mathfrak{n}]$ has trans-Lorentz signature of dimension
$m \ge 4$ with definite orthogonal complement $\mathfrak{v} = (\mathfrak{n}')^\perp$:
* `lemma_tlrn'_abelian` (`l:tlrn'ab`): $\mathfrak{n}'$ is abelian and $\phi(\mathfrak{n}') = 0$.
* `lemma_csperp_ortho_comm`, `lemma_csperp_no_one_dim`, `lemma_csperp_two_dim_center`,
  `lemma_csperp_abelian_pi_center` (`l:csperp` parts (a)–(d)).
* `transLorentz_case1_false`, `transLorentz_case2_false`, `transLorentz_exists_case3_data`:
  elimination of Cases (i) and (ii) and reduction to Case (iii) with non-proportional $U, V$.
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

/-! ### Section 1: Lemma `l:tlrn'ab` ($\mathfrak{n}'$ is abelian) -/

section DerivedAbelian

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- Lemma `l:tlrn'ab`: when $\mathfrak{n}'$ has trans-Lorentz signature of dimension $m \ge 4$,
we have $\phi(\mathfrak{n}') = 0$, and hence $\mathfrak{n}'$ is abelian. -/
theorem lemma_tlrn'_abelian [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hTL : IsTransLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hdim : 4 ≤ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) :
    ∀ X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ∀ Y ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), ⁅X, Y⁆ = 0 := by
  have hnd' := (isTransLorentzMetric_iff.mp hTL).2.1
  obtain ⟨e₁, e₂, em₁, em, eMid, _, _, _, _, _, _, h2m1, _, h1m1, h2m,
    hMidOrth, hMidON, hSpan, hAct⟩ := exists_transLorentz_triangular_basis hTL hdim
      (adDerivedHom (N := N)).range (fun _ ⟨T, hT⟩ ↦ hT ▸ adDerivedHom_isNilpotent T)
      fun _ ⟨T, hT⟩ x y ↦ hT ▸ geodesicOrbit_derived_skew hSymm hnd' hh hGO T x.2 y.2
  have hb1m1 : B e₁.1 em₁.1 = 1 := h1m1; have hb2m : B e₂.1 em.1 = 1 := h2m
  have hb2m1 : B e₂.1 em₁.1 = 0 := h2m1
  have hmo1 (i) : B em₁.1 (eMid i).1 = 0 := (hMidOrth i).2.2.1
  have hmom (i) : B em.1 (eMid i).1 = 0 := (hMidOrth i).2.2.2
  have hActT (T : N) := hAct (adDerivedHom T) ⟨T, rfl⟩
  have hsum_mid := sum_orthonormal_apply hMidON
  have hα_n' {X : N} (hX : X ∈ der1 N) {α : ℝ} (hXem : adDerivedHom X em = (-α) • em₁) :
      α = 0 := by
    have h0 : B ⁅X, em.1⁆ e₁.1 = 0 := linearMap_eq_zero_on_derived (bracketBilinDual B em.1 e₁.1)
      (fun T₁ T₂ ↦ by
        obtain ⟨_, _, _, _, _, _, _, h1m1', h1m'⟩ := hActT T₁
        obtain ⟨_, _, _, _, _, _, _, h2m1', h2m'⟩ := hActT T₂
        rw [bracketBilinDual_lie B em, h2m', h1m', map_smul, map_smul, h1m1', h2m1']
        simp only [smul_zero, sub_self, Submodule.coe_zero, map_zero, LinearMap.zero_apply]) hX
    rw [← adDerivedHom_coe, hXem, SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hSymm.eq em₁.1 e₁.1, hb1m1] at h0; linarith
  have hv_n' {X : N} (hX : X ∈ der1 N) {β : ℝ} {v' : Fin (Module.finrank ℝ (der1 N) - 4) → ℝ}
      (hXe2 : adDerivedHom X e₂ = (∑ i, v' i • eMid i) + β • em₁) (i) : v' i = 0 := by
    have h0 : B ⁅X, e₂.1⁆ (eMid i).1 = 0 := linearMap_eq_zero_on_derived
      (bracketBilinDual B e₂.1 (eMid i).1) (fun T₁ T₂ ↦ by
        obtain ⟨_, _, _, v₁, _, h1e2, h1mid, h1m1', _⟩ := hActT T₁
        obtain ⟨_, _, _, v₂, _, h2e2, h2mid, h2m1', _⟩ := hActT T₂
        have hstep (T : N) (β' : ℝ) (u' v' vo : Fin (Module.finrank ℝ (der1 N) - 4) → ℝ)
            (hm : ∀ j, adDerivedHom T (eMid j) = (-u' j) • em₁ + (-v' j) • em)
            (h1 : adDerivedHom T em₁ = 0) : adDerivedHom T ((∑ j, vo j • eMid j) + β' • em₁) =
              ∑ j, vo j • ((-u' j) • em₁ + (-v' j) • em) := by
          simp only [map_add, map_sum, map_smul, h1, smul_zero, add_zero, hm]
        rw [bracketBilinDual_lie B e₂, h2e2, h1e2, hstep T₁ _ _ _ v₂ h1mid h1m1',
          hstep T₂ _ _ _ v₁ h2mid h2m1']
        simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_add, SetLike.val_smul,
          map_sub, map_sum, map_add, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hmo1, hmom, mul_zero, add_zero,
          Finset.sum_const_zero, sub_self]) hX
    rw [← adDerivedHom_coe, hXe2, Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul,
      map_add, LinearMap.add_apply] at h0; simp_rw [SetLike.val_smul] at h0
    rwa [hsum_mid, map_smul, LinearMap.smul_apply, smul_eq_mul, hmo1, mul_zero, add_zero] at h0
  have he1_range : ∀ Z : der1 N, adDerivedHom e₁.1 Z ∈ (ℝ ∙ em₁ : Submodule ℝ (der1 N)) := by
    obtain ⟨_, _, _, _, _, hfe2, hfmid, hfem1, hfem⟩ := hActT e₁.1
    have hα₁ := hα_n' e₁.2 hfem; have hv₁ := hv_n' e₁.2 hfe2
    refine forall_of_witt_span hSpan ((ℝ ∙ em₁ : Submodule ℝ (der1 N)).comap (adDerivedHom e₁.1))
      (by change adDerivedHom e₁.1 e₁ ∈ ℝ ∙ em₁
          rw [show adDerivedHom e₁.1 e₁ = 0 from Subtype.ext (lie_self e₁.1)]; exact zero_mem _)
      (by change adDerivedHom e₁.1 e₂ ∈ ℝ ∙ em₁
          rw [hfe2, Finset.sum_eq_zero fun i _ ↦ by rw [hv₁ i, zero_smul], zero_add]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self em₁))
      (by change adDerivedHom e₁.1 em₁ ∈ ℝ ∙ em₁; rw [hfem1]; exact zero_mem _)
      (by change adDerivedHom e₁.1 em ∈ ℝ ∙ em₁
          rw [hfem, hα₁, neg_zero, zero_smul]; exact zero_mem _)
      fun i ↦ by
        change adDerivedHom e₁.1 (eMid i) ∈ ℝ ∙ em₁
        rw [hfmid i, hv₁ i, neg_zero, zero_smul, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self em₁)
  intro X hX Y hY; obtain ⟨αX, βX, uX, vX, hXe1, hXe2, hXmid, hXem1, hXem⟩ := hActT X
  have hαX := hα_n' hX hXem; have hvX := hv_n' hX hXe2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (he1_range ⟨X, hX⟩)
  have hXe1_eq : adDerivedHom X e₁ = (-c) • em₁ := Subtype.ext <| by
    change ⁅X, e₁.1⁆ = (-c) • em₁.1
    rw [← lie_skew X e₁.1, show ⁅e₁.1, X⁆ = c • em₁.1 from (congrArg Subtype.val hc).symm,
      neg_smul]
  have huX (i) : uX i = 0 := by
    have h1 : B (adDerivedHom X e₁).1 (eMid i).1 = 0 := by
      rw [hXe1_eq, SetLike.val_smul, map_smul, LinearMap.smul_apply, hmo1, smul_zero]
    rw [hXe1, hαX, zero_smul, zero_add, Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul,
      map_add, LinearMap.add_apply] at h1; simp_rw [SetLike.val_smul] at h1
    rwa [hsum_mid, map_smul, LinearMap.smul_apply, smul_eq_mul, hmom, mul_zero, add_zero] at h1
  have hβX : βX = 0 := by
    have h1 : B (adDerivedHom X e₁).1 e₂.1 = 0 := by
      rw [hXe1_eq, SetLike.val_smul, map_smul, LinearMap.smul_apply, hSymm.eq em₁.1 e₂.1, hb2m1,
        smul_zero]
    rw [hXe1, hαX, zero_smul, zero_add, Finset.sum_eq_zero fun i _ ↦ by rw [huX i, zero_smul],
      zero_add, SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hSymm.eq em.1 e₂.1, hb2m] at h1; linarith
  exact congrArg Subtype.val <| forall_of_witt_span hSpan (LinearMap.ker (adDerivedHom X))
    (by change adDerivedHom X e₁ = 0; rw [hXe1, hαX, hβX, Finset.sum_eq_zero fun i _ ↦ by
          rw [huX i, zero_smul]]; simp only [zero_smul, neg_zero, add_zero])
    (by change adDerivedHom X e₂ = 0; rw [hXe2, hβX, Finset.sum_eq_zero fun i _ ↦ by
          rw [hvX i, zero_smul]]; simp only [zero_smul, add_zero])
    hXem1 (by change adDerivedHom X em = 0; rw [hXem, hαX, neg_zero, zero_smul])
    (fun i ↦ by change adDerivedHom X (eMid i) = 0; rw [hXmid i, huX i, hvX i]
                simp only [neg_zero, zero_smul, add_zero]) ⟨Y, hY⟩

end DerivedAbelian

/-! ### Section 2: Lemma `l:csperp` parts (a)–(d) -/

section CsPerp

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

private theorem exists_nonnull_scaled_sum [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm) (hdef : IsDefinite (B.restrict (vSub B)))
    {X Y : N} (hX : X ∈ der1 N) (hY : Y ∈ vSub B) (hY0 : Y ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ B (t • X + Y) (t • X + Y) ≠ 0 := by
  have hBYY : B Y Y ≠ 0 :=
    hdef.apply_self_ne_zero (v := (⟨Y, hY⟩ : vSub B)) fun h ↦ hY0 (congrArg Subtype.val h)
  obtain ⟨t, ht0, htne⟩ : ∃ t : ℝ, t ≠ 0 ∧ t ^ 2 * B X X + B Y Y ≠ 0 := by
    by_cases h1 : B X X + B Y Y = 0
    · exact ⟨2, two_ne_zero, fun h2 ↦ hBYY (by linarith)⟩
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  have hXY : B X Y = 0 := (B.mem_orthogonal_iff.mp hY) X hX
  refine ⟨t, ht0, fun h ↦ htne ?_⟩
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hXY,
    hSymm.eq Y X ▸ hXY] at h; linear_combination h

private theorem ortho_comm_of_isAdInvariant_le_v [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd' : (B.restrict (der1 N)).Nondegenerate)
    (hdef : IsDefinite (B.restrict (vSub B)))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) {L : Submodule ℝ N} (hLv : L ≤ vSub B)
    (hLinv : IsAdInvariant h L) {x y : N} (hx : x ∈ L) (hy : y ∈ vSub B ⊓ B.orthogonal L) :
    ⁅x, y⁆ = 0 := by
  by_cases hx0 : x = 0; · simp [hx0]
  have hker :
      (⟨⁅x, y⁆, lie_mem_derived_one x y⟩ : der1 N) ∈ LinearMap.ker (B.restrict (der1 N)) := by
    rw [LinearMap.mem_ker]; ext ⟨X, hX⟩; change B ⁅x, y⁆ X = 0
    obtain ⟨t, ht0, hnonnull⟩ := exists_nonnull_scaled_sum hSymm hdef hX (hLv hx) hx0
    obtain ⟨A, hA, hAY, _⟩ :=
      geodesicOrbit_nondeg_split hSymm hnd' hh hGO ((der1 N).smul_mem t hX) (hLv hx) hnonnull
    have h0 := hAY y hy.1
    rw [(B.mem_orthogonal_iff.mp hy.2) (A x) (isAdInvariant_iff.mp hLinv A hA x hx), map_smul,
      smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left ht0
  rw [BilinForm.nondegenerate_iff_ker_eq_bot.mp hnd'] at hker
  exact congrArg Subtype.val ((Submodule.mem_bot ℝ).mp hker)

/-- Lemma `l:csperp` part (a) (`it:LLperp`): if $L \le \mathfrak{c}^\perp$ is
$\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariant, then $[L, L^\perp \cap \mathfrak{v}] = 0$.
In particular, $[\mathfrak{c}, \mathfrak{c}^\perp] = 0$. -/
theorem lemma_csperp_ortho_comm [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    (hdef : IsDefinite (B.restrict
      (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    {L : Submodule ℝ N}
    (hL : L ≤ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥))
    (hLinv : IsAdInvariant h L) {x y : N} (hx : x ∈ L)
    (hy : y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓ B.orthogonal L) :
    ⁅x, y⁆ = 0 :=
  ortho_comm_of_isAdInvariant_le_v hSymm hnd' hdef hh hGO (hL.trans inf_le_left) hLinv hx hy

/-- Lemma `l:csperp` part (b) (`it:pino1`): the subspace $\mathfrak{c}^\perp$ has no
$1$-dimensional $\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariant subspace. -/
theorem lemma_csperp_no_one_dim [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    (hdef : IsDefinite (B.restrict
      (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    {L : Submodule ℝ N}
    (hL : L ≤ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥))
    (hLinv : IsAdInvariant h L) (hdim : Module.finrank ℝ L = 1) : False := by
  let n' := der1 N; let v := vSub B
  obtain ⟨Y, hYL, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    fun (hbot : L = ⊥) ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hLspan : ℝ ∙ Y = L := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem Y L).mpr hYL) (by rw [finrank_span_singleton hY0, hdim])
  have hYv : Y ∈ v := (hL hYL).1
  have hBYY : B Y Y ≠ 0 :=
    hdef.apply_self_ne_zero (v := (⟨Y, hYv⟩ : v)) fun h ↦ hY0 (congrArg (fun z : v ↦ z.1) h)
  have hAY0 : ∀ A ∈ h, A Y = 0 := fun A hA ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (by rw [hLspan]; exact isAdInvariant_iff.mp hLinv A hA Y hYL : A Y ∈ ℝ ∙ Y)
    have hskew := isSkew_B_apply_self hSymm hh hA Y
    rw [← hr, map_smul, LinearMap.smul_apply, smul_eq_mul] at hskew
    rw [← hr, (mul_eq_zero.mp hskew).resolve_right hBYY, zero_smul]
  have hYv_comm : ∀ Y' ∈ v, ⁅Y, Y'⁆ = 0 := fun Y' hY' ↦ by
    have hker : (⟨⁅Y, Y'⁆, lie_mem_derived_one Y Y'⟩ : n') ∈ LinearMap.ker (B.restrict n') := by
      rw [LinearMap.mem_ker]; ext ⟨X, hX⟩; change B ⁅Y, Y'⁆ X = 0
      obtain ⟨t, ht0, hnonnull⟩ := exists_nonnull_scaled_sum hSymm hdef hX hYv hY0
      obtain ⟨A, hA, hAY, _⟩ :=
        geodesicOrbit_nondeg_split hSymm hnd' hh hGO (n'.smul_mem t hX) hYv hnonnull
      have h0 := hAY Y' hY'
      rw [hAY0 A hA, map_zero, LinearMap.zero_apply, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left ht0
    rw [BilinForm.nondegenerate_iff_ker_eq_bot.mp hnd'] at hker
    exact congrArg (fun z : n' ↦ z.1) ((Submodule.mem_bot ℝ).mp hker)
  exact hBYY ((B.mem_orthogonal_iff.mp (hL hYL).2) Y ⟨hYv, mem_transporter_iff.mpr fun X _ ↦
    (Submodule.mem_bot ℝ).mpr
      (lie_eq_zero_of_lieSpan_eq_top (lieSpan_ortho_eq_top hSymm hnd') hYv_comm X)⟩)

/-- Lemma `l:csperp` part (c) (`it:pi2dim`): if $L \le \mathfrak{c}^\perp$ is a $2$-dimensional
$\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariant subspace, then
$[L, L] \le \mathfrak{z}(\mathfrak{n})$. -/
theorem lemma_csperp_two_dim_center [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    (hdef : IsDefinite (B.restrict
      (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    {L : Submodule ℝ N}
    (hL : L ≤ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥))
    (hLinv : IsAdInvariant h L) (hdim : Module.finrank ℝ L = 2)
    {x y : N} (hx : x ∈ L) (hy : y ∈ L) (z : N) : ⁅z, ⁅x, y⁆⁆ = 0 := by
  let n' := der1 N; let v := vSub B
  obtain ⟨ε, hε, b, hb⟩ := exists_signed_orthonormal_basis_of_isDefinite
    (isDefinite_restrict_submodule hdef (hL.trans inf_le_left))
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  let i0 : Fin (Module.finrank ℝ L) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ L) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun heq ↦ by simpa [i0, i1] using congrArg Fin.val heq
  let Y₁ : N := (b i0).1; let Y₂ : N := (b i1).1
  have hb00 : B Y₁ Y₁ = ε := by simpa [Y₁] using hb i0 i0
  have hb11 : B Y₂ Y₂ = ε := by simpa [Y₂] using hb i1 i1
  have hB12 : B Y₁ Y₂ = 0 := by simpa [Y₁, Y₂, hi01] using hb i0 i1
  have hdecomp (w : N) (hw : w ∈ L) : ∃ c₁ c₂ : ℝ, w = c₁ • Y₁ + c₂ • Y₂ := by
    have hw_eq := (b.sum_repr ⟨w, hw⟩).symm; let eFin := finCongr hdim
    rw [← eFin.symm.sum_comp, Fin.sum_univ_two, show eFin.symm 0 = i0 from Fin.ext rfl,
      show eFin.symm 1 = i1 from Fin.ext rfl] at hw_eq
    exact ⟨b.repr ⟨w, hw⟩ i0, b.repr ⟨w, hw⟩ i1, congrArg Subtype.val hw_eq⟩
  let X : N := ⁅Y₁, Y₂⁆; have hXmem : X ∈ n' := lie_mem_derived_one Y₁ Y₂
  have hAX0 (A : LieDerivation ℝ N N) (hA : A ∈ h) : A X = 0 := by
    obtain ⟨c₁, c₂, hAY₁⟩ := hdecomp (A Y₁) (isAdInvariant_iff.mp hLinv A hA Y₁ (b i0).2)
    obtain ⟨d₁, d₂, hAY₂⟩ := hdecomp (A Y₂) (isAdInvariant_iff.mp hLinv A hA Y₂ (b i1).2)
    have hsk1 := isSkew_B_apply_self hSymm hh hA Y₁; have hsk2 := isSkew_B_apply_self hSymm hh hA Y₂
    rw [hAY₁, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hb00, hSymm.eq Y₂ Y₁, hB12] at hsk1
    rw [hAY₂, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hB12, hb11] at hsk2
    rw [(mul_eq_zero.mp (by linarith : c₁ * ε = 0)).resolve_right hε0, zero_smul, zero_add] at hAY₁
    rw [(mul_eq_zero.mp (by linarith : d₂ * ε = 0)).resolve_right hε0, zero_smul, add_zero] at hAY₂
    change A ⁅Y₁, Y₂⁆ =
      0; rw [LieDerivation.apply_lie_eq_add, hAY₁, hAY₂]; simp [lie_smul, smul_lie]
  have hXv (Y : N) (hY : Y ∈ v) : ⁅Y, X⁆ = 0 := by
    by_cases hY0 : Y = 0; · simp [hY0]
    obtain ⟨t, ht0, hnonnull⟩ := exists_nonnull_scaled_sum hSymm hdef hXmem hY hY0
    have hnonnull' : B (X + t⁻¹ • Y) (X + t⁻¹ • Y) ≠ 0 := by
      have hXY : B X Y = 0 := (B.mem_orthogonal_iff.mp hY) X hXmem
      have hsc : t ^ 2 * B (X + t⁻¹ • Y) (X + t⁻¹ • Y) = B (t • X + Y) (t • X + Y) := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hXY,
          hSymm.eq Y X ▸ hXY]; field_simp [ht0]
      exact fun h0 ↦ hnonnull (by rw [h0, mul_zero] at hsc; exact hsc.symm)
    obtain ⟨A, hA, _, hAXeq⟩ :=
      geodesicOrbit_nondeg_split hSymm hnd' hh hGO hXmem (v.smul_mem t⁻¹ hY) hnonnull'
    rw [hAX0 A hA, zero_add, smul_lie] at hAXeq
    exact (smul_eq_zero.mp hAXeq).resolve_left (inv_ne_zero ht0)
  have hXz : ⁅z, X⁆ = 0 :=
    lie_eq_zero_right_of_lieSpan_eq_top (lieSpan_ortho_eq_top hSymm hnd') hXv z
  obtain ⟨a₁, a₂, rfl⟩ := hdecomp x hx; obtain ⟨b₁, b₂, rfl⟩ := hdecomp y hy
  have hbr : ⁅a₁ • Y₁ + a₂ • Y₂, b₁ • Y₁ + b₂ • Y₂⁆ = (a₁ * b₂ - a₂ * b₁) • X := by
    have hsk : ⁅Y₂, Y₁⁆ = -X := by change ⁅Y₂, Y₁⁆ = -⁅Y₁, Y₂⁆; rw [lie_skew]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero, hsk]
    change b₁ • a₂ • (-X) + b₂ • a₁ • X = (a₁ * b₂ - a₂ * b₁) • X; module
  rw [hbr, lie_smul, hXz, smul_zero]

private def restrictDerivHom {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} {W : Submodule ℝ N}
    (hW : IsAdInvariant h W) : h →ₗ⁅ℝ⁆ Module.End ℝ W where
  toLinearMap :=
    { toFun := fun A ↦
        { toFun := fun w ↦ ⟨A.1 w.1, isAdInvariant_iff.mp hW A.1 A.2 w.1 w.2⟩
          map_add' := fun a b ↦ Subtype.ext (map_add A.1 a.1 b.1)
          map_smul' := fun r a ↦ Subtype.ext (map_smul A.1 r a.1) }
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  map_lie' {_ _} := by ext; rfl

private theorem exists_orthogonal_decomp_of_abelian_h [FiniteDimensional ℝ N]
    {B : BilinForm ℝ N} {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    {W : Submodule ℝ N} (hdefW : IsDefinite (B.restrict W)) (hWinv : IsAdInvariant h W)
    (hAb : ∀ A₁ ∈ h, ∀ A₂ ∈ h, ∀ y ∈ W, A₁ (A₂ y) = A₂ (A₁ y)) :
    ∃ (k : ℕ) (M : Fin k → Submodule ℝ N), (∀ i, M i ≤ W) ∧ (∀ i, IsAdInvariant h (M i)) ∧
      (∀ i, 1 ≤ Module.finrank ℝ (M i) ∧ Module.finrank ℝ (M i) ≤ 2) ∧
      (∀ i j, i ≠ j → ∀ a ∈ M i, ∀ b ∈ M j, B a b = 0) ∧ ⨆ i, M i = W := by
  let π := restrictDerivHom hWinv; let S : LieSubalgebra ℝ (Module.End ℝ W) := π.range
  have hAbS : ∀ f ∈ S, ∀ g ∈ S, ⁅f, g⁆ = 0 := by
    rintro _ ⟨A₁, rfl⟩ _ ⟨A₂, rfl⟩
    exact LinearMap.ext fun w ↦ Subtype.ext (sub_eq_zero.mpr (hAb A₁.1 A₁.2 A₂.1 A₂.2 w.1 w.2))
  have hskewS : ∀ f ∈ S, ∀ a b : W, B.restrict W (f a) b + B.restrict W a (f b) = 0 := by
    rintro _ ⟨A, rfl⟩ a b
    exact (LieDerivation.isBilinSkew_iff.mp (LieDerivation.mem_bilinSkewSubalgebra.mp (hh A.2)))
      a.1 b.1
  obtain ⟨k, Ls, hinvLs, hdimLs, horthLs, hsupLs⟩ :=
    exists_orthogonal_decomp_dim_le_two_of_abelian_skew hdefW S hAbS hskewS
  let M : Fin k → Submodule ℝ N := fun i ↦ (Ls i).map W.subtype
  refine ⟨k, M, fun i _ ⟨w, _, hw⟩ ↦ hw ▸ w.2,
    fun i ↦ isAdInvariant_iff.mpr fun A hA _ ⟨w, hwL, hw⟩ ↦
      hw ▸ ⟨π ⟨A, hA⟩ w, hinvLs i (π ⟨A, hA⟩) ⟨⟨A, hA⟩, rfl⟩ w hwL, rfl⟩,
    fun i ↦ by simpa only [M, Submodule.finrank_map_subtype_eq] using hdimLs i,
    fun i j hij _ ⟨u, hu, hu'⟩ _ ⟨w, hw, hw'⟩ ↦ hu' ▸ hw' ▸ horthLs i j hij u hu w hw, ?_⟩
  have h1 : (⨆ i, Ls i).map W.subtype = W := by rw [hsupLs]; exact Submodule.map_subtype_top W
  rwa [Submodule.map_iSup] at h1

/-- Lemma `l:csperp` part (d) (`it:pihnotab`): if the representation of $\mathfrak{h}$ on
$\mathfrak{c}^\perp$ is abelian, then
$[\mathfrak{c}^\perp, \mathfrak{c}^\perp] \le \mathfrak{z}(\mathfrak{n})$. -/
theorem lemma_csperp_abelian_pi_center [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    (hdef : IsDefinite (B.restrict
      (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hAb : ∀ A₁ ∈ h, ∀ A₂ ∈ h,
      ∀ y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
          transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥),
      A₁ (A₂ y) = A₂ (A₁ y))
    {x y : N}
    (hx : x ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥))
    (hy : y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥))
    (z : N) : ⁅z, ⁅x, y⁆⁆ = 0 := by
  have hinv_cPerp := (isAdInvariant_c_subspaces hh).2.2
  have hdefC := isDefinite_restrict_submodule hdef (inf_le_left : cPerpSub B ≤ vSub B)
  obtain ⟨k, M, hMle, hMinv, hM12, hMorth, hMsup⟩ :=
    exists_orthogonal_decomp_of_abelian_h hh hdefC hinv_cPerp hAb
  have hMdim (i) : Module.finrank ℝ (M i) = 2 := by
    have hne1 : Module.finrank ℝ (M i) ≠ 1 := fun h1 ↦
      lemma_csperp_no_one_dim hSymm hnd' hdef hh hGO (hMle i) (hMinv i) h1
    have := hM12 i; omega
  have hMpair (i j a) (ha : a ∈ M i) (b) (hb : b ∈ M j) : ⁅z, ⁅a, b⁆⁆ = 0 := by
    by_cases hij : i = j
    · subst hij
      exact lemma_csperp_two_dim_center hSymm hnd' hdef hh hGO (hMle i) (hMinv i) (hMdim i) ha
        hb z
    · rw [lemma_csperp_ortho_comm hSymm hnd' hdef hh hGO (hMle i) (hMinv i) ha
        ⟨(hMle j hb).1, B.mem_orthogonal_iff.mpr fun w hw ↦ hMorth i j hij w hw b hb⟩, lie_zero]
  refine Submodule.iSup_induction M (motive := fun x ↦ ⁅z, ⁅x, y⁆⁆ = 0) (hMsup ▸ hx)
    (fun i a ha ↦ Submodule.iSup_induction M (motive := fun b ↦ ⁅z, ⁅a, b⁆⁆ = 0) (hMsup ▸ hy)
      (fun j b hb ↦ hMpair i j a ha b hb) (by rw [lie_zero, lie_zero])
      fun b₁ b₂ h₁ h₂ ↦ by rw [lie_add, lie_add, h₁, h₂, add_zero])
    (by rw [zero_lie, lie_zero]) fun a₁ a₂ h₁ h₂ ↦ by rw [add_lie, lie_add, h₁, h₂, add_zero]

end CsPerp


end Papers.arxiv_2307_07937
