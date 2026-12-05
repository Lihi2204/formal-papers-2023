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
public import Papers.arxiv_2307_07937.CartanLemma

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nondegenerate Lorentz Derived Algebra (`ss:dl`, Lemma `l:ci`, Proposition `p:dernondeg2`)

This module formalizes Subsection 2.1 (`ss:dl`) of Chen–Nikolayevsky–Wolf–Zhang
(`arXiv:2307.07937`), together with the nondegenerate-centraliser elimination (`[NW, Theorem 1(b)]`
in the Lorentz derived algebra setting) and the Lorentz geodesic orbit theorem
(`[NW, Theorem 2]`):

* Simultaneous Witt-basis structure (`eq:ip'ug`, `eq:advg`, `eq:omega1`, `eq:Jac`) for the
  adjoint action on a Lorentz derived algebra $\mathfrak{n}'$, showing $\mathfrak{n}'$ is abelian.
* Properties of the centraliser $\mathfrak{c} = \{T \in \mathfrak{n} \mid [T, \mathfrak{n}'] = 0\}$
  and the kernel $\mathfrak{q} = \ker \omega_1$, including $\mathfrak{h}$-invariance and
  codimension bounds (`l:ci` parts (a)–(b)).
* Elimination of nondegenerate $\mathfrak{c}$, yielding the definite-orthogonal corollary
  (`atMostTwoStep_of_lorentz_derived_definite_ortho`) and the Lorentz geodesic orbit theorem
  (`atMostTwoStep_of_lorentz_nondeg_derived`, `[NW, Theorem 2]`).
* Complete proof of Lemma `l:ci` parts (a)–(e) (`lemma_ci`).
* Complete proof of Proposition 1 (`p:dernondeg2`, `proposition_dernondeg2`): when both
  $\mathfrak{n}'$ and $\mathfrak{v} = (\mathfrak{n}')^\perp$ have Lorentz signature, $\mathfrak{n}$
  is abelian or $2$-step nilpotent.

All results are proved under standard Lean axioms.

## Source correspondence

In `main.tex` (`arXiv:2307.07937`):
* `eq:omega1`: `bracketBilinForm`.
* `[NW, Theorem 2]`: `atMostTwoStep_of_lorentz_nondeg_derived`.
* `l:ci` parts (a)–(e): `lemma_ci`.
* `p:dernondeg2`: `proposition_dernondeg2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Elementary algebraic, quadratic-density, and Lorentz helpers -/

section Helpers

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

private theorem lie_mem_derivedSeries_one (x y : N) :
    ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) := by
  change ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℝ N 1
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie trivial trivial

omit [LieAlgebra ℝ N] in
private theorem jacobi_cyclic (x y z : N) :
    ⁅z, ⁅x, y⁆⁆ + ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ = 0 := by
  have h1 := leibniz_lie x y z
  have h2 : ⁅⁅x, y⁆, z⁆ = -⁅z, ⁅x, y⁆⁆ := (lie_skew _ _).symm
  have h3 : ⁅x, z⁆ = -⁅z, x⁆ := (lie_skew _ _).symm
  rw [h2, h3, lie_neg] at h1
  rw [h1]; abel

private theorem bilin_add_self_of_ortho {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BilinForm ℝ V} (hSymm : B.IsSymm) {x y : V} (hxy : B x y = 0) :
    B (x + y) (x + y) = B x x + B y y := by
  have hyx : B y x = 0 := by rw [hSymm.eq]; exact hxy
  simp only [map_add, LinearMap.add_apply, hxy, hyx, add_zero, zero_add]

private theorem bilin_add_smul_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BilinForm ℝ V} (hSymm : B.IsSymm) (x y : V) (t : ℝ) :
    B (x + t • y) (x + t • y) = B y y * t ^ 2 + 2 * B x y * t + B x x := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hSymm.eq y x]
  ring

private theorem finrank_lt_finrank_sup_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {W : Submodule ℝ V} {x : V} (hx : x ∉ W) :
    Module.finrank ℝ W < Module.finrank ℝ ((ℝ ∙ x) ⊔ W : Submodule ℝ V) :=
  Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (le_sup_right : W ≤ (ℝ ∙ x) ⊔ W) fun heq ↦
      hx (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))

private theorem isAlt_eq_zero_of_span_pair_sup_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : BilinForm ℝ V} (hω : ω.IsAlt) {u v : V} (huv : ω u v = 0)
    (hsup : (ℝ ∙ u) ⊔ ((ℝ ∙ v) ⊔ LinearMap.ker ω) = ⊤) : ω = 0 := by
  have hvu : ω v u = 0 := by linarith [hω.neg_eq v u]
  ext x y
  have hx : x ∈ (ℝ ∙ u) ⊔ ((ℝ ∙ v) ⊔ LinearMap.ker ω) := by rw [hsup]; trivial
  have hy : y ∈ (ℝ ∙ u) ⊔ ((ℝ ∙ v) ⊔ LinearMap.ker ω) := by rw [hsup]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨xu, hxu, x', hx', rfl⟩
  rcases Submodule.mem_span_singleton.mp hxu with ⟨ax, rfl⟩
  rcases Submodule.mem_sup.mp hx' with ⟨xv, hxv, xk, hxk, rfl⟩
  rcases Submodule.mem_span_singleton.mp hxv with ⟨bx, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨yu, hyu, y', hy', rfl⟩
  rcases Submodule.mem_span_singleton.mp hyu with ⟨ay, rfl⟩
  rcases Submodule.mem_sup.mp hy' with ⟨yv, hyv, yk, hyk, rfl⟩
  rcases Submodule.mem_span_singleton.mp hyv with ⟨by_, rfl⟩
  have hkl : ∀ z : V, ω xk z = 0 := fun z ↦ LinearMap.congr_fun hxk z
  have hkr : ∀ z : V, ω z yk = 0 := fun z ↦ by
    have h1 : ω yk z = 0 := LinearMap.congr_fun hyk z; linarith [hω.neg_eq z yk]
  change ω (ax • u + (bx • v + xk)) (ay • u + (by_ • v + yk)) = 0
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hkl, hkr, hω.self_eq_zero, huv, hvu]
  ring

private theorem skew_self_zero {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    {A : LieDerivation ℝ N N} (hA : A ∈ h) (x : N) : B (A x) x = 0 := by
  have hsk := (LieDerivation.isBilinSkew_iff.mp
    (LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA))) x x
  rw [hSymm.eq x (A x)] at hsk; linarith

private theorem exists_two_ne_quad_ne_zero {p q r : ℝ} (hpqr : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    ∃ t₁ t₂ : ℝ, t₁ ≠ t₂ ∧ p * t₁ ^ 2 + q * t₁ + r ≠ 0 ∧ p * t₂ ^ 2 + q * t₂ + r ≠ 0 := by
  rcases eq_or_ne (p * 0 ^ 2 + q * 0 + r) 0 with h0 | h0 <;>
    rcases eq_or_ne (p * 1 ^ 2 + q * 1 + r) 0 with h1 | h1 <;>
    rcases eq_or_ne (p * 2 ^ 2 + q * 2 + r) 0 with h2 | h2 <;>
    rcases eq_or_ne (p * 3 ^ 2 + q * 3 + r) 0 with h3 | h3 <;>
    first
    | exact ⟨0, 1, by norm_num, h0, h1⟩ | exact ⟨0, 2, by norm_num, h0, h2⟩
    | exact ⟨0, 3, by norm_num, h0, h3⟩ | exact ⟨1, 2, by norm_num, h1, h2⟩
    | exact ⟨1, 3, by norm_num, h1, h3⟩ | exact ⟨2, 3, by norm_num, h2, h3⟩
    | (rcases hpqr with h | h | h <;> exact absurd (by linarith) h)

private theorem vec_eq_zero_of_line_quad_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u w : V} {p q r : ℝ} (hpqr : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0)
    (h : ∀ t : ℝ, p * t ^ 2 + q * t + r ≠ 0 → u + t • w = 0) : u = 0 := by
  obtain ⟨t₁, t₂, hne, ht₁, ht₂⟩ := exists_two_ne_quad_ne_zero hpqr
  have h1 := h t₁ ht₁
  have h2 := h t₂ ht₂
  have hdiff : (t₁ - t₂) • w = 0 := by
    have : (t₁ - t₂) • w = (u + t₁ • w) - (u + t₂ • w) := by module
    rw [this, h1, h2, sub_zero]
  have hw : w = 0 := (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  simpa [hw] using h1

private theorem finrank_le_one_of_isotropic_lorentz {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : BilinForm ℝ V} {U S : Submodule ℝ V}
    (hLU : IsLorentzMetric (B.restrict U)) (hSU : S ≤ U)
    (hiso : ∀ x ∈ S, ∀ y ∈ S, B x y = 0) :
    Module.finrank ℝ S ≤ 1 := by
  obtain ⟨hSymmU, hndU, hsigU⟩ := isLorentzMetric_iff.mp hLU
  let S' : Submodule ℝ U := S.comap U.subtype
  have hmap : S'.map U.subtype = S := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, S']
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hSU hx⟩, hx, rfl⟩⟩
  have hdim : Module.finrank ℝ S' = Module.finrank ℝ S := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have hle : S' ≤ (B.restrict U).orthogonal S' := fun x hx ↦
    (B.restrict U).mem_orthogonal_iff.mpr fun y hy ↦ hiso y.1 hy x.1 hx
  have hinf : S' ⊓ (B.restrict U).orthogonal S' = S' := inf_eq_left.mpr hle
  have hwitt := finrank_rad_add_sigNeg_le hSymmU hndU S'
  rw [hinf, hsigU, hdim] at hwitt
  omega

private theorem finrank_le_finrank_inf_ker_add_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (f : Module.Dual ℝ V) :
    Module.finrank ℝ W ≤ Module.finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ V) + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.comp W.subtype)
  have hrange : Module.finrank ℝ (LinearMap.range (f.comp W.subtype)) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (f.comp W.subtype))
  have hmap : (LinearMap.ker (f.comp W.subtype)).map W.subtype = W ⊓ LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨⟨y, hyW⟩, hyf, hyx⟩ ↦ ⟨hyx ▸ hyW, hyx ▸ hyf⟩,
      fun ⟨hxW, hxf⟩ ↦ ⟨⟨x, hxW⟩, hxf, rfl⟩⟩
  have hker : Module.finrank ℝ (LinearMap.ker (f.comp W.subtype)) =
      Module.finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ V) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  omega

private theorem eq_zero_of_mem_derived_ortho [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {z : N} (hz : z ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (horth : ∀ X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), B z X = 0) : z = 0 := by
  have hker : (⟨z, hz⟩ : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) ∈
      LinearMap.ker (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) := by
    rw [LinearMap.mem_ker]; ext ⟨X, hX⟩; exact horth X hX
  rw [BilinForm.nondegenerate_iff_ker_eq_bot.mp hnd'] at hker
  exact congrArg Subtype.val ((Submodule.mem_bot ℝ).mp hker)

private theorem bracket_eq_zero_of_AY_ortho [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    {Y Y' : N} (hYv : Y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hY'v : Y' ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hYY : B Y Y ≠ 0) (hAY : ∀ A ∈ h, B (A Y) Y' = 0) :
    ⁅Y, Y'⁆ = 0 := by
  refine eq_zero_of_mem_derived_ortho hnd' (lie_mem_derivedSeries_one Y Y') fun X hX ↦ ?_
  have hquad : ∀ t : ℝ, B X X * t ^ 2 + 0 * t + B Y Y ≠ 0 → t * B ⁅Y, Y'⁆ X = 0 := by
    intro t ht
    have hnn : B (t • X + Y) (t • X + Y) ≠ 0 := by
      have hXY : B (t • X) Y = 0 := (B.mem_orthogonal_iff.mp hYv) _ (Submodule.smul_mem _ t hX)
      rw [bilin_add_self_of_ortho hSymm hXY]
      intro h0; apply ht
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
      linarith
    obtain ⟨A, hA, hAYY, _⟩ :=
      geodesicOrbit_nondeg_split hSymm hnd' hh hGO (Submodule.smul_mem _ t hX) hYv hnn
    have h0 := hAYY Y' hY'v
    rw [hAY A hA, map_smul, smul_eq_mul] at h0
    exact h0.symm
  obtain ⟨t₁, t₂, hne, ht₁, ht₂⟩ := exists_two_ne_quad_ne_zero (Or.inr (Or.inr hYY))
  by_cases ht₁0 : t₁ = 0
  · exact (mul_eq_zero.mp (hquad t₂ ht₂)).resolve_left (fun ht₂0 ↦ hne (ht₁0.trans ht₂0.symm))
  · exact (mul_eq_zero.mp (hquad t₁ ht₁)).resolve_left ht₁0

private theorem center_of_ad_h_zero [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hn'ab : ∀ X₁ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ∀ X₂ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), ⁅X₁, X₂⁆ = 0)
    {X Y₀ : N} (hX : X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hY₀v : Y₀ ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hY₀nn : B Y₀ Y₀ ≠ 0) (hAX0 : ∀ A ∈ h, A X = 0) :
    ∀ T : N, ⁅T, X⁆ = 0 := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  have hcompl : IsCompl n' v := B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hnd'
  have hXv : ∀ Y ∈ v, ⁅Y, X⁆ = 0 := by
    intro Y hY
    refine vec_eq_zero_of_line_quad_ne_zero (w := ⁅Y₀, X⁆)
      (p := B Y₀ Y₀) (q := 2 * B Y Y₀) (r := B X X + B Y Y) (Or.inl hY₀nn) fun t ht ↦ ?_
    have hYt : Y + t • Y₀ ∈ v := v.add_mem hY (v.smul_mem t hY₀v)
    have hnn : B (X + (Y + t • Y₀)) (X + (Y + t • Y₀)) ≠ 0 := by
      have hXY : B X (Y + t • Y₀) = 0 := (B.mem_orthogonal_iff.mp hYt) X hX
      rw [bilin_add_self_of_ortho hSymm hXY, bilin_add_smul_self hSymm Y Y₀ t]
      intro h0; apply ht; linarith
    obtain ⟨A, hA, _, hAX⟩ := geodesicOrbit_nondeg_split hSymm hnd' hh hGO hX hYt hnn
    rw [hAX0 A hA, zero_add, add_lie, smul_lie] at hAX
    exact hAX
  intro T
  have hTmem : T ∈ n' ⊔ v := by rw [hcompl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hTmem with ⟨X', hX', Y, hY, rfl⟩
  rw [add_lie, hn'ab X' hX' X hX, hXv Y hY, add_zero]

private def adDerivedHom :
    N →ₗ⁅ℝ⁆ Module.End ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) where
  toFun T :=
    { toFun := fun x ↦ ⟨⁅T, x.1⁆, lie_mem_derivedSeries_one T x.1⟩
      map_add' := fun a b ↦ Subtype.ext (lie_add T a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (lie_smul r T a.1) }
  map_add' T₁ T₂ := by ext ⟨x, _⟩; exact add_lie T₁ T₂ x
  map_smul' r T := by ext ⟨x, _⟩; exact smul_lie r T x
  map_lie' {T₁ T₂} := by ext ⟨x, _⟩; exact lie_lie T₁ T₂ x

private theorem adDerivedHom_isNilpotent [LieRing.IsNilpotent N] (T : N) :
    IsNilpotent (adDerivedHom T) := by
  obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent (R := ℝ) (L := N) (M := N) T
  refine ⟨k, ?_⟩
  ext ⟨x, hx⟩
  have hpow : ∀ m : ℕ, (((adDerivedHom T) ^ m) ⟨x, hx⟩).1 =
      ((LieModule.toEnd ℝ N N T) ^ m) x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change ⁅T, (((adDerivedHom T) ^ m) ⟨x, hx⟩).1⁆ = ⁅T, ((LieModule.toEnd ℝ N N T) ^ m) x⁆
      rw [ih]
  change (((adDerivedHom T) ^ k) ⟨x, hx⟩).1 = 0
  rw [hpow k, hk, LinearMap.zero_apply]

private theorem atMostTwoStep_of_lorentz_derived_finrank_le_one [FiniteDimensional ℝ N]
    [LieRing.IsNilpotent N] {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hL' : IsLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hdim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤ 1)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2 := by
  have hnd' := (isLorentzMetric_iff.mp hL').2.1
  let K := (adDerivedHom (N := N)).range
  have hnilp : ∀ f ∈ K, IsNilpotent f := by rintro _ ⟨T, rfl⟩; exact adDerivedHom_isNilpotent T
  have hskew : ∀ f ∈ K, ∀ x y : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      B.restrict _ (f x) y + B.restrict _ x (f y) = 0 := by
    rintro _ ⟨T, rfl⟩ x y; exact geodesicOrbit_derived_skew hSymm hnd' hh hGO T x.2 y.2
  have hbot : K = ⊥ := eq_bot_of_lorentz_finrank_le_one hL' hdim K hnilp hskew
  rw [isLieAbelian_or_nilpotencyLength_eq_two_iff, lowerCentralSeries_two_eq_bot_iff]
  intro x y z
  have hmem : adDerivedHom x ∈ (⊥ : LieSubalgebra ℝ _) := hbot ▸ ⟨x, rfl⟩
  rw [LieSubalgebra.mem_bot] at hmem
  exact congrArg Subtype.val (LinearMap.congr_fun hmem ⟨⁅y, z⁆, lie_mem_derivedSeries_one y z⟩)

end Helpers

/-! ### Witt basis, alternating form $\omega_1$, and Jacobi identity (`eq:omega1`, `eq:Jac`) -/

section WittSetup

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- The alternating $2$-form $\omega_1(T_1, T_2) = B([T_1, T_2], e_m)$ (`eq:omega1`). -/
def bracketBilinForm (B : BilinForm ℝ N) (em : N) : BilinForm ℝ N :=
  LinearMap.mk₂ ℝ (fun T₁ T₂ ↦ B ⁅T₁, T₂⁆ em)
    (fun x₁ x₂ y ↦ by simp only [add_lie, map_add, LinearMap.add_apply])
    (fun r x y ↦ by simp only [smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun x y₁ y₂ ↦ by simp only [lie_add, map_add, LinearMap.add_apply])
    (fun r x y ↦ by simp only [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])

theorem bracketBilinForm_def (B : BilinForm ℝ N) (em : N) :
    bracketBilinForm B em =
      LinearMap.mk₂ ℝ (fun T₁ T₂ ↦ B ⁅T₁, T₂⁆ em)
        (fun x₁ x₂ y ↦ by simp only [add_lie, map_add, LinearMap.add_apply])
        (fun r x y ↦ by simp only [smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul])
        (fun x y₁ y₂ ↦ by simp only [lie_add, map_add, LinearMap.add_apply])
        (fun r x y ↦ by simp only [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]) := by
  rfl

@[simp]
theorem bracketBilinForm_apply (B : BilinForm ℝ N) (em : N) (T₁ T₂ : N) :
    bracketBilinForm B em T₁ T₂ = B ⁅T₁, T₂⁆ em := by
  simp [bracketBilinForm]

/-- The $2$-form $\omega_1(T_1, T_2) = B([T_1, T_2], e_m)$ is alternating. -/
theorem bracketBilinForm_isAlt (B : BilinForm ℝ N) (em : N) :
    (bracketBilinForm B em).IsAlt :=
  fun T ↦ by simp

private def phiMap (e₁ : N) : N →ₗ[ℝ] N where
  toFun T := ⁅T, e₁⁆
  map_add' x y := add_lie x y e₁
  map_smul' r x := smul_lie r x e₁

private structure WittData (B : BilinForm ℝ N) where
  d : ℕ
  e₁ : N
  em : N
  eMid : Fin d → N
  he₁ : e₁ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)
  hem : em ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)
  heMid : ∀ i, eMid i ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)
  h11 : B e₁ e₁ = 0
  hmm : B em em = 0
  h1m : B e₁ em = 1
  horth : ∀ i, B e₁ (eMid i) = 0 ∧ B em (eMid i) = 0
  hon : ∀ i j, B (eMid i) (eMid j) = if i = j then 1 else 0
  hspan : Submodule.span ℝ ({e₁, em} ∪ Set.range eMid) =
    (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)
  hTem : ∀ T : N, ⁅T, em⁆ = 0
  hTe₁ : ∀ T : N, ⁅T, e₁⁆ ∈ Submodule.span ℝ (Set.range eMid)
  hTMid : ∀ (T : N) (i : Fin d), ⁅T, eMid i⁆ = (-B ⁅T, e₁⁆ (eMid i)) • em

private theorem exists_wittData [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hL' : IsLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hdim : 2 ≤ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    Nonempty (WittData B) := by
  have hnd' := (isLorentzMetric_iff.mp hL').2.1
  let K := (adDerivedHom (N := N)).range
  have hnilp : ∀ f ∈ K, IsNilpotent f := by rintro _ ⟨T, rfl⟩; exact adDerivedHom_isNilpotent T
  have hskew : ∀ f ∈ K, ∀ x y : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      B.restrict _ (f x) y + B.restrict _ x (f y) = 0 := by
    rintro _ ⟨T, rfl⟩ x y; exact geodesicOrbit_derived_skew hSymm hnd' hh hGO T x.2 y.2
  obtain ⟨e₁', em', eMid', h11, hmm, h1m, horth, hon, hspan', hK⟩ :=
    exists_lorentz_triangular_basis hL' hdim K hnilp hskew
  refine ⟨⟨_, e₁'.1, em'.1, fun i ↦ (eMid' i).1, e₁'.2, em'.2, fun i ↦ (eMid' i).2,
    h11, hmm, h1m, horth, hon, ?_, ?_, ?_, ?_⟩⟩
  · have hmap : (Submodule.span ℝ ({e₁', em'} ∪ Set.range eMid')).map
        (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N).subtype =
        (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) := by
      rw [hspan', Submodule.map_top, Submodule.range_subtype]
    have hEq : Submodule.span ℝ ({e₁'.1, em'.1} ∪ Set.range fun i ↦ (eMid' i).1) =
        (Submodule.span ℝ ({e₁', em'} ∪ Set.range eMid')).map
          (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N).subtype := by
      rw [Submodule.map_span, Set.image_union, Set.image_insert_eq, Set.image_singleton,
        ← Set.range_comp]; rfl
    exact hEq.trans hmap
  · exact fun T ↦ congrArg Subtype.val (hK (adDerivedHom T) ⟨T, rfl⟩).1
  · intro T
    have hmem := (hK (adDerivedHom T) ⟨T, rfl⟩).2.1
    have hmap : (Submodule.span ℝ (Set.range eMid')).map
        (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N).subtype =
        Submodule.span ℝ (Set.range (fun i ↦ (eMid' i).1)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap]; exact ⟨adDerivedHom T e₁', hmem, rfl⟩
  · exact fun T i ↦ congrArg Subtype.val ((hK (adDerivedHom T) ⟨T, rfl⟩).2.2 i)

private theorem witt_expand {B : BilinForm ℝ N} (hSymm : B.IsSymm) (W : WittData B)
    {X : N} (hX : X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) :
    X = B X W.em • W.e₁ + B X W.e₁ • W.em + ∑ i : Fin W.d, B X (W.eMid i) • W.eMid i := by
  have hm1 : B W.em W.e₁ = 1 := by rw [hSymm.eq]; exact W.h1m
  have hi1 : ∀ i, B (W.eMid i) W.e₁ = 0 := fun i ↦ by rw [hSymm.eq]; exact (W.horth i).1
  have him : ∀ i, B (W.eMid i) W.em = 0 := fun i ↦ by rw [hSymm.eq]; exact (W.horth i).2
  have hX' : X ∈ Submodule.span ℝ ({W.e₁, W.em} : Set N) ⊔ Submodule.span ℝ (Set.range W.eMid) := by
    rw [← Submodule.span_union, W.hspan]; exact hX
  rcases Submodule.mem_sup.mp hX' with ⟨h, hh, m, hm, rfl⟩
  rcases Submodule.mem_span_pair.mp hh with ⟨a, b, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hm
  rcases hm with ⟨c, rfl⟩
  have hBm : B (a • W.e₁ + b • W.em + ∑ i, c i • W.eMid i) W.em = a := by
    simp [map_add, map_smul, map_sum, W.h1m, W.hmm, him]
  have hB1 : B (a • W.e₁ + b • W.em + ∑ i, c i • W.eMid i) W.e₁ = b := by
    simp [map_add, map_smul, map_sum, W.h11, hm1, hi1]
  have hBi : ∀ j, B (a • W.e₁ + b • W.em + ∑ i, c i • W.eMid i) (W.eMid j) = c j := fun j ↦ by
    simp [map_add, map_smul, map_sum, (W.horth j).1, (W.horth j).2, W.hon]
  rw [hBm, hB1]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hBi i]

private theorem witt_lie_apply {B : BilinForm ℝ N} (hSymm : B.IsSymm) (W : WittData B)
    (T : N) {X : N} (hX : X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) :
    ⁅T, X⁆ = B X W.em • ⁅T, W.e₁⁆ +
      (∑ i : Fin W.d, B X (W.eMid i) * (-B ⁅T, W.e₁⁆ (W.eMid i))) • W.em := by
  conv_lhs => rw [witt_expand hSymm W hX]
  simp only [lie_add, lie_smul, lie_sum, W.hTem T, smul_zero, add_zero, W.hTMid T, smul_smul,
    Finset.sum_smul]

private theorem ker_phi_eq_centralizer {B : BilinForm ℝ N} (hSymm : B.IsSymm) (W : WittData B) :
    LinearMap.ker (phiMap W.e₁) =
      transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥ := by
  ext T
  simp only [LinearMap.mem_ker, phiMap, LinearMap.coe_mk, AddHom.coe_mk, mem_transporter_iff,
    Submodule.mem_bot]
  exact ⟨fun hT X hX ↦ by rw [witt_lie_apply hSymm W T hX, hT]; simp, fun hT ↦ hT W.e₁ W.he₁⟩

private theorem atMostTwoStep_of_phi_eq_zero {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (W : WittData B) (hΦ : ∀ T : N, ⁅T, W.e₁⁆ = 0) :
    IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2 := by
  rw [isLieAbelian_or_nilpotencyLength_eq_two_iff, lowerCentralSeries_two_eq_bot_iff]
  intro x y z
  have hx_c : x ∈ transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥ := by
    rw [← ker_phi_eq_centralizer hSymm W]; exact hΦ x
  exact (Submodule.mem_bot ℝ).mp
    ((mem_transporter_iff.mp hx_c) ⁅y, z⁆ (lie_mem_derivedSeries_one y z))

private theorem derivedSeries_le_ker_phi {B : BilinForm ℝ N} (W : WittData B) :
    (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤ LinearMap.ker (phiMap W.e₁) := by
  rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
  rintro _ ⟨T₁, T₂, rfl⟩
  change ⁅⁅T₁, T₂⁆, W.e₁⁆ = 0
  have hact : ∀ S₁ S₂ : N,
      ⁅S₁, ⁅S₂, W.e₁⁆⁆ =
        (∑ i : Fin W.d, B ⁅S₂, W.e₁⁆ (W.eMid i) * (-B ⁅S₁, W.e₁⁆ (W.eMid i))) • W.em := by
    intro S₁ S₂
    conv_lhs => rw [eq_sum_of_mem_span_orthonormal W.hon (W.hTe₁ S₂)]
    simp only [lie_sum, lie_smul, W.hTMid S₁, smul_smul, Finset.sum_smul]
  rw [lie_lie, hact T₁ T₂, hact T₂ T₁]
  have hsum : (∑ i : Fin W.d, B ⁅T₂, W.e₁⁆ (W.eMid i) * (-B ⁅T₁, W.e₁⁆ (W.eMid i))) =
      ∑ i : Fin W.d, B ⁅T₁, W.e₁⁆ (W.eMid i) * (-B ⁅T₂, W.e₁⁆ (W.eMid i)) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, sub_self]

private theorem derivedSeries_abelian_of_witt {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (W : WittData B) :
    ∀ X₁ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ∀ X₂ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), ⁅X₁, X₂⁆ = 0 := by
  intro X₁ hX₁ X₂ hX₂
  have hmem : X₁ ∈ transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥ :=
    (ker_phi_eq_centralizer hSymm W) ▸ derivedSeries_le_ker_phi W hX₁
  exact (Submodule.mem_bot ℝ).mp ((mem_transporter_iff.mp hmem) X₂ hX₂)

private theorem bilin_em_eq_zero_of_mid {B : BilinForm ℝ N} (W : WittData B)
    {u : N} (hu : u ∈ Submodule.span ℝ (Set.range W.eMid)) : B W.em u = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, rfl⟩; exact (W.horth i).2
  · simp
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro r x _ hx; simp [hx]

private theorem mid_eq_zero_of_add_smul_em_eq_zero {B : BilinForm ℝ N} (W : WittData B)
    {u : N} (hu : u ∈ Submodule.span ℝ (Set.range W.eMid)) {r : ℝ} (h0 : u + r • W.em = 0) :
    u = 0 := by
  have hBu : ∀ i : Fin W.d, B u (W.eMid i) = 0 := fun i ↦ by
    have h1 : B (u + r • W.em) (W.eMid i) = 0 := by rw [h0, map_zero, LinearMap.zero_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      (W.horth i).2, mul_zero, add_zero] at h1
    exact h1
  rw [eq_sum_of_mem_span_orthonormal W.hon hu]
  simp [hBu]

private theorem mid_self_ne_zero {B : BilinForm ℝ N} (W : WittData B)
    {u : N} (hu : u ∈ Submodule.span ℝ (Set.range W.eMid)) (hu0 : u ≠ 0) : B u u ≠ 0 := by
  have hexp := eq_sum_of_mem_span_orthonormal W.hon hu
  have hB : B u u = ∑ i : Fin W.d, B u (W.eMid i) ^ 2 := by
    conv_lhs => rw [hexp]
    simp [map_sum, map_smul, W.hon, sq]
  intro h0; rw [hB] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp h0
  apply hu0; rw [hexp]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)), zero_smul]

private theorem jacobi_witt {B : BilinForm ℝ N} (hSymm : B.IsSymm) (W : WittData B)
    (T₁ T₂ T₃ : N) :
    bracketBilinForm B W.em T₁ T₂ • ⁅T₃, W.e₁⁆ +
      bracketBilinForm B W.em T₂ T₃ • ⁅T₁, W.e₁⁆ +
      bracketBilinForm B W.em T₃ T₁ • ⁅T₂, W.e₁⁆ = 0 := by
  have hjac := jacobi_cyclic T₁ T₂ T₃
  rw [witt_lie_apply hSymm W T₃ (lie_mem_derivedSeries_one T₁ T₂),
    witt_lie_apply hSymm W T₁ (lie_mem_derivedSeries_one T₂ T₃),
    witt_lie_apply hSymm W T₂ (lie_mem_derivedSeries_one T₃ T₁)] at hjac
  let u := bracketBilinForm B W.em T₁ T₂ • ⁅T₃, W.e₁⁆ +
    bracketBilinForm B W.em T₂ T₃ • ⁅T₁, W.e₁⁆ +
    bracketBilinForm B W.em T₃ T₁ • ⁅T₂, W.e₁⁆
  let r := (∑ i : Fin W.d, B ⁅T₁, T₂⁆ (W.eMid i) * (-B ⁅T₃, W.e₁⁆ (W.eMid i))) +
    (∑ i : Fin W.d, B ⁅T₂, T₃⁆ (W.eMid i) * (-B ⁅T₁, W.e₁⁆ (W.eMid i))) +
    (∑ i : Fin W.d, B ⁅T₃, T₁⁆ (W.eMid i) * (-B ⁅T₂, W.e₁⁆ (W.eMid i)))
  have hu : u ∈ Submodule.span ℝ (Set.range W.eMid) :=
    Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (W.hTe₁ T₃)) (Submodule.smul_mem _ _ (W.hTe₁ T₁)))
      (Submodule.smul_mem _ _ (W.hTe₁ T₂))
  have h0 : u + r • W.em = 0 := by rw [← hjac]; simp only [u, r, bracketBilinForm_apply]; module
  exact mid_eq_zero_of_add_smul_em_eq_zero W hu h0

private theorem derivedSeries_le_ker_omega1 [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (W : WittData B) :
    (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤
      LinearMap.ker (bracketBilinForm B W.em) := by
  intro X hX; rw [LinearMap.mem_ker]; ext T
  change B ⁅X, T⁆ W.em = 0
  have hsk := geodesicOrbit_derived_skew hSymm hnd' hh hGO T hX W.hem
  rw [W.hTem T, map_zero, add_zero] at hsk
  have hneg : ⁅X, T⁆ = -⁅T, X⁆ := (lie_skew X T).symm
  rw [hneg, map_neg, LinearMap.neg_apply, hsk, neg_zero]

private theorem bracketBilinForm_ne_zero {B : BilinForm ℝ N} (W : WittData B) :
    bracketBilinForm B W.em ≠ 0 := by
  intro h0
  have hall : ∀ X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), B X W.em = 0 := by
    intro X hX
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨x, y, rfl⟩
      simpa using LinearMap.congr_fun (LinearMap.congr_fun h0 x) y
    · simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro r a _ ha; simp [ha]
  have := hall W.e₁ W.he₁
  linarith [W.h1m]

private theorem bilin_em_eq_zero_of_center {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (W : WittData B) (hΦ : ∃ T : N, ⁅T, W.e₁⁆ ≠ 0) {z : N}
    (hz : z ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hzC : ∀ T : N, ⁅T, z⁆ = 0) : B z W.em = 0 := by
  obtain ⟨T, hT⟩ := hΦ
  have h0 := witt_lie_apply hSymm W T hz
  rw [hzC T] at h0
  have hsmul := mid_eq_zero_of_add_smul_em_eq_zero W (Submodule.smul_mem _ _ (W.hTe₁ T)) h0.symm
  exact (smul_eq_zero.mp hsmul).resolve_right hT

end WittSetup

/-! ### Structure of $\mathfrak{c}$ and $\mathfrak{q}$ (`l:ci` parts (a)–(b)) -/

section SubspacesCQ

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

private theorem lorentz_derived_cq_props [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (W : WittData B) (hΦ : ∃ T : N, ⁅T, W.e₁⁆ ≠ 0) :
    let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
    let c : Submodule ℝ N := transporter n' ⊥
    let q : Submodule ℝ N := LinearMap.ker (bracketBilinForm B W.em)
    n' ≤ q ∧ q ≤ c ∧ IsAdInvariant h c ∧ IsAdInvariant h q ∧
      (∀ x ∈ c, ∀ y ∈ c, ∀ T : N, ⁅T, ⁅x, y⁆⁆ = 0) ∧
      Module.finrank ℝ N - Module.finrank ℝ q = 2 ∧
      (Module.finrank ℝ N - Module.finrank ℝ c = 1 ∨
        (Module.finrank ℝ N - Module.finrank ℝ c = 2 ∧ c = q)) := by
  intro n' c q
  let ω₁ := bracketBilinForm B W.em
  let Φ := phiMap W.e₁
  have hc_ker : c = LinearMap.ker Φ := (ker_phi_eq_centralizer hSymm W).symm
  have hω₁_ne : ω₁ ≠ 0 := bracketBilinForm_ne_zero W
  have hω₁_alt : ω₁.IsAlt := bracketBilinForm_isAlt B W.em
  have hn'q : n' ≤ q := derivedSeries_le_ker_omega1 hSymm hnd' hh hGO W
  have hqc : q ≤ c := by
    intro T₁ hT₁
    rw [hc_ker, LinearMap.mem_ker]
    obtain ⟨T₂, T₃, h23⟩ : ∃ T₂ T₃ : N, ω₁ T₂ T₃ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hω₁_ne (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ hall a b)
    have hjac := jacobi_witt hSymm W T₁ T₂ T₃
    have h12 : ω₁ T₁ T₂ = 0 := LinearMap.congr_fun hT₁ T₂
    have h31 : ω₁ T₃ T₁ = 0 := by
      have h13 : ω₁ T₁ T₃ = 0 := LinearMap.congr_fun hT₁ T₃
      linarith [hω₁_alt.neg_eq T₃ T₁]
    change ω₁ T₁ T₂ • ⁅T₃, W.e₁⁆ + ω₁ T₂ T₃ • ⁅T₁, W.e₁⁆ + ω₁ T₃ T₁ • ⁅T₂, W.e₁⁆ = 0 at hjac
    rw [h12, h31, zero_smul, zero_smul, zero_add, add_zero] at hjac
    exact (smul_eq_zero.mp hjac).resolve_left h23
  have hc_inv : IsAdInvariant h c := isAdInvariant_centralizer (isAdInvariant_derivedSeries_one h)
  -- Show ℝ ∙ em = [v, n'] ∩ [v, n']⊥ for h-invariance of q
  let v : Submodule ℝ N := B.orthogonal n'
  have hcompl : IsCompl n' v := B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hnd'
  let U : Submodule ℝ N := bracketSubmodule v n'
  have hU_le : U ≤ Submodule.span ℝ (Set.range W.eMid) ⊔ (ℝ ∙ W.em) := by
    dsimp only [U]
    rw [bracketSubmodule_def, Submodule.span_le]
    rintro _ ⟨Y, _, X, hX, rfl⟩
    rw [witt_lie_apply hSymm W Y hX]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (W.hTe₁ Y))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self W.em))
  have hem_U : W.em ∈ U := by
    obtain ⟨T, hT⟩ := hΦ
    have hTmem : T ∈ n' ⊔ v := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hTmem with ⟨X, hX, Y, hY, rfl⟩
    have hX0 : ⁅X, W.e₁⁆ = 0 := derivedSeries_le_ker_phi W hX
    have hY0 : ⁅Y, W.e₁⁆ ≠ 0 := fun hy0 ↦ hT (by rw [add_lie, hX0, hy0, add_zero])
    obtain ⟨i, hi⟩ : ∃ i : Fin W.d, B ⁅Y, W.e₁⁆ (W.eMid i) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hY0; rw [eq_sum_of_mem_span_orthonormal W.hon (W.hTe₁ Y)]; simp [hall]
    have hbr : ⁅Y, W.eMid i⁆ ∈ U := lie_mem_bracketSubmodule hY (W.heMid i)
    rw [W.hTMid Y i] at hbr
    have hsm := U.smul_mem (-B ⁅Y, W.e₁⁆ (W.eMid i))⁻¹ hbr
    rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hi), one_smul] at hsm
  have hspan_em : (ℝ ∙ W.em) = U ⊓ B.orthogonal U := by
    apply le_antisymm
    · refine le_inf ((Submodule.span_singleton_le_iff_mem _ _).mpr hem_U) ?_
      rw [Submodule.span_singleton_le_iff_mem, B.mem_orthogonal_iff]
      intro w hw
      rcases Submodule.mem_sup.mp (hU_le hw) with ⟨u, hu, r, hr, rfl⟩
      rcases Submodule.mem_span_singleton.mp hr with ⟨a, rfl⟩
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, W.hmm,
        mul_zero, add_zero, hSymm.eq]
      exact bilin_em_eq_zero_of_mid W hu
    · intro z ⟨hzU, hzO⟩
      rcases Submodule.mem_sup.mp (hU_le hzU) with ⟨u, hu, r, hr, hzr⟩
      rcases Submodule.mem_span_singleton.mp hr with ⟨a, rfl⟩
      have huU : u ∈ U := by
        have : u = z - a • W.em := by rw [← hzr]; abel
        rw [this]; exact U.sub_mem hzU (U.smul_mem a hem_U)
      have hBuz : B u z = 0 := (B.mem_orthogonal_iff.mp hzO) u huU
      have hBuu : B u u = 0 := by
        rw [← hzr, map_add, map_smul, smul_eq_mul, hSymm.eq u W.em,
          bilin_em_eq_zero_of_mid W hu, mul_zero, add_zero] at hBuz
        exact hBuz
      have hu0 : u = 0 := by by_contra hne; exact mid_self_ne_zero W hu hne hBuu
      rw [← hzr, hu0, zero_add]
      exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self W.em)
  have hem_inv : IsAdInvariant h (ℝ ∙ W.em) := by
    rw [hspan_em]
    have hU_inv : IsAdInvariant h U :=
      isAdInvariant_bracket (isAdInvariant_orthogonal hh (isAdInvariant_derivedSeries_one h))
        (isAdInvariant_derivedSeries_one h)
    exact isAdInvariant_inf hU_inv (isAdInvariant_orthogonal hh hU_inv)
  have hq_eq : q = transporter ⊤ (B.orthogonal (ℝ ∙ W.em)) := by
    ext T
    simp only [q, LinearMap.mem_ker, mem_transporter_iff, Submodule.mem_top, forall_true_left,
      B.mem_orthogonal_iff]
    constructor
    · intro hT x z hz
      rcases Submodule.mem_span_singleton.mp hz with ⟨a, rfl⟩
      have h0 : B ⁅T, x⁆ W.em = 0 := LinearMap.congr_fun hT x
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hSymm.eq, h0, mul_zero]
    · intro hT; ext x; change B ⁅T, x⁆ W.em = 0
      rw [hSymm.eq]; exact hT x W.em (Submodule.mem_span_singleton_self W.em)
  have hq_inv : IsAdInvariant h q := by
    rw [hq_eq]
    exact isAdInvariant_transporter (isAdInvariant_iff.mpr fun _ _ _ _ ↦ trivial)
      (isAdInvariant_orthogonal hh hem_inv)
  have hcc_center : ∀ x ∈ c, ∀ y ∈ c, ∀ T : N, ⁅T, ⁅x, y⁆⁆ = 0 := by
    intro x hx y hy T
    rw [leibniz_lie]
    have h1 : ⁅⁅T, x⁆, y⁆ = 0 := by
      have hy0 : ⁅y, ⁅T, x⁆⁆ = 0 :=
        (Submodule.mem_bot ℝ).mp ((mem_transporter_iff.mp hy) ⁅T,
          x⁆ (lie_mem_derivedSeries_one T x))
      rw [← lie_skew, hy0, neg_zero]
    have h2 : ⁅x, ⁅T, y⁆⁆ = 0 :=
      (Submodule.mem_bot ℝ).mp ((mem_transporter_iff.mp hx) ⁅T, y⁆ (lie_mem_derivedSeries_one T y))
    rw [h1, h2, add_zero]
  have hcc_omega1 : ∀ x ∈ c, ∀ y ∈ c, ω₁ x y = 0 := fun x hx y hy ↦
    bilin_em_eq_zero_of_center hSymm W hΦ (lie_mem_derivedSeries_one x y) (hcc_center x hx y hy)
  -- Rank of Φ is 1 or 2
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrk_pos : 1 ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    obtain ⟨T, hT⟩ := hΦ
    have hne : LinearMap.range Φ ≠ ⊥ := fun hbot ↦
      hT ((Submodule.mem_bot ℝ).mp (hbot ▸ LinearMap.mem_range_self Φ T))
    have h0 : Module.finrank ℝ (LinearMap.range Φ) ≠ 0 := fun heq ↦
      hne (Submodule.finrank_eq_zero.mp heq)
    omega
  have hrk_le : Module.finrank ℝ (LinearMap.range Φ) ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨T₁, T₂, h12⟩ : ∃ T₁ T₂ : N, ω₁ T₁ T₂ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hω₁_ne (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ hall a b)
    let S : Submodule ℝ N := Submodule.span ℝ ({Φ T₁, Φ T₂} : Set N)
    have hS_le : S ≤ LinearMap.range Φ := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact LinearMap.mem_range_self Φ T₁
      · exact LinearMap.mem_range_self Φ T₂
    have hS_dim : Module.finrank ℝ S ≤ 2 := by
      have hsp : S = (ℝ ∙ Φ T₁) ⊔ (ℝ ∙ Φ T₂) := by rw [← Submodule.span_union, Set.singleton_union]
      rw [hsp]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ Φ T₁) (ℝ ∙ Φ T₂)
      have h2 : Module.finrank ℝ (ℝ ∙ Φ T₁) ≤ 1 := by
        by_cases h : Φ T₁ = 0
        · rw [h, Submodule.span_zero_singleton, finrank_bot]; omega
        · rw [finrank_span_singleton h]
      have h3 : Module.finrank ℝ (ℝ ∙ Φ T₂) ≤ 1 := by
        by_cases h : Φ T₂ = 0
        · rw [h, Submodule.span_zero_singleton, finrank_bot]; omega
        · rw [finrank_span_singleton h]
      omega
    have hS_ne : S ≠ LinearMap.range Φ := fun heq ↦ by rw [heq] at hS_dim; omega
    obtain ⟨y, hyR, hyS⟩ : ∃ y ∈ LinearMap.range Φ, y ∉ S := by
      by_contra hall; push Not at hall; exact hS_ne (le_antisymm hS_le hall)
    obtain ⟨T₃, rfl⟩ := hyR
    have hjac := jacobi_witt hSymm W T₁ T₂ T₃
    change ω₁ T₁ T₂ • Φ T₃ + ω₁ T₂ T₃ • Φ T₁ + ω₁ T₃ T₁ • Φ T₂ = 0 at hjac
    have hcomb : Φ T₃ = (-(ω₁ T₁ T₂)⁻¹ * ω₁ T₂ T₃) • Φ T₁ +
        (-(ω₁ T₁ T₂)⁻¹ * ω₁ T₃ T₁) • Φ T₂ := by
      have hmul : ω₁ T₁ T₂ • Φ T₃ = (-ω₁ T₂ T₃) • Φ T₁ + (-ω₁ T₃ T₁) • Φ T₂ := by
        rw [neg_smul, neg_smul, ← neg_add, eq_neg_iff_add_eq_zero]
        simpa [add_assoc] using hjac
      calc Φ T₃ = (ω₁ T₁ T₂)⁻¹ • (ω₁ T₁ T₂ • Φ T₃) := by rw [inv_smul_smul₀ h12]
        _ = (ω₁ T₁ T₂)⁻¹ • ((-ω₁ T₂ T₃) • Φ T₁ + (-ω₁ T₃ T₁) • Φ T₂) := by rw [hmul]
        _ = (-(ω₁ T₁ T₂)⁻¹ * ω₁ T₂ T₃) • Φ T₁ + (-(ω₁ T₁ T₂)⁻¹ * ω₁ T₃ T₁) • Φ T₂ := by
          rw [smul_add, smul_smul, smul_smul]; congr 2 <;> ring
    exact hyS (hcomb ▸ Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩)
  have hcodim_c : Module.finrank ℝ N - Module.finrank ℝ c =
      Module.finrank ℝ (LinearMap.range Φ) := by rw [hc_ker]; omega
  -- Codimension of q is 2, and if codim c = 2 then c = q
  have hq_codim_and : Module.finrank ℝ N - Module.finrank ℝ q = 2 ∧
      (Module.finrank ℝ N - Module.finrank ℝ c = 1 ∨
        (Module.finrank ℝ N - Module.finrank ℝ c = 2 ∧ c = q)) := by
    have hcases : Module.finrank ℝ (LinearMap.range Φ) = 1 ∨
        Module.finrank ℝ (LinearMap.range Φ) = 2 := by omega
    rcases hcases with hr1 | hr2
    · have hdim_c : Module.finrank ℝ c + 1 = Module.finrank ℝ N := by rw [hc_ker]; omega
      obtain ⟨T₀, hT₀⟩ : ∃ T₀ : N, T₀ ∉ c := by
        by_contra hall; push Not at hall
        have htop : c = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
        rw [htop, finrank_top] at hdim_c; omega
      have hsup : (ℝ ∙ T₀) ⊔ c = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hlt := finrank_lt_finrank_sup_span hT₀
        have hle := Submodule.finrank_le ((ℝ ∙ T₀) ⊔ c : Submodule ℝ N)
        omega
      have hinf_le : c ⊓ LinearMap.ker (ω₁ T₀) ≤ q := by
        intro x ⟨hxc, hx0⟩
        rw [LinearMap.mem_ker]; ext y
        have hy : y ∈ (ℝ ∙ T₀) ⊔ c := by rw [hsup]; trivial
        rcases Submodule.mem_sup.mp hy with ⟨z, hz, y', hy', rfl⟩
        rcases Submodule.mem_span_singleton.mp hz with ⟨a, rfl⟩
        have hxT₀ : ω₁ x T₀ = 0 := by
          have h0 : ω₁ T₀ x = 0 := hx0; linarith [hω₁_alt.neg_eq x T₀]
        change ω₁ x (a • T₀ + y') = 0
        rw [map_add, map_smul, smul_eq_mul, hxT₀, mul_zero, zero_add, hcc_omega1 x hxc y' hy']
      have hstep := finrank_le_finrank_inf_ker_add_one c (ω₁ T₀)
      have hmono := Submodule.finrank_mono hinf_le
      have hev := even_codim_ker_of_isAlt hω₁_alt
      have hlt : Module.finrank ℝ q < Module.finrank ℝ N := by
        have hne_top : q ≠ ⊤ := fun htop ↦
          hω₁_ne (LinearMap.ext fun x ↦ by
            have hx : x ∈ q := by rw [htop]; trivial
            exact LinearMap.mem_ker.mp hx)
        exact lt_of_le_of_ne (Submodule.finrank_le q) fun heq ↦
          hne_top (Submodule.eq_top_of_finrank_eq heq)
      rcases hev with ⟨k, hk⟩
      change Module.finrank ℝ N - Module.finrank ℝ q = k + k at hk
      exact ⟨by omega, Or.inl (by omega)⟩
    · let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range Φ) hr2
      obtain ⟨T₁, hT₁⟩ := (b 0).2
      obtain ⟨T₂, hT₂⟩ := (b 1).2
      have hli : LinearIndependent ℝ ![Φ T₁, Φ T₂] := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hsum : a 0 • b 0 + a 1 • b 1 = 0 := by
          apply Subtype.ext; simpa [Fin.sum_univ_two, hT₁, hT₂] using ha
        exact Fintype.linearIndependent_iff.mp b.linearIndependent a
          (by simpa [Fin.sum_univ_two] using hsum)
      have hsup : Submodule.span ℝ ({T₁, T₂} : Set N) ⊔ c = ⊤ := by
        rw [eq_top_iff]; intro x _
        let y : LinearMap.range Φ := ⟨Φ x, LinearMap.mem_range_self Φ x⟩
        let a₀ := b.repr y 0
        let a₁ := b.repr y 1
        have hΦx : Φ x = a₀ • Φ T₁ + a₁ • Φ T₂ := by
          have h1 := congrArg Subtype.val (b.sum_repr y).symm
          change Φ x = (∑ i : Fin 2, b.repr y i • b i : LinearMap.range Φ).1 at h1
          rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
            Submodule.coe_smul_of_tower, ← hT₁, ← hT₂] at h1
          exact h1
        have hrem : x - (a₀ • T₁ + a₁ • T₂) ∈ c := by
          rw [hc_ker, LinearMap.mem_ker, map_sub, map_add, map_smul, map_smul, hΦx, sub_self]
        have hx_eq : x = (a₀ • T₁ + a₁ • T₂) + (x - (a₀ • T₁ + a₁ • T₂)) := by abel
        rw [hx_eq]
        exact Submodule.add_mem_sup (Submodule.mem_span_pair.mpr ⟨a₀, a₁, rfl⟩) hrem
      have hcq : c ≤ q := by
        intro T₃ hT₃
        have hΦ₃ : Φ T₃ = 0 := by
          have hmem : T₃ ∈ LinearMap.ker Φ := by rwa [← hc_ker]
          exact hmem
        have hjac := jacobi_witt hSymm W T₁ T₂ T₃
        change ω₁ T₁ T₂ • Φ T₃ + ω₁ T₂ T₃ • Φ T₁ + ω₁ T₃ T₁ • Φ T₂ = 0 at hjac
        rw [hΦ₃, smul_zero, zero_add] at hjac
        have hcoef := Fintype.linearIndependent_iff.mp hli ![ω₁ T₂ T₃, ω₁ T₃ T₁]
          (by simpa [Fin.sum_univ_two] using hjac)
        have h23 : ω₁ T₂ T₃ = 0 := hcoef 0
        have h31 : ω₁ T₃ T₁ = 0 := hcoef 1
        have h32 : ω₁ T₃ T₂ = 0 := by linarith [hω₁_alt.neg_eq T₃ T₂]
        rw [LinearMap.mem_ker]; ext y
        have hy : y ∈ Submodule.span ℝ ({T₁, T₂} : Set N) ⊔ c := by rw [hsup]; trivial
        rcases Submodule.mem_sup.mp hy with ⟨z, hz, y', hy', rfl⟩
        rcases Submodule.mem_span_pair.mp hz with ⟨a, b', rfl⟩
        change ω₁ T₃ (a • T₁ + b' • T₂ + y') = 0
        rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h31, h32,
          hcc_omega1 T₃ hT₃ y' hy', mul_zero, mul_zero, add_zero, add_zero]
      have heqcq : c = q := le_antisymm hcq hqc
      exact ⟨by rw [← heqcq, hcodim_c, hr2], Or.inr ⟨by omega, heqcq⟩⟩
  exact ⟨hn'q, hqc, hc_inv, hq_inv, hcc_center, hq_codim_and.1, hq_codim_and.2⟩

end SubspacesCQ

/-! ### Nondegenerate $\mathfrak{c}$ elimination and Lorentz GO corollaries (`[NW, Theorem 2]`) -/

section NondegCentralizer

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

private theorem not_nondegenerate_centralizer_of_phi_ne_zero [FiniteDimensional ℝ N]
    [LieRing.IsNilpotent N] {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (W : WittData B) (hΦ : ∃ T : N, ⁅T, W.e₁⁆ ≠ 0)
    (hc_nd : (B.restrict
      (transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥)).Nondegenerate) :
    False := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  let c : Submodule ℝ N := transporter n' ⊥
  let cO : Submodule ℝ N := B.orthogonal c
  let ω₁ := bracketBilinForm B W.em
  let q : Submodule ℝ N := LinearMap.ker ω₁
  obtain ⟨hn'q, hqc, hc_inv, _, _, _, hcodim⟩ :=
    lorentz_derived_cq_props hSymm hnd' hh hGO W hΦ
  have hn'c : n' ≤ c := hn'q.trans hqc
  have hcO_le_v : cO ≤ v := fun x hx ↦
    B.mem_orthogonal_iff.mpr fun y hy ↦ (B.mem_orthogonal_iff.mp hx) y (hn'c hy)
  have hcO_inv : IsAdInvariant h cO := isAdInvariant_orthogonal hh hc_inv
  have hcompl_c : IsCompl c cO :=
    B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hc_nd
  have hcO_nd : (B.restrict cO).Nondegenerate :=
    B.nondegenerate_restrict_orthogonal_of_isCompl hSymm.isRefl hnd hcompl_c
  have hcO_dim : Module.finrank ℝ cO = Module.finrank ℝ N - Module.finrank ℝ c :=
    B.finrank_orthogonal hnd c
  rcases hcodim with hc1 | ⟨hc2, heqcq⟩
  · -- Subcase 1: dim c⊥ = 1
    have hdim1 : Module.finrank ℝ cO = 1 := by
      change Module.finrank ℝ N - Module.finrank ℝ c = 1 at hc1; omega
    have : Nontrivial cO := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨⟨Y, hYcO⟩, hYY⟩ := exists_nonnull_of_nondegenerate (hSymm.restrict cO) hcO_nd
    change B Y Y ≠ 0 at hYY
    have hY0 : Y ≠ 0 := fun h0 ↦ hYY (by simp [h0])
    have hcO_eq : cO = ℝ ∙ Y :=
      (Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hYcO)
        (by rw [finrank_span_singleton hY0, hdim1])).symm
    have hAY : ∀ A ∈ h, A Y = 0 := by
      intro A hA
      rcases Submodule.mem_span_singleton.mp
        (hcO_eq ▸ (isAdInvariant_iff.mp hcO_inv) A hA Y hYcO) with ⟨r, hr⟩
      have hsk := skew_self_zero hSymm hh hA Y
      rw [← hr, map_smul, LinearMap.smul_apply, smul_eq_mul] at hsk
      rw [← hr, (mul_eq_zero.mp hsk).resolve_right hYY, zero_smul]
    have hYv : ∀ Y' ∈ v, ⁅Y, Y'⁆ = 0 := fun Y' hY' ↦
      bracket_eq_zero_of_AY_ortho hSymm hnd' hh hGO (hcO_le_v hYcO) hY' hYY
        fun A hA ↦ by rw [hAY A hA, map_zero, LinearMap.zero_apply]
    have hcompl_n' : IsCompl n' v :=
      B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hnd'
    have hv_gen : LieSubalgebra.lieSpan ℝ N (v : Set N) = ⊤ :=
      lieSpan_eq_top_of_sup_derivedSeries_eq_top (by rw [sup_comm]; exact hcompl_n'.sup_eq_top)
    have hY_c : Y ∈ c := mem_transporter_iff.mpr fun X _ ↦
      (Submodule.mem_bot ℝ).mpr (lie_eq_zero_of_lieSpan_eq_top hv_gen hYv X)
    have hY_bot : Y ∈ (⊥ : Submodule ℝ N) := hcompl_c.inf_eq_bot ▸ ⟨hY_c, hYcO⟩
    exact hY0 ((Submodule.mem_bot ℝ).mp hY_bot)
  · -- Subcase 2: dim c⊥ = 2 and c = q
    have hdim2 : Module.finrank ℝ cO = 2 := by
      change Module.finrank ℝ N - Module.finrank ℝ c = 2 at hc2; omega
    have : Nontrivial cO := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨y₁, hy₁_nn⟩ := exists_nonnull_of_nondegenerate (hSymm.restrict cO) hcO_nd
    let L : Submodule ℝ cO := (B.restrict cO).orthogonal (ℝ ∙ y₁)
    obtain ⟨hcompl_L, hnd_L, hdim_L, _⟩ :=
      orth_span_nonnull_props (hSymm.restrict cO) hcO_nd hy₁_nn
    change Module.finrank ℝ L + 1 = Module.finrank ℝ cO at hdim_L
    have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨⟨y₂, hy₂L⟩, hy₂_nn⟩ :=
      exists_nonnull_of_nondegenerate ((hSymm.restrict cO).restrict L) hnd_L
    let Y₁ : N := y₁.1
    let Y₂ : N := y₂.1
    have hY₁Y₁ : B Y₁ Y₁ ≠ 0 := hy₁_nn
    have hY₂Y₂ : B Y₂ Y₂ ≠ 0 := hy₂_nn
    have hY₁Y₂ : B Y₁ Y₂ = 0 :=
      ((B.restrict cO).mem_orthogonal_iff.mp hy₂L) y₁ (Submodule.mem_span_singleton_self y₁)
    have hY₂Y₁ : B Y₂ Y₁ = 0 := by rw [hSymm.eq]; exact hY₁Y₂
    have hL_eq : L = ℝ ∙ y₂ := by
      have hy₂0 : y₂ ≠ 0 := fun h0 ↦ hY₂Y₂ (by simp [Y₂, h0])
      exact (Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hy₂L)
        (by rw [finrank_span_singleton hy₂0]; omega)).symm
    have hcO_span : ∀ z ∈ cO, ∃ a b : ℝ, z = a • Y₁ + b • Y₂ := by
      intro z hz
      have hmem : (⟨z, hz⟩ : cO) ∈ (ℝ ∙ y₁) ⊔ L := by rw [hcompl_L.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, hzw⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp (hL_eq ▸ hw) with ⟨b, rfl⟩
      exact ⟨a, b, (congrArg Subtype.val hzw).symm⟩
    have hA_br : ∀ A ∈ h, A ⁅Y₁, Y₂⁆ = 0 := by
      intro A hA
      obtain ⟨a₁, b₁, hAY₁⟩ := hcO_span (A Y₁) ((isAdInvariant_iff.mp hcO_inv) A hA Y₁ y₁.2)
      obtain ⟨a₂, b₂, hAY₂⟩ := hcO_span (A Y₂) ((isAdInvariant_iff.mp hcO_inv) A hA Y₂ y₂.2)
      have hsk1 := skew_self_zero hSymm hh hA Y₁
      rw [hAY₁, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hY₂Y₁, mul_zero, add_zero] at hsk1
      have hsk2 := skew_self_zero hSymm hh hA Y₂
      rw [hAY₂, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hY₁Y₂, mul_zero, zero_add] at hsk2
      rw [(mul_eq_zero.mp hsk1).resolve_right hY₁Y₁, zero_smul, zero_add] at hAY₁
      rw [(mul_eq_zero.mp hsk2).resolve_right hY₂Y₂, zero_smul, add_zero] at hAY₂
      rw [LieDerivation.apply_lie_eq_add, hAY₁, hAY₂, lie_smul, smul_lie, lie_self, lie_self,
        smul_zero, smul_zero, add_zero]
    have hX_cent := center_of_ad_h_zero hSymm hnd' hh hGO (derivedSeries_abelian_of_witt hSymm W)
      (lie_mem_derivedSeries_one Y₁ Y₂) (hcO_le_v y₁.2) hY₁Y₁ hA_br
    have hω₁_12 : ω₁ Y₁ Y₂ = 0 :=
      bilin_em_eq_zero_of_center hSymm W hΦ (lie_mem_derivedSeries_one Y₁ Y₂) hX_cent
    have hsup_top : (ℝ ∙ Y₁) ⊔ ((ℝ ∙ Y₂) ⊔ LinearMap.ker ω₁) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hx : x ∈ c ⊔ cO := by rw [hcompl_c.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨xc, hxc, xo, hxo, rfl⟩
      obtain ⟨a, b, rfl⟩ := hcO_span xo hxo
      change c = LinearMap.ker ω₁ at heqcq
      have hxcq : xc ∈ LinearMap.ker ω₁ := heqcq ▸ hxc
      have hxeq : xc + (a • Y₁ + b • Y₂) = a • Y₁ + (b • Y₂ + xc) := by abel
      rw [hxeq]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self Y₁))
        (Submodule.add_mem_sup (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self Y₂)) hxcq)
    exact bracketBilinForm_ne_zero W
      (isAlt_eq_zero_of_span_pair_sup_ker (bracketBilinForm_isAlt B W.em) hω₁_12 hsup_top)

/-- If $\mathfrak{n}'$ has Lorentz signature and $\mathfrak{v} = (\mathfrak{n}')^\perp$ is
definite, then $\mathfrak{n}$ is abelian or $2$-step nilpotent. -/
theorem atMostTwoStep_of_lorentz_derived_definite_ortho [FiniteDimensional ℝ N]
    [LieRing.IsNilpotent N] {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    (hL' : IsLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hDv : IsDefinite
      (B.restrict (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2 := by
  have hnd' := (isLorentzMetric_iff.mp hL').2.1
  by_cases hdim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤ 1
  · exact atMostTwoStep_of_lorentz_derived_finrank_le_one hSymm hL' hdim hh hGO
  · obtain ⟨W⟩ := exists_wittData hSymm hL' (by omega) hh hGO
    let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
    let v : Submodule ℝ N := B.orthogonal n'
    let c : Submodule ℝ N := transporter n' ⊥
    by_cases hΦ : ∃ T : N, ⁅T, W.e₁⁆ ≠ 0
    · exfalso
      have hn'c : n' ≤ c := by
        dsimp only [c]; rw [← ker_phi_eq_centralizer hSymm W]; exact derivedSeries_le_ker_phi W
      have hc_nd : (B.restrict c).Nondegenerate := by
        have hcompl : IsCompl n' v :=
          B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hnd'
        have hleft : ∀ x : c, (∀ y : c, B.restrict c x y = 0) → x = 0 := by
          intro ⟨x, hxc⟩ hx
          have hmem : x ∈ n' ⊔ v := by rw [hcompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hmem with ⟨x₁, hx₁, x₂, hx₂, hxeq⟩
          have hx₂c : x₂ ∈ c := by
            have : x₂ = x - x₁ := by rw [← hxeq]; abel
            rw [this]; exact c.sub_mem hxc (hn'c hx₁)
          have hx₁0 : x₁ = 0 := eq_zero_of_mem_derived_ortho hnd' hx₁ fun z hz ↦ by
            have h0 : B x z = 0 := hx ⟨z, hn'c hz⟩
            have hx₂z : B x₂ z = 0 := by
              rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp hx₂) z hz
            rw [← hxeq, map_add, LinearMap.add_apply, hx₂z, add_zero] at h0
            exact h0
          have hxx₂ : x = x₂ := by rw [← hxeq, hx₁0, zero_add]
          have hB0 : B x₂ x₂ = 0 := by
            have h0 : B x x₂ = 0 := hx ⟨x₂, hx₂c⟩
            rwa [hxx₂] at h0
          have hx₂0 : (⟨x₂, hx₂⟩ : v) = 0 := by
            by_contra hne; exact hDv.apply_self_ne_zero hne hB0
          exact Subtype.ext (hxx₂.trans (congrArg Subtype.val hx₂0))
        exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [(hSymm.restrict c).eq]; exact hy x⟩
      exact not_nondegenerate_centralizer_of_phi_ne_zero hSymm hnd hnd' hh hGO W hΦ hc_nd
    · push Not at hΦ
      exact atMostTwoStep_of_phi_eq_zero hSymm W hΦ

/-- Lorentz geodesic orbit theorem (`[NW, Theorem 2]`): if $B$ has Lorentz signature and
$B|_{\mathfrak{n}'}$ is nondegenerate, then $\mathfrak{n}$ is abelian or $2$-step nilpotent. -/
theorem atMostTwoStep_of_lorentz_nondeg_derived [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hL : IsLorentzMetric B)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2 := by
  obtain ⟨hSymm, hnd, hsig⟩ := isLorentzMetric_iff.mp hL
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  have hadd : sigNeg (B.restrict n').toQuadraticMap + sigNeg (B.restrict v).toQuadraticMap = 1 := by
    have := sigNeg_add_sigNeg_orthogonal hSymm hnd'
    rwa [hsig] at this
  have hcompl : IsCompl n' v := B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hnd'
  have hndv : (B.restrict v).Nondegenerate :=
    B.nondegenerate_restrict_orthogonal_of_isCompl hSymm.isRefl hnd hcompl
  have hcases : sigNeg (B.restrict n').toQuadraticMap = 0 ∨
      sigNeg (B.restrict n').toQuadraticMap = 1 := by omega
  rcases hcases with h0 | h1
  · exact atMostTwoStep_of_definite_derived hSymm
      (isDefinite_iff.mpr ⟨hSymm.restrict n', hnd', Or.inl h0⟩) hh hGO
  · have hL' : IsLorentzMetric (B.restrict n') :=
      isLorentzMetric_iff.mpr ⟨hSymm.restrict n', hnd', h1⟩
    have hDv : IsDefinite (B.restrict v) :=
      isDefinite_iff.mpr ⟨hSymm.restrict v, hndv, Or.inl (by omega)⟩
    exact atMostTwoStep_of_lorentz_derived_definite_ortho hSymm hnd hL' hDv hh hGO

end NondegCentralizer

/-! ### Lemma `l:ci` and Proposition 1 (`p:dernondeg2`) -/

section LemmaCiAndProp1

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- **Lemma `l:ci`**, parts (a)–(e): structural properties of $\mathfrak{c}$, $\mathfrak{q}$,
the radical generator $e \in \mathfrak{c} \cap \mathfrak{c}^\perp$, and its null hyperbolic
complement $f \in \mathfrak{v}$ when both $\mathfrak{n}'$ and $\mathfrak{v}$ have Lorentz
signature and $\Phi \ne 0$. -/
theorem lemma_ci [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hL' : IsLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hLv : IsLorentzMetric
      (B.restrict (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    {d : ℕ} {e₁ em : N} {eMid : Fin d → N}
    (he₁ : e₁ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hem : em ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (heMid : ∀ i, eMid i ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (h11 : B e₁ e₁ = 0) (hmm : B em em = 0) (h1m : B e₁ em = 1)
    (horth : ∀ i, B e₁ (eMid i) = 0 ∧ B em (eMid i) = 0)
    (hon : ∀ i j, B (eMid i) (eMid j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ ({e₁, em} ∪ Set.range eMid) =
      (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hTem : ∀ T : N, ⁅T, em⁆ = 0)
    (hTe₁ : ∀ T : N, ⁅T, e₁⁆ ∈ Submodule.span ℝ (Set.range eMid))
    (hTMid : ∀ (T : N) (i : Fin d), ⁅T, eMid i⁆ = (-B ⁅T, e₁⁆ (eMid i)) • em)
    (hΦ : ∃ T : N, ⁅T, e₁⁆ ≠ 0) :
    let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
    let v : Submodule ℝ N := B.orthogonal n'
    let c : Submodule ℝ N := transporter n' ⊥
    let q : Submodule ℝ N := LinearMap.ker (bracketBilinForm B em)
    (n' ≤ q ∧ q ≤ c ∧ IsAdInvariant h c ∧ IsAdInvariant h q ∧
      ∀ x ∈ c, ∀ y ∈ c, ∀ T : N, ⁅T, ⁅x, y⁆⁆ = 0) ∧
    (Module.finrank ℝ N - Module.finrank ℝ q = 2 ∧
      (Module.finrank ℝ N - Module.finrank ℝ c = 1 ∨
        (Module.finrank ℝ N - Module.finrank ℝ c = 2 ∧ c = q))) ∧
    (∀ e : N, e ∈ c ⊓ B.orthogonal c → e ≠ 0 →
      e ∈ v ∧ B e e = 0 ∧ IsAdInvariant h (ℝ ∙ e) ∧
        ∀ x ∈ B.orthogonal (ℝ ∙ e), ⁅e, x⁆ = 0) ∧
    (∀ e : N, e ∈ c ⊓ B.orthogonal c → e ≠ 0 →
      ∀ f ∈ v, B f f = 0 → B f e = 1 → ∀ A ∈ h, A ⁅f, e⁆ = 0) ∧
    (∀ e : N, e ∈ c ⊓ B.orthogonal c → e ≠ 0 →
      ∀ f ∈ v, B f f = 0 → B f e = 1 →
        (⁅f, e⁆ ∈ n' ∧ ∀ T : N, ⁅T, ⁅f, e⁆⁆ = 0) ∧ e ∈ q) := by
  intro n' v c q
  let W : WittData B :=
    ⟨d, e₁, em, eMid, he₁, hem, heMid, h11, hmm, h1m, horth, hon, hspan, hTem, hTe₁, hTMid⟩
  have hnd' := (isLorentzMetric_iff.mp hL').2.1
  obtain ⟨hn'q, hqc, hc_inv, hq_inv, hcc_cent, hq_codim, hc_codim⟩ :=
    lorentz_derived_cq_props hSymm hnd' hh hGO W hΦ
  have hn'c : n' ≤ c := hn'q.trans hqc
  have hcompl_n' : IsCompl n' v := B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hnd'
  have part_c : ∀ e : N, e ∈ c ⊓ B.orthogonal c → e ≠ 0 →
      e ∈ v ∧ B e e = 0 ∧ IsAdInvariant h (ℝ ∙ e) ∧
        ∀ x ∈ B.orthogonal (ℝ ∙ e), ⁅e, x⁆ = 0 := by
    intro e ⟨hec, heO⟩ he0
    have hev : e ∈ v := B.mem_orthogonal_iff.mpr fun z hz ↦
      (B.mem_orthogonal_iff.mp heO) z (hn'c hz)
    have hee : B e e = 0 := (B.mem_orthogonal_iff.mp heO) e hec
    have hrad_le_v : c ⊓ B.orthogonal c ≤ v := fun z hz ↦
      B.mem_orthogonal_iff.mpr fun w hw ↦ (B.mem_orthogonal_iff.mp hz.2) w (hn'c hw)
    have hrad_iso : ∀ x ∈ c ⊓ B.orthogonal c, ∀ y ∈ c ⊓ B.orthogonal c, B x y = 0 :=
      fun x hx y hy ↦ (B.mem_orthogonal_iff.mp hy.2) x hx.1
    have hrad_dim := finrank_le_one_of_isotropic_lorentz hLv hrad_le_v hrad_iso
    have hrad_eq : c ⊓ B.orthogonal c = ℝ ∙ e :=
      (Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem e (c ⊓ B.orthogonal c)).mpr ⟨hec, heO⟩)
        (by rw [finrank_span_singleton he0]; exact hrad_dim)).symm
    have he_inv : IsAdInvariant h (ℝ ∙ e) := by
      rw [← hrad_eq]; exact isAdInvariant_inf hc_inv (isAdInvariant_orthogonal hh hc_inv)
    have he_orth_comm : ∀ x ∈ B.orthogonal (ℝ ∙ e), ⁅e, x⁆ = 0 := by
      intro x hx
      have hxmem : x ∈ n' ⊔ v := by rw [hcompl_n'.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hxmem with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      have hx₁_zero : ⁅e, x₁⁆ = 0 := (Submodule.mem_bot ℝ).mp ((mem_transporter_iff.mp hec) x₁ hx₁)
      have hx₂_orth : x₂ ∈ B.orthogonal (ℝ ∙ e) := by
        rw [B.mem_orthogonal_iff] at hx ⊢
        intro z hz; rcases Submodule.mem_span_singleton.mp hz with ⟨a, rfl⟩
        have h0 := hx (a • e) (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e))
        have hx₁e : B (a • e) x₁ = 0 := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hSymm.eq,
            (B.mem_orthogonal_iff.mp hev) x₁ hx₁, mul_zero]
        rw [map_add, hx₁e, zero_add] at h0; exact h0
      have hx₂_zero : ⁅e, x₂⁆ = 0 :=
        eq_zero_of_mem_derived_ortho hnd' (lie_mem_derivedSeries_one e x₂) fun X hX ↦ by
          let X₀ : N := e₁ + em
          have hX₀_mem : X₀ ∈ n' := n'.add_mem he₁ hem
          have hX₀ : B X₀ X₀ ≠ 0 := by
            have hm1 : B em e₁ = 1 := by rw [hSymm.eq]; exact h1m
            simp [X₀, map_add, h11, hmm, h1m, hm1]
          refine quad_zero_of_eq_zero_of_ne_zero (a := 0) (b := B ⁅e, x₂⁆ X₀)
            (p := B X₀ X₀) (q := 2 * B X X₀) (r := B X X) (Or.inl hX₀) fun t ht ↦ ?_
          have hXt : X + t • X₀ ∈ n' := n'.add_mem hX (n'.smul_mem t hX₀_mem)
          have hnn : B (X + t • X₀ + e) (X + t • X₀ + e) ≠ 0 := by
            have hXe : B (X + t • X₀) e = 0 := (B.mem_orthogonal_iff.mp hev) _ hXt
            rw [bilin_add_self_of_ortho hSymm hXe, hee, add_zero, bilin_add_smul_self hSymm X X₀ t]
            exact ht
          obtain ⟨A, hA, hAYY, _⟩ := geodesicOrbit_nondeg_split hSymm hnd' hh hGO hXt hev hnn
          have h0 := hAYY x₂ hx₂
          have hAe : A e ∈ ℝ ∙ e :=
            (isAdInvariant_iff.mp he_inv) A hA e (Submodule.mem_span_singleton_self e)
          rw [(B.mem_orthogonal_iff.mp hx₂_orth) (A e) hAe, map_add, map_smul, smul_eq_mul] at h0
          linarith
      rw [lie_add, hx₁_zero, hx₂_zero, add_zero]
    exact ⟨hev, hee, he_inv, he_orth_comm⟩
  have part_d : ∀ e : N, e ∈ c ⊓ B.orthogonal c → e ≠ 0 →
      ∀ f ∈ v, B f f = 0 → B f e = 1 → ∀ A ∈ h, A ⁅f, e⁆ = 0 := by
    intro e he he0 f _ _ hfe A hA
    obtain ⟨_, _, he_inv, he_orth_comm⟩ := part_c e he he0
    rcases Submodule.mem_span_singleton.mp
      ((isAdInvariant_iff.mp he_inv) A hA e (Submodule.mem_span_singleton_self e)) with ⟨a, ha⟩
    have hsk := (LieDerivation.isBilinSkew_iff.mp
      (LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA))) f e
    rw [← ha, map_smul, smul_eq_mul, hfe, mul_one] at hsk
    have hmem : A f + a • f ∈ B.orthogonal (ℝ ∙ e) := by
      rw [B.mem_orthogonal_iff]; intro z hz
      rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul, smul_eq_mul,
        hSymm.eq e (A f), hSymm.eq e f, hfe]
      linear_combination r * hsk
    have hcomm : ⁅A f + a • f, e⁆ = 0 := by rw [← lie_skew, he_orth_comm _ hmem, neg_zero]
    rw [add_lie, smul_lie] at hcomm
    rw [LieDerivation.apply_lie_eq_add, ← ha, lie_smul, eq_neg_of_add_eq_zero_left hcomm,
      add_neg_cancel]
  have part_e : ∀ e : N, e ∈ c ⊓ B.orthogonal c → e ≠ 0 →
      ∀ f ∈ v, B f f = 0 → B f e = 1 →
        (⁅f, e⁆ ∈ n' ∧ ∀ T : N, ⁅T, ⁅f, e⁆⁆ = 0) ∧ e ∈ q := by
    intro e he he0 f hfv hff hfe
    obtain ⟨hev, hee, _, he_orth_comm⟩ := part_c e he he0
    have hfe_mem : ⁅f, e⁆ ∈ n' := lie_mem_derivedSeries_one f e
    have hef : B e f = 1 := by rw [hSymm.eq]; exact hfe
    have hY₀_nn : B (e + f) (e + f) ≠ 0 := by
      have : B (e + f) (e + f) = 2 := by
        simp only [map_add, LinearMap.add_apply, hee, hff, hfe, hef]; norm_num
      rw [this]; norm_num
    have hfe_cent := center_of_ad_h_zero hSymm hnd' hh hGO (derivedSeries_abelian_of_witt hSymm W)
      hfe_mem (v.add_mem hev hfv) hY₀_nn (part_d e he he0 f hfv hff hfe)
    have hB_fe_em : B ⁅f, e⁆ em = 0 := bilin_em_eq_zero_of_center hSymm W hΦ hfe_mem hfe_cent
    have heq : e ∈ q := by
      rw [LinearMap.mem_ker]; ext T; change B ⁅e, T⁆ em = 0
      have hmem : T - B T e • f ∈ B.orthogonal (ℝ ∙ e) := by
        rw [B.mem_orthogonal_iff]; intro z hz
        rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul, smul_eq_mul,
          hSymm.eq e T, hef, mul_one, sub_self, mul_zero]
      have h0 : ⁅e, T - B T e • f⁆ = 0 := he_orth_comm _ hmem
      rw [lie_sub, lie_smul, sub_eq_zero] at h0
      have hef_eq : ⁅e, f⁆ = -⁅f, e⁆ := (lie_skew e f).symm
      rw [h0, hef_eq, smul_neg, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
        smul_eq_mul, hB_fe_em, mul_zero, neg_zero]
    exact ⟨⟨hfe_mem, hfe_cent⟩, heq⟩
  exact ⟨⟨hn'q, hqc, hc_inv, hq_inv, hcc_cent⟩, ⟨hq_codim, hc_codim⟩, part_c, part_d, part_e⟩

/-- **Proposition 1 (`p:dernondeg2`)**: if both $\mathfrak{n}' = [\mathfrak{n}, \mathfrak{n}]$ and
$\mathfrak{v} = (\mathfrak{n}')^\perp$ have Lorentz signature on a geodesic orbit nilmanifold
$(\mathfrak{n}, B, \mathfrak{h})$, then $\mathfrak{n}$ is abelian or $2$-step nilpotent. -/
theorem proposition_dernondeg2 [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    (hL' : IsLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hLv : IsLorentzMetric
      (B.restrict (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2 := by
  have hnd' := (isLorentzMetric_iff.mp hL').2.1
  obtain ⟨hSymmv, hndv, _⟩ := isLorentzMetric_iff.mp hLv
  by_cases hdim : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤ 1
  · exact atMostTwoStep_of_lorentz_derived_finrank_le_one hSymm hL' hdim hh hGO
  · obtain ⟨W⟩ := exists_wittData hSymm hL' (by omega) hh hGO
    let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
    let v : Submodule ℝ N := B.orthogonal n'
    by_cases hΦ : ∃ T : N, ⁅T, W.e₁⁆ ≠ 0
    · exfalso
      let c : Submodule ℝ N := transporter n' ⊥
      let ω₁ := bracketBilinForm B W.em
      let q : Submodule ℝ N := LinearMap.ker ω₁
      obtain ⟨⟨hn'q, hqc, _, hq_inv, _⟩, ⟨hq_codim, _⟩, part_c, _, part_e⟩ :=
        lemma_ci hSymm hL' hLv hh hGO W.he₁ W.hem W.heMid W.h11 W.hmm W.h1m W.horth W.hon
          W.hspan W.hTem W.hTe₁ W.hTMid hΦ
      have hc_deg : ¬ (B.restrict c).Nondegenerate := fun hc_nd ↦
        not_nondegenerate_centralizer_of_phi_ne_zero hSymm hnd hnd' hh hGO W hΦ hc_nd
      have hrad_ne : c ⊓ B.orthogonal c ≠ ⊥ := fun hbot ↦ hc_deg <|
        (B.restrict_nondegenerate_iff_disjoint_orthogonal hSymm.isRefl).mpr (disjoint_iff.mpr hbot)
      obtain ⟨e, he_rad, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad_ne
      obtain ⟨hev, hee, _, _⟩ := part_c e he_rad he0
      obtain ⟨⟨f, hfv⟩, hff, hef⟩ := exists_hyperbolic_complement hSymmv hndv
        (e := (⟨e, hev⟩ : v)) (fun h0 ↦ he0 (congrArg Subtype.val h0)) hee
      change B f f = 0 at hff
      change B e f = 1 at hef
      have hfe : B f e = 1 := by rw [hSymm.eq]; exact hef
      obtain ⟨⟨hfe_mem, hfe_cent⟩, heq⟩ := part_e e he_rad he0 f hfv hff hfe
      -- Construct q⊥ = span {e, Y₀} ≤ v with B Y₀ Y₀ ≠ 0
      let qO : Submodule ℝ N := B.orthogonal q
      have hqO_le_v : qO ≤ v := fun z hz ↦
        B.mem_orthogonal_iff.mpr fun w hw ↦ (B.mem_orthogonal_iff.mp hz) w (hn'q hw)
      have he_qO : e ∈ qO := B.mem_orthogonal_iff.mpr fun w hw ↦
        (B.mem_orthogonal_iff.mp he_rad.2) w (hqc hw)
      have hqO_dim : Module.finrank ℝ qO = 2 := by
        rw [B.finrank_orthogonal hnd q]; exact hq_codim
      have hlt_qO : (ℝ ∙ e) < qO :=
        lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr he_qO) fun heq_span ↦ by
          have h1 : Module.finrank ℝ (ℝ ∙ e) = 1 := finrank_span_singleton he0
          rw [heq_span, hqO_dim] at h1; omega
      obtain ⟨Y₀, hY₀_qO, hY₀_ne_e⟩ : ∃ Y₀ ∈ qO, Y₀ ∉ (ℝ ∙ e) := by
        by_contra hall; push Not at hall; exact hlt_qO.ne (le_antisymm hlt_qO.le hall)
      have hY₀_v : Y₀ ∈ v := hqO_le_v hY₀_qO
      have heY₀ : B e Y₀ = 0 := (B.mem_orthogonal_iff.mp hY₀_qO) e heq
      have hY₀e : B Y₀ e = 0 := by rw [hSymm.eq]; exact heY₀
      have hqO_eq : qO = Submodule.span ℝ ({e, Y₀} : Set N) := by
        have hle : Submodule.span ℝ ({e, Y₀} : Set N) ≤ qO := by
          rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
        have hsp : Submodule.span ℝ ({e, Y₀} : Set N) = (ℝ ∙ Y₀) ⊔ (ℝ ∙ e) := by
          rw [Set.pair_comm, ← Submodule.span_union, Set.singleton_union]
        have hlt := finrank_lt_finrank_sup_span hY₀_ne_e
        rw [finrank_span_singleton he0, ← hsp] at hlt
        exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
      have hY₀_nn : B Y₀ Y₀ ≠ 0 := fun h0 ↦ by
        have hiso : ∀ x ∈ qO, ∀ y ∈ qO, B x y = 0 := by
          intro x hx y hy
          rcases Submodule.mem_span_pair.mp (hqO_eq ▸ hx) with ⟨ax, bx, rfl⟩
          rcases Submodule.mem_span_pair.mp (hqO_eq ▸ hy) with ⟨ay, by_, rfl⟩
          simp [hee, heY₀, hY₀e, h0]
        have := finrank_le_one_of_isotropic_lorentz hLv hqO_le_v hiso
        omega
      have hY₀_not_q : Y₀ ∉ q := fun hmem ↦ hY₀_nn ((B.mem_orthogonal_iff.mp hY₀_qO) Y₀ hmem)
      -- Decompose N = ℝ f ⊕ ℝ Y₀ ⊕ q and show κ₁ = ω₁(f, Y₀) ≠ 0
      have hN_decomp : (ℝ ∙ f) ⊔ ((ℝ ∙ Y₀) ⊔ q) = ⊤ := by
        have heO_dim : Module.finrank ℝ (B.orthogonal (ℝ ∙ e)) + 1 = Module.finrank ℝ N := by
          have := B.finrank_orthogonal hnd (ℝ ∙ e)
          rw [finrank_span_singleton he0] at this
          have hpos : 1 ≤ Module.finrank ℝ N := by
            have hle := Submodule.finrank_le (ℝ ∙ e); rwa [finrank_span_singleton he0] at hle
          omega
        have hYq_le : (ℝ ∙ Y₀) ⊔ q ≤ B.orthogonal (ℝ ∙ e) := by
          refine sup_le ?_ ?_
          · rw [Submodule.span_singleton_le_iff_mem, B.mem_orthogonal_iff]
            intro z hz; rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩; simp [heY₀]
          · intro x hx; rw [B.mem_orthogonal_iff]
            intro z hz; rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hSymm.eq e x,
              (B.mem_orthogonal_iff.mp he_qO) x hx, mul_zero]
        have hYq_eq : (ℝ ∙ Y₀) ⊔ q = B.orthogonal (ℝ ∙ e) := by
          refine Submodule.eq_of_le_of_finrank_le hYq_le ?_
          have hlt := finrank_lt_finrank_sup_span hY₀_not_q
          change Module.finrank ℝ N - Module.finrank ℝ q = 2 at hq_codim
          omega
        rw [hYq_eq]
        apply Submodule.eq_top_of_finrank_eq
        have hf_not : f ∉ B.orthogonal (ℝ ∙ e) := fun hfO ↦ by
          have h0 := (B.mem_orthogonal_iff.mp hfO) e (Submodule.mem_span_singleton_self e)
          linarith
        have hlt := finrank_lt_finrank_sup_span hf_not
        have hle := Submodule.finrank_le ((ℝ ∙ f) ⊔ B.orthogonal (ℝ ∙ e) : Submodule ℝ N)
        omega
      let κ₁ : ℝ := ω₁ f Y₀
      have hκ₁ : κ₁ ≠ 0 := fun h0 ↦
        bracketBilinForm_ne_zero W
          (isAlt_eq_zero_of_span_pair_sup_ker (bracketBilinForm_isAlt B W.em) h0 hN_decomp)
      -- [Y₀, q ∩ v] = 0 and A Y₀ ∈ ℝ ∙ e for all A ∈ h
      have hqO_inv : IsAdInvariant h qO := isAdInvariant_orthogonal hh hq_inv
      have hY₀_qv : ∀ Y' ∈ q ⊓ v, ⁅Y₀, Y'⁆ = 0 := fun Y' ⟨hY'q, hY'v⟩ ↦
        bracket_eq_zero_of_AY_ortho hSymm hnd' hh hGO hY₀_v hY'v hY₀_nn fun A hA ↦ by
          rw [hSymm.eq]
          exact (B.mem_orthogonal_iff.mp ((isAdInvariant_iff.mp hqO_inv) A hA Y₀ hY₀_qO)) Y' hY'q
      have hAY₀ : ∀ A ∈ h, ∃ μ : ℝ, A Y₀ = μ • e := by
        intro A hA
        rcases Submodule.mem_span_pair.mp
          (hqO_eq ▸ (isAdInvariant_iff.mp hqO_inv) A hA Y₀ hY₀_qO) with ⟨μ, ν, hμν⟩
        have hsk := skew_self_zero hSymm hh hA Y₀
        rw [← hμν, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, heY₀, mul_zero, zero_add] at hsk
        have hν : ν = 0 := (mul_eq_zero.mp hsk).resolve_right hY₀_nn
        exact ⟨μ, by rw [← hμν, hν, zero_smul, add_zero]⟩
      -- Apply eq:AYX1 to X = [f, Y₀] and Y = f + λ e with B(X + Y, X + Y) = 1 ≠ 0
      let X : N := ⁅f, Y₀⁆
      have hX_mem : X ∈ n' := lie_mem_derivedSeries_one f Y₀
      let lam : ℝ := (1 - B X X) / 2
      let Y : N := f + lam • e
      have hY_v : Y ∈ v := v.add_mem hfv (v.smul_mem lam hev)
      have hnn : B (X + Y) (X + Y) ≠ 0 := by
        have hXY : B X Y = 0 := (B.mem_orthogonal_iff.mp hY_v) X hX_mem
        rw [bilin_add_self_of_ortho hSymm hXY, bilin_add_smul_self hSymm f e lam, hff, hee, hfe]
        have : B X X + (0 * lam ^ 2 + 2 * 1 * lam + 0) = 1 := by simp only [lam]; ring
        rw [this]; norm_num
      obtain ⟨A, hA, _, hAX⟩ := geodesicOrbit_nondeg_split hSymm hnd' hh hGO hX_mem hY_v hnn
      have heX : ⁅e, X⁆ = 0 := (Submodule.mem_bot ℝ).mp ((mem_transporter_iff.mp he_rad.1) X hX_mem)
      have hAf_v : A f ∈ v :=
        (isAdInvariant_iff.mp (isAdInvariant_orthogonal hh (isAdInvariant_derivedSeries_one h)))
          A hA f hfv
      have hAf_mem : A f ∈ (ℝ ∙ f) ⊔ ((ℝ ∙ Y₀) ⊔ q) := by rw [hN_decomp]; trivial
      rcases Submodule.mem_sup.mp hAf_mem with ⟨af, haf, rem, hrem, hAf_eq⟩
      rcases Submodule.mem_span_singleton.mp haf with ⟨a, rfl⟩
      rcases Submodule.mem_sup.mp hrem with ⟨bY, hbY, Y', hY'q, rfl⟩
      rcases Submodule.mem_span_singleton.mp hbY with ⟨b, rfl⟩
      have hY'v : Y' ∈ v := by
        have : Y' = A f - a • f - b • Y₀ := by rw [← hAf_eq]; abel
        rw [this]; exact v.sub_mem (v.sub_mem hAf_v (v.smul_mem a hfv)) (v.smul_mem b hY₀_v)
      have hAfY₀ : ⁅A f, Y₀⁆ = a • X := by
        rw [← hAf_eq, add_lie, add_lie, smul_lie, smul_lie, lie_self, smul_zero,
          ← lie_skew Y' Y₀, hY₀_qv Y' ⟨hY'q, hY'v⟩, neg_zero, add_zero, add_zero]
      obtain ⟨μ, hμ⟩ := hAY₀ A hA
      have hmain : a • X + μ • ⁅f, e⁆ + ⁅f, X⁆ = 0 := by
        have hder : A X = ⁅f, A Y₀⁆ + ⁅A f, Y₀⁆ := LieDerivation.apply_lie_eq_add A f Y₀
        rw [hder, hμ, lie_smul, hAfY₀, show ⁅Y, X⁆ = ⁅f, X⁆ by
          simp only [Y, add_lie, smul_lie, heX, smul_zero, add_zero]] at hAX
        rw [← hAX]; abel
      -- Pair hmain with em to deduce a = 0, then with u = [f, e₁] to get κ₁ * B u u = 0
      have hB_fe_em : B ⁅f, e⁆ W.em = 0 := bilin_em_eq_zero_of_center hSymm W hΦ hfe_mem hfe_cent
      have hB_fX_em : B ⁅f, X⁆ W.em = 0 := by
        have hsk := geodesicOrbit_derived_skew hSymm hnd' hh hGO f hX_mem W.hem
        rw [W.hTem f, map_zero, add_zero] at hsk; exact hsk
      have ha0 : a = 0 := by
        have h0 : B (a • X + μ • ⁅f, e⁆ + ⁅f, X⁆) W.em = 0 := by
          rw [hmain, map_zero, LinearMap.zero_apply]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hB_fe_em, hB_fX_em, mul_zero, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right hκ₁
      let u : N := ⁅f, W.e₁⁆
      have hu_mem : u ∈ Submodule.span ℝ (Set.range W.eMid) := W.hTe₁ f
      have hf_not_c : f ∉ c := fun hfc ↦ by
        have h0 := (B.mem_orthogonal_iff.mp he_rad.2) f hfc; linarith
      have hu0 : u ≠ 0 := fun h0 ↦ hf_not_c <| by
        dsimp only [c]; rw [← ker_phi_eq_centralizer hSymm W]; exact h0
      have hBuu : B u u ≠ 0 := mid_self_ne_zero W hu_mem hu0
      have hB_fe_u : B ⁅f, e⁆ u = 0 := by
        have hsk := geodesicOrbit_derived_skew hSymm hnd' hh hGO f hfe_mem W.he₁
        rw [hfe_cent f, map_zero, LinearMap.zero_apply, zero_add] at hsk; exact hsk
      have hB_fX_u : B ⁅f, X⁆ u = κ₁ * B u u := by
        rw [witt_lie_apply hSymm W f hX_mem]
        have hem_u : B W.em u = 0 := bilin_em_eq_zero_of_mid W hu_mem
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hem_u, mul_zero, add_zero]
        rfl
      have hpair : B (a • X + μ • ⁅f, e⁆ + ⁅f, X⁆) u = 0 := by
        rw [hmain, map_zero, LinearMap.zero_apply]
      rw [ha0, zero_smul, zero_add, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hB_fe_u, mul_zero, zero_add, hB_fX_u] at hpair
      exact mul_ne_zero hκ₁ hBuu hpair
    · push Not at hΦ
      exact atMostTwoStep_of_phi_eq_zero hSymm W hΦ

end LemmaCiAndProp1

end Papers.arxiv_2307_07937
