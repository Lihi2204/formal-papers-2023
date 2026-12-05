module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_07404.AffineDynamics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Base Change, Reduction Modulo $p$, and Translation Conjugacy

Functorial base change of points and endomorphisms on $\mathbb{A}^N_R$, specializations to
$\mathbb{F}_p$ and $\mathbb{Z}_p$, and translation conjugacy moving a rational or integral
point to the zero section (`arXiv:2310.07404v1`, Sections 2–3).

## Main declarations

* `Papers.arxiv_2310_07404.baseChangePoint`, `Papers.arxiv_2310_07404.baseChangeEndo`,
  `Papers.arxiv_2310_07404.reduceModPPoint`, `Papers.arxiv_2310_07404.reduceModPEndo`,
  `Papers.arxiv_2310_07404.primitivePeriod_reduceModP_dvd`,
  `Papers.arxiv_2310_07404.padicIntPoint`, `Papers.arxiv_2310_07404.padicIntEndo`,
  `Papers.arxiv_2310_07404.isPeriodicPoint_padicInt_iff`,
  `Papers.arxiv_2310_07404.primitivePeriod_padicInt_eq`: base change and period behavior under
  reduction modulo $p$ and embedding into $\mathbb{Z}_p$.
* `Papers.arxiv_2310_07404.conjByPoint`, `Papers.arxiv_2310_07404.conjByIntPoint`,
  `Papers.arxiv_2310_07404.primitivePeriod_zeroSection_conjByPoint`,
  `Papers.arxiv_2310_07404.primitivePeriod_zeroSection_conjByIntPoint`: translation conjugacy
  moving $P$ to `zeroSection` while preserving primitive period and commuting with base change.

## Source correspondence

`main.tex` (`arXiv:2310.07404v1`):
* Section 2 (`Reduction Modulo Prime`, , lines 223–231): `baseChangePoint`,
  `baseChangeEndo`, `reduceModPPoint`, `reduceModPEndo`, `primitivePeriod_reduceModP_dvd`,
  `conjByPoint`, `conjByIntPoint`, `primitivePeriod_zeroSection_conjByPoint`,
  `primitivePeriod_zeroSection_conjByIntPoint`.
* Section 3 (`A Tighter Upper Bound`, , lines 302–303): `padicIntPoint`,
  `padicIntEndo`, `isPeriodicPoint_padicInt_iff`, `primitivePeriod_padicInt_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AffineSpace
open PaperLib.AlgebraicGeometry.AffineSpace

namespace Papers.arxiv_2310_07404

open scoped Papers.arxiv_2310_07404

/-! ### 1. Base Change, Reduction Modulo $p$, and $p$-adic Specialization -/

section BaseChange

/-- Functorial base change of a `Spec (.of R)`-point along `φ : R →+* S`, via
`Spec.map (CommRingCat.ofHom φ)` and `homOfVector`. -/
noncomputable def baseChangePoint (N : ℕ) {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) :
    { Q : Spec (.of S) ⟶ 𝔸(Fin N; Spec (.of S)) // Q.IsOver (Spec (.of S)) } :=
  ⟨homOfVector (𝟙 (Spec (.of S)))
      (fun i ↦ (Spec.map (CommRingCat.ofHom φ)).appTop (P.1.appTop (coord (Spec (.of R)) i))),
    ⟨homOfVector_over _ _⟩⟩

/-- Functorial base change of a `Spec (.of R)`-endomorphism along `φ : R →+* S`, via
`AffineSpace.map (Fin N) (Spec.map (CommRingCat.ofHom φ))` and `homOfVector`. -/
noncomputable def baseChangeEndo (N : ℕ) {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    { g : 𝔸(Fin N; Spec (.of S)) ⟶ 𝔸(Fin N; Spec (.of S)) // g.IsOver (Spec (.of S)) } :=
  ⟨homOfVector (𝔸(Fin N; Spec (.of S)) ↘ Spec (.of S))
      (fun i ↦ (map (Fin N) (Spec.map (CommRingCat.ofHom φ))).appTop
        (f.1.appTop (coord (Spec (.of R)) i))),
    inferInstance⟩

section BaseChangeProps
variable {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- Pullback square compatibility of `baseChangePoint`. -/
@[reassoc] lemma baseChangePoint_comp_map (φ : R →+* S)
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) :
    (baseChangePoint N φ P).1 ≫ map (Fin N) (Spec.map (CommRingCat.ofHom φ)) =
      Spec.map (CommRingCat.ofHom φ) ≫ P.1 := by
  apply hom_ext
  · rw [Category.assoc, map_over, ← Category.assoc, (baseChangePoint N φ P).2.1, Category.assoc,
      P.2.1]
    change 𝟙 (Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom φ) ≫ 𝟙 (Spec (.of R)); simp
  · intro i; rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact homOfVector_appTop_coord _ _ i

/-- `baseChangePoint` applies `φ` to each coordinate of `affPointEquiv`. -/
@[simp] lemma affPointEquiv_baseChangePoint (φ : R →+* S)
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) :
    affPointEquiv N S (baseChangePoint N φ P) = fun i ↦ φ (affPointEquiv N R P i) := by
  funext i; rw [affPointEquiv_apply]
  change (Scheme.ΓSpecIso (.of S)).hom
    ((homOfVector (𝟙 (Spec (.of S))) _).appTop (coord (Spec (.of S)) i)) =
    φ (affPointEquiv N R P i)
  rw [homOfVector_appTop_coord, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality,
    CommRingCat.comp_apply]; rfl

/-- Pullback square compatibility of `baseChangeEndo`. -/
@[reassoc] lemma baseChangeEndo_comp_map (φ : R →+* S)
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    (baseChangeEndo N φ f).1 ≫ map (Fin N) (Spec.map (CommRingCat.ofHom φ)) =
      map (Fin N) (Spec.map (CommRingCat.ofHom φ)) ≫ f.1 := by
  apply hom_ext
  · rw [Category.assoc, map_over, ← Category.assoc, (baseChangeEndo N φ f).2.1, Category.assoc,
      f.2.1, map_over]
  · intro i; rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact homOfVector_appTop_coord _ _ i

private lemma affGlobalSectionsEquiv_map_appTop (φ : R →+* S) (s : Γ(𝔸(Fin N; Spec (.of R)), ⊤)) :
    affGlobalSectionsEquiv N S ((map (Fin N) (Spec.map (CommRingCat.ofHom φ))).appTop s) =
      MvPolynomial.map φ (affGlobalSectionsEquiv N R s) := by
  have hmap : (SpecIso (Fin N) (.of S)).inv ≫ map (Fin N) (Spec.map (CommRingCat.ofHom φ)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map φ)) ≫ (SpecIso (Fin N) (.of R)).inv := by
    rw [map_SpecMap, Iso.inv_hom_id_assoc]
  change (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) S))).hom
    (((SpecIso (Fin N) (.of S)).inv ≫ map (Fin N) (Spec.map (CommRingCat.ofHom φ))).appTop s) = _
  rw [hmap, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]; rfl

/-- `baseChangeEndo` maps polynomial coordinates via `MvPolynomial.map φ`. -/
@[simp] lemma affEndoEquiv_baseChangeEndo (φ : R →+* S)
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    affEndoEquiv N S (baseChangeEndo N φ f) =
      fun i ↦ MvPolynomial.map φ (affEndoEquiv N R f i) := by
  funext i; rw [affEndoEquiv_apply]
  change affGlobalSectionsEquiv N S
    ((homOfVector (𝔸(Fin N; Spec (.of S)) ↘ Spec (.of S)) _).appTop
      (coord (Spec (.of S)) i)) = MvPolynomial.map φ (affEndoEquiv N R f i)
  rw [homOfVector_appTop_coord, affGlobalSectionsEquiv_map_appTop, affEndoEquiv_apply]

/-- Base change preserves the identity endomorphism. -/
@[simp] lemma baseChangeEndo_id (φ : R →+* S) :
    baseChangeEndo N φ ⟨𝟙 𝔸(Fin N; Spec (.of R)), inferInstance⟩ =
      ⟨𝟙 𝔸(Fin N; Spec (.of S)), inferInstance⟩ := by
  apply (affEndoEquiv N S).injective; funext i; simp

/-- Base change is functorial with respect to composition of endomorphisms. -/
@[simp] lemma baseChangeEndo_comp (φ : R →+* S)
    (f g : { h : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // h.IsOver (Spec (.of R)) })
    (hfg : (f.1 ≫ g.1).IsOver (Spec (.of R)) := ⟨by rw [Category.assoc, g.2.1, f.2.1]⟩)
    (hbc : ((baseChangeEndo N φ f).1 ≫ (baseChangeEndo N φ g).1).IsOver (Spec (.of S)) :=
      ⟨by rw [Category.assoc, (baseChangeEndo N φ g).2.1, (baseChangeEndo N φ f).2.1]⟩) :
    baseChangeEndo N φ ⟨f.1 ≫ g.1, hfg⟩ =
      ⟨(baseChangeEndo N φ f).1 ≫ (baseChangeEndo N φ g).1, hbc⟩ := by
  apply Subtype.ext
  apply (isPullback_map (n := Fin N) (Spec.map (CommRingCat.ofHom φ))).hom_ext
  · rw [baseChangeEndo_comp_map]; dsimp only
    rw [Category.assoc, baseChangeEndo_comp_map, baseChangeEndo_comp_map_assoc]
  · rw [(baseChangeEndo N φ ⟨f.1 ≫ g.1, hfg⟩).2.1, Category.assoc,
      (baseChangeEndo N φ g).2.1, (baseChangeEndo N φ f).2.1]

/-- Base change commutes with `iterateEndo`. -/
@[simp] lemma baseChangeEndo_iterateEndo (φ : R →+* S)
    (f : { h : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // h.IsOver (Spec (.of R)) })
    (k : ℕ) (hfk : (iterateEndo f.1 k).IsOver (Spec (.of R)) := isOver_iterateEndo f.2 k)
    (hbck : (iterateEndo (baseChangeEndo N φ f).1 k).IsOver (Spec (.of S)) :=
      isOver_iterateEndo (baseChangeEndo N φ f).2 k) :
    baseChangeEndo N φ ⟨iterateEndo f.1 k, hfk⟩ =
      ⟨iterateEndo (baseChangeEndo N φ f).1 k, hbck⟩ := by
  induction k with
  | zero => exact baseChangeEndo_id φ
  | succ k ih =>
    apply Subtype.ext
    have hfk' := isOver_iterateEndo f.2 k
    have hbck' := isOver_iterateEndo (baseChangeEndo N φ f).2 k
    let fk : { h : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) //
        h.IsOver (Spec (.of R)) } := ⟨iterateEndo f.1 k, hfk'⟩
    have hstep : baseChangeEndo N φ ⟨iterateEndo f.1 (k + 1), hfk⟩ =
        baseChangeEndo N φ ⟨fk.1 ≫ f.1, ⟨by rw [Category.assoc, f.2.1, fk.2.1]⟩⟩ :=
      congrArg (baseChangeEndo N φ) (Subtype.ext (iterateEndo_succ f.1 k))
    rw [hstep, baseChangeEndo_comp φ fk f]
    exact congrArg (· ≫ (baseChangeEndo N φ f).1) (congrArg Subtype.val (ih hfk' hbck'))

/-- Base change intertwines evaluation of points under endomorphisms. -/
@[simp] lemma baseChangePoint_comp_baseChangeEndo (φ : R →+* S)
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) })
    (hPf : (P.1 ≫ f.1).IsOver (Spec (.of R)) := ⟨by rw [Category.assoc, f.2.1, P.2.1]⟩)
    (hbc : ((baseChangePoint N φ P).1 ≫ (baseChangeEndo N φ f).1).IsOver (Spec (.of S)) :=
      ⟨by rw [Category.assoc, (baseChangeEndo N φ f).2.1, (baseChangePoint N φ P).2.1]⟩) :
    baseChangePoint N φ ⟨P.1 ≫ f.1, hPf⟩ =
      ⟨(baseChangePoint N φ P).1 ≫ (baseChangeEndo N φ f).1, hbc⟩ := by
  apply Subtype.ext
  apply (isPullback_map (n := Fin N) (Spec.map (CommRingCat.ofHom φ))).hom_ext
  · rw [baseChangePoint_comp_map]; dsimp only
    rw [Category.assoc, baseChangeEndo_comp_map, baseChangePoint_comp_map_assoc]
  · rw [(baseChangePoint N φ ⟨P.1 ≫ f.1, hPf⟩).2.1, Category.assoc,
      (baseChangeEndo N φ f).2.1, (baseChangePoint N φ P).2.1]

/-- Base change preserves the zero section. -/
@[simp] lemma baseChangePoint_zeroSection (φ : R →+* S) :
    baseChangePoint N φ ⟨zeroSection (Fin N) (Spec (.of R)), inferInstance⟩ =
      ⟨zeroSection (Fin N) (Spec (.of S)), inferInstance⟩ := by
  apply (affPointEquiv N S).injective; funext i; simp

/-- Base change commutes with `endoPointOverStep`. -/
lemma baseChangePoint_endoPointOverStep (φ : R →+* S)
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) })
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) :
    baseChangePoint N φ (endoPointOverStep f P) =
      endoPointOverStep (baseChangeEndo N φ f) (baseChangePoint N φ P) :=
  baseChangePoint_comp_baseChangeEndo φ P f

end BaseChangeProps

/-- Reduction modulo `p` of an integral point `P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))`. -/
noncomputable def reduceModPPoint (p N : ℕ) (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    { Q : Spec (.of (ZMod p)) ⟶ 𝔸(Fin N; Spec (.of (ZMod p))) // Q.IsOver (Spec (.of (ZMod p))) } :=
  baseChangePoint N (Int.castRingHom (ZMod p)) ⟨P, inferInstance⟩

/-- Reduction modulo `p` of an integral endomorphism `f`. -/
noncomputable def reduceModPEndo (p N : ℕ) (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    { g : 𝔸(Fin N; Spec (.of (ZMod p))) ⟶ 𝔸(Fin N; Spec (.of (ZMod p))) //
      g.IsOver (Spec (.of (ZMod p))) } :=
  baseChangeEndo N (Int.castRingHom (ZMod p)) ⟨f, inferInstance⟩

section ReduceModP
variable {p N : ℕ}

/-- Coordinates of `reduceModPPoint p N P` are the modulo-`p` residues of `intPointEquiv N P`. -/
@[simp] lemma affPointEquiv_reduceModPPoint (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    affPointEquiv N (ZMod p) (reduceModPPoint p N P) = fun i ↦ (intPointEquiv N P i : ZMod p) :=
  affPointEquiv_baseChangePoint (Int.castRingHom (ZMod p)) ⟨P, inferInstance⟩

/-- Polynomial coordinates of `reduceModPEndo p N f` are the modulo-`p` reductions of
`intEndoEquiv N f`. -/
@[simp] lemma affEndoEquiv_reduceModPEndo (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    affEndoEquiv N (ZMod p) (reduceModPEndo p N f) =
      fun i ↦ MvPolynomial.map (Int.castRingHom (ZMod p)) (intEndoEquiv N f i) :=
  affEndoEquiv_baseChangeEndo (Int.castRingHom (ZMod p)) ⟨f, inferInstance⟩

/-- Reduction modulo `p` commutes with point evaluation under `f`. -/
@[simp] lemma reduceModPPoint_comp (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hbc : ((reduceModPPoint p N P).1 ≫ (reduceModPEndo p N f).1).IsOver (Spec (.of (ZMod p))) :=
      ⟨by rw [Category.assoc, (reduceModPEndo p N f).2.1, (reduceModPPoint p N P).2.1]⟩) :
    reduceModPPoint p N (P ≫ f) = ⟨(reduceModPPoint p N P).1 ≫ (reduceModPEndo p N f).1, hbc⟩ :=
  baseChangePoint_comp_baseChangeEndo (Int.castRingHom (ZMod p))
    ⟨P, inferInstance⟩ ⟨f, inferInstance⟩

/-- Reduction modulo `p` commutes with `iterateEndo`. -/
@[simp] lemma reduceModPEndo_iterateEndo (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (k : ℕ) (hbc : (iterateEndo (reduceModPEndo p N f).1 k).IsOver (Spec (.of (ZMod p))) :=
      isOver_iterateEndo (reduceModPEndo p N f).2 k) :
    reduceModPEndo p N (iterateEndo f k) = ⟨iterateEndo (reduceModPEndo p N f).1 k, hbc⟩ :=
  baseChangeEndo_iterateEndo (Int.castRingHom (ZMod p)) ⟨f, inferInstance⟩ k

/-- Reduction modulo `p` maps `zeroSection` to `zeroSection`. -/
@[simp] lemma reduceModPPoint_zeroSection :
    reduceModPPoint p N (zeroSection (Fin N) (Spec (.of ℤ))) =
      ⟨zeroSection (Fin N) (Spec (.of (ZMod p))), inferInstance⟩ :=
  baseChangePoint_zeroSection (Int.castRingHom (ZMod p))

/-- Reduction modulo `p` sends `f`-periodic points to periodic points of `reduceModPEndo p N f`. -/
lemma isPeriodicPoint_reduceModP {f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))}
    {P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))} (hP : IsPeriodicPoint (endoPointStep f) P) :
    IsPeriodicPoint (endoPointOverStep (reduceModPEndo p N f)) (reduceModPPoint p N P) :=
  isPeriodicPoint_map (fun Q ↦ reduceModPPoint_comp Q f) hP

/-- The primitive period of `reduceModPPoint p N P` divides the primitive period of `P`. -/
theorem primitivePeriod_reduceModP_dvd {f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))}
    {P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))} (hP : IsPeriodicPoint (endoPointStep f) P) :
    primitivePeriod (endoPointOverStep (reduceModPEndo p N f)) (reduceModPPoint p N P) ∣
      primitivePeriod (endoPointStep f) P :=
  primitivePeriod_map_dvd (fun Q ↦ reduceModPPoint_comp Q f) hP

end ReduceModP

/-- Base change of an integral point `P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))` to `ℤ_[p]`. -/
noncomputable def padicIntPoint (p N : ℕ) [Fact p.Prime]
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    { Q : Spec (.of ℤ_[p]) ⟶ 𝔸(Fin N; Spec (.of ℤ_[p])) // Q.IsOver (Spec (.of ℤ_[p])) } :=
  baseChangePoint N (Int.castRingHom ℤ_[p]) ⟨P, inferInstance⟩

/-- Base change of an integral endomorphism `f` to `ℤ_[p]`. -/
noncomputable def padicIntEndo (p N : ℕ) [Fact p.Prime]
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    { g : 𝔸(Fin N; Spec (.of ℤ_[p])) ⟶ 𝔸(Fin N; Spec (.of ℤ_[p])) //
      g.IsOver (Spec (.of ℤ_[p])) } :=
  baseChangeEndo N (Int.castRingHom ℤ_[p]) ⟨f, inferInstance⟩

section PadicInt
variable {p N : ℕ} [Fact p.Prime]

/-- Coordinates of `padicIntPoint p N P` are the `ℤ_[p]`-images of `intPointEquiv N P`. -/
@[simp] lemma affPointEquiv_padicIntPoint (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    affPointEquiv N ℤ_[p] (padicIntPoint p N P) = fun i ↦ (intPointEquiv N P i : ℤ_[p]) :=
  affPointEquiv_baseChangePoint (Int.castRingHom ℤ_[p]) ⟨P, inferInstance⟩

/-- Polynomial coordinates of `padicIntEndo p N f` are the `ℤ_[p]`-images of `intEndoEquiv N f`. -/
@[simp] lemma affEndoEquiv_padicIntEndo (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    affEndoEquiv N ℤ_[p] (padicIntEndo p N f) =
      fun i ↦ MvPolynomial.map (Int.castRingHom ℤ_[p]) (intEndoEquiv N f i) :=
  affEndoEquiv_baseChangeEndo (Int.castRingHom ℤ_[p]) ⟨f, inferInstance⟩

/-- Base change to `ℤ_[p]` commutes with point evaluation under `f`. -/
@[simp] lemma padicIntPoint_comp (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hbc : ((padicIntPoint p N P).1 ≫ (padicIntEndo p N f).1).IsOver (Spec (.of ℤ_[p])) :=
      ⟨by rw [Category.assoc, (padicIntEndo p N f).2.1, (padicIntPoint p N P).2.1]⟩) :
    padicIntPoint p N (P ≫ f) = ⟨(padicIntPoint p N P).1 ≫ (padicIntEndo p N f).1, hbc⟩ :=
  baseChangePoint_comp_baseChangeEndo (Int.castRingHom ℤ_[p]) ⟨P, inferInstance⟩ ⟨f, inferInstance⟩

/-- Base change to `ℤ_[p]` commutes with `iterateEndo`. -/
@[simp] lemma padicIntEndo_iterateEndo (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (k : ℕ) (hbc : (iterateEndo (padicIntEndo p N f).1 k).IsOver (Spec (.of ℤ_[p])) :=
      isOver_iterateEndo (padicIntEndo p N f).2 k) :
    padicIntEndo p N (iterateEndo f k) = ⟨iterateEndo (padicIntEndo p N f).1 k, hbc⟩ :=
  baseChangeEndo_iterateEndo (Int.castRingHom ℤ_[p]) ⟨f, inferInstance⟩ k

/-- Base change to `ℤ_[p]` preserves `zeroSection`. -/
@[simp] lemma padicIntPoint_zeroSection :
    padicIntPoint p N (zeroSection (Fin N) (Spec (.of ℤ))) =
      ⟨zeroSection (Fin N) (Spec (.of ℤ_[p])), inferInstance⟩ :=
  baseChangePoint_zeroSection (Int.castRingHom ℤ_[p])

end PadicInt

/-- `padicIntPoint p N` is injective. -/
lemma padicIntPoint_injective (p N : ℕ) [Fact p.Prime] :
    Function.Injective (padicIntPoint p N) := by
  intro P Q hPQ; apply (intPointEquiv N).injective; funext i
  have h := congrFun (congrArg (affPointEquiv N ℤ_[p]) hPQ) i
  simp only [affPointEquiv_padicIntPoint] at h; exact Int.cast_injective h

/-- `P` is `f`-periodic iff `padicIntPoint p N P` is periodic under `padicIntEndo p N f`. -/
lemma isPeriodicPoint_padicInt_iff {p N : ℕ} [Fact p.Prime]
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    IsPeriodicPoint (endoPointOverStep (padicIntEndo p N f)) (padicIntPoint p N P) ↔
      IsPeriodicPoint (endoPointStep f) P :=
  isPeriodicPoint_map_iff_of_injective (padicIntPoint_injective p N)
    (fun Q ↦ padicIntPoint_comp Q f) P

/-- Base change to `ℤ_[p]` preserves the primitive period of every integral point. -/
theorem primitivePeriod_padicInt_eq {p N : ℕ} [Fact p.Prime]
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    primitivePeriod (endoPointOverStep (padicIntEndo p N f)) (padicIntPoint p N P) =
      primitivePeriod (endoPointStep f) P :=
  primitivePeriod_map_of_injective (padicIntPoint_injective p N)
    (fun Q ↦ padicIntPoint_comp Q f) P

end BaseChange

/-! ### 2. Translation Conjugacy via `AffineSpace.translate` -/

section Conjugacy

private noncomputable def translateOverEquiv (N : ℕ) (R : Type) [CommRing R]
    (v : Fin N → Γ(Spec (.of R), ⊤)) :
    { Q : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // Q.IsOver (Spec (.of R)) } ≃
      { Q : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // Q.IsOver (Spec (.of R)) } where
  toFun Q := ⟨Q.1 ≫ translate (-v), ⟨by rw [Category.assoc, translate_over, Q.2.1]⟩⟩
  invFun Q := ⟨Q.1 ≫ translate v, ⟨by rw [Category.assoc, translate_over, Q.2.1]⟩⟩
  left_inv Q := Subtype.ext <| by
    dsimp only; rw [Category.assoc, translate_cancel_neg, Category.comp_id]
  right_inv Q := Subtype.ext <| by
    dsimp only; rw [Category.assoc, translate_neg_cancel, Category.comp_id]

section ConjR
variable {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- Global coordinate sections `i ↦ P.appTop (coord i)` of an `R`-point `P`. -/
noncomputable def pointSections
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) :
    Fin N → Γ(Spec (.of R), ⊤) := fun i ↦ P.1.appTop (coord (Spec (.of R)) i)

private lemma coordSection_pointSections
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) :
    coordSection (pointSections P) = P.1 := by
  apply hom_ext; · rw [coordSection_over, P.2.1]; rfl
  · intro i; exact coordSection_appTop_coord _ i

private lemma pointSections_baseChangePoint (φ : R →+* S)
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) :
    pointSections (baseChangePoint N φ P) =
      (Spec.map (CommRingCat.ofHom φ)).appTop ∘ pointSections P := by
  funext i; exact homOfVector_appTop_coord _ _ i

private lemma baseChangeEndo_translate (φ : R →+* S) (v : Fin N → Γ(Spec (.of R), ⊤)) :
    baseChangeEndo N φ ⟨translate v, inferInstance⟩ =
      ⟨translate ((Spec.map (CommRingCat.ofHom φ)).appTop ∘ v), inferInstance⟩ := by
  apply Subtype.ext; apply hom_ext
  · rw [(baseChangeEndo N φ ⟨translate v, inferInstance⟩).2.1, translate_over]
  · intro i; rw [translate_appTop_coord]
    change (homOfVector (𝔸(Fin N; Spec (.of S)) ↘ Spec (.of S)) _).appTop
        (coord (Spec (.of S)) i) = _
    rw [homOfVector_appTop_coord, translate_appTop_coord, map_add, map_appTop_coord,
      Function.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, map_over,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- Conjugate an `R`-endomorphism `f` by the fiberwise translation moving `P` to `zeroSection`,
defined directly as `translate v ≫ f ≫ translate (-v)`. -/
noncomputable def conjByPoint
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    { g : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // g.IsOver (Spec (.of R)) } :=
  ⟨translate (pointSections P) ≫ f.1 ≫ translate (-pointSections P),
    ⟨by simp [Category.assoc, f.2.1]⟩⟩

/-- Underlying scheme morphism of `conjByPoint P f`. -/
lemma conjByPoint_coe
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    (conjByPoint P f).1 =
      translate (fun i ↦ P.1.appTop (coord (Spec (.of R)) i)) ≫ f.1 ≫
        translate (-fun i ↦ P.1.appTop (coord (Spec (.of R)) i)) := by rfl

/-- Iterating `conjByPoint P f` conjugates `iterateEndo f.1 k` by translation. -/
lemma iterateEndo_conjByPoint
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) })
    (k : ℕ) :
    iterateEndo (conjByPoint P f).1 k =
      translate (fun i ↦ P.1.appTop (coord (Spec (.of R)) i)) ≫ iterateEndo f.1 k ≫
        translate (-fun i ↦ P.1.appTop (coord (Spec (.of R)) i)) := by
  induction k with
  | zero => rw [iterateEndo_zero, iterateEndo_zero, Category.id_comp, translate_neg_cancel]
  | succ k ih =>
    rw [iterateEndo_succ, ih, conjByPoint_coe]; simp only [Category.assoc]
    rw [← Category.assoc (translate (-fun i ↦ P.1.appTop (coord (Spec (.of R)) i))),
      translate_cancel_neg, Category.id_comp]
    conv_lhs => rw [← Category.assoc (iterateEndo f.1 k), ← iterateEndo_succ]

/-- `conjByPoint P f` sends `zeroSection` to the shifted image of `P` under `f`. -/
lemma zeroSection_comp_conjByPoint
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    zeroSection (Fin N) (Spec (.of R)) ≫ (conjByPoint P f).1 =
      (P.1 ≫ f.1) ≫ translate (-fun i ↦ P.1.appTop (coord (Spec (.of R)) i)) := by
  rw [conjByPoint_coe, ← Category.assoc, zeroSection_translate]
  change coordSection (pointSections P) ≫ _ = _; rw [coordSection_pointSections, Category.assoc]

/-- Coordinate formula for `zeroSection` composed with `conjByPoint P f`. -/
@[simp] lemma affPointEquiv_zeroSection_conjByPoint
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) })
    (hz : (zeroSection (Fin N) (Spec (.of R)) ≫ (conjByPoint P f).1).IsOver (Spec (.of R)) :=
      ⟨by rw [Category.assoc, (conjByPoint P f).2.1, zeroSection_over]; rfl⟩)
    (hPf : (P.1 ≫ f.1).IsOver (Spec (.of R)) := ⟨by rw [Category.assoc, f.2.1, P.2.1]⟩) :
    affPointEquiv N R ⟨zeroSection (Fin N) (Spec (.of R)) ≫ (conjByPoint P f).1, hz⟩ =
      affPointEquiv N R ⟨P.1 ≫ f.1, hPf⟩ - affPointEquiv N R P := by
  have h : (⟨zeroSection (Fin N) (Spec (.of R)) ≫ (conjByPoint P f).1, hz⟩ :
      { Q : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // Q.IsOver (Spec (.of R)) }) =
      ⟨(P.1 ≫ f.1) ≫ translate (-pointSections P),
        ⟨by rw [Category.assoc, translate_over, hPf.1]⟩⟩ :=
    Subtype.ext (zeroSection_comp_conjByPoint P f)
  rw [h, affPointEquiv_comp_translate ⟨P.1 ≫ f.1, hPf⟩]
  funext i; rw [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, map_neg, sub_eq_add_neg]; rfl

private lemma translateOverEquiv_point
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) :
    translateOverEquiv N R (pointSections P) P =
      ⟨zeroSection (Fin N) (Spec (.of R)), inferInstance⟩ := by
  apply Subtype.ext; change P.1 ≫ translate (-pointSections P) = _
  rw [← coordSection_pointSections P, coordSection_translate_neg_self]

private lemma translateOverEquiv_semiconj
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    Function.Semiconj (translateOverEquiv N R (pointSections P))
      (endoPointOverStep f) (endoPointOverStep (conjByPoint P f)) := by
  intro Q; apply Subtype.ext
  change (Q.1 ≫ f.1) ≫ translate (-pointSections P) =
    (Q.1 ≫ translate (-pointSections P)) ≫ (conjByPoint P f).1
  rw [conjByPoint_coe]
  change (Q.1 ≫ f.1) ≫ translate (-pointSections P) =
    (Q.1 ≫ translate (-pointSections P)) ≫
      translate (pointSections P) ≫ f.1 ≫ translate (-pointSections P)
  rw [Category.assoc, Category.assoc, ← Category.assoc (translate (-pointSections P)),
    translate_cancel_neg, Category.id_comp]

/-- `zeroSection` is periodic for `conjByPoint P f` iff `P` is periodic for `f`. -/
lemma isPeriodicPoint_zeroSection_conjByPoint_iff
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    IsPeriodicPoint (endoPointOverStep (conjByPoint P f))
        ⟨zeroSection (Fin N) (Spec (.of R)), inferInstance⟩ ↔
      IsPeriodicPoint (endoPointOverStep f) P := by
  rw [← translateOverEquiv_point P]
  exact isPeriodicPoint_map_iff_of_injective (translateOverEquiv N R (pointSections P)).injective
    (translateOverEquiv_semiconj P f) P

/-- Conjugating `f` by `conjByPoint P f` preserves the primitive period of `P` at
`zeroSection`. -/
theorem primitivePeriod_zeroSection_conjByPoint
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    primitivePeriod (endoPointOverStep (conjByPoint P f))
        ⟨zeroSection (Fin N) (Spec (.of R)), inferInstance⟩ =
      primitivePeriod (endoPointStep f.1) P.1 := by
  rw [← translateOverEquiv_point P]
  have h1 := primitivePeriod_map_of_injective (translateOverEquiv N R (pointSections P)).injective
    (translateOverEquiv_semiconj P f) P
  have h2 : primitivePeriod (endoPointOverStep f) P = primitivePeriod (endoPointStep f.1) P.1 :=
    (primitivePeriod_map_of_injective
      (Subtype.val_injective : Function.Injective
        (Subtype.val :
          { Q : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // Q.IsOver (Spec (.of R)) } → _))
      (fun _ ↦ rfl) P).symm
  exact h1.trans h2

/-- `baseChangeEndo` commutes with `conjByPoint`. -/
@[simp] lemma baseChangeEndo_conjByPoint (φ : R →+* S)
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    baseChangeEndo N φ (conjByPoint P f) =
      conjByPoint (baseChangePoint N φ P) (baseChangeEndo N φ f) := by
  let t1 : { h : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // h.IsOver (Spec (.of R)) } :=
    ⟨translate (pointSections P), inferInstance⟩
  let t2 : { h : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // h.IsOver (Spec (.of R)) } :=
    ⟨translate (-pointSections P), inferInstance⟩
  let ft2 : { h : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // h.IsOver (Spec (.of R)) } :=
    ⟨f.1 ≫ t2.1, ⟨by rw [Category.assoc, t2.2.1, f.2.1]⟩⟩
  have h1 : conjByPoint P f = ⟨t1.1 ≫ ft2.1, ⟨by rw [Category.assoc, ft2.2.1, t1.2.1]⟩⟩ :=
    Subtype.ext rfl
  have hc1 := congrArg Subtype.val (baseChangeEndo_comp φ t1 ft2)
  have hc2 := congrArg Subtype.val (baseChangeEndo_comp φ f t2)
  apply Subtype.ext
  rw [h1, hc1]
  dsimp only
  rw [hc2]
  dsimp only [t1, t2, ft2]
  rw [congrArg Subtype.val (baseChangeEndo_translate φ (pointSections P)),
    congrArg Subtype.val (baseChangeEndo_translate φ (-pointSections P)), conjByPoint_coe]
  have hneg : (Spec.map (CommRingCat.ofHom φ)).appTop ∘ (-pointSections P) =
      -((Spec.map (CommRingCat.ofHom φ)).appTop ∘ pointSections P) := by
    funext i; simp [map_neg]
  change translate ((Spec.map (CommRingCat.ofHom φ)).appTop ∘ pointSections P) ≫
      (baseChangeEndo N φ f).1 ≫ translate ((Spec.map (CommRingCat.ofHom φ)).appTop ∘
        (-pointSections P)) =
    translate (pointSections (baseChangePoint N φ P)) ≫ (baseChangeEndo N φ f).1 ≫
      translate (-pointSections (baseChangePoint N φ P))
  rw [pointSections_baseChangePoint, hneg]

end ConjR

section ConjInt
variable {N : ℕ}

/-- Conjugate an integral endomorphism `f` by the translation moving `P` to `zeroSection`. -/
noncomputable def conjByIntPoint (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)) :=
  (conjByPoint (⟨P, inferInstance⟩ :
      { P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)) // P.IsOver (Spec (.of ℤ)) })
    ⟨f, inferInstance⟩).1

/-- Definitional characterization of `conjByIntPoint`. -/
lemma conjByIntPoint_def (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    conjByIntPoint P f =
      (conjByPoint (⟨P, inferInstance⟩ :
        { P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)) // P.IsOver (Spec (.of ℤ)) })
        ⟨f, inferInstance⟩).1 := by rfl

/-- Iterating `conjByIntPoint P f` conjugates `iterateEndo f k`. -/
lemma iterateEndo_conjByIntPoint (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) (k : ℕ) :
    iterateEndo (conjByIntPoint P f) k =
      translate (fun i ↦ P.appTop (coord (Spec (.of ℤ)) i)) ≫ iterateEndo f k ≫
        translate (-fun i ↦ P.appTop (coord (Spec (.of ℤ)) i)) :=
  iterateEndo_conjByPoint ⟨P, inferInstance⟩ ⟨f, inferInstance⟩ k

/-- Coordinate formula for `zeroSection` composed with `conjByIntPoint P f`. -/
lemma intPointEquiv_zeroSection_conjByIntPoint
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ conjByIntPoint P f) =
      intPointEquiv N (P ≫ f) - intPointEquiv N P :=
  affPointEquiv_zeroSection_conjByPoint ⟨P, inferInstance⟩ ⟨f, inferInstance⟩

private lemma isPeriodicPoint_endoPointStep_iff_over
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    IsPeriodicPoint (endoPointStep f) P ↔
      IsPeriodicPoint (endoPointOverStep (⟨f, instIsOverSpecZ f⟩ :
        { f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)) // f.IsOver (Spec (.of ℤ)) }))
        ⟨P, instIsOverSpecZ P⟩ :=
  (isPeriodicPoint_map_iff_of_injective
    (Equiv.subtypeUnivEquiv (fun Q ↦ instIsOverSpecZ Q)).symm.injective (fun _ ↦ rfl) P).symm

private lemma primitivePeriod_endoPointStep_eq_over
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    primitivePeriod (endoPointStep f) P =
      primitivePeriod (endoPointOverStep (⟨f, instIsOverSpecZ f⟩ :
        { f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)) // f.IsOver (Spec (.of ℤ)) }))
        ⟨P, instIsOverSpecZ P⟩ :=
  (primitivePeriod_map_of_injective
    (Equiv.subtypeUnivEquiv (fun Q ↦ instIsOverSpecZ Q)).symm.injective (fun _ ↦ rfl) P).symm

/-- `zeroSection` is periodic under `conjByIntPoint P f` iff `P` is periodic under `f`. -/
lemma isPeriodicPoint_zeroSection_conjByIntPoint_iff
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    IsPeriodicPoint (endoPointStep (conjByIntPoint P f)) (zeroSection (Fin N) (Spec (.of ℤ))) ↔
      IsPeriodicPoint (endoPointStep f) P := by
  rw [isPeriodicPoint_endoPointStep_iff_over, isPeriodicPoint_endoPointStep_iff_over]
  exact isPeriodicPoint_zeroSection_conjByPoint_iff ⟨P, inferInstance⟩ ⟨f, inferInstance⟩

/-- `conjByIntPoint P f` preserves the primitive period of `P` at `zeroSection`. -/
theorem primitivePeriod_zeroSection_conjByIntPoint
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    primitivePeriod (endoPointStep (conjByIntPoint P f)) (zeroSection (Fin N) (Spec (.of ℤ))) =
      primitivePeriod (endoPointStep f) P := by
  rw [primitivePeriod_endoPointStep_eq_over]
  exact primitivePeriod_zeroSection_conjByPoint ⟨P, inferInstance⟩ ⟨f, inferInstance⟩

/-- `reduceModPEndo` commutes with `conjByIntPoint`. -/
@[simp] lemma reduceModPEndo_conjByIntPoint {p : ℕ}
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    reduceModPEndo p N (conjByIntPoint P f) =
      conjByPoint (reduceModPPoint p N P) (reduceModPEndo p N f) :=
  baseChangeEndo_conjByPoint (Int.castRingHom (ZMod p)) ⟨P, inferInstance⟩ ⟨f, inferInstance⟩

/-- `padicIntEndo` commutes with `conjByIntPoint`. -/
@[simp] lemma padicIntEndo_conjByIntPoint {p : ℕ} [Fact p.Prime]
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    padicIntEndo p N (conjByIntPoint P f) =
      conjByPoint (padicIntPoint p N P) (padicIntEndo p N f) :=
  baseChangeEndo_conjByPoint (Int.castRingHom ℤ_[p]) ⟨P, inferInstance⟩ ⟨f, inferInstance⟩

end ConjInt

end Conjugacy

end Papers.arxiv_2310_07404
