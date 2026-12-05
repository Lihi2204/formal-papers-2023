module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ismael Calomino, Gustavo Pelaitay, William Zuluaga Botero,
"An alternative definition of tense operators on residuated lattices",
arXiv:2312.10876 (v1), https://arxiv.org/abs/2312.10876.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2312_10876.Kalman

/-!
# Functors `K` and `C` and Categorical Equivalence

This module formalizes the morphism, functorial, and categorical-equivalence results of Section 5
of Calomino, Pelaitay, and Zuluaga Botero, *An alternative definition of tense operators on
residuated lattices* (`arXiv:2312.10876v1`):

- `TenseICRDLHom`, `TenseDRLHom`: homomorphisms of tense ICRDL-algebras and tense DRL-algebras.
- `KalmanAlgebra.map`, `ConeAlgebra.map`: functorial action of `K` and `C` on morphisms (Lemma 24,
  `\label{tDRL to tICRL}`, morphism part).
- `alphaHom`, `alphaInvHom`, `alphaNatIso`: the natural isomorphism `α_L : L ≅ C(K(L))`
  (Lemma 25, `\label{lemma alpha map}`).
- `HasCKMul`, `betaFun`, `betaFun_injective`, `hasCKMul_iff_betaFun_surjective`, `betaHom`,
  `betaHom_injective`, `betaHom_mono`, `hasCKMul_iff_betaHom_surjective`, `betaNatIso`: condition
  `(CK^\cdot)`, Lemma 26 (`\label{CMS_lemma}`), and Lemma 27.
- `StrongTenseICRDLCat`, `TenseDRLCatC`, `kalmanFunctor`, `coneFunctor`, `kalmanConeEquivalence`
  (Theorem 28, `\label{equivalence theorem}`), plus the unconditioned adjunction `coneKalmanAdj`
  between `TenseDRLCat` and `StrongTenseICRDLCat` (`C ⊣ K`) used in Section 7.

## Main declarations

- `TenseICRDLHom`, `TenseDRLHom`, `KalmanAlgebra.map`, `ConeAlgebra.map`.
- `alphaHom`, `alphaInvHom`, `HasCKMul`, `betaFun`, `betaFun_injective`,
  `hasCKMul_iff_betaFun_surjective`, `betaHom`, `betaHom_injective`, `betaHom_mono`,
  `hasCKMul_iff_betaHom_surjective`, `kalman_hasCKMul`, `betaInvHom`.
- `StrongTenseICRDLCat`, `TenseDRLCat`, `TenseDRLCatC`, `kalmanFunctor`, `coneFunctor`,
  `alphaNatIso`, `betaNatIso`, `kalmanConeEquivalence`, `coneKalmanAdj`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 5
(lines 601–686):

- Functor `K` on morphisms (lines 601–602): `KalmanAlgebra.map`, `kalmanFunctor`.
- Lemma 24 morphism part (`\label{tDRL to tICRL}`, lines 614–627): `ConeAlgebra.map`,
  `coneFunctor`.
- Lemma 25 (`\label{lemma alpha map}`, lines 632–645): `alphaHom`, `alphaInvHom`, `alphaNatIso`.
- Condition `(CK^\cdot)` and Lemma 26 (`\label{CMS_lemma}`, lines 648–661): `betaFun`,
  `betaFun_injective`, `HasCKMul`, `hasCKMul_iff_betaFun_surjective`,
  `hasCKMul_iff_betaHom_surjective`.
- Lemma 27 (lines 666–680): `betaHom`, `betaHom_injective`, `betaHom_mono`, `betaNatIso`.
- Theorem 28 (`\label{equivalence theorem}`, lines 684–686): `kalmanConeEquivalence`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10876

open ICRDLAlgebra CategoryTheory

universe u

/-! ### Morphisms of Tense ICRDL-Algebras and Tense DRL-Algebras -/

/-- Homomorphism of tense ICRDL-algebras preserving `⊔, ⊓, *, ⇨, ⊥, ⊤, G, H, F, P`. -/
structure TenseICRDLHom (L M : Type*) [TenseICRDLAlgebra L] [TenseICRDLAlgebra M] where
  /-- Underlying function. -/
  toFun : L → M
  map_sup' (x y : L) : toFun (x ⊔ y) = toFun x ⊔ toFun y
  map_inf' (x y : L) : toFun (x ⊓ y) = toFun x ⊓ toFun y
  map_mul' (x y : L) : toFun (x * y) = toFun x * toFun y
  map_himp' (x y : L) : toFun (x ⇨ y) = toFun x ⇨ toFun y
  map_bot' : toFun ⊥ = ⊥
  map_top' : toFun ⊤ = ⊤
  map_G' (x : L) : toFun (TenseICRDLAlgebra.G x) = TenseICRDLAlgebra.G (toFun x)
  map_H' (x : L) : toFun (TenseICRDLAlgebra.H x) = TenseICRDLAlgebra.H (toFun x)
  map_F' (x : L) : toFun (TenseICRDLAlgebra.F x) = TenseICRDLAlgebra.F (toFun x)
  map_P' (x : L) : toFun (TenseICRDLAlgebra.P x) = TenseICRDLAlgebra.P (toFun x)

namespace TenseICRDLHom

section

variable {L M N : Type*} [TenseICRDLAlgebra L] [TenseICRDLAlgebra M] [TenseICRDLAlgebra N]

instance : FunLike (TenseICRDLHom L M) L M where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : TenseICRDLHom L M} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] lemma coe_mk (f : L → M) (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) :
    ⇑(⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ : TenseICRDLHom L M) = f := rfl

@[simp, grind =] lemma map_sup (f : TenseICRDLHom L M) (x y : L) :
    f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y
@[simp, grind =] lemma map_inf (f : TenseICRDLHom L M) (x y : L) :
    f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y
@[simp, grind =] lemma map_mul (f : TenseICRDLHom L M) (x y : L) :
    f (x * y) = f x * f y := f.map_mul' x y
@[simp, grind =] lemma map_himp (f : TenseICRDLHom L M) (x y : L) :
    f (x ⇨ y) = f x ⇨ f y := f.map_himp' x y
@[simp, grind =] lemma map_bot (f : TenseICRDLHom L M) : f ⊥ = ⊥ := f.map_bot'
@[simp, grind =] lemma map_top (f : TenseICRDLHom L M) : f ⊤ = ⊤ := f.map_top'
@[simp, grind =] lemma map_G (f : TenseICRDLHom L M) (x : L) :
    f (TenseICRDLAlgebra.G x) = TenseICRDLAlgebra.G (f x) := f.map_G' x
@[simp, grind =] lemma map_H (f : TenseICRDLHom L M) (x : L) :
    f (TenseICRDLAlgebra.H x) = TenseICRDLAlgebra.H (f x) := f.map_H' x
@[simp, grind =] lemma map_F (f : TenseICRDLHom L M) (x : L) :
    f (TenseICRDLAlgebra.F x) = TenseICRDLAlgebra.F (f x) := f.map_F' x
@[simp, grind =] lemma map_P (f : TenseICRDLHom L M) (x : L) :
    f (TenseICRDLAlgebra.P x) = TenseICRDLAlgebra.P (f x) := f.map_P' x

variable (L) in
/-- Identity tense ICRDL-homomorphism. -/
def id : TenseICRDLHom L L where
  toFun x := x
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_mul' _ _ := rfl
  map_himp' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl
  map_G' _ := rfl
  map_H' _ := rfl
  map_F' _ := rfl
  map_P' _ := rfl

/-- Composition of tense ICRDL-homomorphisms. -/
def comp (g : TenseICRDLHom M N) (f : TenseICRDLHom L M) : TenseICRDLHom L N where
  toFun x := g (f x)
  map_sup' x y := by simp
  map_inf' x y := by simp
  map_mul' x y := by simp
  map_himp' x y := by simp
  map_bot' := by simp
  map_top' := by simp
  map_G' x := by simp
  map_H' x := by simp
  map_F' x := by simp
  map_P' x := by simp

@[simp] lemma id_apply (x : L) : id L x = x := rfl
@[simp] lemma comp_apply (g : TenseICRDLHom M N) (f : TenseICRDLHom L M) (x : L) :
    comp g f x = g (f x) := rfl

end

end TenseICRDLHom

/-- Homomorphism of tense DRL-algebras preserving `⊔, ⊓, *, inv, center, ⊥, ⊤, G, H`. -/
structure TenseDRLHom (A B : Type*) [TenseDRLAlgebra A] [TenseDRLAlgebra B] where
  /-- Underlying function. -/
  toFun : A → B
  map_sup' (x y : A) : toFun (x ⊔ y) = toFun x ⊔ toFun y
  map_inf' (x y : A) : toFun (x ⊓ y) = toFun x ⊓ toFun y
  map_mul' (x y : A) : toFun (x * y) = toFun x * toFun y
  map_inv' (x : A) : toFun (DRLAlgebra.inv x) = DRLAlgebra.inv (toFun x)
  map_center' : toFun DRLAlgebra.center = DRLAlgebra.center
  map_bot' : toFun ⊥ = ⊥
  map_top' : toFun ⊤ = ⊤
  map_G' (x : A) : toFun (TenseDRLAlgebra.G x) = TenseDRLAlgebra.G (toFun x)
  map_H' (x : A) : toFun (TenseDRLAlgebra.H x) = TenseDRLAlgebra.H (toFun x)

namespace TenseDRLHom

section

variable {A B C : Type*} [TenseDRLAlgebra A] [TenseDRLAlgebra B] [TenseDRLAlgebra C]

instance : FunLike (TenseDRLHom A B) A B where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : TenseDRLHom A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] lemma coe_mk (f : A → B) (h1 h2 h3 h4 h5 h6 h7 h8 h9) :
    ⇑(⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ : TenseDRLHom A B) = f := rfl

@[simp, grind =] lemma map_sup (f : TenseDRLHom A B) (x y : A) :
    f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y
@[simp, grind =] lemma map_inf (f : TenseDRLHom A B) (x y : A) :
    f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y
@[simp, grind =] lemma map_mul (f : TenseDRLHom A B) (x y : A) :
    f (x * y) = f x * f y := f.map_mul' x y
@[simp, grind =] lemma map_inv (f : TenseDRLHom A B) (x : A) :
    f (DRLAlgebra.inv x) = DRLAlgebra.inv (f x) := f.map_inv' x
@[simp, grind =] lemma map_center (f : TenseDRLHom A B) :
    f DRLAlgebra.center = DRLAlgebra.center := f.map_center'
@[simp, grind =] lemma map_bot (f : TenseDRLHom A B) : f ⊥ = ⊥ := f.map_bot'
@[simp, grind =] lemma map_top (f : TenseDRLHom A B) : f ⊤ = ⊤ := f.map_top'
@[simp, grind =] lemma map_G (f : TenseDRLHom A B) (x : A) :
    f (TenseDRLAlgebra.G x) = TenseDRLAlgebra.G (f x) := f.map_G' x
@[simp, grind =] lemma map_H (f : TenseDRLHom A B) (x : A) :
    f (TenseDRLAlgebra.H x) = TenseDRLAlgebra.H (f x) := f.map_H' x

@[simp, grind =] lemma map_himp (f : TenseDRLHom A B) (x y : A) :
    f (x ⇨ y) = f x ⇨ f y := by
  rw [DRLAlgebra.himp_eq_inv_mul_inv, DRLAlgebra.himp_eq_inv_mul_inv, map_inv, map_mul, map_inv]

@[simp, grind =] lemma map_F (f : TenseDRLHom A B) (x : A) :
    f (TenseDRLAlgebra.F x) = TenseDRLAlgebra.F (f x) := by
  rw [TenseDRLAlgebra.F_def, TenseDRLAlgebra.F_def, map_inv, map_G, map_inv]

@[simp, grind =] lemma map_P (f : TenseDRLHom A B) (x : A) :
    f (TenseDRLAlgebra.P x) = TenseDRLAlgebra.P (f x) := by
  rw [TenseDRLAlgebra.P_def, TenseDRLAlgebra.P_def, map_inv, map_H, map_inv]

lemma monotone (f : TenseDRLHom A B) : Monotone f := by
  intro x y h
  have : f x = f (x ⊓ y) := by rw [inf_of_le_left h]
  rw [this, map_inf]
  exact inf_le_right

variable (A) in
/-- Identity tense DRL-homomorphism. -/
def id : TenseDRLHom A A where
  toFun x := x
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_mul' _ _ := rfl
  map_inv' _ := rfl
  map_center' := rfl
  map_bot' := rfl
  map_top' := rfl
  map_G' _ := rfl
  map_H' _ := rfl

/-- Composition of tense DRL-homomorphisms. -/
def comp (g : TenseDRLHom B C) (f : TenseDRLHom A B) : TenseDRLHom A C where
  toFun x := g (f x)
  map_sup' x y := by simp
  map_inf' x y := by simp
  map_mul' x y := by simp
  map_inv' x := by simp
  map_center' := by simp
  map_bot' := by simp
  map_top' := by simp
  map_G' x := by simp
  map_H' x := by simp

@[simp] lemma id_apply (x : A) : id A x = x := rfl
@[simp] lemma comp_apply (g : TenseDRLHom B C) (f : TenseDRLHom A B) (x : A) :
    comp g f x = g (f x) := rfl

end

end TenseDRLHom

/-! ### Functorial Action of `K` and `C` on Morphisms -/

/-- Action of Kalman's functor `K` on morphisms: `K(f)(x, y) := (f x, f y)`. -/
def KalmanAlgebra.map {L M : Type*} [StrongTenseICRDLAlgebra L] [StrongTenseICRDLAlgebra M]
    (f : TenseICRDLHom L M) : TenseDRLHom (KalmanAlgebra L) (KalmanAlgebra M) where
  toFun x := ⟨f x.fst, f x.snd, by rw [← f.map_mul, x.mul_eq_bot, f.map_bot]⟩
  map_sup' _ _ := KalmanAlgebra.ext (by simp) (by simp)
  map_inf' _ _ := KalmanAlgebra.ext (by simp) (by simp)
  map_mul' _ _ := KalmanAlgebra.ext (by simp) (by simp)
  map_inv' _ := KalmanAlgebra.ext rfl rfl
  map_center' := KalmanAlgebra.ext (by simp) (by simp)
  map_bot' := KalmanAlgebra.ext (by simp) (by simp)
  map_top' := KalmanAlgebra.ext (by simp) (by simp)
  map_G' _ := KalmanAlgebra.ext (by simp) (by simp)
  map_H' _ := KalmanAlgebra.ext (by simp) (by simp)

@[simp] lemma KalmanAlgebra.map_fst {L M : Type*} [StrongTenseICRDLAlgebra L]
    [StrongTenseICRDLAlgebra M] (f : TenseICRDLHom L M) (x : KalmanAlgebra L) :
    (KalmanAlgebra.map f x).fst = f x.fst := rfl

@[simp] lemma KalmanAlgebra.map_snd {L M : Type*} [StrongTenseICRDLAlgebra L]
    [StrongTenseICRDLAlgebra M] (f : TenseICRDLHom L M) (x : KalmanAlgebra L) :
    (KalmanAlgebra.map f x).snd = f x.snd := rfl

/-- Action of the upper-cone functor `C` on tense DRL-homomorphisms: `C(f)(x) := f(x)` is a
tense ICRDL-homomorphism `ConeAlgebra A → ConeAlgebra B`. -/
def ConeAlgebra.map {A B : Type*} [TenseDRLAlgebra A] [TenseDRLAlgebra B] (f : TenseDRLHom A B) :
    TenseICRDLHom (ConeAlgebra A) (ConeAlgebra B) where
  toFun x := ⟨f x.val, f.map_center.symm.trans_le (f.monotone x.center_le)⟩
  map_sup' _ _ := ConeAlgebra.ext (by simp)
  map_inf' _ _ := ConeAlgebra.ext (by simp)
  map_mul' _ _ := ConeAlgebra.ext (by simp)
  map_himp' _ _ := ConeAlgebra.ext (by simp)
  map_bot' := ConeAlgebra.ext (by simp)
  map_top' := ConeAlgebra.ext (by simp)
  map_G' _ := ConeAlgebra.ext (f.map_G _)
  map_H' _ := ConeAlgebra.ext (f.map_H _)
  map_F' _ := ConeAlgebra.ext (f.map_F _)
  map_P' _ := ConeAlgebra.ext (f.map_P _)

@[simp] lemma ConeAlgebra.map_val {A B : Type*} [TenseDRLAlgebra A] [TenseDRLAlgebra B]
    (f : TenseDRLHom A B) (x : ConeAlgebra A) : (ConeAlgebra.map f x).val = f x.val := rfl

/-! ### Natural Isomorphisms `α` and `β` and Categorical Equivalence (Lemmas 25–27, Theorem 28) -/

section Equivalence

/-- Natural isomorphism forward component `α_L : L → C(K(L))` sending `x ↦ (x, 0)`. -/
def alphaHom (L : Type*) [StrongTenseICRDLAlgebra L] :
    TenseICRDLHom L (ConeAlgebra (KalmanAlgebra L)) where
  toFun x := ⟨⟨x, ⊥, mul_bot x⟩, ⟨bot_le, le_rfl⟩⟩
  map_sup' _ _ := ConeAlgebra.ext (KalmanAlgebra.ext rfl (by simp))
  map_inf' _ _ := ConeAlgebra.ext (KalmanAlgebra.ext rfl (by simp))
  map_mul' _ _ := ConeAlgebra.ext (KalmanAlgebra.ext (by simp) (by simp))
  map_himp' _ _ := ConeAlgebra.ext (KalmanAlgebra.ext (by simp) (by simp))
  map_bot' := ConeAlgebra.ext (KalmanAlgebra.ext rfl rfl)
  map_top' := ConeAlgebra.ext (KalmanAlgebra.ext rfl rfl)
  map_G' _ := ConeAlgebra.ext (KalmanAlgebra.ext rfl (by simp))
  map_H' _ := ConeAlgebra.ext (KalmanAlgebra.ext rfl (by simp))
  map_F' _ := ConeAlgebra.ext (KalmanAlgebra.ext rfl (by simp))
  map_P' _ := ConeAlgebra.ext (KalmanAlgebra.ext rfl (by simp))

/-- Inverse map `α_L⁻¹ : C(K(L)) → L` sending `(x, 0) ↦ x`. -/
def alphaInvHom (L : Type*) [StrongTenseICRDLAlgebra L] :
    TenseICRDLHom (ConeAlgebra (KalmanAlgebra L)) L where
  toFun u := u.val.fst
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_mul' _ _ := by simp
  map_himp' u v := by
    have hv : v.val.snd = ⊥ := le_bot_iff.mp v.center_le.2
    simp [hv]
  map_bot' := rfl
  map_top' := rfl
  map_G' _ := rfl
  map_H' _ := rfl
  map_F' _ := rfl
  map_P' _ := rfl

@[simp] lemma alphaHom_val_fst {L : Type*} [StrongTenseICRDLAlgebra L] (x : L) :
    (alphaHom L x).val.fst = x := rfl
@[simp] lemma alphaHom_val_snd {L : Type*} [StrongTenseICRDLAlgebra L] (x : L) :
    (alphaHom L x).val.snd = (⊥ : L) := rfl
@[simp] lemma alphaInvHom_apply {L : Type*} [StrongTenseICRDLAlgebra L]
    (u : ConeAlgebra (KalmanAlgebra L)) : alphaInvHom L u = u.val.fst := rfl

/-- Underlying map `β_A : A → K(C(A))` sending `x ↦ (x ⊔ c, ~x ⊔ c)` for any `DRLAlgebra A`. -/
def betaFun (A : Type*) [DRLAlgebra A] (x : A) : KalmanAlgebra (ConeAlgebra A) :=
  ⟨⟨x ⊔ DRLAlgebra.center, le_sup_right⟩,
   ⟨DRLAlgebra.inv x ⊔ DRLAlgebra.center, le_sup_right⟩, by
     apply ConeAlgebra.ext
     simp only [ConeAlgebra.mul_val, ConeAlgebra.bot_val]
     rw [DRLAlgebra.sup_center_mul_sup_center_sup_center, DRLAlgebra.inv_eq_neg,
       mul_neg_self, bot_sup_eq]⟩

@[simp] lemma betaFun_fst_val {A : Type*} [DRLAlgebra A] (x : A) :
    (betaFun A x).fst.val = x ⊔ DRLAlgebra.center := rfl

@[simp] lemma betaFun_snd_val {A : Type*} [DRLAlgebra A] (x : A) :
    (betaFun A x).snd.val = DRLAlgebra.inv x ⊔ DRLAlgebra.center := rfl

/-- For any `DRLAlgebra A`, the map `β_A : A → K(C(A))` is injective. -/
theorem betaFun_injective (A : Type*) [DRLAlgebra A] :
    Function.Injective (betaFun A) := by
  intro x y h
  have h1 : x ⊔ DRLAlgebra.center = y ⊔ DRLAlgebra.center :=
    congrArg (fun u ↦ u.fst.val) h
  have h2 : DRLAlgebra.inv x ⊔ DRLAlgebra.center = DRLAlgebra.inv y ⊔ DRLAlgebra.center :=
    congrArg (fun u ↦ u.snd.val) h
  have h3 : x ⊓ DRLAlgebra.center = y ⊓ DRLAlgebra.center := by
    apply DRLAlgebra.inv_injective
    simpa using h2
  calc
    x = x ⊓ (x ⊔ DRLAlgebra.center) := (inf_sup_self).symm
    _ = x ⊓ (y ⊔ DRLAlgebra.center) := by rw [h1]
    _ = (x ⊓ y) ⊔ (x ⊓ DRLAlgebra.center) := inf_sup_left x y DRLAlgebra.center
    _ = (y ⊓ x) ⊔ (y ⊓ DRLAlgebra.center) := by rw [inf_comm x y, h3]
    _ = y ⊓ (x ⊔ DRLAlgebra.center) := (inf_sup_left y x DRLAlgebra.center).symm
    _ = y ⊓ (y ⊔ DRLAlgebra.center) := by rw [h1]
    _ = y := inf_sup_self

/-- For any tense DRL-algebra `A`, the map `β_A : A → K(C(A))` sending `x ↦ (x ⊔ c, ~x ⊔ c)` is
a tense DRL-homomorphism. -/
def betaHom (A : Type*) [TenseDRLAlgebra A] :
    TenseDRLHom A (KalmanAlgebra (ConeAlgebra A)) where
  toFun := betaFun A
  map_sup' x y := KalmanAlgebra.ext
    (ConeAlgebra.ext (by
      simp only [betaFun_fst_val, KalmanAlgebra.sup_fst, ConeAlgebra.sup_val]
      ac_rfl))
    (ConeAlgebra.ext (by simp [sup_inf_right]))
  map_inf' x y := KalmanAlgebra.ext
    (ConeAlgebra.ext (by simp [sup_inf_right]))
    (ConeAlgebra.ext (by
      simp only [betaFun_snd_val, DRLAlgebra.inv_inf, KalmanAlgebra.inf_snd, ConeAlgebra.sup_val]
      ac_rfl))
  map_mul' x y := KalmanAlgebra.ext
    (ConeAlgebra.ext (DRLAlgebra.sup_center_mul_sup_center_sup_center x y).symm)
    (ConeAlgebra.ext (by
      simp only [betaFun_fst_val, betaFun_snd_val, KalmanAlgebra.mul_snd, ConeAlgebra.inf_val,
        ConeAlgebra.himp_val]
      rw [DRLAlgebra.himp_eq_inv_mul_inv, DRLAlgebra.himp_eq_inv_mul_inv,
        DRLAlgebra.inv_mul_inv_sup_center_inf]))
  map_inv' _ :=
    KalmanAlgebra.ext (ConeAlgebra.ext rfl) (ConeAlgebra.ext (by simp [DRLAlgebra.inv_inv]))
  map_center' := KalmanAlgebra.ext (ConeAlgebra.ext (by simp)) (ConeAlgebra.ext (by simp))
  map_bot' := KalmanAlgebra.ext (ConeAlgebra.ext (by simp)) (ConeAlgebra.ext (by simp))
  map_top' := KalmanAlgebra.ext (ConeAlgebra.ext (by simp)) (ConeAlgebra.ext (by simp))
  map_G' x := KalmanAlgebra.ext
    (ConeAlgebra.ext (TenseDRLAlgebra.G_sup_center x).symm)
    (ConeAlgebra.ext (by
      simp only [betaFun_snd_val, KalmanAlgebra.tenseDRL_G_snd, ConeAlgebra.tenseICRDL_F_val]
      rw [TenseDRLAlgebra.F_sup, TenseDRLAlgebra.F_center, TenseDRLAlgebra.F_def,
        DRLAlgebra.inv_inv]))
  map_H' x := KalmanAlgebra.ext
    (ConeAlgebra.ext (TenseDRLAlgebra.H_sup_center x).symm)
    (ConeAlgebra.ext (by
      simp only [betaFun_snd_val, KalmanAlgebra.tenseDRL_H_snd, ConeAlgebra.tenseICRDL_P_val]
      rw [TenseDRLAlgebra.P_sup, TenseDRLAlgebra.P_center, TenseDRLAlgebra.P_def,
        DRLAlgebra.inv_inv]))

@[simp] lemma betaHom_fst_val {A : Type*} [TenseDRLAlgebra A] (x : A) :
    (betaHom A x).fst.val = x ⊔ DRLAlgebra.center := rfl

@[simp] lemma betaHom_snd_val {A : Type*} [TenseDRLAlgebra A] (x : A) :
    (betaHom A x).snd.val = DRLAlgebra.inv x ⊔ DRLAlgebra.center := rfl

/-- The homomorphism `β_A : A → K(C(A))` is injective on every tense DRL-algebra `A`. -/
theorem betaHom_injective (A : Type*) [TenseDRLAlgebra A] :
    Function.Injective (betaHom A) :=
  betaFun_injective A

/-- Condition `(CK^\cdot)`: for every `x, y ≥ c` with `x ·_C y ≤ c`, there exists `z ∈ A` such
that `z ⊔ c = x` and `~z ⊔ c = y`. -/
def HasCKMul (A : Type*) [DRLAlgebra A] : Prop :=
  ∀ x y : ConeAlgebra A, x * y ≤ ⊥ →
    ∃ z : A, z ⊔ DRLAlgebra.center = x.val ∧ DRLAlgebra.inv z ⊔ DRLAlgebra.center = y.val

/-- A DRL-algebra `A` satisfies `(CK^\cdot)` if and only if `β_A : A → K(C(A))` is surjective. -/
theorem hasCKMul_iff_betaFun_surjective (A : Type*) [DRLAlgebra A] :
    HasCKMul A ↔ Function.Surjective (betaFun A) := by
  constructor
  · intro hCK p
    obtain ⟨z, hz1, hz2⟩ := hCK p.fst p.snd p.mul_eq_bot.le
    exact ⟨z, KalmanAlgebra.ext (ConeAlgebra.ext hz1) (ConeAlgebra.ext hz2)⟩
  · intro hsurj x y hxy
    obtain ⟨z, hz⟩ := hsurj ⟨x, y, le_bot_iff.mp hxy⟩
    exact ⟨z, congrArg (fun u ↦ u.fst.val) hz, congrArg (fun u ↦ u.snd.val) hz⟩

/-- A tense DRL-algebra `A` satisfies `(CK^\cdot)` if and only if `betaHom A` is surjective. -/
theorem hasCKMul_iff_betaHom_surjective (A : Type*) [TenseDRLAlgebra A] :
    HasCKMul A ↔ Function.Surjective (betaHom A) :=
  hasCKMul_iff_betaFun_surjective A

/-- Every Kalman algebra `K(L)` satisfies condition `(CK^\cdot)`. -/
theorem kalman_hasCKMul (L : Type*) [StrongTenseICRDLAlgebra L] :
    HasCKMul (KalmanAlgebra L) := by
  intro x y hxy
  have hx : x.val.snd = ⊥ := le_bot_iff.mp x.center_le.2
  have hy : y.val.snd = ⊥ := le_bot_iff.mp y.center_le.2
  have hmul : x.val.fst * y.val.fst = ⊥ := by
    have h1 : (x * y).val.fst ≤ ⊥ := (ConeAlgebra.le_iff.mp hxy).1
    simpa using le_bot_iff.mp h1
  refine ⟨⟨x.val.fst, y.val.fst, hmul⟩, ?_, ?_⟩
  · apply KalmanAlgebra.ext (by simp) (by simp [hx])
  · apply KalmanAlgebra.ext (by simp) (by simp [hy])

/-- Inverse `β_A⁻¹ : K(C(A)) → A` when `A` satisfies `(CK^\cdot)`. -/
noncomputable def betaInvHom {A : Type*} [TenseDRLAlgebra A] (hCK : HasCKMul A) :
    TenseDRLHom (KalmanAlgebra (ConeAlgebra A)) A where
  toFun p := Function.surjInv ((hasCKMul_iff_betaHom_surjective A).mp hCK) p
  map_sup' p q := betaHom_injective A (by
    rw [Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      (betaHom A).map_sup,
      Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK)])
  map_inf' p q := betaHom_injective A (by
    rw [Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      (betaHom A).map_inf,
      Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK)])
  map_mul' p q := betaHom_injective A (by
    rw [Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      (betaHom A).map_mul,
      Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK)])
  map_inv' p := betaHom_injective A (by
    rw [Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      (betaHom A).map_inv,
      Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK)])
  map_center' := betaHom_injective A (by
    rw [Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      (betaHom A).map_center])
  map_bot' := betaHom_injective A (by
    rw [Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      (betaHom A).map_bot])
  map_top' := betaHom_injective A (by
    rw [Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      (betaHom A).map_top])
  map_G' p := betaHom_injective A (by
    rw [Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      (betaHom A).map_G,
      Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK)])
  map_H' p := betaHom_injective A (by
    rw [Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK),
      (betaHom A).map_H,
      Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp hCK)])

/-- Bundled category `tICRDL_s` of strong tense ICRDL-algebras and tense ICRDL-homomorphisms. -/
structure StrongTenseICRDLCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Strong tense ICRDL-algebra instance. -/
  [str : StrongTenseICRDLAlgebra carrier]

attribute [local instance] StrongTenseICRDLCat.str

instance : CoeSort StrongTenseICRDLCat.{u} (Type u) := ⟨StrongTenseICRDLCat.carrier⟩

instance : Category.{u} StrongTenseICRDLCat.{u} where
  Hom L M := TenseICRDLHom L M
  id L := TenseICRDLHom.id L
  comp f g := TenseICRDLHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Bundled category `tDRL` of all tense DRL-algebras and tense DRL-homomorphisms. -/
structure TenseDRLCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Tense DRL-algebra instance. -/
  [str : TenseDRLAlgebra carrier]

attribute [local instance] TenseDRLCat.str

instance : CoeSort TenseDRLCat.{u} (Type u) := ⟨TenseDRLCat.carrier⟩

instance : Category.{u} TenseDRLCat.{u} where
  Hom A B := TenseDRLHom A B
  id A := TenseDRLHom.id A
  comp f g := TenseDRLHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- For every tense DRL-algebra `A`, `β_A : A → K(C(A))` is a monomorphism in `TenseDRLCat`. -/
theorem betaHom_mono (A : Type u) [TenseDRLAlgebra A] :
    @CategoryTheory.Mono TenseDRLCat.{u} _ ⟨A⟩ ⟨KalmanAlgebra (ConeAlgebra A)⟩ (betaHom A) :=
  ⟨fun {_ _ _} hgh ↦ TenseDRLHom.ext fun x ↦
    betaHom_injective A (congrArg (fun φ : TenseDRLHom _ _ ↦ φ x) hgh)⟩

/-- Bundled category `tDRL_c` of tense DRL-algebras satisfying `(CK^\cdot)` and tense
DRL-homomorphisms. -/
structure TenseDRLCatC : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Tense DRL-algebra instance. -/
  [str : TenseDRLAlgebra carrier]
  /-- Condition `(CK^\cdot)`. -/
  hasCK : HasCKMul carrier

attribute [local instance] TenseDRLCatC.str

instance : CoeSort TenseDRLCatC.{u} (Type u) := ⟨TenseDRLCatC.carrier⟩

instance : Category.{u} TenseDRLCatC.{u} where
  Hom A B := TenseDRLHom A B
  id A := TenseDRLHom.id A
  comp f g := TenseDRLHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Kalman functor `K : tICRDL_s ⥤ tDRL_c`. -/
def kalmanFunctor : StrongTenseICRDLCat.{u} ⥤ TenseDRLCatC.{u} where
  obj L := ⟨KalmanAlgebra L, kalman_hasCKMul L⟩
  map f := KalmanAlgebra.map f
  map_id _ := TenseDRLHom.ext fun _ ↦ KalmanAlgebra.ext rfl rfl
  map_comp _ _ := TenseDRLHom.ext fun _ ↦ KalmanAlgebra.ext rfl rfl

/-- Upper-cone functor `C : tDRL_c ⥤ tICRDL_s`. -/
def coneFunctor : TenseDRLCatC.{u} ⥤ StrongTenseICRDLCat.{u} where
  obj A := ⟨ConeAlgebra A⟩
  map f := ConeAlgebra.map f
  map_id _ := TenseICRDLHom.ext fun _ ↦ ConeAlgebra.ext rfl
  map_comp _ _ := TenseICRDLHom.ext fun _ ↦ ConeAlgebra.ext rfl

/-- Natural isomorphism `α : 𝟭 tICRDL_s ≅ K ⋙ C`. -/
def alphaNatIso :
    𝟭 StrongTenseICRDLCat.{u} ≅ kalmanFunctor.{u} ⋙ coneFunctor.{u} :=
  NatIso.ofComponents
    (fun L ↦
      { hom := alphaHom L
        inv := alphaInvHom L
        hom_inv_id := TenseICRDLHom.ext fun _ ↦ rfl
        inv_hom_id := TenseICRDLHom.ext fun u ↦
          ConeAlgebra.ext (KalmanAlgebra.ext rfl (le_bot_iff.mp u.center_le.2).symm) })
    (fun f ↦ TenseICRDLHom.ext fun _ ↦ ConeAlgebra.ext (KalmanAlgebra.ext rfl f.map_bot.symm))

/-- Natural isomorphism `β : 𝟭 tDRL_c ≅ C ⋙ K`. -/
noncomputable def betaNatIso :
    𝟭 TenseDRLCatC.{u} ≅ coneFunctor.{u} ⋙ kalmanFunctor.{u} :=
  NatIso.ofComponents
    (fun A ↦
      { hom := betaHom A
        inv := betaInvHom A.hasCK
        hom_inv_id := TenseDRLHom.ext fun x ↦
          betaHom_injective A (Function.surjInv_eq
            ((hasCKMul_iff_betaHom_surjective A).mp A.hasCK) (betaHom A x))
        inv_hom_id := TenseDRLHom.ext fun p ↦
          Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective A).mp A.hasCK) p })
    (fun {X Y} (f : TenseDRLHom X Y) ↦ TenseDRLHom.ext fun x ↦ KalmanAlgebra.ext
      (ConeAlgebra.ext (by
        change f x ⊔ DRLAlgebra.center = f (x ⊔ DRLAlgebra.center)
        rw [f.map_sup, f.map_center]))
      (ConeAlgebra.ext (by
        change DRLAlgebra.inv (f x) ⊔ DRLAlgebra.center = f (DRLAlgebra.inv x ⊔ DRLAlgebra.center)
        rw [f.map_sup, f.map_inv, f.map_center])))

/-- Categorical equivalence between `tICRDL_s` and `tDRL_c` via the Kalman functor `K` and the
upper-cone functor `C`, with unit isomorphism `α` and counit isomorphism `β⁻¹`. -/
noncomputable def kalmanConeEquivalence :
    StrongTenseICRDLCat.{u} ≌ TenseDRLCatC.{u} where
  functor := kalmanFunctor.{u}
  inverse := coneFunctor.{u}
  unitIso := alphaNatIso.{u}
  counitIso := betaNatIso.{u}.symm
  functor_unitIso_comp L := by
    apply TenseDRLHom.ext
    intro x
    apply betaHom_injective (KalmanAlgebra L)
    change betaHom (KalmanAlgebra L)
        (betaInvHom (kalman_hasCKMul L) (KalmanAlgebra.map (alphaHom L) x)) =
      betaHom (KalmanAlgebra L) x
    rw [show (betaInvHom (kalman_hasCKMul L) : _ → _) =
        Function.surjInv ((hasCKMul_iff_betaHom_surjective _).mp (kalman_hasCKMul L)) from rfl,
      Function.surjInv_eq ((hasCKMul_iff_betaHom_surjective _).mp (kalman_hasCKMul L))]
    apply KalmanAlgebra.ext
    · apply ConeAlgebra.ext
      apply KalmanAlgebra.ext
      · change x.fst = x.fst ⊔ ⊥
        exact (sup_bot_eq _).symm
      · change ⊥ = x.snd ⊓ ⊥
        exact (inf_bot_eq _).symm
    · apply ConeAlgebra.ext
      apply KalmanAlgebra.ext
      · change x.snd = x.snd ⊔ ⊥
        exact (sup_bot_eq _).symm
      · change ⊥ = x.fst ⊓ ⊥
        exact (inf_bot_eq _).symm

/-- Full Kalman functor `K : tICRDL_s ⥤ tDRL` into all tense DRL-algebras. -/
def kalmanFunctorFull : StrongTenseICRDLCat.{u} ⥤ TenseDRLCat.{u} where
  obj L := ⟨KalmanAlgebra L⟩
  map f := KalmanAlgebra.map f
  map_id _ := TenseDRLHom.ext fun _ ↦ KalmanAlgebra.ext rfl rfl
  map_comp _ _ := TenseDRLHom.ext fun _ ↦ KalmanAlgebra.ext rfl rfl

/-- Full upper-cone functor `C : tDRL ⥤ tICRDL_s` on all tense DRL-algebras. -/
def coneFunctorFull : TenseDRLCat.{u} ⥤ StrongTenseICRDLCat.{u} where
  obj A := ⟨ConeAlgebra A⟩
  map f := ConeAlgebra.map f
  map_id _ := TenseICRDLHom.ext fun _ ↦ ConeAlgebra.ext rfl
  map_comp _ _ := TenseICRDLHom.ext fun _ ↦ ConeAlgebra.ext rfl

/-- Adjunction `C ⊣ K` between `tDRL` and `tICRDL_s` (`coneFunctorFull ⊣ kalmanFunctorFull`) with
unit `β_A : A → K(C(A))` and counit `α_L⁻¹ : C(K(L)) → L`. -/
def coneKalmanAdj : coneFunctorFull.{u} ⊣ kalmanFunctorFull.{u} :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app A := betaHom A
          naturality X Y (f : TenseDRLHom X Y) := TenseDRLHom.ext fun x ↦ KalmanAlgebra.ext
            (ConeAlgebra.ext (by
              change f x ⊔ DRLAlgebra.center = f (x ⊔ DRLAlgebra.center)
              rw [f.map_sup, f.map_center]))
            (ConeAlgebra.ext (by
              change DRLAlgebra.inv (f x) ⊔ DRLAlgebra.center =
                f (DRLAlgebra.inv x ⊔ DRLAlgebra.center)
              rw [f.map_sup, f.map_inv, f.map_center])) }
      counit :=
        { app L := alphaInvHom L
          naturality _ _ _ := TenseICRDLHom.ext fun _ ↦ rfl }
      left_triangle := NatTrans.ext (funext fun _ ↦
        TenseICRDLHom.ext fun x ↦ ConeAlgebra.ext (sup_of_le_left x.center_le))
      right_triangle := NatTrans.ext (funext fun _ ↦
        TenseDRLHom.ext fun x ↦ KalmanAlgebra.ext (sup_bot_eq x.fst) (sup_bot_eq x.snd)) }

end Equivalence

end Papers.arxiv_2312_10876
