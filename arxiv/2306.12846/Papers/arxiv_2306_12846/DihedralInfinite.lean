module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12846.DihedralFinite
public import TauCeti.RepresentationTheory.Irreducible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Infinite Dihedral Reflection Representations

This module constructs the fundamental complex representations of the infinite dihedral group
`DihedralGroup 0` (`r := DihedralGroup.sr 0`, `t := DihedralGroup.sr 1`, `r * t = .r 1`),
corresponding to the opening constructions and Lemma 2.7 of Hongsheng Hu, *Reflection
Representations of Coxeter Groups and Homology of Coxeter Graphs* (`arXiv:2306.12846`).

We construct and analyze:
* the four one-dimensional characters `trivRepInf`, `signRepInf`, `signLeftRepInf`, and
  `signRightRepInf`;
* the two-parameter family `varrhoXY x y` on `Fin 2 → ℂ`, its `+1`-eigenspaces, equivalence
  criterion (`varrhoXY_equiv_iff`), irreducibility criterion (`x * y ≠ 4`), and degenerate cases;
* `canonicalSqrt`, `varrhoZ z`, `varrhoRT`, `varrhoTR`, `varrhoExotic`, and the quotient
  homomorphism `dihedralInfToFinHom m` with the factorization of `varrhoZ (4 * cos²(k π / m))`
  through `rhoK`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

/-! ### Group Generator and Linear-Algebra Helpers -/

theorem funext_fin_two {α : Type*} {f g : Fin 2 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

theorem matrix_fin_two_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

theorem single_fin_two_ne_zero (i : Fin 2) : (Pi.single i (1 : ℂ) : Fin 2 → ℂ) ≠ 0 :=
  fun h => one_ne_zero (by have hi := congrFun h i; rwa [Pi.single_eq_same] at hi)

theorem dihedral_closure_induction {m : ℕ} (P : DihedralGroup m → Prop)
    (h0 : P (.sr 0)) (h1 : P (.sr 1)) (hone : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b)) (g : DihedralGroup m) : P g := by
  set S := Submonoid.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup m))
  have hs0 : DihedralGroup.sr 0 ∈ S := Submonoid.subset_closure (by simp)
  have hs1 : DihedralGroup.sr 1 ∈ S := Submonoid.subset_closure (by simp)
  have hr1 : DihedralGroup.r 1 ∈ S := by
    rw [show (DihedralGroup.r 1 : DihedralGroup m) = .sr 0 * .sr 1 by
      rw [DihedralGroup.sr_mul_sr, sub_zero]]
    exact S.mul_mem hs0 hs1
  have hrn1 : DihedralGroup.r (-1) ∈ S := by
    rw [show (DihedralGroup.r (-1) : DihedralGroup m) = .sr 1 * .sr 0 by
      rw [DihedralGroup.sr_mul_sr, zero_sub]]
    exact S.mul_mem hs1 hs0
  have hrpow : ∀ (z : ℤ), DihedralGroup.r (z : ZMod m) ∈ S := fun z => by
    rw [← DihedralGroup.r_one_zpow]
    cases z with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using S.pow_mem hr1 n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, DihedralGroup.inv_r]; exact S.pow_mem hrn1 (n + 1)
  have hgS : g ∈ S := by
    cases g with
    | r i => rw [← ZMod.intCast_zmod_cast i]; exact hrpow (ZMod.cast i : ℤ)
    | sr i =>
      rw [show (DihedralGroup.sr i : DihedralGroup m) = .sr 0 * .r i by
        rw [DihedralGroup.sr_mul_r, zero_add], ← ZMod.intCast_zmod_cast i]
      exact S.mul_mem hs0 (hrpow (ZMod.cast i : ℤ))
  induction hgS using Submonoid.closure_induction with
  | mem y hy => rcases hy with rfl | rfl <;> assumption
  | one => exact hone
  | mul a b _ _ ha hb => exact hmul a b ha hb

private lemma monoidHom_ext_dihedral {M : Type*} [Monoid M] {m : ℕ} {f g : DihedralGroup m →* M}
    (h0 : f (.sr 0) = g (.sr 0)) (h1 : f (.sr 1) = g (.sr 1)) : f = g :=
  MonoidHom.ext fun x => dihedral_closure_induction (fun y => f y = g y) h0 h1 (by simp)
    (fun a b ha hb => by simp [map_mul, ha, hb]) x

theorem isIntertwiningMap_of_sr_zero_sr_one {k : Type*} [CommRing k] {m : ℕ}
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k (DihedralGroup m) V} {σ : Representation k (DihedralGroup m) W}
    (f : V →ₗ[k] W) (h0 : f ∘ₗ ρ (.sr 0) = σ (.sr 0) ∘ₗ f)
    (h1 : f ∘ₗ ρ (.sr 1) = σ (.sr 1) ∘ₗ f) (g : DihedralGroup m) : f ∘ₗ ρ g = σ g ∘ₗ f := by
  refine dihedral_closure_induction (fun y => f ∘ₗ ρ y = σ y ∘ₗ f) h0 h1
    (by simp [Module.End.one_eq_id]) (fun a b ha hb => ?_) g
  rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc]

private lemma dihedralHom_sr_zero {M : Type*} [Monoid M] {m : ℕ} {s t : M}
    (hs : s * s = 1) (ht : t * t = 1) (hn : (s * t) ^ m = 1) :
    TauCeti.dihedralHom hs ht hn (.sr 0) = s := by
  simp only [TauCeti.dihedralHom_sr_units, ZMod.cast_zero, zpow_zero, Units.val_one, mul_one]

private lemma dihedralHom_sr_one {M : Type*} [Monoid M] {m : ℕ} {s t : M}
    (hs : s * s = 1) (ht : t * t = 1) (hn : (s * t) ^ m = 1) :
    TauCeti.dihedralHom hs ht hn (.sr 1) = t := by
  rw [TauCeti.dihedralHom_sr_units]
  set u : Mˣ := ⟨s, s, hs, hs⟩ * ⟨t, t, ht, ht⟩
  have hu_pow : u ^ m = 1 := Units.ext (by simpa [u] using hn)
  have hu_one : u ^ (ZMod.cast (1 : ZMod m) : ℤ) = u := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hm1 : m = 1
      · subst hm1; have hu1 : u = 1 := by simpa using hu_pow
        simp [hu1]
      · have : NeZero m := ⟨hm0⟩; have : Fact (1 < m) := ⟨by omega⟩
        rw [ZMod.cast_eq_val, ZMod.val_one]; simp
  rw [hu_one]; change s * (s * t) = t; rw [← mul_assoc, hs, one_mul]

private lemma dihedralHom_r_one {M : Type*} [Monoid M] {m : ℕ} {s t : M}
    (hs : s * s = 1) (ht : t * t = 1) (hn : (s * t) ^ m = 1) :
    TauCeti.dihedralHom hs ht hn (.r 1) = s * t := by
  rw [show (DihedralGroup.r 1 : DihedralGroup m) = .sr 0 * .sr 1 by
    rw [DihedralGroup.sr_mul_sr, sub_zero], map_mul, dihedralHom_sr_zero, dihedralHom_sr_one]

private def equiv_of_matrices {ρ σ : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ)}
    (P Q : Matrix (Fin 2) (Fin 2) ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (h0 : P.toLin' ∘ₗ ρ (.sr 0) = σ (.sr 0) ∘ₗ P.toLin')
    (h1 : P.toLin' ∘ₗ ρ (.sr 1) = σ (.sr 1) ∘ₗ P.toLin') : ρ.Equiv σ :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap P.toLin' Q.toLin'
      (by rw [← Matrix.toLin'_mul, hPQ, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hQP, Matrix.toLin'_one]))
    (isIntertwiningMap_of_sr_zero_sr_one _ h0 h1)

/-- The one-dimensional subrepresentation of `DihedralGroup 0` spanned by a common eigenvector
`u` of `sr 0` and `sr 1`. -/
def spanSingletonSubrep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (DihedralGroup 0) V}
    (u : V) {ε₀ ε₁ : ℂ} (h0 : ρ (.sr 0) u = ε₀ • u) (h1 : ρ (.sr 1) u = ε₁ • u) :
    Subrepresentation ρ where
  toSubmodule := Submodule.span ℂ {u}
  apply_mem_toSubmodule g v hv := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hg : ∀ (k : DihedralGroup 0) (w : V),
        w ∈ Submodule.span ℂ {u} → ρ k w ∈ Submodule.span ℂ {u} :=
      dihedral_closure_induction
        (fun k => ∀ w ∈ Submodule.span ℂ {u}, ρ k w ∈ Submodule.span ℂ {u})
        (fun w hw => by
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
          rw [map_smul, h0, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (fun w hw => by
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
          rw [map_smul, h1, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (fun w hw => by simpa using hw)
        (fun a₁ a₂ ha1 ha2 w hw => by rw [map_mul, mul_apply_eq_comp]; exact ha1 _ (ha2 w hw))
    rw [map_smul]; exact Submodule.smul_mem _ a (hg g u (Submodule.subset_span rfl))

theorem spanSingletonSubrep_toSubmodule {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (DihedralGroup 0) V}
    (u : V) {ε₀ ε₁ : ℂ} (h0 : ρ (.sr 0) u = ε₀ • u) (h1 : ρ (.sr 1) u = ε₁ • u) :
    (spanSingletonSubrep u h0 h1).toSubmodule = Submodule.span ℂ {u} := by rfl

/-! ### One-Dimensional Characters -/

/-- The trivial one-dimensional complex representation of `DihedralGroup 0`. -/
@[expose] def trivRepInf : Representation ℂ (DihedralGroup 0) ℂ := trivRepFin 0

/-- Definitional equality relating `trivRepInf` to `trivRepFin 0`. -/
theorem trivRepInf_def : trivRepInf = trivRepFin 0 := rfl

@[simp] theorem trivRepInf_apply (g : DihedralGroup 0) (z : ℂ) : trivRepInf g z = z := rfl

instance isIrreducible_trivRepInf : trivRepInf.IsIrreducible := isIrreducible_trivRepFin 0

/-- The sign representation of `DihedralGroup 0`, sending both reflections `sr 0` and `sr 1`
to `-1`. -/
@[expose] def signRepInf : Representation ℂ (DihedralGroup 0) ℂ := signRepFin 0

/-- Definitional equality relating `signRepInf` to `signRepFin 0`. -/
theorem signRepInf_def : signRepInf = signRepFin 0 := rfl

@[simp] theorem signRepInf_sr_zero : signRepInf (.sr 0) = -1 := signRepFin_sr_zero 0
@[simp] theorem signRepInf_sr_one : signRepInf (.sr 1) = -1 := signRepFin_sr_one 0
@[simp] theorem signRepInf_r (i : ZMod 0) (z : ℂ) : signRepInf (.r i) z = z := signRepFin_r 0 i z
@[simp] theorem signRepInf_sr (i : ZMod 0) (z : ℂ) : signRepInf (.sr i) z = -z :=
  signRepFin_sr 0 i z

instance isIrreducible_signRepInf : signRepInf.IsIrreducible := isIrreducible_signRepFin 0

/-- The mixed sign character of `DihedralGroup 0` sending `sr 0 ↦ -1` and `sr 1 ↦ 1`. -/
@[expose] def signLeftRepInf : Representation ℂ (DihedralGroup 0) ℂ :=
  signLeftRepFin (by decide : Even 0)

/-- Definitional equality relating `signLeftRepInf` to `signLeftRepFin`. -/
theorem signLeftRepInf_def : signLeftRepInf = signLeftRepFin (by decide : Even 0) := rfl

@[simp] theorem signLeftRepInf_sr_zero : signLeftRepInf (.sr 0) = -1 :=
  signLeftRepFin_sr_zero (by decide : Even 0)

@[simp] theorem signLeftRepInf_sr_one : signLeftRepInf (.sr 1) = 1 :=
  signLeftRepFin_sr_one (by decide : Even 0)

@[simp] theorem signLeftRepInf_r_one : signLeftRepInf (.r 1) = -1 :=
  signLeftRepFin_r_one (by decide : Even 0)

@[simp] theorem signLeftRepInf_r (i : ZMod 0) (z : ℂ) :
    signLeftRepInf (.r i) z = (-1 : ℂ) ^ (ZMod.cast i : ℤ) * z := by
  simp [signLeftRepInf]

@[simp] theorem signLeftRepInf_sr (i : ZMod 0) (z : ℂ) :
    signLeftRepInf (.sr i) z = -((-1 : ℂ) ^ (ZMod.cast i : ℤ) * z) := by
  simp [signLeftRepInf]

instance isIrreducible_signLeftRepInf : signLeftRepInf.IsIrreducible :=
  isIrreducible_signLeftRepFin (by decide : Even 0)

/-- The mixed sign character of `DihedralGroup 0` sending `sr 0 ↦ 1` and `sr 1 ↦ -1`. -/
@[expose] def signRightRepInf : Representation ℂ (DihedralGroup 0) ℂ :=
  signRightRepFin (by decide : Even 0)

/-- Definitional equality relating `signRightRepInf` to `signRightRepFin`. -/
theorem signRightRepInf_def : signRightRepInf = signRightRepFin (by decide : Even 0) := rfl

@[simp] theorem signRightRepInf_sr_zero : signRightRepInf (.sr 0) = 1 :=
  signRightRepFin_sr_zero (by decide : Even 0)

@[simp] theorem signRightRepInf_sr_one : signRightRepInf (.sr 1) = -1 :=
  signRightRepFin_sr_one (by decide : Even 0)

@[simp] theorem signRightRepInf_r_one : signRightRepInf (.r 1) = -1 :=
  signRightRepFin_r_one (by decide : Even 0)

@[simp] theorem signRightRepInf_r (i : ZMod 0) (z : ℂ) :
    signRightRepInf (.r i) z = (-1 : ℂ) ^ (ZMod.cast i : ℤ) * z := by
  simp [signRightRepInf]

@[simp] theorem signRightRepInf_sr (i : ZMod 0) (z : ℂ) :
    signRightRepInf (.sr i) z = (-1 : ℂ) ^ (ZMod.cast i : ℤ) * z := by
  simp [signRightRepInf]

instance isIrreducible_signRightRepInf : signRightRepInf.IsIrreducible :=
  isIrreducible_signRightRepFin (by decide : Even 0)


/-! ### The Two-Parameter Family `varrhoXY` -/

/-- Matrix of the reflection `sr 0` in `varrhoXY x y`. -/
@[expose] def varrhoXYMatR (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => -1 | 0, 1 => x | 1, 0 => 0 | 1, 1 => 1

/-- Definitional entry formula for `varrhoXYMatR`. -/
theorem varrhoXYMatR_def (x : ℂ) :
    varrhoXYMatR x = Matrix.of fun i j : Fin 2 =>
      match i, j with | 0, 0 => -1 | 0, 1 => x | 1, 0 => 0 | 1, 1 => 1 := rfl

@[simp] theorem varrhoXYMatR_zero_zero (x : ℂ) : varrhoXYMatR x 0 0 = -1 := rfl
@[simp] theorem varrhoXYMatR_zero_one (x : ℂ) : varrhoXYMatR x 0 1 = x := rfl
@[simp] theorem varrhoXYMatR_one_zero (x : ℂ) : varrhoXYMatR x 1 0 = 0 := rfl
@[simp] theorem varrhoXYMatR_one_one (x : ℂ) : varrhoXYMatR x 1 1 = 1 := rfl

/-- Matrix of the reflection `sr 1` in `varrhoXY x y`. -/
@[expose] def varrhoXYMatT (y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => y | 1, 1 => -1

/-- Definitional entry formula for `varrhoXYMatT`. -/
theorem varrhoXYMatT_def (y : ℂ) :
    varrhoXYMatT y = Matrix.of fun i j : Fin 2 =>
      match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => y | 1, 1 => -1 := rfl

@[simp] theorem varrhoXYMatT_zero_zero (y : ℂ) : varrhoXYMatT y 0 0 = 1 := rfl
@[simp] theorem varrhoXYMatT_zero_one (y : ℂ) : varrhoXYMatT y 0 1 = 0 := rfl
@[simp] theorem varrhoXYMatT_one_zero (y : ℂ) : varrhoXYMatT y 1 0 = y := rfl
@[simp] theorem varrhoXYMatT_one_one (y : ℂ) : varrhoXYMatT y 1 1 = -1 := rfl

theorem varrhoXYMatR_mul_self (x : ℂ) : varrhoXYMatR x * varrhoXYMatR x = 1 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem varrhoXYMatT_mul_self (y : ℂ) : varrhoXYMatT y * varrhoXYMatT y = 1 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The two-dimensional representation `ϱ_{x,y}` of `DihedralGroup 0` on `Fin 2 → ℂ` sending
`sr 0 ↦ [[-1, x], [0, 1]]` and `sr 1 ↦ [[1, 0], [y, -1]]`. -/
def varrhoXY (x y : ℂ) : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ) :=
  TauCeti.dihedralHom (n := 0) (s := (varrhoXYMatR x).toLin') (t := (varrhoXYMatT y).toLin')
    (by rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, varrhoXYMatR_mul_self,
      Matrix.toLin'_one]; rfl)
    (by rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, varrhoXYMatT_mul_self,
      Matrix.toLin'_one]; rfl)
    (pow_zero _)

@[simp] theorem varrhoXY_sr_zero (x y : ℂ) :
    varrhoXY x y (.sr 0) = (varrhoXYMatR x).toLin' := dihedralHom_sr_zero _ _ _

@[simp] theorem varrhoXY_sr_one (x y : ℂ) :
    varrhoXY x y (.sr 1) = (varrhoXYMatT y).toLin' := dihedralHom_sr_one _ _ _

@[simp] theorem varrhoXY_r_one (x y : ℂ) :
    varrhoXY x y (.r 1) = (varrhoXYMatR x * varrhoXYMatT y).toLin' := by
  rw [varrhoXY, dihedralHom_r_one, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]

theorem varrhoXY_sr_zero_apply (x y : ℂ) (v : Fin 2 → ℂ) :
    varrhoXY x y (.sr 0) v = ![-v 0 + x * v 1, v 1] := by
  refine funext_fin_two ?_ ?_ <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem varrhoXY_sr_one_apply (x y : ℂ) (v : Fin 2 → ℂ) :
    varrhoXY x y (.sr 1) v = ![v 0, y * v 0 - v 1] := by
  refine funext_fin_two ?_ ?_
  · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem varrhoXY_sr_zero_single_zero (x y : ℂ) :
    varrhoXY x y (.sr 0) (Pi.single 0 1) = -(Pi.single 0 1) := by
  rw [varrhoXY_sr_zero_apply]; refine funext_fin_two ?_ ?_ <;> simp

theorem varrhoXY_sr_zero_single_one (x y : ℂ) :
    varrhoXY x y (.sr 0) (Pi.single 1 1) = x • Pi.single 0 1 + Pi.single 1 1 := by
  rw [varrhoXY_sr_zero_apply]; refine funext_fin_two ?_ ?_ <;> simp

theorem varrhoXY_sr_one_single_zero (x y : ℂ) :
    varrhoXY x y (.sr 1) (Pi.single 0 1) = Pi.single 0 1 + y • Pi.single 1 1 := by
  rw [varrhoXY_sr_one_apply]; refine funext_fin_two ?_ ?_ <;> simp

theorem varrhoXY_sr_one_single_one (x y : ℂ) :
    varrhoXY x y (.sr 1) (Pi.single 1 1) = -(Pi.single 1 1) := by
  rw [varrhoXY_sr_one_apply]; refine funext_fin_two ?_ ?_ <;> simp

/-- Trace of `varrhoXY x y (.r 1)` equals `x * y - 2`. -/
theorem varrhoXY_r_one_trace (x y : ℂ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (varrhoXY x y (.r 1)) = x * y - 2 := by
  rw [varrhoXY_r_one, Matrix.trace_toLin'_eq, Matrix.trace]
  simp [Fin.sum_univ_two, Matrix.mul_apply]; ring

/-- The `+1`-eigenspace of `sr 0` under `varrhoXY x y` is spanned by `![x, 2]`. -/
theorem ker_varrhoXY_sr_zero_sub_one_eq_span (x y : ℂ) :
    LinearMap.ker (varrhoXY x y (.sr 0) - 1) = Submodule.span ℂ {![x, 2]} := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
    varrhoXY_sr_zero_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hv0 : -v 0 + x * v 1 = v 0 := by simpa using congrFun hv 0
    refine ⟨v 1 / 2, funext_fin_two (by simp; linear_combination hv0 / 2) (by simp)⟩
  · rintro ⟨a, rfl⟩; refine funext_fin_two (by simp; ring) (by simp)

/-- The `+1`-eigenspace of `sr 1` under `varrhoXY x y` is spanned by `![2, y]`. -/
theorem ker_varrhoXY_sr_one_sub_one_eq_span (x y : ℂ) :
    LinearMap.ker (varrhoXY x y (.sr 1) - 1) = Submodule.span ℂ {![2, y]} := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
    varrhoXY_sr_one_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hv1 : y * v 0 - v 1 = v 1 := by simpa using congrFun hv 1
    refine ⟨v 0 / 2, funext_fin_two (by simp) (by simp; linear_combination hv1 / 2)⟩
  · rintro ⟨a, rfl⟩; refine funext_fin_two (by simp) (by simp; ring)

/-- The `+1`-eigenspace of `sr 0` under `varrhoXY x y` has dimension `1`. -/
theorem ker_varrhoXY_sr_zero_sub_one_finrank (x y : ℂ) :
    Module.finrank ℂ (LinearMap.ker (varrhoXY x y (.sr 0) - 1)) = 1 := by
  rw [ker_varrhoXY_sr_zero_sub_one_eq_span, finrank_span_singleton]
  intro h0; simpa using congrFun h0 1

/-- The `+1`-eigenspace of `sr 1` under `varrhoXY x y` has dimension `1`. -/
theorem ker_varrhoXY_sr_one_sub_one_finrank (x y : ℂ) :
    Module.finrank ℂ (LinearMap.ker (varrhoXY x y (.sr 1) - 1)) = 1 := by
  rw [ker_varrhoXY_sr_one_sub_one_eq_span, finrank_span_singleton]
  intro h0; simpa using congrFun h0 0

/-! ### Distinguished Models and Quotient Factorization -/

/-- A fixed choice of complex square root `u = canonicalSqrt z` with `u ^ 2 = z` such that
`canonicalSqrt r = (Real.sqrt r : ℂ)` when `r : ℝ` satisfies `0 ≤ r`. -/
noncomputable def canonicalSqrt (z : ℂ) : ℂ :=
  if 0 ≤ z.re ∧ z.im = 0 then (Real.sqrt z.re : ℂ)
  else Classical.choose (IsAlgClosed.exists_pow_nat_eq z zero_lt_two)

theorem canonicalSqrt_sq (z : ℂ) : canonicalSqrt z ^ 2 = z := by
  unfold canonicalSqrt
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h.1]; exact Complex.ext rfl h.2.symm
  · exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq z zero_lt_two)

@[simp] theorem canonicalSqrt_zero : canonicalSqrt 0 = 0 := by simp [canonicalSqrt]

theorem canonicalSqrt_ne_zero_iff (z : ℂ) : canonicalSqrt z ≠ 0 ↔ z ≠ 0 := by
  constructor
  · intro hz h0; subst h0; exact hz canonicalSqrt_zero
  · intro hz h0; apply hz; rw [← canonicalSqrt_sq z, h0, zero_pow two_ne_zero]

theorem canonicalSqrt_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    canonicalSqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  simp [canonicalSqrt, hr]

theorem canonicalSqrt_pos_of_pos {r : ℝ} (hr : 0 < r) :
    0 < (canonicalSqrt (r : ℂ)).re ∧ (canonicalSqrt (r : ℂ)).im = 0 := by
  rw [canonicalSqrt_of_nonneg hr.le]; exact ⟨Real.sqrt_pos.mpr hr, rfl⟩

theorem canonicalSqrt_four_mul_cos_sq {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    canonicalSqrt (4 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) ^ 2) =
      2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 ≤ (k : ℝ) * Real.pi / m := by positivity
  have hθpi2 : (k : ℝ) * Real.pi / m ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm0 zero_lt_two]
    have hk2 : (2 * k : ℝ) ≤ m := by exact_mod_cast hkm
    nlinarith [Real.pi_pos]
  have hcos : 0 ≤ Real.cos ((k : ℝ) * Real.pi / m) :=
    Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (div_nonneg Real.pi_pos.le
      zero_le_two)).trans hθ0, hθpi2⟩
  have hcast : (4 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) ^ 2) =
      ((4 * Real.cos ((k : ℝ) * Real.pi / m) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, canonicalSqrt_of_nonneg (by positivity)]
  have hsq : 4 * Real.cos ((k : ℝ) * Real.pi / m) ^ 2 =
      (2 * Real.cos ((k : ℝ) * Real.pi / m)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]; push_cast; ring

/-- The normalized two-dimensional representation `ϱ_z := ϱ_{u,u}` (`u = canonicalSqrt z`) of
`DihedralGroup 0`. -/
@[expose] noncomputable def varrhoZ (z : ℂ) : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ) :=
  varrhoXY (canonicalSqrt z) (canonicalSqrt z)

theorem varrhoZ_def (z : ℂ) : varrhoZ z = varrhoXY (canonicalSqrt z) (canonicalSqrt z) := rfl

/-- The indecomposable degenerate representation `ϱ_r^t := ϱ_{1,0}` of `DihedralGroup 0`. -/
@[expose] def varrhoRT : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ) := varrhoXY 1 0

theorem varrhoRT_def : varrhoRT = varrhoXY 1 0 := rfl

@[simp] theorem varrhoRT_sr_zero : varrhoRT (.sr 0) = (varrhoXYMatR 1).toLin' :=
  varrhoXY_sr_zero 1 0

@[simp] theorem varrhoRT_sr_one : varrhoRT (.sr 1) = (varrhoXYMatT 0).toLin' :=
  varrhoXY_sr_one 1 0

@[simp] theorem varrhoRT_r_one :
    varrhoRT (.r 1) = (varrhoXYMatR 1 * varrhoXYMatT 0).toLin' := varrhoXY_r_one 1 0

/-- The indecomposable degenerate representation `ϱ_t^r := ϱ_{0,1}` of `DihedralGroup 0`. -/
@[expose] def varrhoTR : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ) := varrhoXY 0 1

theorem varrhoTR_def : varrhoTR = varrhoXY 0 1 := rfl

@[simp] theorem varrhoTR_sr_zero : varrhoTR (.sr 0) = (varrhoXYMatR 0).toLin' :=
  varrhoXY_sr_zero 0 1

@[simp] theorem varrhoTR_sr_one : varrhoTR (.sr 1) = (varrhoXYMatT 1).toLin' :=
  varrhoXY_sr_one 0 1

@[simp] theorem varrhoTR_r_one :
    varrhoTR (.r 1) = (varrhoXYMatR 0 * varrhoXYMatT 1).toLin' := varrhoXY_r_one 0 1

/-- Matrix of `sr 0` in the exotic representation `varrhoExotic`. -/
@[expose] def varrhoExoticMatR : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

/-- Matrix of `sr 1` in the exotic representation `varrhoExotic`. -/
@[expose] def varrhoExoticMatT : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

@[simp] theorem varrhoExoticMatR_zero_zero : varrhoExoticMatR 0 0 = -1 := rfl
@[simp] theorem varrhoExoticMatR_zero_one : varrhoExoticMatR 0 1 = 0 := rfl
@[simp] theorem varrhoExoticMatR_one_zero : varrhoExoticMatR 1 0 = 0 := rfl
@[simp] theorem varrhoExoticMatR_one_one : varrhoExoticMatR 1 1 = 1 := rfl

@[simp] theorem varrhoExoticMatT_zero_zero : varrhoExoticMatT 0 0 = -1 := rfl
@[simp] theorem varrhoExoticMatT_zero_one : varrhoExoticMatT 0 1 = 1 := rfl
@[simp] theorem varrhoExoticMatT_one_zero : varrhoExoticMatT 1 0 = 0 := rfl
@[simp] theorem varrhoExoticMatT_one_one : varrhoExoticMatT 1 1 = 1 := rfl

theorem varrhoExoticMatR_mul_self : varrhoExoticMatR * varrhoExoticMatR = 1 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem varrhoExoticMatT_mul_self : varrhoExoticMatT * varrhoExoticMatT = 1 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The exotic two-dimensional indecomposable representation `ϱ_ε^1` of `DihedralGroup 0`
sending `sr 0 ↦ [[-1, 0], [0, 1]]` and `sr 1 ↦ [[-1, 1], [0, 1]]`. -/
def varrhoExotic : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ) :=
  TauCeti.dihedralHom (n := 0) (s := varrhoExoticMatR.toLin') (t := varrhoExoticMatT.toLin')
    (by rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, varrhoExoticMatR_mul_self,
      Matrix.toLin'_one]; rfl)
    (by rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, varrhoExoticMatT_mul_self,
      Matrix.toLin'_one]; rfl)
    (pow_zero _)

@[simp] theorem varrhoExotic_sr_zero : varrhoExotic (.sr 0) = varrhoExoticMatR.toLin' :=
  dihedralHom_sr_zero _ _ _

@[simp] theorem varrhoExotic_sr_one : varrhoExotic (.sr 1) = varrhoExoticMatT.toLin' :=
  dihedralHom_sr_one _ _ _

@[simp] theorem varrhoExotic_r_one :
    varrhoExotic (.r 1) = (varrhoExoticMatR * varrhoExoticMatT).toLin' := by
  rw [varrhoExotic, dihedralHom_r_one, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]

theorem varrhoExotic_sr_zero_apply (v : Fin 2 → ℂ) : varrhoExotic (.sr 0) v = ![-v 0, v 1] := by
  refine funext_fin_two ?_ ?_ <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem varrhoExotic_sr_one_apply (v : Fin 2 → ℂ) :
    varrhoExotic (.sr 1) v = ![-v 0 + v 1, v 1] := by
  refine funext_fin_two ?_ ?_ <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The canonical quotient homomorphism `DihedralGroup 0 →* DihedralGroup m` sending
`sr 0 ↦ sr 0` and `sr 1 ↦ sr 1`. -/
def dihedralInfToFinHom (m : ℕ) : DihedralGroup 0 →* DihedralGroup m :=
  TauCeti.dihedralHom (n := 0) (s := DihedralGroup.sr (0 : ZMod m))
    (t := DihedralGroup.sr (1 : ZMod m))
    (DihedralGroup.sr_mul_self 0) (DihedralGroup.sr_mul_self 1) (pow_zero _)

@[simp] theorem dihedralInfToFinHom_sr_zero (m : ℕ) :
    dihedralInfToFinHom m (.sr 0) = .sr 0 := dihedralHom_sr_zero _ _ _

@[simp] theorem dihedralInfToFinHom_sr_one (m : ℕ) :
    dihedralInfToFinHom m (.sr 1) = .sr 1 := dihedralHom_sr_one _ _ _

@[simp] theorem dihedralInfToFinHom_r_one (m : ℕ) :
    dihedralInfToFinHom m (.r 1) = .r 1 := by
  rw [dihedralInfToFinHom, dihedralHom_r_one, DihedralGroup.sr_mul_sr, sub_zero]

theorem dihedralInfToFinHom_r (m : ℕ) (i : ℤ) :
    dihedralInfToFinHom m (.r (i : ZMod 0)) = .r (i : ZMod m) := by
  have hr : (DihedralGroup.r (i : ZMod 0) : DihedralGroup 0) = (.r 1 : DihedralGroup 0) ^ i :=
    (DihedralGroup.r_one_zpow (n := 0) i).symm
  rw [hr, map_zpow, dihedralInfToFinHom_r_one, DihedralGroup.r_one_zpow]

theorem dihedralInfToFinHom_sr (m : ℕ) (i : ℤ) :
    dihedralInfToFinHom m (.sr (i : ZMod 0)) = .sr (i : ZMod m) := by
  let i₀ : ZMod 0 := (i : ZMod 0)
  have hsr : (DihedralGroup.sr i₀ : DihedralGroup 0) = .sr 0 * .r i₀ := by
    rw [DihedralGroup.sr_mul_r 0 i₀, zero_add]
  change dihedralInfToFinHom m (.sr i₀) = _
  rw [hsr, map_mul, dihedralInfToFinHom_sr_zero, dihedralInfToFinHom_r,
    DihedralGroup.sr_mul_r (0 : ZMod m) (i : ZMod m), zero_add]

/-- The quotient homomorphism `dihedralInfToFinHom m` is surjective. -/
theorem dihedralInfToFinHom_surjective (m : ℕ) :
    Function.Surjective (dihedralInfToFinHom m) := by
  rintro (j | j)
  · exact ⟨.r ((ZMod.cast j : ℤ) : ZMod 0), by
      rw [dihedralInfToFinHom_r, ZMod.intCast_zmod_cast]⟩
  · exact ⟨.sr ((ZMod.cast j : ℤ) : ZMod 0), by
      rw [dihedralInfToFinHom_sr, ZMod.intCast_zmod_cast]⟩

/-- For `1 ≤ k` and `2 * k < m`, `varrhoZ (4 * cos²(k π / m))` factors through `DihedralGroup m`
via `rhoK m k`. -/
theorem varrhoZ_four_mul_cos_sq_eq_rhoK_comp {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m) :
    varrhoZ (4 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) ^ 2) =
      (rhoK m k hk hkm.le).comp (dihedralInfToFinHom m) := by
  have hsqrt := canonicalSqrt_four_mul_cos_sq hk hkm.le
  refine monoidHom_ext_dihedral ?_ ?_
  · change varrhoZ _ (.sr 0) = rhoK m k hk hkm.le (dihedralInfToFinHom m (.sr 0))
    rw [dihedralInfToFinHom_sr_zero, rhoK_sr_zero, varrhoZ_def, varrhoXY_sr_zero, hsqrt]; congr 1
  · change varrhoZ _ (.sr 1) = rhoK m k hk hkm.le (dihedralInfToFinHom m (.sr 1))
    rw [dihedralInfToFinHom_sr_one, rhoK_sr_one, varrhoZ_def, varrhoXY_sr_one, hsqrt]; congr 1

/-! ### Equivalence, Irreducibility, and Degenerate Structures (`varrhoXY`) -/

private lemma equiv_varrhoXY_of_diag {x y x' y' a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : a * x = b * x') (h1 : b * y = a * y') :
    Nonempty ((varrhoXY x y).Equiv (varrhoXY x' y')) := by
  refine ⟨equiv_of_matrices (Matrix.diagonal ![a, b]) (Matrix.diagonal ![a⁻¹, b⁻¹]) ?_ ?_ ?_ ?_⟩
  · refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [ha, hb]
  · refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [ha, hb]
  · rw [varrhoXY_sr_zero, varrhoXY_sr_zero, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    congr 1; refine matrix_fin_two_ext (by simp) ?_ (by simp) (by simp)
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h0.trans (mul_comm _ _)
  · rw [varrhoXY_sr_one, varrhoXY_sr_one, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    congr 1; refine matrix_fin_two_ext (by simp) (by simp) ?_ (by simp)
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h1.trans (mul_comm _ _)

/-- Equivalence criterion for `varrhoXY`: for nonzero parameters, `varrhoXY x y ≃ varrhoXY x' y'`
if and only if `x * y = x' * y'`. -/
theorem varrhoXY_equiv_iff {x y x' y' : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx' : x' ≠ 0) (hy' : y' ≠ 0) :
    Nonempty ((varrhoXY x y).Equiv (varrhoXY x' y')) ↔ x * y = x' * y' := by
  constructor
  · rintro ⟨e⟩
    set P : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix' e.toLinearMap
    have hP_r : P * varrhoXYMatR x = varrhoXYMatR x' * P := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
        ← varrhoXY_sr_zero x y, ← varrhoXY_sr_zero x' y']
      exact e.toIntertwiningMap.isIntertwining' (.sr 0)
    have hP_t : P * varrhoXYMatT y = varrhoXYMatT y' * P := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
        ← varrhoXY_sr_one x y, ← varrhoXY_sr_one x' y']
      exact e.toIntertwiningMap.isIntertwining' (.sr 1)
    have hr00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hP_r
    have hr01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hP_r
    have ht00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hP_t
    have ht10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hP_t
    simp only [Matrix.mul_apply, Fin.sum_univ_two, varrhoXYMatR_zero_zero,
      varrhoXYMatR_zero_one, varrhoXYMatR_one_zero, varrhoXYMatR_one_one,
      varrhoXYMatT_zero_zero, varrhoXYMatT_zero_one, varrhoXYMatT_one_zero,
      varrhoXYMatT_one_one] at hr00 hr01 ht00 ht10
    have hc : P 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hr00 : x' * P 1 0 = 0)).resolve_left hx'
    have hb : P 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination ht00 : P 0 1 * y = 0)).resolve_right hy
    have hax : P 0 0 * x = P 1 1 * x' := by linear_combination hr01 - 2 * hb
    have hdy : P 1 1 * y = P 0 0 * y' := by linear_combination ht10 - 2 * hc
    have hne : ∀ i : Fin 2, P i i ≠ 0 := fun i h0 => by
      have hei : e (Pi.single i 1) = 0 := by
        change e.toLinearMap (Pi.single i 1) = 0
        rw [← Matrix.toLin'_toMatrix' e.toLinearMap, Matrix.toLin'_apply]
        fin_cases i <;> (refine funext_fin_two ?_ ?_ <;>
          simp_all [P, Matrix.mulVec, dotProduct])
      exact single_fin_two_ne_zero i (e.injective (hei.trans e.map_zero.symm))
    have hmul : (P 0 0 * P 1 1) * (x * y) = (P 0 0 * P 1 1) * (x' * y') := by
      calc (P 0 0 * P 1 1) * (x * y) = (P 0 0 * x) * (P 1 1 * y) := by ring
        _ = (P 1 1 * x') * (P 0 0 * y') := by rw [hax, hdy]
        _ = (P 0 0 * P 1 1) * (x' * y') := by ring
    exact mul_left_cancel₀ (mul_ne_zero (hne 0) (hne 1)) hmul
  · intro hxy
    exact equiv_varrhoXY_of_diag (mul_ne_zero hx' hy') (mul_ne_zero hx hy') (by ring)
      (by linear_combination y' * hxy)

/-- A two-dimensional representation possessing a one-dimensional invariant subspace cannot be
irreducible. -/
theorem not_isIrreducible_of_span_subrep
    {ρ : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ)}
    (S : Subrepresentation ρ) (u : Fin 2 → ℂ) (hu0 : u ≠ 0)
    (hspan : S.toSubmodule = Submodule.span ℂ {u}) (hirr : ρ.IsIrreducible) : False := by
  have hbot : S ≠ ⊥ := fun hb => hu0 <| by
    have hm : u ∈ S.toSubmodule := by rw [hspan]; exact Submodule.subset_span rfl
    rwa [hb, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm
  have htop := (hirr.eq_bot_or_eq_top S).resolve_left hbot
  have hfr := congrArg (fun T : Subrepresentation ρ => Module.finrank ℂ T.toSubmodule) htop
  have hle : Module.finrank ℂ S.toSubmodule ≤ 1 := by
    rw [hspan]; exact (finrank_span_le_card ({u} : Set (Fin 2 → ℂ))).trans (by simp)
  rw [Subrepresentation.toSubmodule_top, finrank_top, Module.finrank_fin_fun] at hfr
  omega

/-- Irreducibility criterion for `varrhoXY`: for nonzero `x, y`, `varrhoXY x y` is irreducible if
and only if `x * y ≠ 4`. -/
theorem isIrreducible_varrhoXY_iff {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (varrhoXY x y).IsIrreducible ↔ x * y ≠ 4 := by
  constructor
  · intro hirr hxy
    let U := spanSingletonSubrep (ρ := varrhoXY x y) ![2, y] (ε₀ := 1) (ε₁ := 1)
      (by rw [varrhoXY_sr_zero_apply]; refine funext_fin_two ?_ ?_ <;>
        [simp; simp]; linear_combination hxy)
      (by rw [varrhoXY_sr_one_apply]; refine funext_fin_two (by simp) (by simp; ring))
    exact not_isIrreducible_of_span_subrep U ![2, y] (fun h => by simpa using congrFun h 0) rfl
      hirr
  · intro hne4
    refine ⟨fun U => ?_⟩
    by_cases hbot : U = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      obtain ⟨v, hvU, hv0⟩ := (Submodule.ne_bot_iff U.toSubmodule).mp
        (fun h => hbot (Subrepresentation.toSubmodule_injective h))
      have hv_plus : v 1 • (![x, 2] : Fin 2 → ℂ) ∈ U := by
        have heq : v + varrhoXY x y (.sr 0) v = v 1 • ![x, 2] := by
          rw [varrhoXY_sr_zero_apply]
          exact funext_fin_two (by simp; ring) (by simp; ring)
        rw [← heq]; exact U.toSubmodule.add_mem hvU (U.apply_mem_toSubmodule (.sr 0) hvU)
      have hv_minus : (2 * v 0 - x * v 1) • (Pi.single 0 1 : Fin 2 → ℂ) ∈ U := by
        have heq : v - varrhoXY x y (.sr 0) v = (2 * v 0 - x * v 1) • Pi.single 0 1 := by
          rw [varrhoXY_sr_zero_apply]
          exact funext_fin_two (by simp; ring) (by simp)
        rw [← heq]; exact U.toSubmodule.sub_mem hvU (U.apply_mem_toSubmodule (.sr 0) hvU)
      have h_single0 : Pi.single 0 (1 : ℂ) ∈ U := by
        by_cases hv1 : v 1 = 0
        · have hv0' : v 0 ≠ 0 := fun h0 => hv0 (funext_fin_two h0 hv1)
          exact (U.toSubmodule.smul_mem_iff (by simp [hv1, hv0'])).mp hv_minus
        · have hax2 : (![x, 2] : Fin 2 → ℂ) ∈ U := (U.toSubmodule.smul_mem_iff hv1).mp hv_plus
          have hsub : (![x, 2] : Fin 2 → ℂ) - varrhoXY x y (.sr 1) ![x, 2] =
              (4 - x * y) • Pi.single 1 1 := by
            rw [varrhoXY_sr_one_apply]
            exact funext_fin_two (by simp) (by simp; ring)
          have h1mem : (4 - x * y) • (Pi.single 1 1 : Fin 2 → ℂ) ∈ U := by
            rw [← hsub]; exact U.toSubmodule.sub_mem hax2 (U.apply_mem_toSubmodule (.sr 1) hax2)
          have hs1 : (Pi.single 1 1 : Fin 2 → ℂ) ∈ U :=
            (U.toSubmodule.smul_mem_iff (sub_ne_zero.mpr hne4.symm)).mp h1mem
          have hrem : (![x, 2] : Fin 2 → ℂ) - (2 : ℂ) • Pi.single 1 1 = x • Pi.single 0 1 := by
            refine funext_fin_two ?_ ?_ <;> simp
          have hxmem : x • (Pi.single 0 1 : Fin 2 → ℂ) ∈ U := by
            rw [← hrem]; exact U.toSubmodule.sub_mem hax2 (U.toSubmodule.smul_mem 2 hs1)
          exact (U.toSubmodule.smul_mem_iff hx).mp hxmem
      have h_single1 : Pi.single 1 (1 : ℂ) ∈ U := by
        have hsub : varrhoXY x y (.sr 1) (Pi.single 0 1) - Pi.single 0 1 =
            y • (Pi.single 1 1 : Fin 2 → ℂ) := by rw [varrhoXY_sr_one_single_zero]; module
        have hymem : y • (Pi.single 1 1 : Fin 2 → ℂ) ∈ U := by
          rw [← hsub]; exact U.toSubmodule.sub_mem (U.apply_mem_toSubmodule (.sr 1) h_single0)
            h_single0
        exact (U.toSubmodule.smul_mem_iff hy).mp hymem
      refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun w => ?_)
      rw [show w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 from
        funext_fin_two (by simp) (by simp)]
      exact U.toSubmodule.add_mem (U.toSubmodule.smul_mem _ h_single0)
        (U.toSubmodule.smul_mem _ h_single1)

/-- For nonzero `x`, `varrhoXY x 0` is equivalent to `varrhoRT`. -/
theorem varrhoXY_zero_right_equiv {x : ℂ} (hx : x ≠ 0) :
    Nonempty ((varrhoXY x 0).Equiv varrhoRT) :=
  equiv_varrhoXY_of_diag one_ne_zero hx (by ring) (by ring)

/-- For nonzero `y`, `varrhoXY 0 y` is equivalent to `varrhoTR`. -/
theorem varrhoXY_zero_left_equiv {y : ℂ} (hy : y ≠ 0) :
    Nonempty ((varrhoXY 0 y).Equiv varrhoTR) :=
  equiv_varrhoXY_of_diag hy one_ne_zero (by ring) (by ring)

/-- `varrhoXY 0 0` splits as the direct sum `signLeftRepInf ⊕ signRightRepInf`. -/
theorem varrhoXY_zero_zero_equiv :
    Nonempty ((varrhoXY 0 0).Equiv (signLeftRepInf.prod signRightRepInf)) := by
  refine ⟨Representation.Equiv.mk (LinearEquiv.finTwoArrow ℂ ℂ) fun g => ?_⟩
  refine isIntertwiningMap_of_sr_zero_sr_one (LinearEquiv.finTwoArrow ℂ ℂ).toLinearMap ?_ ?_ g
  · refine LinearMap.ext fun v => ?_
    dsimp [LinearEquiv.finTwoArrow]; rw [varrhoXY_sr_zero_apply]; ext <;> simp
  · refine LinearMap.ext fun v => ?_
    dsimp [LinearEquiv.finTwoArrow]; rw [varrhoXY_sr_one_apply]; ext <;> simp

/-- `varrhoZ 0` splits as the direct sum `signLeftRepInf ⊕ signRightRepInf`. -/
theorem varrhoZ_zero_equiv :
    Nonempty ((varrhoZ 0).Equiv (signLeftRepInf.prod signRightRepInf)) := by
  simpa [varrhoZ_def, canonicalSqrt_zero] using varrhoXY_zero_zero_equiv

end Papers.arxiv_2306_12846
