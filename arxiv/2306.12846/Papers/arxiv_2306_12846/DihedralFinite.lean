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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Irreducible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Finite Dihedral Reflection Representations

This module formalizes the complex representation theory of finite dihedral groups `DihedralGroup m`
(`m ≥ 2`), corresponding to Section 2.1 of Hongsheng Hu, *Reflection Representations of Coxeter
Groups and Homology of Coxeter Graphs* (`arXiv:2306.12846`).

Using Mathlib's generator convention `r := DihedralGroup.sr 0` and `t := DihedralGroup.sr 1`
(so `r * t = DihedralGroup.r 1`), we construct:
* the one-dimensional characters `trivRepFin`, `signRepFin`, and (for even `m`) `signLeftRepFin`
  and `signRightRepFin`;
* the two-dimensional reflection-plane representations `rhoK m k` (`1 ≤ k`, `2 * k ≤ m`) in the
  reflection basis `(Pi.single 0 1, Pi.single 1 1)`, together with their traces, irreducibility
  for `2 * k < m`, direct-sum splitting `signLeftRepFin ⊕ signRightRepFin` at `2 * k = m`, and
  pairwise distinctness;
* Serre's complete classification of irreducible complex representations of `DihedralGroup m` for
  odd and even `m`;
* `+1`-eigenspace dimensions, triviality of simultaneous fixed vectors, Schur's lemma on
  `endSubalgebra`, quotient factorizations
  `dihedralQuotHom : DihedralGroup m →* DihedralGroup (m / d)`, and the one-parameter spaces of
  invariant bilinear and sesquilinear/Hermitian forms.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

/-! ### Dihedral Group Generator and Coordinate Helpers -/

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨n, hn⟩
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma funext_fin_two {α : Type*} {f g : Fin 2 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

private lemma matrix_fin_two_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;> assumption

private lemma mem_submonoid_closure_sr {m : ℕ} (g : DihedralGroup m) :
    g ∈ Submonoid.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup m)) := by
  set S := Submonoid.closure
    ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup m))
  have h0 : DihedralGroup.sr 0 ∈ S := Submonoid.subset_closure (by simp)
  have h1 : DihedralGroup.sr 1 ∈ S := Submonoid.subset_closure (by simp)
  have hr1 : DihedralGroup.r 1 ∈ S := by
    rw [show (DihedralGroup.r 1 : DihedralGroup m) = .sr 0 * .sr 1 by
      rw [DihedralGroup.sr_mul_sr, sub_zero]]
    exact S.mul_mem h0 h1
  have hrneg1 : DihedralGroup.r (-1) ∈ S := by
    rw [show (DihedralGroup.r (-1) : DihedralGroup m) = .sr 1 * .sr 0 by
      rw [DihedralGroup.sr_mul_sr, zero_sub]]
    exact S.mul_mem h1 h0
  have hrpow : ∀ (z : ℤ), DihedralGroup.r (z : ZMod m) ∈ S := fun z => by
    rw [← DihedralGroup.r_one_zpow]
    cases z with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using S.pow_mem hr1 n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, DihedralGroup.inv_r]
      exact S.pow_mem hrneg1 (n + 1)
  cases g with
  | r i => rw [← ZMod.intCast_zmod_cast i]; exact hrpow (ZMod.cast i : ℤ)
  | sr i =>
    have hsr : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    rw [hsr, ← ZMod.intCast_zmod_cast i]
    exact S.mul_mem h0 (hrpow (ZMod.cast i : ℤ))

private lemma dihedral_closure_induction {m : ℕ} (P : DihedralGroup m → Prop)
    (h0 : P (.sr 0)) (h1 : P (.sr 1)) (hone : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b)) (g : DihedralGroup m) : P g := by
  have hx := mem_submonoid_closure_sr g
  induction hx using Submonoid.closure_induction with
  | mem y hy => rcases hy with rfl | rfl <;> assumption
  | one => exact hone
  | mul a b _ _ ha hb => exact hmul a b ha hb

private lemma monoidHom_ext_dihedral {M : Type*} [Monoid M] {m : ℕ} {f g : DihedralGroup m →* M}
    (h0 : f (.sr 0) = g (.sr 0)) (h1 : f (.sr 1) = g (.sr 1)) : f = g :=
  MonoidHom.ext fun x => dihedral_closure_induction (fun y => f y = g y) h0 h1 (by simp)
    (fun a b ha hb => by simp [map_mul, ha, hb]) x

private lemma isIntertwiningMap_of_sr_zero_sr_one {k : Type*} [CommRing k] {m : ℕ}
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k (DihedralGroup m) V} {σ : Representation k (DihedralGroup m) W}
    (f : V →ₗ[k] W) (h0 : f ∘ₗ ρ (.sr 0) = σ (.sr 0) ∘ₗ f)
    (h1 : f ∘ₗ ρ (.sr 1) = σ (.sr 1) ∘ₗ f) (g : DihedralGroup m) :
    f ∘ₗ ρ g = σ g ∘ₗ f := by
  refine dihedral_closure_induction (fun y => f ∘ₗ ρ y = σ y ∘ₗ f) h0 h1
    (by simp [Module.End.one_eq_id]) (fun a b ha hb => ?_) g
  rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc]

private lemma isInvariantForm_of_sr_zero_sr_one {k : Type*} [CommSemiring k] {m : ℕ}
    {V : Type*} [AddCommMonoid V] [Module k V]
    {ρ : Representation k (DihedralGroup m) V} {B : LinearMap.BilinForm k V}
    (h0 : ∀ x y : V, B (ρ (.sr 0) x) (ρ (.sr 0) y) = B x y)
    (h1 : ∀ x y : V, B (ρ (.sr 1) x) (ρ (.sr 1) y) = B x y) :
    TauCeti.Representation.IsInvariantForm ρ B := by
  rw [TauCeti.Representation.isInvariantForm_iff]
  intro g
  refine dihedral_closure_induction (fun y => ∀ u v : V, B (ρ y u) (ρ y v) = B u v)
    h0 h1 (by simp) (fun a b ha hb u v => ?_) g
  simp only [map_mul, mul_apply_eq_comp, ha (ρ b u) (ρ b v), hb u v]

private lemma isInvariantSesqForm_of_sr_zero_sr_one {R : Type*} [CommSemiring R] [StarRing R]
    {m : ℕ} {V : Type*} [AddCommMonoid V] [Module R V]
    {ρ : Representation R (DihedralGroup m) V} {H : V →ₗ⋆[R] V →ₗ[R] R}
    (h0 : ∀ x y : V, H (ρ (.sr 0) x) (ρ (.sr 0) y) = H x y)
    (h1 : ∀ x y : V, H (ρ (.sr 1) x) (ρ (.sr 1) y) = H x y) :
    Representation.IsInvariantSesqForm ρ H := by
  rw [Representation.isInvariantSesqForm_iff]
  intro g
  refine dihedral_closure_induction (fun y => ∀ u v : V, H (ρ y u) (ρ y v) = H u v)
    h0 h1 (by simp) (fun a b ha hb u v => ?_) g
  simp only [map_mul, mul_apply_eq_comp, ha (ρ b u) (ρ b v), hb u v]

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
        rw [hu1, one_zpow]
      · have : NeZero m := ⟨hm0⟩; have : Fact (1 < m) := ⟨by omega⟩
        rw [ZMod.cast_eq_val, ZMod.val_one]; simp
  rw [hu_one]; change s * (s * t) = t; rw [← mul_assoc, hs, one_mul]

private lemma dihedralHom_r_one {M : Type*} [Monoid M] {m : ℕ} {s t : M}
    (hs : s * s = 1) (ht : t * t = 1) (hn : (s * t) ^ m = 1) :
    TauCeti.dihedralHom hs ht hn (.r 1) = s * t := by
  rw [show (DihedralGroup.r 1 : DihedralGroup m) = .sr 0 * .sr 1 by
    rw [DihedralGroup.sr_mul_sr, sub_zero]]
  rw [map_mul, dihedralHom_sr_zero, dihedralHom_sr_one]

private lemma neg_one_end_zpow_apply (k : ℤ) (z : ℂ) :
    (((-1 : (Module.End ℂ ℂ)ˣ) ^ k : (Module.End ℂ ℂ)ˣ) : Module.End ℂ ℂ) z =
      (-1 : ℂ) ^ k * z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Units.val_mul, mul_apply_eq_comp, Units.val_neg, Units.val_one,
      LinearMap.neg_apply, one_apply_eq_self, map_neg, ih, zpow_add₀ (by norm_num), zpow_one]
    ring
  | pred n ih =>
    have hinv : ((-1 : (Module.End ℂ ℂ)ˣ)⁻¹ : (Module.End ℂ ℂ)ˣ) = -1 := by
      rw [inv_eq_iff_mul_eq_one, neg_mul_neg, one_mul]
    rw [zpow_sub, zpow_one, Units.val_mul, hinv, mul_apply_eq_comp, Units.val_neg,
      Units.val_one, LinearMap.neg_apply, one_apply_eq_self, map_neg, ih,
      zpow_sub₀ (by norm_num), zpow_one]
    norm_num; ring

/-! ### One-Dimensional Characters -/

/-- The trivial one-dimensional complex representation of `DihedralGroup m`. -/
@[expose] def trivRepFin (m : ℕ) : Representation ℂ (DihedralGroup m) ℂ :=
  Representation.trivial ℂ (DihedralGroup m) ℂ

/-- Definitional characterization of `trivRepFin`. -/
theorem trivRepFin_def (m : ℕ) :
    trivRepFin m = Representation.trivial ℂ (DihedralGroup m) ℂ := rfl

@[simp] theorem trivRepFin_apply (m : ℕ) (g : DihedralGroup m) (z : ℂ) :
    trivRepFin m g z = z := rfl

instance isIrreducible_trivRepFin (m : ℕ) : (trivRepFin m).IsIrreducible :=
  Representation.isIrreducible_trivial_self

/-- The sign representation of `DihedralGroup m`, sending both reflections `sr 0` and `sr 1` to
`-1`. -/
def signRepFin (m : ℕ) : Representation ℂ (DihedralGroup m) ℂ :=
  TauCeti.dihedralHom (s := (-1 : Module.End ℂ ℂ)) (t := (-1 : Module.End ℂ ℂ))
    (by simp) (by simp) (by simp)

@[simp] theorem signRepFin_sr_zero (m : ℕ) : signRepFin m (.sr 0) = -1 :=
  dihedralHom_sr_zero (s := (-1 : Module.End ℂ ℂ)) (t := -1) _ _ _

@[simp] theorem signRepFin_sr_one (m : ℕ) : signRepFin m (.sr 1) = -1 :=
  dihedralHom_sr_one (s := (-1 : Module.End ℂ ℂ)) (t := -1) _ _ _

@[simp] theorem signRepFin_r (m : ℕ) (i : ZMod m) (z : ℂ) : signRepFin m (.r i) z = z := by
  have hunit : (⟨(-1 : Module.End ℂ ℂ), -1, by simp, by simp⟩ : (Module.End ℂ ℂ)ˣ) *
      ⟨-1, -1, by simp, by simp⟩ = 1 := Units.ext (by simp)
  rw [signRepFin, TauCeti.dihedralHom_r_units, hunit, one_zpow, Units.val_one, one_apply_eq_self]

@[simp] theorem signRepFin_sr (m : ℕ) (i : ZMod m) (z : ℂ) : signRepFin m (.sr i) z = -z := by
  have hunit : (⟨(-1 : Module.End ℂ ℂ), -1, by simp, by simp⟩ : (Module.End ℂ ℂ)ˣ) *
      ⟨-1, -1, by simp, by simp⟩ = 1 := Units.ext (by simp)
  rw [signRepFin, TauCeti.dihedralHom_sr_units, hunit, one_zpow, Units.val_one, mul_one,
    LinearMap.neg_apply, one_apply_eq_self]

instance isIrreducible_signRepFin (m : ℕ) : (signRepFin m).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

/-- For even `m`, the mixed sign character of `DihedralGroup m` sending `sr 0 ↦ -1` and
`sr 1 ↦ 1`. -/
def signLeftRepFin {m : ℕ} (hm : Even m) : Representation ℂ (DihedralGroup m) ℂ :=
  TauCeti.dihedralHom (s := (-1 : Module.End ℂ ℂ)) (t := (1 : Module.End ℂ ℂ))
    (by simp) (by simp) (by rw [mul_one]; exact hm.neg_one_pow)

@[simp] theorem signLeftRepFin_sr_zero {m : ℕ} (hm : Even m) : signLeftRepFin hm (.sr 0) = -1 :=
  dihedralHom_sr_zero (s := (-1 : Module.End ℂ ℂ)) (t := 1) _ _ _

@[simp] theorem signLeftRepFin_sr_one {m : ℕ} (hm : Even m) : signLeftRepFin hm (.sr 1) = 1 :=
  dihedralHom_sr_one (s := (-1 : Module.End ℂ ℂ)) (t := 1) _ _ _

@[simp] theorem signLeftRepFin_r_one {m : ℕ} (hm : Even m) : signLeftRepFin hm (.r 1) = -1 := by
  rw [signLeftRepFin, dihedralHom_r_one, mul_one]

@[simp] theorem signLeftRepFin_r {m : ℕ} (hm : Even m) (i : ZMod m) (z : ℂ) :
    signLeftRepFin hm (.r i) z = (-1 : ℂ) ^ (ZMod.cast i : ℤ) * z := by
  have hunit : (⟨(-1 : Module.End ℂ ℂ), -1, by simp, by simp⟩ : (Module.End ℂ ℂ)ˣ) *
      ⟨1, 1, by simp, by simp⟩ = -1 := Units.ext (by simp)
  rw [signLeftRepFin, TauCeti.dihedralHom_r_units, hunit]
  exact neg_one_end_zpow_apply (ZMod.cast i : ℤ) z

@[simp] theorem signLeftRepFin_sr {m : ℕ} (hm : Even m) (i : ZMod m) (z : ℂ) :
    signLeftRepFin hm (.sr i) z = -((-1 : ℂ) ^ (ZMod.cast i : ℤ) * z) := by
  have hsr : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
    rw [DihedralGroup.sr_mul_r, zero_add]
  rw [hsr, map_mul, mul_apply_eq_comp, signLeftRepFin_sr_zero, signLeftRepFin_r]; simp

instance isIrreducible_signLeftRepFin {m : ℕ} (hm : Even m) :
    (signLeftRepFin hm).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

/-- For even `m`, the mixed sign character of `DihedralGroup m` sending `sr 0 ↦ 1` and
`sr 1 ↦ -1`. -/
def signRightRepFin {m : ℕ} (hm : Even m) : Representation ℂ (DihedralGroup m) ℂ :=
  TauCeti.dihedralHom (s := (1 : Module.End ℂ ℂ)) (t := (-1 : Module.End ℂ ℂ))
    (by simp) (by simp) (by rw [one_mul]; exact hm.neg_one_pow)

@[simp] theorem signRightRepFin_sr_zero {m : ℕ} (hm : Even m) : signRightRepFin hm (.sr 0) = 1 :=
  dihedralHom_sr_zero (s := (1 : Module.End ℂ ℂ)) (t := -1) _ _ _

@[simp] theorem signRightRepFin_sr_one {m : ℕ} (hm : Even m) : signRightRepFin hm (.sr 1) = -1 :=
  dihedralHom_sr_one (s := (1 : Module.End ℂ ℂ)) (t := -1) _ _ _

@[simp] theorem signRightRepFin_r_one {m : ℕ} (hm : Even m) : signRightRepFin hm (.r 1) = -1 := by
  rw [signRightRepFin, dihedralHom_r_one, one_mul]

@[simp] theorem signRightRepFin_r {m : ℕ} (hm : Even m) (i : ZMod m) (z : ℂ) :
    signRightRepFin hm (.r i) z = (-1 : ℂ) ^ (ZMod.cast i : ℤ) * z := by
  have hunit : (⟨(1 : Module.End ℂ ℂ), 1, by simp, by simp⟩ : (Module.End ℂ ℂ)ˣ) *
      ⟨-1, -1, by simp, by simp⟩ = -1 := Units.ext (by simp)
  rw [signRightRepFin, TauCeti.dihedralHom_r_units, hunit]
  exact neg_one_end_zpow_apply (ZMod.cast i : ℤ) z

@[simp] theorem signRightRepFin_sr {m : ℕ} (hm : Even m) (i : ZMod m) (z : ℂ) :
    signRightRepFin hm (.sr i) z = (-1 : ℂ) ^ (ZMod.cast i : ℤ) * z := by
  have hsr : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
    rw [DihedralGroup.sr_mul_r, zero_add]
  rw [hsr, map_mul, mul_apply_eq_comp, signRightRepFin_sr_zero, signRightRepFin_r]; simp

instance isIrreducible_signRightRepFin {m : ℕ} (hm : Even m) :
    (signRightRepFin hm).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

/-! ### Two-Dimensional Reflection-Plane Representations -/

/-- Matrix of the reflection `sr 0` in the reflection basis `(Pi.single 0 1, Pi.single 1 1)`. -/
@[expose] noncomputable def rhoKMatR (m k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 => match i, j with
    | 0, 0 => -1 | 0, 1 => 2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) | 1, 0 => 0 | 1, 1 => 1

/-- Definitional entry formula for `rhoKMatR`. -/
theorem rhoKMatR_def (m k : ℕ) :
    rhoKMatR m k = Matrix.of fun i j : Fin 2 => match i, j with
      | 0, 0 => -1 | 0, 1 => 2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) | 1, 0 => 0 | 1, 1 => 1 :=
  rfl

@[simp] theorem rhoKMatR_zero_zero (m k : ℕ) : rhoKMatR m k 0 0 = -1 := rfl
@[simp] theorem rhoKMatR_zero_one (m k : ℕ) :
    rhoKMatR m k 0 1 = 2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) := rfl
@[simp] theorem rhoKMatR_one_zero (m k : ℕ) : rhoKMatR m k 1 0 = 0 := rfl
@[simp] theorem rhoKMatR_one_one (m k : ℕ) : rhoKMatR m k 1 1 = 1 := rfl

/-- Matrix of the reflection `sr 1` in the reflection basis `(Pi.single 0 1, Pi.single 1 1)`. -/
@[expose] noncomputable def rhoKMatT (m k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 => match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) | 1, 1 => -1

/-- Definitional entry formula for `rhoKMatT`. -/
theorem rhoKMatT_def (m k : ℕ) :
    rhoKMatT m k = Matrix.of fun i j : Fin 2 => match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) | 1, 1 => -1 :=
  rfl

@[simp] theorem rhoKMatT_zero_zero (m k : ℕ) : rhoKMatT m k 0 0 = 1 := rfl
@[simp] theorem rhoKMatT_zero_one (m k : ℕ) : rhoKMatT m k 0 1 = 0 := rfl
@[simp] theorem rhoKMatT_one_zero (m k : ℕ) :
    rhoKMatT m k 1 0 = 2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) := rfl
@[simp] theorem rhoKMatT_one_one (m k : ℕ) : rhoKMatT m k 1 1 = -1 := rfl

theorem rhoKMatR_mul_self (m k : ℕ) : rhoKMatR m k * rhoKMatR m k = 1 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem rhoKMatT_mul_self (m k : ℕ) : rhoKMatT m k * rhoKMatT m k = 1 := by
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def eigenZeta (m k : ℕ) : ℂ :=
  Complex.exp (((k : ℝ) * Real.pi / m : ℝ) * Complex.I)

private lemma eigenZeta_ne_zero (m k : ℕ) : eigenZeta m k ≠ 0 := Complex.exp_ne_zero _

private lemma eigenZeta_parts (m k : ℕ) :
    eigenZeta m k = (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) +
        (Real.sin ((k : ℝ) * Real.pi / m) : ℂ) * Complex.I ∧
      (eigenZeta m k)⁻¹ = (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) -
        (Real.sin ((k : ℝ) * Real.pi / m) : ℂ) * Complex.I := by
  set θ : ℝ := (k : ℝ) * Real.pi / m
  have h1 : eigenZeta m k = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simp [eigenZeta, θ, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h2 : (eigenZeta m k)⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [eigenZeta, ← Complex.exp_neg]
    have hneg : -(((θ : ℝ) : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hneg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  exact ⟨h1, h2⟩

private lemma two_cos_eq_eigenZeta_add_inv (m k : ℕ) :
    2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) = eigenZeta m k + (eigenZeta m k)⁻¹ := by
  obtain ⟨h1, h2⟩ := eigenZeta_parts m k; rw [h2, h1]; ring

private lemma eigenZeta_sub_inv_ne_zero {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    eigenZeta m k - (eigenZeta m k)⁻¹ ≠ 0 := by
  set θ : ℝ := (k : ℝ) * Real.pi / m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 < θ := by positivity
  have hθpi : θ < Real.pi := by
    change (k : ℝ) * Real.pi / m < Real.pi; rw [div_lt_iff₀ hm0]
    have hk2 : (k : ℝ) < m := by exact_mod_cast (by omega : k < m)
    nlinarith [Real.pi_pos]
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
  obtain ⟨h1, h2⟩ := eigenZeta_parts m k; rw [h2, h1]
  have hdiff : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) -
      ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) = 2 * (Real.sin θ : ℂ) * Complex.I := by
    ring
  rw [hdiff]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hsin)) Complex.I_ne_zero

private lemma eigenZeta_pow_two_mul {m k : ℕ} (hm : 0 < m) : (eigenZeta m k) ^ (2 * m) = 1 := by
  rw [eigenZeta, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨k, ?_⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  push_cast; field_simp

private noncomputable def eigenChangeMat (m k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 => match i, j with
    | 0, 0 => eigenZeta m k | 0, 1 => (eigenZeta m k)⁻¹ | 1, 0 => 1 | 1, 1 => 1

private noncomputable def eigenChangeMatInv (m k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (eigenZeta m k - (eigenZeta m k)⁻¹)⁻¹ • Matrix.of fun i j : Fin 2 => match i, j with
    | 0, 0 => 1 | 0, 1 => -(eigenZeta m k)⁻¹ | 1, 0 => -1 | 1, 1 => eigenZeta m k

private lemma eigenChangeMat_mul_inv {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    eigenChangeMat m k * eigenChangeMatInv m k = 1 := by
  have hd : eigenZeta m k - (eigenZeta m k)⁻¹ ≠ 0 := eigenZeta_sub_inv_ne_zero hk hkm
  have hz0 : eigenZeta m k ≠ 0 := eigenZeta_ne_zero m k
  have h1 := mul_inv_cancel₀ hd
  have h2 := mul_inv_cancel₀ hz0
  have h3 := inv_mul_cancel₀ hz0
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
    simp [eigenChangeMat, eigenChangeMatInv, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h1
  · linear_combination (eigenZeta m k - (eigenZeta m k)⁻¹)⁻¹ * (h3 - h2)
  · linear_combination h1

private lemma eigenChangeMatInv_mul {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    eigenChangeMatInv m k * eigenChangeMat m k = 1 := by
  have h1 := mul_inv_cancel₀ (eigenZeta_sub_inv_ne_zero hk hkm)
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
    simp [eigenChangeMat, eigenChangeMatInv, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h1
  · linear_combination h1

private noncomputable def swapFinTwoMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0

private lemma rhoKMatR_mul_eigenChangeMat (m k : ℕ) :
    rhoKMatR m k * eigenChangeMat m k = eigenChangeMat m k * swapFinTwoMat := by
  have hc := two_cos_eq_eigenZeta_add_inv m k
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
    (simp only [rhoKMatR, eigenChangeMat, swapFinTwoMat, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, hc]; ring)

private lemma rhoKMatR_mul_rhoKMatT_mul_eigenChangeMat (m k : ℕ) :
    (rhoKMatR m k * rhoKMatT m k) * eigenChangeMat m k =
      eigenChangeMat m k * Matrix.diagonal ![eigenZeta m k ^ 2, (eigenZeta m k)⁻¹ ^ 2] := by
  have hc := two_cos_eq_eigenZeta_add_inv m k
  have hz0 : eigenZeta m k ≠ 0 := eigenZeta_ne_zero m k
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
    (rw [Matrix.mul_diagonal]; simp only [rhoKMatR, rhoKMatT, eigenChangeMat, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc, inv_pow];
     field_simp; ring)

private lemma rhoKMatR_mul_rhoKMatT_pow_mul_eigenChangeMat (m k j : ℕ) :
    (rhoKMatR m k * rhoKMatT m k) ^ j * eigenChangeMat m k =
      eigenChangeMat m k *
        Matrix.diagonal ![eigenZeta m k ^ (2 * j), (eigenZeta m k)⁻¹ ^ (2 * j)] := by
  induction j with
  | zero =>
    have hdiag : (Matrix.diagonal ![(1 : ℂ), 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      matrix_fin_two_ext (by simp) (by simp) (by simp) (by simp)
    simp [hdiag]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, rhoKMatR_mul_rhoKMatT_mul_eigenChangeMat, ← Matrix.mul_assoc,
      ih, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2; ext i; fin_cases i <;> simp [Nat.mul_succ, pow_add]

theorem rhoKMatR_mul_rhoKMatT_pow {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    (rhoKMatR m k * rhoKMatT m k) ^ m = 1 := by
  have hm : 0 < m := by omega
  have h1 := rhoKMatR_mul_rhoKMatT_pow_mul_eigenChangeMat m k m
  have hz : eigenZeta m k ^ (2 * m) = 1 := eigenZeta_pow_two_mul hm
  have hz' : (eigenZeta m k)⁻¹ ^ (2 * m) = 1 := by rw [inv_pow, hz, inv_one]
  rw [hz, hz'] at h1
  have hdiag : (Matrix.diagonal ![(1 : ℂ), 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    matrix_fin_two_ext (by simp) (by simp) (by simp) (by simp)
  rw [hdiag, Matrix.mul_one] at h1
  calc (rhoKMatR m k * rhoKMatT m k) ^ m
      = ((rhoKMatR m k * rhoKMatT m k) ^ m * eigenChangeMat m k) * eigenChangeMatInv m k := by
          rw [Matrix.mul_assoc, eigenChangeMat_mul_inv hk hkm, Matrix.mul_one]
    _ = eigenChangeMat m k * eigenChangeMatInv m k := by rw [h1]
    _ = 1 := eigenChangeMat_mul_inv hk hkm

/-- The two-dimensional reflection-plane representation `ρ_k` of `DihedralGroup m` on
`Fin 2 → ℂ` (`1 ≤ k`, `2 * k ≤ m`), sending `sr 0 ↦ rhoKMatR m k` and `sr 1 ↦ rhoKMatT m k`. -/
noncomputable def rhoK (m k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    Representation ℂ (DihedralGroup m) (Fin 2 → ℂ) :=
  TauCeti.dihedralHom (s := (rhoKMatR m k).toLin') (t := (rhoKMatT m k).toLin')
    (by rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, rhoKMatR_mul_self, Matrix.toLin'_one]; rfl)
    (by rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, rhoKMatT_mul_self, Matrix.toLin'_one]; rfl)
    (by
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_pow,
        rhoKMatR_mul_rhoKMatT_pow hk hkm, Matrix.toLin'_one]; rfl)

@[simp] theorem rhoK_sr_zero {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.sr 0) = (rhoKMatR m k).toLin' := dihedralHom_sr_zero _ _ _

@[simp] theorem rhoK_sr_one {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.sr 1) = (rhoKMatT m k).toLin' := dihedralHom_sr_one _ _ _

@[simp] theorem rhoK_r_one {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.r 1) = (rhoKMatR m k * rhoKMatT m k).toLin' := by
  rw [rhoK, dihedralHom_r_one, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]

theorem rhoK_sr_zero_apply {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) (v : Fin 2 → ℂ) :
    rhoK m k hk hkm (.sr 0) v =
      ![-v 0 + 2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) * v 1, v 1] := by
  refine funext_fin_two ?_ ?_ <;>
    simp [rhoK_sr_zero, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem rhoK_sr_one_apply {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) (v : Fin 2 → ℂ) :
    rhoK m k hk hkm (.sr 1) v =
      ![v 0, 2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) * v 0 - v 1] := by
  refine funext_fin_two ?_ ?_
  · simp [rhoK_sr_one, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [rhoK_sr_one, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem rhoK_sr_zero_single_zero {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.sr 0) (Pi.single 0 1) = -(Pi.single 0 1) := by
  rw [rhoK_sr_zero_apply]; refine funext_fin_two ?_ ?_ <;> simp

theorem rhoK_sr_zero_single_one {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.sr 0) (Pi.single 1 1) =
      (2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ)) • Pi.single 0 1 + Pi.single 1 1 := by
  rw [rhoK_sr_zero_apply]; refine funext_fin_two ?_ ?_ <;> simp

theorem rhoK_sr_one_single_zero {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.sr 1) (Pi.single 0 1) =
      Pi.single 0 1 + (2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ)) • Pi.single 1 1 := by
  rw [rhoK_sr_one_apply]; refine funext_fin_two ?_ ?_ <;> simp

theorem rhoK_sr_one_single_one {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.sr 1) (Pi.single 1 1) = -(Pi.single 1 1) := by
  rw [rhoK_sr_one_apply]; refine funext_fin_two ?_ ?_ <;> simp

theorem rhoK_r_eq_toLin' {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) (j : ZMod m) :
    rhoK m k hk hkm (.r j) = ((rhoKMatR m k * rhoKMatT m k) ^ j.val).toLin' := by
  have : NeZero m := ⟨by omega⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val j, ← DihedralGroup.r_one_pow]
  rw [map_pow, rhoK_r_one, Matrix.toLin'_pow]

theorem rhoK_sr_eq_toLin' {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) (j : ZMod m) :
    rhoK m k hk hkm (.sr j) = (rhoKMatR m k * (rhoKMatR m k * rhoKMatT m k) ^ j.val).toLin' := by
  have hsr : DihedralGroup.sr j = DihedralGroup.sr 0 * DihedralGroup.r j := by
    rw [DihedralGroup.sr_mul_r, zero_add]
  rw [hsr, map_mul, rhoK_sr_zero, rhoK_r_eq_toLin', Module.End.mul_eq_comp, ← Matrix.toLin'_mul]

/-- Character of `rhoK` on rotations `r j`: `tr(ρ_k(r j)) = 2 cos(2 k j π / m)`. -/
theorem rhoK_r_trace {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) (j : ZMod m) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (rhoK m k hk hkm (.r j)) =
      2 * (Real.cos (2 * (k : ℝ) * (j.val : ℝ) * Real.pi / m) : ℂ) := by
  rw [rhoK_r_eq_toLin', Matrix.trace_toLin'_eq]
  have hconj : (rhoKMatR m k * rhoKMatT m k) ^ j.val =
      (eigenChangeMat m k *
        Matrix.diagonal ![eigenZeta m k ^ (2 * j.val), (eigenZeta m k)⁻¹ ^ (2 * j.val)]) *
        eigenChangeMatInv m k := by
    rw [← rhoKMatR_mul_rhoKMatT_pow_mul_eigenChangeMat, Matrix.mul_assoc,
      eigenChangeMat_mul_inv hk hkm, Matrix.mul_one]
  rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenChangeMatInv_mul hk hkm,
    Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set θ : ℝ := 2 * (k : ℝ) * (j.val : ℝ) * Real.pi / m
  have hz1 : eigenZeta m k ^ (2 * j.val) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [eigenZeta, ← Complex.exp_nat_mul]; congr 1; simp only [θ]; push_cast; ring
  have hz2 : (eigenZeta m k)⁻¹ ^ (2 * j.val) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [inv_pow, hz1, ← Complex.exp_neg]
  rw [hz1, hz2, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I, Complex.ofReal_cos]
  have hsq := Complex.cos_sq_add_sin_sq (θ : ℂ)
  have hinv : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)⁻¹ =
      Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination hsq - (Complex.sin (θ : ℂ)) ^ 2 * Complex.I_sq
  rw [hinv]; ring

/-- Character of `rhoK` on the generating rotation `r 1`: `tr(ρ_k(r 1)) = 2 cos(2 k π / m)`. -/
theorem rhoK_r_one_trace {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (rhoK m k hk hkm (.r 1)) =
      2 * (Real.cos (2 * (k : ℝ) * Real.pi / m) : ℂ) := by
  have : NeZero m := ⟨by omega⟩; have : Fact (1 < m) := ⟨by omega⟩
  simpa [ZMod.val_one] using rhoK_r_trace hk hkm 1

/-- Character of `rhoK` on reflections `sr j`: `tr(ρ_k(sr j)) = 0`. -/
theorem rhoK_sr_trace {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) (j : ZMod m) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (rhoK m k hk hkm (.sr j)) = 0 := by
  rw [rhoK_sr_eq_toLin', Matrix.trace_toLin'_eq]
  have hconj : rhoKMatR m k * (rhoKMatR m k * rhoKMatT m k) ^ j.val =
      (eigenChangeMat m k * (swapFinTwoMat *
        Matrix.diagonal ![eigenZeta m k ^ (2 * j.val), (eigenZeta m k)⁻¹ ^ (2 * j.val)])) *
        eigenChangeMatInv m k := by
    calc rhoKMatR m k * (rhoKMatR m k * rhoKMatT m k) ^ j.val
        = rhoKMatR m k * (((rhoKMatR m k * rhoKMatT m k) ^ j.val * eigenChangeMat m k) *
            eigenChangeMatInv m k) := by
            rw [Matrix.mul_assoc, eigenChangeMat_mul_inv hk hkm, Matrix.mul_one]
      _ = (eigenChangeMat m k * (swapFinTwoMat *
            Matrix.diagonal ![eigenZeta m k ^ (2 * j.val), (eigenZeta m k)⁻¹ ^ (2 * j.val)])) *
            eigenChangeMatInv m k := by
            rw [rhoKMatR_mul_rhoKMatT_pow_mul_eigenChangeMat]
            simp only [← Matrix.mul_assoc, rhoKMatR_mul_eigenChangeMat]
  rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenChangeMatInv_mul hk hkm,
    Matrix.one_mul, Matrix.trace]
  simp [Fin.sum_univ_two, swapFinTwoMat, Matrix.mul_apply]

/-! ### Irreducibility, Splitting, and Pairwise Distinctness -/

private noncomputable def eigenVecPlus (m k : ℕ) : Fin 2 → ℂ := ![eigenZeta m k, 1]
private noncomputable def eigenVecMinus (m k : ℕ) : Fin 2 → ℂ := ![(eigenZeta m k)⁻¹, 1]

private lemma rhoK_sr_zero_eigenVecPlus {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.sr 0) (eigenVecPlus m k) = eigenVecMinus m k := by
  have hc := two_cos_eq_eigenZeta_add_inv m k
  rw [rhoK_sr_zero_apply]; refine funext_fin_two ?_ rfl
  simp only [eigenVecPlus, eigenVecMinus, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hc]; ring

private lemma rhoK_sr_zero_eigenVecMinus {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.sr 0) (eigenVecMinus m k) = eigenVecPlus m k := by
  have hc := two_cos_eq_eigenZeta_add_inv m k
  rw [rhoK_sr_zero_apply]; refine funext_fin_two ?_ rfl
  simp only [eigenVecPlus, eigenVecMinus, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hc]; ring

private lemma rhoK_r_one_eigenVecPlus {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.r 1) (eigenVecPlus m k) = eigenZeta m k ^ 2 • eigenVecPlus m k := by
  have hcol : eigenVecPlus m k = Matrix.mulVec (eigenChangeMat m k) (Pi.single 0 1) := by
    refine funext_fin_two ?_ ?_ <;> simp [eigenVecPlus, eigenChangeMat, Matrix.mulVec, dotProduct]
  rw [rhoK_r_one, Matrix.toLin'_apply, hcol, Matrix.mulVec_mulVec,
    rhoKMatR_mul_rhoKMatT_mul_eigenChangeMat, ← Matrix.mulVec_mulVec]
  have hdiag : Matrix.mulVec (Matrix.diagonal ![eigenZeta m k ^ 2, (eigenZeta m k)⁻¹ ^ 2])
      (Pi.single 0 1) = eigenZeta m k ^ 2 • Pi.single 0 1 := by
    refine funext_fin_two ?_ ?_ <;> simp [Matrix.mulVec_diagonal]
  rw [hdiag, Matrix.mulVec_smul, ← hcol]

private lemma rhoK_r_one_eigenVecMinus {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    rhoK m k hk hkm (.r 1) (eigenVecMinus m k) =
      (eigenZeta m k)⁻¹ ^ 2 • eigenVecMinus m k := by
  have hcol : eigenVecMinus m k = Matrix.mulVec (eigenChangeMat m k) (Pi.single 1 1) := by
    refine funext_fin_two ?_ ?_ <;> simp [eigenVecMinus, eigenChangeMat, Matrix.mulVec, dotProduct]
  rw [rhoK_r_one, Matrix.toLin'_apply, hcol, Matrix.mulVec_mulVec,
    rhoKMatR_mul_rhoKMatT_mul_eigenChangeMat, ← Matrix.mulVec_mulVec]
  have hdiag : Matrix.mulVec (Matrix.diagonal ![eigenZeta m k ^ 2, (eigenZeta m k)⁻¹ ^ 2])
      (Pi.single 1 1) = (eigenZeta m k)⁻¹ ^ 2 • Pi.single 1 1 := by
    refine funext_fin_two ?_ ?_ <;> simp [Matrix.mulVec_diagonal]
  rw [hdiag, Matrix.mulVec_smul, ← hcol]

private lemma cos_k_pi_div_m_ne_zero {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m) :
    (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) ≠ 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 < (k : ℝ) * Real.pi / m := by positivity
  have hθpi2 : (k : ℝ) * Real.pi / m < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hm0 zero_lt_two]; have : (2 * k : ℝ) < m := by exact_mod_cast hkm
    nlinarith [Real.pi_pos]
  exact Complex.ofReal_ne_zero.mpr
    (Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)).trans hθ0,
      hθpi2⟩).ne'

private lemma eigenZeta_sq_ne_inv_sq {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m) :
    eigenZeta m k ^ 2 ≠ (eigenZeta m k)⁻¹ ^ 2 := by
  have hprod : eigenZeta m k ^ 2 - (eigenZeta m k)⁻¹ ^ 2 =
      2 * (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) * (eigenZeta m k - (eigenZeta m k)⁻¹) := by
    rw [two_cos_eq_eigenZeta_add_inv]; ring
  intro heq; rw [sub_eq_zero.mpr heq] at hprod
  exact mul_ne_zero (mul_ne_zero two_ne_zero (cos_k_pi_div_m_ne_zero hk hkm))
    (eigenZeta_sub_inv_ne_zero hk hkm.le) hprod.symm

private lemma vec_decomp_eigenVec {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) (v : Fin 2 → ℂ) :
    v = Matrix.mulVec (eigenChangeMatInv m k) v 0 • eigenVecPlus m k +
      Matrix.mulVec (eigenChangeMatInv m k) v 1 • eigenVecMinus m k := by
  have h1 : Matrix.mulVec (eigenChangeMat m k) (Matrix.mulVec (eigenChangeMatInv m k) v) = v := by
    rw [Matrix.mulVec_mulVec, eigenChangeMat_mul_inv hk hkm, Matrix.one_mulVec]
  refine funext_fin_two ?_ ?_
  · simpa [eigenVecPlus, eigenVecMinus, eigenChangeMat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, mul_comm] using (congrFun h1 0).symm
  · simpa [eigenVecPlus, eigenVecMinus, eigenChangeMat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, mul_comm] using (congrFun h1 1).symm

/-- For `1 ≤ k` and `2 * k < m`, the representation `rhoK m k` is irreducible. -/
theorem isIrreducible_rhoK {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m) :
    (rhoK m k hk hkm.le).IsIrreducible := by
  refine ⟨fun U => ?_⟩
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    obtain ⟨v, hvU, hv0⟩ := (Submodule.ne_bot_iff U.toSubmodule).mp
      (fun h => hbot (Subrepresentation.toSubmodule_injective h))
    set c := Matrix.mulVec (eigenChangeMatInv m k) v
    have hv_decomp : v = c 0 • eigenVecPlus m k + c 1 • eigenVecMinus m k :=
      vec_decomp_eigenVec hk hkm.le v
    have hrvU : rhoK m k hk hkm.le (.r 1) v ∈ U := U.apply_mem_toSubmodule (.r 1) hvU
    have hdiff : eigenZeta m k ^ 2 ≠ (eigenZeta m k)⁻¹ ^ 2 := eigenZeta_sq_ne_inv_sq hk hkm
    have hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hv0 (by rw [hv_decomp, h0.1, h0.2, zero_smul, zero_smul, add_zero])
    have hplus : eigenVecPlus m k ∈ U := by
      rcases hc_ne with hc0 | hc1
      · have hw := U.toSubmodule.sub_mem hrvU (U.toSubmodule.smul_mem ((eigenZeta m k)⁻¹ ^ 2) hvU)
        have hcalc : rhoK m k hk hkm.le (.r 1) v - (eigenZeta m k)⁻¹ ^ 2 • v =
            (c 0 * (eigenZeta m k ^ 2 - (eigenZeta m k)⁻¹ ^ 2)) • eigenVecPlus m k := by
          nth_rw 1 [hv_decomp]
          rw [map_add, map_smul, map_smul, rhoK_r_one_eigenVecPlus, rhoK_r_one_eigenVecMinus]
          nth_rw 1 [hv_decomp]; module
        rw [hcalc] at hw
        exact (U.toSubmodule.smul_mem_iff (mul_ne_zero hc0 (sub_ne_zero.mpr hdiff))).mp hw
      · have hw := U.toSubmodule.sub_mem hrvU (U.toSubmodule.smul_mem (eigenZeta m k ^ 2) hvU)
        have hcalc : rhoK m k hk hkm.le (.r 1) v - eigenZeta m k ^ 2 • v =
            (c 1 * ((eigenZeta m k)⁻¹ ^ 2 - eigenZeta m k ^ 2)) • eigenVecMinus m k := by
          nth_rw 1 [hv_decomp]
          rw [map_add, map_smul, map_smul, rhoK_r_one_eigenVecPlus, rhoK_r_one_eigenVecMinus]
          nth_rw 1 [hv_decomp]; module
        rw [hcalc] at hw
        have hminus : eigenVecMinus m k ∈ U :=
          (U.toSubmodule.smul_mem_iff (mul_ne_zero hc1 (sub_ne_zero.mpr hdiff.symm))).mp hw
        have hm' := U.apply_mem_toSubmodule (.sr 0) hminus
        rwa [rhoK_sr_zero_eigenVecMinus] at hm'
    have hminus : eigenVecMinus m k ∈ U := by
      have hp' := U.apply_mem_toSubmodule (.sr 0) hplus
      rwa [rhoK_sr_zero_eigenVecPlus] at hp'
    refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun w => ?_)
    rw [vec_decomp_eigenVec hk hkm.le w]
    exact U.toSubmodule.add_mem (U.toSubmodule.smul_mem _ hplus)
      (U.toSubmodule.smul_mem _ hminus)

/-- Explicit equivariant isomorphism `ρ_{m/2} ≃ ε_r ⊕ ε_t` when `m` is even and `2 * k = m`. -/
noncomputable def rhoKEquivProdOfTwoMulEq {m k : ℕ} (hm : Even m) (hk : 1 ≤ k) (hkm : 2 * k = m) :
    (rhoK m k hk hkm.le).Equiv ((signLeftRepFin hm).prod (signRightRepFin hm)) :=
  Representation.Equiv.mk (LinearEquiv.finTwoArrow ℂ ℂ) fun g => by
    have hcos : Real.cos ((k : ℝ) * Real.pi / m) = 0 := by
      have hangle : (k : ℝ) * Real.pi / m = Real.pi / 2 := by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hkmr : 2 * (k : ℝ) = m := by exact_mod_cast hkm
        field_simp; linarith
      rw [hangle, Real.cos_pi_div_two]
    refine isIntertwiningMap_of_sr_zero_sr_one (LinearEquiv.finTwoArrow ℂ ℂ).toLinearMap ?_ ?_ g
    · refine LinearMap.ext fun v => ?_
      dsimp [LinearEquiv.finTwoArrow]; rw [rhoK_sr_zero_apply]; ext <;> simp [hcos]
    · refine LinearMap.ext fun v => ?_
      dsimp [LinearEquiv.finTwoArrow]; rw [rhoK_sr_one_apply]; ext <;> simp [hcos]

/-- When `m` is even and `2 * k = m`, `rhoK m k` splits as `signLeftRepFin ⊕ signRightRepFin`. -/
theorem rhoK_equiv_prod_of_two_mul_eq {m k : ℕ} (hm : Even m) (hk : 1 ≤ k) (hkm : 2 * k = m) :
    Nonempty ((rhoK m k hk hkm.le).Equiv ((signLeftRepFin hm).prod (signRightRepFin hm))) :=
  ⟨rhoKEquivProdOfTwoMulEq hm hk hkm⟩

/-- Two representations `rhoK m k₁` and `rhoK m k₂` (`1 ≤ kᵢ`, `2 * kᵢ ≤ m`) are equivalent if and
only if `k₁ = k₂`. -/
theorem rhoK_equiv_rhoK_iff {m k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hkm₁ : 2 * k₁ ≤ m)
    (hk₂ : 1 ≤ k₂) (hkm₂ : 2 * k₂ ≤ m) :
    Nonempty ((rhoK m k₁ hk₁ hkm₁).Equiv (rhoK m k₂ hk₂ hkm₂)) ↔ k₁ = k₂ := by
  constructor
  · rintro ⟨e⟩
    have hconj : e.toLinearEquiv.conj (rhoK m k₁ hk₁ hkm₁ (.r 1)) =
        rhoK m k₂ hk₂ hkm₂ (.r 1) := by
      refine LinearMap.ext fun v => ?_
      have hi := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (.r 1)) (e.symm v)
      change (e.toLinearMap ∘ₗ rhoK m k₁ hk₁ hkm₁ (.r 1)) (e.symm v) =
        rhoK m k₂ hk₂ hkm₂ (.r 1) v
      rw [hi, LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap, e.apply_symm_apply]
    have htr := congrArg (LinearMap.trace ℂ (Fin 2 → ℂ)) hconj
    rw [LinearMap.trace_conj', rhoK_r_one_trace, rhoK_r_one_trace] at htr
    have hcos : Real.cos (2 * (k₁ : ℝ) * Real.pi / m) =
        Real.cos (2 * (k₂ : ℝ) * Real.pi / m) :=
      Complex.ofReal_injective (mul_left_cancel₀ two_ne_zero htr)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hmem1 : 2 * (k₁ : ℝ) * Real.pi / m ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hm0]; have : (2 * k₁ : ℝ) ≤ m := by exact_mod_cast hkm₁
      nlinarith [Real.pi_pos]
    have hmem2 : 2 * (k₂ : ℝ) * Real.pi / m ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hm0]; have : (2 * k₂ : ℝ) ≤ m := by exact_mod_cast hkm₂
      nlinarith [Real.pi_pos]
    have hang := Real.strictAntiOn_cos.injOn hmem1 hmem2 hcos
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hmne : (m : ℝ) ≠ 0 := hm0.ne'
    have hkeq : (k₁ : ℝ) = k₂ := by field_simp at hang; nlinarith
    exact_mod_cast hkeq
  · rintro rfl; exact ⟨Representation.Equiv.refl _⟩

/-! ### Pairwise Non-Equivalence and Classification of Irreducibles -/

private lemma isEmpty_equiv_of_finrank_ne {G V W : Type*} [Monoid G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (h : Module.finrank ℂ V ≠ Module.finrank ℂ W) :
    IsEmpty (ρ.Equiv σ) :=
  ⟨fun e => h e.toLinearEquiv.finrank_eq⟩

private lemma isEmpty_equiv_oneDim_of_ne {m : ℕ}
    {ρ σ : Representation ℂ (DihedralGroup m) ℂ} (g : DihedralGroup m)
    (h : ρ g 1 ≠ σ g 1) : IsEmpty (ρ.Equiv σ) := by
  refine ⟨fun e => h ?_⟩
  have h1 := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) 1
  simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at h1
  have he1 : e 1 ≠ 0 := fun hz => one_ne_zero (e.injective (hz.trans e.map_zero.symm))
  have hσ1 : σ g (e 1) = σ g 1 * e 1 := by
    calc σ g (e 1) = σ g (e 1 • (1 : ℂ)) := by simp [smul_eq_mul]
      _ = e 1 • σ g 1 := map_smul _ _ _
      _ = σ g 1 * e 1 := by rw [smul_eq_mul, mul_comm]
  have hρe : e (ρ g 1) = ρ g 1 * e 1 := by
    simpa [smul_eq_mul] using e.map_smul (ρ g 1) 1
  rw [hρe, hσ1] at h1
  exact mul_right_cancel₀ he1 h1

/-- Pairwise non-equivalence among the irreducible representations of `DihedralGroup m`. -/
theorem finDihedral_irreps_pairwise_nonEquiv (m : ℕ) :
    IsEmpty ((trivRepFin m).Equiv (signRepFin m)) ∧
      (∀ {k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m),
        IsEmpty ((trivRepFin m).Equiv (rhoK m k hk hkm.le)) ∧
        IsEmpty ((signRepFin m).Equiv (rhoK m k hk hkm.le))) ∧
      (∀ (hm : Even m),
        IsEmpty ((trivRepFin m).Equiv (signLeftRepFin hm)) ∧
        IsEmpty ((trivRepFin m).Equiv (signRightRepFin hm)) ∧
        IsEmpty ((signRepFin m).Equiv (signLeftRepFin hm)) ∧
        IsEmpty ((signRepFin m).Equiv (signRightRepFin hm)) ∧
        IsEmpty ((signLeftRepFin hm).Equiv (signRightRepFin hm)) ∧
        (∀ {k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m),
          IsEmpty ((signLeftRepFin hm).Equiv (rhoK m k hk hkm.le)) ∧
          IsEmpty ((signRightRepFin hm).Equiv (rhoK m k hk hkm.le)))) ∧
      (∀ {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hkm₁ : 2 * k₁ < m) (hk₂ : 1 ≤ k₂) (hkm₂ : 2 * k₂ < m),
        k₁ ≠ k₂ →
        IsEmpty ((rhoK m k₁ hk₁ hkm₁.le).Equiv (rhoK m k₂ hk₂ hkm₂.le))) := by
  have h12 : Module.finrank ℂ ℂ ≠ Module.finrank ℂ (Fin 2 → ℂ) := by
    simp [Module.finrank_self]
  refine ⟨isEmpty_equiv_oneDim_of_ne (.sr 0) (by simp; norm_num),
    fun hk hkm => ⟨isEmpty_equiv_of_finrank_ne h12, isEmpty_equiv_of_finrank_ne h12⟩,
    fun hm => ⟨isEmpty_equiv_oneDim_of_ne (.sr 0) (by simp; norm_num),
      isEmpty_equiv_oneDim_of_ne (.sr 1) (by simp; norm_num),
      isEmpty_equiv_oneDim_of_ne (.sr 1) (by simp; norm_num),
      isEmpty_equiv_oneDim_of_ne (.sr 0) (by simp; norm_num),
      isEmpty_equiv_oneDim_of_ne (.sr 0) (by simp; norm_num),
      fun hk hkm => ⟨isEmpty_equiv_of_finrank_ne h12, isEmpty_equiv_of_finrank_ne h12⟩⟩,
    fun hk₁ hkm₁ hk₂ hkm₂ hne => ⟨fun e =>
      hne ((rhoK_equiv_rhoK_iff hk₁ hkm₁.le hk₂ hkm₂.le).mp ⟨e⟩)⟩⟩

private lemma span_singleton_eq_top_of_eigenvector {m : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (DihedralGroup m) V} (hρ : ρ.IsIrreducible)
    {u : V} (hu0 : u ≠ 0) {ε₀ ε₁ : ℂ}
    (h0 : ρ (.sr 0) u = ε₀ • u) (h1 : ρ (.sr 1) u = ε₁ • u) :
    Submodule.span ℂ {u} = ⊤ := by
  let U : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ {u}
      apply_mem_toSubmodule g x hx := by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        have hg : ∀ (y : DihedralGroup m) (z : V), z ∈ Submodule.span ℂ {u} →
            ρ y z ∈ Submodule.span ℂ {u} :=
          dihedral_closure_induction
            (fun y => ∀ z ∈ Submodule.span ℂ {u}, ρ y z ∈ Submodule.span ℂ {u})
            (fun z hz => by
              obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
              rw [map_smul, h0, smul_smul]
              exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
            (fun z hz => by
              obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
              rw [map_smul, h1, smul_smul]
              exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
            (fun z hz => by simpa using hz)
            (fun a₁ a₂ ha1 ha2 z hz => by
              rw [map_mul, mul_apply_eq_comp]; exact ha1 _ (ha2 z hz))
        rw [map_smul]; exact Submodule.smul_mem _ a (hg g u (Submodule.subset_span rfl)) }
  have hbot : U ≠ ⊥ := fun hb => hu0 (by
    have hm : u ∈ U.toSubmodule := Submodule.subset_span rfl
    rwa [hb, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm)
  exact congrArg Subrepresentation.toSubmodule ((hρ.eq_bot_or_eq_top U).resolve_left hbot)

private lemma span_pair_eq_top_of_actions {m : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (DihedralGroup m) V} (hρ : ρ.IsIrreducible)
    {v₀ v₁ : V} (hv₀0 : v₀ ≠ 0) (hs0 : ρ (.sr 0) v₀ = v₁) (hs1 : ρ (.sr 0) v₁ = v₀)
    {a b : ℂ} (hr0 : ρ (.r 1) v₀ = a • v₀) (hr1 : ρ (.r 1) v₁ = b • v₁) :
    Submodule.span ℂ {v₀, v₁} = ⊤ := by
  let U : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ {v₀, v₁}
      apply_mem_toSubmodule g x hx :=
        dihedral_closure_induction
          (fun y => ∀ z ∈ Submodule.span ℂ {v₀, v₁}, ρ y z ∈ Submodule.span ℂ {v₀, v₁})
          (fun z hz => by
            obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hz
            rw [map_add, map_smul, map_smul, hs0, hs1]
            exact Submodule.add_mem _ (Submodule.smul_mem _ c₁ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ c₂ (Submodule.subset_span (by simp))))
          (fun z hz => by
            have hsr1 : (DihedralGroup.sr 1 : DihedralGroup m) = .sr 0 * .r 1 := by
              rw [DihedralGroup.sr_mul_r, zero_add]
            obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hz
            rw [hsr1, map_mul, mul_apply_eq_comp, map_add, map_smul, map_smul, hr0, hr1,
              map_add, map_smul, map_smul, map_smul, map_smul, hs0, hs1, smul_smul, smul_smul]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ (c₁ * a) (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ (c₂ * b) (Submodule.subset_span (by simp))))
          (fun z hz => by simpa using hz)
          (fun a₁ a₂ ha1 ha2 z hz => by
            rw [map_mul, mul_apply_eq_comp]; exact ha1 _ (ha2 z hz))
          g x hx }
  have hbot : U ≠ ⊥ := fun hb => hv₀0 (by
    have hm : v₀ ∈ U.toSubmodule := Submodule.subset_span (by simp)
    rwa [hb, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm)
  exact congrArg Subrepresentation.toSubmodule ((hρ.eq_bot_or_eq_top U).resolve_left hbot)

private theorem isIrreducible_finDihedral_aux {m : ℕ} (hm : 2 ≤ m)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) (hρ : ρ.IsIrreducible) :
    (∃ (ε₀ ε₁ : ℂ), (ε₀ = 1 ∨ ε₀ = -1) ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₀ * ε₁) ^ m = 1 ∧
      ∃ e : V ≃ₗ[ℂ] ℂ,
        (∀ v, e (ρ (.sr 0) v) = ε₀ * e v) ∧ (∀ v, e (ρ (.sr 1) v) = ε₁ * e v)) ∨
    ∃ (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k < m), Nonempty (ρ.Equiv (rhoK m k hk hkm.le)) := by
  have : NeZero m := ⟨by omega⟩
  have : FiniteDimensional ℂ V := Module.Finite.equiv ρ.asModuleEquiv
  have : Nontrivial V := hρ.nontrivial
  obtain ⟨ξ, hξ⟩ := Module.End.exists_eigenvalue (ρ (.r 1))
  obtain ⟨v, hv_eig⟩ := hξ.exists_hasEigenvector
  have hv : ρ (.r 1) v = ξ • v := hv_eig.apply_eq_smul
  have hv0 : v ≠ 0 := hv_eig.2
  have hrm : ∀ (n : ℕ), ρ (.r 1 ^ n) v = ξ ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ']
      congr 1; ring
  have hξm : ξ ^ m = 1 := by
    have h1 := hrm m; rw [DihedralGroup.r_one_pow_n, map_one, one_apply_eq_self] at h1
    exact smul_left_injective ℂ hv0 (h1.symm.trans (one_smul ℂ v).symm)
  have hξ0 : ξ ≠ 0 := fun h0 => by rw [h0, zero_pow (by omega)] at hξm; exact zero_ne_one hξm
  have hrel : (DihedralGroup.r 1 : DihedralGroup m) * .sr 0 = .sr 0 * (.r 1)⁻¹ := by
    rw [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, zero_sub, zero_add]
  have hrinv : ∀ (w : V) (c : ℂ), c ≠ 0 → ρ (.r 1) w = c • w →
      ρ (.r 1)⁻¹ w = c⁻¹ • w := fun w c hc hw => by
    calc ρ (.r 1)⁻¹ w = ρ (.r 1)⁻¹ (c⁻¹ • (c • w)) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • ρ (.r 1)⁻¹ (ρ (.r 1) w) := by rw [map_smul, hw]
      _ = c⁻¹ • w := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hsrv : ρ (.r 1) (ρ (.sr 0) v) = ξ⁻¹ • (ρ (.sr 0) v) := by
    calc ρ (.r 1) (ρ (.sr 0) v) = (ρ (.r 1 * .sr 0)) v := by rw [map_mul]; rfl
      _ = (ρ (.sr 0 * (.r 1)⁻¹)) v := by rw [hrel]
      _ = ρ (.sr 0) (ρ (.r 1)⁻¹ v) := by rw [map_mul]; rfl
      _ = ξ⁻¹ • ρ (.sr 0) v := by rw [hrinv v ξ hξ0 hv, map_smul]
  have hsrsr : ∀ w : V, ρ (.sr 0) (ρ (.sr 0) w) = w := fun w => by
    rw [← mul_apply_eq_comp, ← map_mul, DihedralGroup.sr_mul_self, map_one, one_apply_eq_self]
  by_cases hxi : ξ = 1 ∨ ξ = -1
  · left
    have hinv_eq : ξ⁻¹ = ξ := by rcases hxi with rfl | rfl <;> simp
    set w₁ := v + ρ (.sr 0) v
    set w₂ := v - ρ (.sr 0) v
    have hw_ne : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
      by_contra h0; push Not at h0
      have hadd : w₁ + w₂ = (2 : ℂ) • v := by simp only [w₁, w₂]; module
      rw [h0.1, h0.2, add_zero] at hadd
      exact hv0 ((smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).mp hadd.symm)
    have hchoose : ∃ u : V, ∃ ε₀ : ℂ, u ≠ 0 ∧ (ε₀ = 1 ∨ ε₀ = -1) ∧
        ρ (.sr 0) u = ε₀ • u ∧ ρ (.r 1) u = ξ • u := by
      rcases hw_ne with hne1 | hne2
      · exact ⟨w₁, 1, hne1, Or.inl rfl, by simp [w₁, map_add, hsrsr, add_comm],
          by simp [w₁, map_add, hv, hsrv, hinv_eq, smul_add]⟩
      · exact ⟨w₂, -1, hne2, Or.inr rfl, by simp [w₂, map_sub, hsrsr],
          by simp [w₂, map_sub, hv, hsrv, hinv_eq, smul_sub]⟩
    obtain ⟨u, ε₀, hu0, hε₀, hsu, hru⟩ := hchoose
    have hsr1u : ρ (.sr 1) u = (ε₀ * ξ) • u := by
      have hsr1 : (DihedralGroup.sr 1 : DihedralGroup m) = .sr 0 * .r 1 := by
        rw [DihedralGroup.sr_mul_r, zero_add]
      rw [hsr1, map_mul, mul_apply_eq_comp, hru, map_smul, hsu, smul_smul, mul_comm]
    have hspan := span_singleton_eq_top_of_eigenvector hρ hu0 hsu hsr1u
    have hli1 : LinearIndependent ℂ (fun _ : Fin 1 => u) :=
      Fintype.linearIndependent_iff.mpr fun f hf i => by
        fin_cases i; exact (smul_eq_zero.mp (by simpa using hf)).resolve_right hu0
    let b : Module.Basis (Fin 1) ℂ V := Module.Basis.mk hli1 (by rw [Set.range_const, hspan])
    let e : V ≃ₗ[ℂ] ℂ := b.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
    have heu : e u = 1 := by
      change (b.repr u) 0 = 1
      have : b 0 = u := Module.Basis.mk_apply _ _ 0
      rw [← this, b.repr_self]; simp
    have hε₁ : ε₀ * ξ = 1 ∨ ε₀ * ξ = -1 := by
      rcases hε₀ with rfl | rfl <;> rcases hxi with rfl | rfl <;> simp
    have hpow : (ε₀ * (ε₀ * ξ)) ^ m = 1 := by
      have hsq : ε₀ * ε₀ = 1 := by rcases hε₀ with rfl | rfl <;> simp
      calc (ε₀ * (ε₀ * ξ)) ^ m = ((ε₀ * ε₀) * ξ) ^ m := by ring_nf
        _ = ξ ^ m := by rw [hsq, one_mul]
        _ = 1 := hξm
    refine ⟨ε₀, ε₀ * ξ, hε₀, hε₁, hpow, e, fun x => ?_, fun x => ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : x ∈ _)
      simp [map_smul, hsu, smul_eq_mul, heu]; ring
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : x ∈ _)
      simp [map_smul, hsr1u, smul_eq_mul, heu]; ring
  · right
    push Not at hxi
    have hmem : Units.mk0 ξ hξ0 ∈ rootsOfUnity m ℂ := by
      rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      exact hξm
    obtain ⟨j, hjlt, hjexp⟩ := (Complex.mem_rootsOfUnity m (Units.mk0 ξ hξ0)).mp hmem
    simp only [Units.val_mk0] at hjexp
    have hj0 : j ≠ 0 := by rintro rfl; apply hxi.1; simpa using hjexp.symm
    have h2jm : 2 * j ≠ m := fun h2j => hxi.2 <| by
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) / m) = Real.pi * Complex.I := by
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2jc : 2 * (j : ℂ) = m := by exact_mod_cast h2j
        field_simp; rw [h2jc]
      rw [← hjexp, hexp, Complex.exp_pi_mul_I]
    have hchoose : ∃ (k : ℕ) (v₀ : V), 1 ≤ k ∧ 2 * k < m ∧ v₀ ≠ 0 ∧
        ρ (.r 1) v₀ = eigenZeta m k ^ 2 • v₀ := by
      rcases lt_or_gt_of_ne h2jm with hlt | hgt
      · refine ⟨j, v, Nat.pos_of_ne_zero hj0, hlt, hv0, ?_⟩
        rw [hv]; congr 1; rw [← hjexp, eigenZeta, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      · refine ⟨m - j, ρ (.sr 0) v, by omega, by omega,
          fun h0 => hv0 (by simpa [h0] using (hsrsr v).symm), ?_⟩
        rw [hsrv]; congr 1
        rw [eigenZeta, ← Complex.exp_nat_mul, ← hjexp, ← Complex.exp_neg]
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub : ((m - j : ℕ) : ℂ) = m - j := Nat.cast_sub hjlt.le
        have hdiff : ((2 : ℕ) : ℂ) * (((((m - j : ℕ) : ℝ) * Real.pi / m : ℝ) : ℂ) *
            Complex.I) = 2 * (Real.pi : ℂ) * Complex.I +
            -(2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) / m)) := by
          push_cast; rw [hsub]; field_simp; ring
        rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    obtain ⟨k, v₀, hk, hkm, hv₀0, hrv₀⟩ := hchoose
    set v₁ := ρ (.sr 0) v₀
    have hv₁0 : v₁ ≠ 0 := fun h0 => hv₀0 (by simpa [v₁, h0] using (hsrsr v₀).symm)
    have hsv₁ : ρ (.sr 0) v₁ = v₀ := hsrsr v₀
    have hrv₁ : ρ (.r 1) v₁ = (eigenZeta m k)⁻¹ ^ 2 • v₁ := by
      have hi0 := hrinv v₀ (eigenZeta m k ^ 2) (pow_ne_zero 2 (eigenZeta_ne_zero m k)) hrv₀
      calc ρ (.r 1) v₁ = (ρ (.r 1 * .sr 0)) v₀ := by rw [map_mul]; rfl
        _ = (ρ (.sr 0 * (.r 1)⁻¹)) v₀ := by rw [hrel]
        _ = ρ (.sr 0) (ρ (.r 1)⁻¹ v₀) := by rw [map_mul]; rfl
        _ = (eigenZeta m k)⁻¹ ^ 2 • v₁ := by rw [hi0, inv_pow, map_smul]
    have hli : LinearIndependent ℂ ![v₀, v₁] := by
      rw [Fintype.linearIndependent_iff]; intro f hf
      have hf' : f 0 • v₀ + f 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hf
      have hrf : f 0 • (eigenZeta m k ^ 2 • v₀) + f 1 • ((eigenZeta m k)⁻¹ ^ 2 • v₁) = 0 := by
        simpa [map_add, map_smul, hrv₀, hrv₁] using congrArg (ρ (.r 1)) hf'
      have hdiff := eigenZeta_sq_ne_inv_sq hk hkm
      have hf0 : f 0 = 0 := by
        have hc : (f 0 * (eigenZeta m k ^ 2 - (eigenZeta m k)⁻¹ ^ 2)) • v₀ = 0 := by
          have := congrArg₂ (· - ·) hrf (congrArg ((eigenZeta m k)⁻¹ ^ 2 • ·) hf')
          simp only [smul_zero, sub_self] at this; rw [← this]; module
        exact (mul_eq_zero.mp ((smul_eq_zero.mp hc).resolve_right hv₀0)).resolve_right
          (sub_ne_zero.mpr hdiff)
      have hf1 : f 1 = 0 := by
        rw [hf0, zero_smul, zero_add] at hf'
        exact (smul_eq_zero.mp hf').resolve_right hv₁0
      intro i; fin_cases i <;> assumption
    have hspanV : Submodule.span ℂ (Set.range ![v₀, v₁]) = ⊤ := by
      have hrng : Set.range ![v₀, v₁] = {v₀, v₁} := by
        ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
      rw [hrng]; exact span_pair_eq_top_of_actions hρ hv₀0 rfl hsv₁ hrv₀ hrv₁
    let bV : Module.Basis (Fin 2) ℂ V := Module.Basis.mk hli (le_of_eq hspanV.symm)
    let eP : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      LinearEquiv.ofLinearMap (eigenChangeMat m k).toLin' (eigenChangeMatInv m k).toLin'
        (by rw [← Matrix.toLin'_mul, eigenChangeMat_mul_inv hk hkm.le, Matrix.toLin'_one])
        (by rw [← Matrix.toLin'_mul, eigenChangeMatInv_mul hk hkm.le, Matrix.toLin'_one])
    let eVU : V ≃ₗ[ℂ] (Fin 2 → ℂ) := bV.equivFun.trans eP
    have hbV0 : bV 0 = v₀ := Module.Basis.mk_apply _ _ 0
    have hbV1 : bV 1 = v₁ := Module.Basis.mk_apply _ _ 1
    have heVU0 : eVU v₀ = eigenVecPlus m k := by
      have hbv0 : bV.equivFun v₀ = Pi.single 0 1 := by
        rw [← hbV0]; refine funext_fin_two ?_ ?_ <;> simp
      change (eigenChangeMat m k).toLin' (bV.equivFun v₀) = eigenVecPlus m k
      rw [hbv0, Matrix.toLin'_apply]
      refine funext_fin_two ?_ ?_ <;> simp [eigenVecPlus, eigenChangeMat, Matrix.mulVec, dotProduct]
    have heVU1 : eVU v₁ = eigenVecMinus m k := by
      have hbv1 : bV.equivFun v₁ = Pi.single 1 1 := by
        rw [← hbV1]; refine funext_fin_two ?_ ?_ <;> simp
      change (eigenChangeMat m k).toLin' (bV.equivFun v₁) = eigenVecMinus m k
      rw [hbv1, Matrix.toLin'_apply]
      refine funext_fin_two ?_ ?_ <;>
        simp [eigenVecMinus, eigenChangeMat, Matrix.mulVec, dotProduct]
    have hsr0 : eVU.toLinearMap ∘ₗ ρ (.sr 0) = rhoK m k hk hkm.le (.sr 0) ∘ₗ eVU.toLinearMap := by
      refine bV.ext fun i => ?_
      rcases fin_two_cases i with rfl | rfl
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hbV0, heVU0]
        rw [rhoK_sr_zero_eigenVecPlus, ← heVU1]
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hbV1, hsv₁, heVU1]
        rw [rhoK_sr_zero_eigenVecMinus, ← heVU0]
    have hr1 : eVU.toLinearMap ∘ₗ ρ (.r 1) = rhoK m k hk hkm.le (.r 1) ∘ₗ eVU.toLinearMap := by
      refine bV.ext fun i => ?_
      rcases fin_two_cases i with rfl | rfl
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hbV0, hrv₀, map_smul, heVU0]
        rw [rhoK_r_one_eigenVecPlus]
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hbV1, hrv₁, map_smul, heVU1]
        rw [rhoK_r_one_eigenVecMinus]
    have hsr1 : eVU.toLinearMap ∘ₗ ρ (.sr 1) = rhoK m k hk hkm.le (.sr 1) ∘ₗ eVU.toLinearMap := by
      have hsr1_eq : (DihedralGroup.sr 1 : DihedralGroup m) = .sr 0 * .r 1 := by
        rw [DihedralGroup.sr_mul_r, zero_add]
      rw [hsr1_eq, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, hsr0, LinearMap.comp_assoc, hr1, ← LinearMap.comp_assoc]
    exact ⟨k, hk, hkm, ⟨Representation.Equiv.mk eVU
      (isIntertwiningMap_of_sr_zero_sr_one _ hsr0 hsr1)⟩⟩

private def equivOneDimOfGenerators {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (DihedralGroup m) V} {σ : Representation ℂ (DihedralGroup m) ℂ}
    (e : V ≃ₗ[ℂ] ℂ) (h0 : ∀ v, e (ρ (.sr 0) v) = σ (.sr 0) (e v))
    (h1 : ∀ v, e (ρ (.sr 1) v) = σ (.sr 1) (e v)) : ρ.Equiv σ :=
  Representation.Equiv.mk e <| isIntertwiningMap_of_sr_zero_sr_one e.toLinearMap
    (LinearMap.ext h0) (LinearMap.ext h1)

/-- Serre's classification of irreducible complex representations of `DihedralGroup m` when `m` is
odd (`2 ≤ m`): every irreducible representation is equivalent to `trivRepFin m`, `signRepFin m`, or
`rhoK m k` for some `1 ≤ k` with `2 * k < m`. -/
theorem isIrreducible_finDihedral_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) (hρ : ρ.IsIrreducible) :
    Nonempty (ρ.Equiv (trivRepFin m)) ∨ Nonempty (ρ.Equiv (signRepFin m)) ∨
      ∃ (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k < m), Nonempty (ρ.Equiv (rhoK m k hk hkm.le)) := by
  rcases isIrreducible_finDihedral_aux hm ρ hρ with
    ⟨ε₀, ε₁, hε₀, hε₁, hpow, e, he0, he1⟩ | ⟨k, hk, hkm, he⟩
  · have hprod1 : ε₀ * ε₁ = 1 := by
      have hm1 : (-1 : ℂ) ^ m = -1 := hodd.neg_one_pow
      rcases hε₀ with rfl | rfl <;> rcases hε₁ with rfl | rfl
      · simp
      · exfalso; norm_num at hpow; rw [hm1] at hpow; norm_num at hpow
      · exfalso; norm_num at hpow; rw [hm1] at hpow; norm_num at hpow
      · simp
    rcases hε₀ with rfl | rfl
    · have : ε₁ = 1 := by simpa using hprod1
      subst this
      exact Or.inl ⟨equivOneDimOfGenerators e (fun v => by simpa using he0 v)
        (fun v => by simpa using he1 v)⟩
    · have : ε₁ = -1 := by linear_combination -(hprod1 : -1 * ε₁ = 1)
      subst this
      exact Or.inr (Or.inl ⟨equivOneDimOfGenerators e
        (fun v => by simp [he0 v]) (fun v => by simp [he1 v])⟩)
  · exact Or.inr (Or.inr ⟨k, hk, hkm, he⟩)

/-- Serre's classification of irreducible complex representations of `DihedralGroup m` when `m` is
even (`2 ≤ m`): every irreducible representation is equivalent to `trivRepFin m`, `signRepFin m`,
`signLeftRepFin heven`, `signRightRepFin heven`, or `rhoK m k` for some `1 ≤ k` with `2 * k < m`. -/
theorem isIrreducible_finDihedral_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) (hρ : ρ.IsIrreducible) :
    Nonempty (ρ.Equiv (trivRepFin m)) ∨ Nonempty (ρ.Equiv (signRepFin m)) ∨
      Nonempty (ρ.Equiv (signLeftRepFin heven)) ∨
      Nonempty (ρ.Equiv (signRightRepFin heven)) ∨
      ∃ (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k < m), Nonempty (ρ.Equiv (rhoK m k hk hkm.le)) := by
  rcases isIrreducible_finDihedral_aux hm ρ hρ with
    ⟨ε₀, ε₁, hε₀, hε₁, _, e, he0, he1⟩ | ⟨k, hk, hkm, he⟩
  · rcases hε₀ with rfl | rfl <;> rcases hε₁ with rfl | rfl
    · exact Or.inl ⟨equivOneDimOfGenerators e
        (fun v => by simpa using he0 v) (fun v => by simpa using he1 v)⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨equivOneDimOfGenerators e
        (fun v => by simp [he0 v]) (fun v => by simp [he1 v])⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨equivOneDimOfGenerators e
        (fun v => by simp [he0 v]) (fun v => by simp [he1 v])⟩))
    · exact Or.inr (Or.inl ⟨equivOneDimOfGenerators e
        (fun v => by simp [he0 v]) (fun v => by simp [he1 v])⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, hkm, he⟩)))

/-! ### Eigenspaces, Schur's Lemma, and Quotient Factorization -/

/-- The `+1`-eigenspace of `sr 0` under `rhoK m k` is spanned by `![cos(k π / m), 1]`. -/
theorem ker_rhoK_sr_zero_sub_one_eq_span {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    LinearMap.ker (rhoK m k hk hkm (.sr 0) - 1) =
      Submodule.span ℂ {![(Real.cos ((k : ℝ) * Real.pi / m) : ℂ), 1]} := by
  set c : ℂ := (Real.cos ((k : ℝ) * Real.pi / m) : ℂ)
  ext v
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
    rhoK_sr_zero_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hv0 : -v 0 + 2 * c * v 1 = v 0 := by simpa [c] using congrFun hv 0
    have hv0' : v 0 = c * v 1 := by linear_combination -hv0 / 2
    refine ⟨v 1, ?_⟩; refine funext_fin_two ?_ ?_ <;> simp [hv0', mul_comm]
  · rintro ⟨a, rfl⟩; refine funext_fin_two ?_ ?_
    · simp [c]; ring
    · simp

/-- The `+1`-eigenspace of `sr 1` under `rhoK m k` is spanned by `![1, cos(k π / m)]`. -/
theorem ker_rhoK_sr_one_sub_one_eq_span {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    LinearMap.ker (rhoK m k hk hkm (.sr 1) - 1) =
      Submodule.span ℂ {![1, (Real.cos ((k : ℝ) * Real.pi / m) : ℂ)]} := by
  set c : ℂ := (Real.cos ((k : ℝ) * Real.pi / m) : ℂ)
  ext v
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
    rhoK_sr_one_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hv1 : 2 * c * v 0 - v 1 = v 1 := by simpa [c] using congrFun hv 1
    have hv1' : v 1 = c * v 0 := by linear_combination -hv1 / 2
    refine ⟨v 0, ?_⟩; refine funext_fin_two ?_ ?_ <;> simp [hv1', mul_comm]
  · rintro ⟨a, rfl⟩; refine funext_fin_two ?_ ?_
    · simp
    · simp [c]; ring

/-- The `+1`-eigenspace of `sr 0` under `rhoK m k` has dimension `1`. -/
theorem ker_rhoK_sr_zero_sub_one_finrank {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    Module.finrank ℂ (LinearMap.ker (rhoK m k hk hkm (.sr 0) - 1)) = 1 := by
  rw [ker_rhoK_sr_zero_sub_one_eq_span hk hkm, finrank_span_singleton]
  intro h0; simpa using congrFun h0 1

/-- The `+1`-eigenspace of `sr 1` under `rhoK m k` has dimension `1`. -/
theorem ker_rhoK_sr_one_sub_one_finrank {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    Module.finrank ℂ (LinearMap.ker (rhoK m k hk hkm (.sr 1) - 1)) = 1 := by
  rw [ker_rhoK_sr_one_sub_one_eq_span hk hkm, finrank_span_singleton]
  intro h0; simpa using congrFun h0 0

/-- No nonzero vector in `Fin 2 → ℂ` is fixed simultaneously by `sr 0` and `sr 1` under
`rhoK m k`. -/
theorem eq_zero_of_rhoK_sr_fixed {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) {v : Fin 2 → ℂ}
    (h0 : rhoK m k hk hkm (.sr 0) v = v) (h1 : rhoK m k hk hkm (.sr 1) v = v) : v = 0 := by
  set c : ℝ := Real.cos ((k : ℝ) * Real.pi / m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 < (k : ℝ) * Real.pi / m := by positivity
  have hθpi : (k : ℝ) * Real.pi / m < Real.pi := by
    rw [div_lt_iff₀ hm0]; have hklt : (k : ℝ) < m := by exact_mod_cast (by omega : k < m)
    nlinarith [Real.pi_pos]
  have hc_lt : c < 1 := by
    simpa [c, Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ0.le, hθpi.le⟩ hθ0
  have hc_gt : -1 < c := by
    simpa [c, Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hθpi
  have hcsq : (1 : ℂ) - (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by nlinarith : (1 : ℝ) - c ^ 2 ≠ 0)
  have hv0 : v 0 = (c : ℂ) * v 1 := by
    have h := congrFun h0 0; rw [rhoK_sr_zero_apply] at h; simp only [Matrix.cons_val_zero] at h
    linear_combination -h / 2
  have hv1 : v 1 = (c : ℂ) * v 0 := by
    have h := congrFun h1 1; rw [rhoK_sr_one_apply] at h
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linear_combination -h / 2
  have hv0' : (1 - (c : ℂ) ^ 2) * v 0 = 0 := by
    calc (1 - (c : ℂ) ^ 2) * v 0 = v 0 - (c : ℂ) * ((c : ℂ) * v 0) := by ring
      _ = v 0 - (c : ℂ) * v 1 := by rw [← hv1]
      _ = 0 := sub_eq_zero.mpr hv0
  have hv0_eq : v 0 = 0 := (mul_eq_zero.mp hv0').resolve_left hcsq
  exact funext_fin_two hv0_eq (by simp [hv1, hv0_eq])

/-- Schur's lemma for `rhoK`: every equivariant endomorphism in `(rhoK m k).endSubalgebra` is a
scalar multiple of the identity (`1 ≤ k`, `2 * k < m`). -/
theorem endSubalgebra_rhoK_eq_scalar {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m)
    (f : (rhoK m k hk hkm.le).endSubalgebra) :
    ∃ c : ℂ, (f : Module.End ℂ (Fin 2 → ℂ)) = c • LinearMap.id := by
  have : (rhoK m k hk hkm.le).IsIrreducible := isIrreducible_rhoK hk hkm
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul f.1
    (Representation.mem_endSubalgebra_iff_apply.mp f.2)
  exact ⟨c, LinearMap.ext hc⟩

/-- Schur's lemma in unbundled `IntertwiningMap` form for `rhoK` (`1 ≤ k`, `2 * k < m`). -/
theorem intertwiningMap_rhoK_eq_scalar {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m)
    (f : (rhoK m k hk hkm.le).IntertwiningMap (rhoK m k hk hkm.le)) :
    ∃ c : ℂ, ∀ v, f v = c • v := by
  have : (rhoK m k hk hkm.le).IsIrreducible := isIrreducible_rhoK hk hkm
  exact Representation.IsIrreducible.exists_forall_apply_eq_smul f.toLinearMap f.isIntertwining

/-- The natural quotient homomorphism `DihedralGroup m →* DihedralGroup (m / d)` when `d ∣ m`. -/
def dihedralQuotHom {m d : ℕ} (hdm : d ∣ m) : DihedralGroup m →* DihedralGroup (m / d) :=
  TauCeti.dihedralHom (s := DihedralGroup.sr (0 : ZMod (m / d)))
    (t := DihedralGroup.sr (1 : ZMod (m / d)))
    (DihedralGroup.sr_mul_self 0) (DihedralGroup.sr_mul_self 1) (by
      rw [DihedralGroup.sr_mul_sr, sub_zero, DihedralGroup.r_one_pow]
      obtain ⟨q, rfl⟩ := hdm
      rcases eq_or_ne d 0 with rfl | hd0
      · simp
      · rw [Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hd0), Nat.cast_mul,
          ZMod.natCast_self, mul_zero, DihedralGroup.r_zero])

@[simp] theorem dihedralQuotHom_sr_zero {m d : ℕ} (hdm : d ∣ m) :
    dihedralQuotHom hdm (.sr 0) = .sr 0 := dihedralHom_sr_zero _ _ _

@[simp] theorem dihedralQuotHom_sr_one {m d : ℕ} (hdm : d ∣ m) :
    dihedralQuotHom hdm (.sr 1) = .sr 1 := dihedralHom_sr_one _ _ _

@[simp] theorem dihedralQuotHom_r_one {m d : ℕ} (hdm : d ∣ m) :
    dihedralQuotHom hdm (.r 1) = .r 1 := by
  rw [dihedralQuotHom, dihedralHom_r_one, DihedralGroup.sr_mul_sr, sub_zero]

theorem dihedralQuotHom_r {m d : ℕ} (hdm : d ∣ m) (i : ℤ) :
    dihedralQuotHom hdm (.r (i : ZMod m)) = .r (i : ZMod (m / d)) := by
  rw [← DihedralGroup.r_one_zpow, map_zpow, dihedralQuotHom_r_one, DihedralGroup.r_one_zpow]

theorem dihedralQuotHom_sr {m d : ℕ} (hdm : d ∣ m) (i : ℤ) :
    dihedralQuotHom hdm (.sr (i : ZMod m)) = .sr (i : ZMod (m / d)) := by
  have hsr : (DihedralGroup.sr (i : ZMod m) : DihedralGroup m) = .sr 0 * .r (i : ZMod m) := by
    rw [DihedralGroup.sr_mul_r, zero_add]
  rw [hsr, map_mul, dihedralQuotHom_sr_zero, dihedralQuotHom_r, DihedralGroup.sr_mul_r, zero_add]

/-- The quotient homomorphism `dihedralQuotHom` is surjective. -/
theorem dihedralQuotHom_surjective {m d : ℕ} (hdm : d ∣ m) :
    Function.Surjective (dihedralQuotHom hdm) := by
  rintro (j | j)
  · exact ⟨.r ((ZMod.cast j : ℤ) : ZMod m), by rw [dihedralQuotHom_r, ZMod.intCast_zmod_cast]⟩
  · exact ⟨.sr ((ZMod.cast j : ℤ) : ZMod m), by rw [dihedralQuotHom_sr, ZMod.intCast_zmod_cast]⟩

/-- If `d ≥ 1` divides both `k` and `m`, then `rhoK m k` factors through `dihedralQuotHom hdm` via
`rhoK (m / d) (k / d)`. -/
theorem rhoK_comp_dihedralQuotHom {m k d : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    (hd : 1 ≤ d) (hdk : d ∣ k) (hdm : d ∣ m) :
    rhoK m k hk hkm =
      (rhoK (m / d) (k / d)
        (Nat.div_pos (Nat.le_of_dvd hk hdk) hd)
        (by
          have h1 : d * (2 * (k / d)) ≤ d * (m / d) := by
            calc d * (2 * (k / d)) = 2 * (d * (k / d)) := by ring
              _ = 2 * k := by rw [Nat.mul_div_cancel' hdk]
              _ ≤ m := hkm
              _ = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
          exact Nat.le_of_mul_le_mul_left h1 hd)).comp (dihedralQuotHom hdm) := by
  have hpos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk hdk) hd
  have hle : 2 * (k / d) ≤ m / d := Nat.le_of_mul_le_mul_left (by
    calc d * (2 * (k / d)) = 2 * (d * (k / d)) := by ring
      _ = 2 * k := by rw [Nat.mul_div_cancel' hdk]
      _ ≤ m := hkm
      _ = d * (m / d) := (Nat.mul_div_cancel' hdm).symm) hd
  have hangle : ((k / d : ℕ) : ℝ) * Real.pi / ((m / d : ℕ) : ℝ) =
      (k : ℝ) * Real.pi / (m : ℝ) := by
    have hk_eq : (k : ℝ) = (d : ℝ) * ((k / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdk).symm
    have hm_eq : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdm).symm
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdk_le : d ≤ k := Nat.le_of_dvd hk hdk
    have hmd0 : ((m / d : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ m / d := Nat.div_pos (by omega) hd; exact Nat.cast_ne_zero.mpr (by omega)
    rw [hk_eq, hm_eq]; field_simp
  refine monoidHom_ext_dihedral ?_ ?_
  · change rhoK m k hk hkm (.sr 0) = rhoK (m / d) (k / d) hpos hle (dihedralQuotHom hdm (.sr 0))
    rw [dihedralQuotHom_sr_zero, rhoK_sr_zero, rhoK_sr_zero]
    congr 1; refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [hangle]
  · change rhoK m k hk hkm (.sr 1) = rhoK (m / d) (k / d) hpos hle (dihedralQuotHom hdm (.sr 1))
    rw [dihedralQuotHom_sr_one, rhoK_sr_one, rhoK_sr_one]
    congr 1; refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [hangle]

/-! ### Invariant Bilinear and Sesquilinear Forms -/

private lemma form_coeffs_of_dihedral_rels {c : ℝ} (hc0 : (c : ℂ) ≠ 0)
    {a00 a01 a10 a11 : ℂ}
    (hr01 : -(2 * (c : ℂ) * a00) + -a01 = a01) (hr10 : -(2 * (c : ℂ) * a00 + a10) = a10)
    (ht01 : -(a01 + 2 * (c : ℂ) * a11) = a01) :
    a01 = -(c : ℂ) * a00 ∧ a10 = -(c : ℂ) * a00 ∧ a11 = a00 := by
  have h01 : a01 = -(c : ℂ) * a00 := by linear_combination -hr01 / 2
  have h10 : a10 = -(c : ℂ) * a00 := by linear_combination -hr10 / 2
  have h01' : a01 = -(c : ℂ) * a11 := by linear_combination -ht01 / 2
  have hmul : (c : ℂ) * a11 = (c : ℂ) * a00 := by
    rw [← neg_inj, ← neg_mul, ← neg_mul, ← h01', ← h01]
  exact ⟨h01, h10, mul_left_cancel₀ hc0 hmul⟩

/-- The canonical `DihedralGroup m`-invariant symmetric bilinear form on `rhoK m k`, with Gram
matrix `[[1, -cos(k π / m)], [-cos(k π / m), 1]]` in the reflection basis. -/
noncomputable def rhoKBilinForm (m k : ℕ) : LinearMap.BilinForm ℂ (Fin 2 → ℂ) :=
  Matrix.toBilin' (Matrix.of fun i j : Fin 2 =>
    if i = j then (1 : ℂ) else -(Real.cos ((k : ℝ) * Real.pi / m) : ℂ))

theorem rhoKBilinForm_apply (m k : ℕ) (x y : Fin 2 → ℂ) :
    rhoKBilinForm m k x y = x 0 * y 0 + x 1 * y 1 -
      (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) * (x 0 * y 1 + x 1 * y 0) := by
  simp only [rhoKBilinForm, Matrix.toBilin'_apply, Fin.sum_univ_two, Matrix.of_apply]
  norm_num; ring

@[simp] theorem rhoKBilinForm_single_zero_zero (m k : ℕ) :
    rhoKBilinForm m k (Pi.single 0 1) (Pi.single 0 1) = 1 := by simp [rhoKBilinForm_apply]

@[simp] theorem rhoKBilinForm_single_one_one (m k : ℕ) :
    rhoKBilinForm m k (Pi.single 1 1) (Pi.single 1 1) = 1 := by simp [rhoKBilinForm_apply]

@[simp] theorem rhoKBilinForm_single_zero_one (m k : ℕ) :
    rhoKBilinForm m k (Pi.single 0 1) (Pi.single 1 1) =
      -(Real.cos ((k : ℝ) * Real.pi / m) : ℂ) := by simp [rhoKBilinForm_apply]

@[simp] theorem rhoKBilinForm_single_one_zero (m k : ℕ) :
    rhoKBilinForm m k (Pi.single 1 1) (Pi.single 0 1) =
      -(Real.cos ((k : ℝ) * Real.pi / m) : ℂ) := by simp [rhoKBilinForm_apply]

theorem rhoKBilinForm_ne_zero (m k : ℕ) : rhoKBilinForm m k ≠ 0 := fun h => by
  have h1 : rhoKBilinForm m k (Pi.single 0 1) (Pi.single 0 1) = 0 := by rw [h]; rfl
  simp at h1

theorem rhoKBilinForm_isSymm (m k : ℕ) : (rhoKBilinForm m k).IsSymm :=
  ⟨fun x y => by simp only [rhoKBilinForm_apply]; ring⟩

theorem isInvariantForm_rhoKBilinForm {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    TauCeti.Representation.IsInvariantForm (rhoK m k hk hkm) (rhoKBilinForm m k) := by
  refine isInvariantForm_of_sr_zero_sr_one ?_ ?_
  · intro x y; simp only [rhoK_sr_zero_apply, rhoKBilinForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  · intro x y; simp only [rhoK_sr_one_apply, rhoKBilinForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring

/-- Classification of `DihedralGroup m`-invariant bilinear forms on `rhoK m k` (`1 ≤ k`,
`2 * k < m`): every invariant bilinear form is a scalar multiple of `rhoKBilinForm m k`. -/
theorem isInvariantForm_rhoK_iff {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m)
    (B : LinearMap.BilinForm ℂ (Fin 2 → ℂ)) :
    TauCeti.Representation.IsInvariantForm (rhoK m k hk hkm.le) B ↔
      ∃ c : ℂ, B = c • rhoKBilinForm m k := by
  constructor
  · intro hB
    set c : ℝ := Real.cos ((k : ℝ) * Real.pi / m)
    have hc0 : (c : ℂ) ≠ 0 := cos_k_pi_div_m_ne_zero hk hkm
    have hr01 := hB.apply (.sr 0) (Pi.single 0 1) (Pi.single 1 1)
    have hr10 := hB.apply (.sr 0) (Pi.single 1 1) (Pi.single 0 1)
    have ht01 := hB.apply (.sr 1) (Pi.single 0 1) (Pi.single 1 1)
    simp only [rhoK_sr_zero_single_zero, rhoK_sr_zero_single_one,
      rhoK_sr_one_single_zero, rhoK_sr_one_single_one,
      map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply] at hr01 hr10 ht01
    rw [LinearMap.map_smul, smul_eq_mul] at hr01
    rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul] at hr10 ht01
    obtain ⟨hb01, hb10, hb11⟩ := form_coeffs_of_dihedral_rels hc0 hr01 hr10 ht01
    refine ⟨B (Pi.single 0 1) (Pi.single 0 1), LinearMap.BilinForm.toMatrix'.injective ?_⟩
    refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
      (simp only [LinearMap.BilinForm.toMatrix'_apply, LinearMap.smul_apply, smul_eq_mul,
        rhoKBilinForm_single_zero_zero, rhoKBilinForm_single_zero_one,
        rhoKBilinForm_single_one_zero, rhoKBilinForm_single_one_one, hb01, hb10, hb11, c]; ring)
  · rintro ⟨c, rfl⟩; exact (isInvariantForm_rhoKBilinForm hk hkm.le).smul c

/-- Every `DihedralGroup m`-invariant bilinear form on `rhoK m k` (`1 ≤ k`, `2 * k < m`) is
symmetric. -/
theorem isSymm_of_isInvariantForm_rhoK {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m)
    {B : LinearMap.BilinForm ℂ (Fin 2 → ℂ)}
    (hB : TauCeti.Representation.IsInvariantForm (rhoK m k hk hkm.le) B) : B.IsSymm := by
  obtain ⟨c, rfl⟩ := (isInvariantForm_rhoK_iff hk hkm B).mp hB
  exact (rhoKBilinForm_isSymm m k).smul c

/-- The canonical `DihedralGroup m`-invariant Hermitian sesquilinear form on `rhoK m k`.
Note that Mathlib/TauCeti's `Representation.IsInvariantSesqForm` takes sesquilinear forms that are
conjugate-linear in the first argument and linear in the second (`V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ`); since the
Gram matrix `[[1, -cos(k π / m)], [-cos(k π / m), 1]]` is real symmetric, this matches the
opposite-sided convention up to swapping arguments. -/
noncomputable def rhoKSesqForm (m k : ℕ) : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  Matrix.toLinearMapₛₗ₂' ℂ (starRingEnd ℂ) (RingHom.id ℂ)
    (Matrix.of fun i j : Fin 2 =>
      if i = j then (1 : ℂ) else -(Real.cos ((k : ℝ) * Real.pi / m) : ℂ))

theorem rhoKSesqForm_apply (m k : ℕ) (x y : Fin 2 → ℂ) :
    rhoKSesqForm m k x y =
      starRingEnd ℂ (x 0) * y 0 + starRingEnd ℂ (x 1) * y 1 -
        (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) *
          (starRingEnd ℂ (x 0) * y 1 + starRingEnd ℂ (x 1) * y 0) := by
  simp only [rhoKSesqForm, Matrix.toLinearMapₛₗ₂'_apply, Fin.sum_univ_two, Matrix.of_apply,
    RingHom.id_apply, smul_eq_mul]
  norm_num; ring

@[simp] theorem rhoKSesqForm_single_zero_zero (m k : ℕ) :
    rhoKSesqForm m k (Pi.single 0 1) (Pi.single 0 1) = 1 := by simp [rhoKSesqForm_apply]

@[simp] theorem rhoKSesqForm_single_one_one (m k : ℕ) :
    rhoKSesqForm m k (Pi.single 1 1) (Pi.single 1 1) = 1 := by simp [rhoKSesqForm_apply]

@[simp] theorem rhoKSesqForm_single_zero_one (m k : ℕ) :
    rhoKSesqForm m k (Pi.single 0 1) (Pi.single 1 1) =
      -(Real.cos ((k : ℝ) * Real.pi / m) : ℂ) := by simp [rhoKSesqForm_apply]

@[simp] theorem rhoKSesqForm_single_one_zero (m k : ℕ) :
    rhoKSesqForm m k (Pi.single 1 1) (Pi.single 0 1) =
      -(Real.cos ((k : ℝ) * Real.pi / m) : ℂ) := by simp [rhoKSesqForm_apply]

theorem rhoKSesqForm_ne_zero (m k : ℕ) : rhoKSesqForm m k ≠ 0 := fun h => by
  have h1 : rhoKSesqForm m k (Pi.single 0 1) (Pi.single 0 1) = 0 := by rw [h]; rfl
  simp at h1

theorem rhoKSesqForm_isSymm (m k : ℕ) : (rhoKSesqForm m k).IsSymm :=
  ⟨fun x y => by
    simp only [rhoKSesqForm_apply, map_sub, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_conj]; ring⟩

theorem isInvariantSesqForm_rhoKSesqForm {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    Representation.IsInvariantSesqForm (rhoK m k hk hkm) (rhoKSesqForm m k) := by
  refine isInvariantSesqForm_of_sr_zero_sr_one ?_ ?_
  · intro x y; simp only [rhoK_sr_zero_apply, rhoKSesqForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_neg, map_mul, map_ofNat, Complex.conj_ofReal]; ring
  · intro x y; simp only [rhoK_sr_one_apply, rhoKSesqForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_sub, map_mul, map_ofNat, Complex.conj_ofReal]; ring

/-- Classification of `DihedralGroup m`-invariant sesquilinear forms on `rhoK m k` (`1 ≤ k`,
`2 * k < m`): every invariant sesquilinear form is a scalar multiple of `rhoKSesqForm m k`. -/
theorem isInvariantSesqForm_rhoK_iff {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m)
    (H : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ) :
    Representation.IsInvariantSesqForm (rhoK m k hk hkm.le) H ↔
      ∃ c : ℂ, H = c • rhoKSesqForm m k := by
  constructor
  · intro hH
    set c : ℝ := Real.cos ((k : ℝ) * Real.pi / m)
    have hc0 : (c : ℂ) ≠ 0 := cos_k_pi_div_m_ne_zero hk hkm
    have hr01 := hH.apply (.sr 0) (Pi.single 0 1) (Pi.single 1 1)
    have hr10 := hH.apply (.sr 0) (Pi.single 1 1) (Pi.single 0 1)
    have ht01 := hH.apply (.sr 1) (Pi.single 0 1) (Pi.single 1 1)
    simp only [rhoK_sr_zero_single_zero, rhoK_sr_zero_single_one,
      rhoK_sr_one_single_zero, rhoK_sr_one_single_one,
      map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply] at hr01 hr10 ht01
    rw [LinearMap.map_smul, smul_eq_mul] at hr01
    rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, map_ofNat,
      Complex.conj_ofReal] at hr10 ht01
    obtain ⟨hh01, hh10, hh11⟩ := form_coeffs_of_dihedral_rels hc0 hr01 hr10 ht01
    refine ⟨H (Pi.single 0 1) (Pi.single 0 1),
      (LinearMap.toMatrixₛₗ₂' ℂ (σ₁ := starRingEnd ℂ) (σ₂ := RingHom.id ℂ)).injective ?_⟩
    refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
      (simp only [LinearMap.toMatrixₛₗ₂'_apply, LinearMap.smul_apply, smul_eq_mul,
        rhoKSesqForm_single_zero_zero, rhoKSesqForm_single_zero_one,
        rhoKSesqForm_single_one_zero, rhoKSesqForm_single_one_one, hh01, hh10, hh11, c]; ring)
  · rintro ⟨c, rfl⟩; exact (isInvariantSesqForm_rhoKSesqForm hk hkm.le).smul c

/-- A scalar multiple `c • rhoKSesqForm m k` is Hermitian (`IsSymm`) if and only if `c` is real
(`c.im = 0`). -/
theorem isSymm_smul_rhoKSesqForm_iff (m k : ℕ) (c : ℂ) :
    (c • rhoKSesqForm m k).IsSymm ↔ c.im = 0 := by
  constructor
  · intro h
    have h00 := h.eq (Pi.single 0 1) (Pi.single 0 1)
    simp only [LinearMap.smul_apply, rhoKSesqForm_single_zero_zero, smul_eq_mul, mul_one] at h00
    exact Complex.conj_eq_iff_im.mp h00
  · intro him
    have hconj : starRingEnd ℂ c = c := Complex.conj_eq_iff_im.mpr him
    refine ⟨fun x y => ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, hconj, (rhoKSesqForm_isSymm m k).eq]

end Papers.arxiv_2306_12846
