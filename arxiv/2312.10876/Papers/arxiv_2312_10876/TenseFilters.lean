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

public import Papers.arxiv_2312_10876.KalmanEquivalence

/-!
# Congruences and a Round Trip Between Tense Filters

This module formalizes Section 6 of Calomino, Pelaitay, and Zuluaga Botero,
*An alternative definition of tense operators on residuated lattices* (`arXiv:2312.10876v1`):

- `TenseICRDLCon L`: congruences of a tense ICRDL-algebra `L` (extending `ResiduatedCon L` from
  `PaperLib.Logic.NonClassical.ResiduatedLattice` with compatibility under `G, H, F, P`).
- `TenseDRLCon A`: congruences of a tense DRL-algebra `A` (compatibility with `⊔, ⊓, *, ~, G, H`),
  canonically equivalent to `TenseICRDLCon A` via `inv x = x ⇨ ⊥`.
- Lemma 29 (`\label{iso gamma}`, lines 705–710) and Lemma 30 (`\label{iso theta}`, lines 712–717):
  mutually inverse congruence maps `gammaOfTheta` (`γ_θ`) and `thetaOfGamma` (`θ^γ`) between `L`
  and `KalmanAlgebra L`.
- Theorem 31 (`\label{iso congruencias via funtor K}`, lines 722–724): order isomorphism
  `conKalmanOrderIso : TenseICRDLCon L ≃o TenseDRLCon (KalmanAlgebra L)`.
- Definition 32 (lines 727–729) and Remark 33 (`\label{vale}`, lines 731–733): `TenseFilter L` and
  automatic closure under `F` and `P` (`TenseFilter.F_mem`, `TenseFilter.P_mem`).
- Theorem 34 (`\label{congruences tICRDL}`, lines 738–748) and Corollary 35
  (`\label{congruencias tDRL}`, lines 754–756): mutually-inverse poset isomorphisms
  `tenseICRDLConFilterIso : TenseICRDLCon L ≃o TenseFilter L` and
  `tenseDRLConFilterIso : TenseDRLCon A ≃o TenseFilter A`.
- Cone congruence isomorphism `w : Con(A) → Con(C(A))` (lines 694, 759–766, 777):
  `coneConOfDRL`, `drlConOfCone`, `conConeOrderIso`, and `conConeOrderIso_r_iff`.
- Lemma 36 (`\label{Fil(A) to Fil(C(A))}`, lines 769–782), Lemma 37
  (`\label{Fil(C(A)) to Fil(A)}`, lines 798–824), and Theorem 38 (lines 826–831): mutually-inverse
  poset isomorphism `tenseFilterConeOrderIso : TenseFilter A ≃o TenseFilter (ConeAlgebra A)`.
- Theorem 39 (lines 843–845): mutually-inverse poset isomorphism
  `tenseFilterKalmanOrderIso : TenseFilter L ≃o TenseFilter (KalmanAlgebra L)`.

## Main declarations

- `TenseICRDLCon`, `TenseDRLCon`, `tenseDRLConEquivICRDLCon`.
- `gammaOfTheta`, `thetaOfGamma`, `conKalmanOrderIso`.
- `TenseFilter`, `TenseFilter.F_mem`, `TenseFilter.P_mem`.
- `filterOfCon`, `conOfFilter`, `tenseICRDLConFilterIso`, `tenseDRLConFilterIso`.
- `coneConOfDRL`, `drlConOfCone`, `conConeOrderIso`, `conConeOrderIso_r_iff`.
- `coneFilterOfDRL`, `drlFilterOfCone`, `tenseFilterConeOrderIso`.
- `kalmanFilterOfICRDL`, `icrdlFilterOfKalman`, `tenseFilterKalmanOrderIso`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 6
(lines 692–845):

- Lemma 29 (`\label{iso gamma}`, lines 705–710): `gammaOfTheta`.
- Lemma 30 (`\label{iso theta}`, lines 712–717): `thetaOfGamma`.
- Theorem 31 (`\label{iso congruencias via funtor K}`, lines 722–724): `conKalmanOrderIso`.
- Definition 32 (lines 727–729): `TenseFilter`.
- Remark 33 (`\label{vale}`, lines 731–733): `TenseFilter.F_mem`, `TenseFilter.P_mem`.
- Theorem 34 (`\label{congruences tICRDL}`, lines 738–748): `filterOfCon`, `conOfFilter`,
  `tenseICRDLConFilterIso`.
- Corollary 35 (`\label{congruencias tDRL}`, lines 754–756): `tenseDRLConFilterIso`.
- Cone congruence isomorphism `w` (lines 694, 759–766, 777): `coneConOfDRL`, `drlConOfCone`,
  `conConeOrderIso`, `conConeOrderIso_r_iff`, `filterOfCon_coneConOfDRL`.
- Lemma 36 (`\label{Fil(A) to Fil(C(A))}`, lines 769–782): `coneFilterOfDRL`.
- Lemma 37 (`\label{Fil(C(A)) to Fil(A)}`, lines 798–824): `drlFilterOfCone`.
- Theorem 38 (lines 826–831): `tenseFilterConeOrderIso`.
- Theorem 39 (lines 843–845): `kalmanFilterOfICRDL`, `icrdlFilterOfKalman`,
  `tenseFilterKalmanOrderIso`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10876

open ICRDLAlgebra

/-! ### Congruences of Tense ICRDL-Algebras and Tense DRL-Algebras -/

/-- A congruence on a `TenseICRDLAlgebra L`: a residuated-lattice congruence (`ResiduatedCon L`)
additionally compatible with `G, H, F, P`. -/
structure TenseICRDLCon (L : Type*) [TenseICRDLAlgebra L] extends ResiduatedCon L where
  map_G' {x y : L} : r x y → r (TenseICRDLAlgebra.G x) (TenseICRDLAlgebra.G y)
  map_H' {x y : L} : r x y → r (TenseICRDLAlgebra.H x) (TenseICRDLAlgebra.H y)
  map_F' {x y : L} : r x y → r (TenseICRDLAlgebra.F x) (TenseICRDLAlgebra.F y)
  map_P' {x y : L} : r x y → r (TenseICRDLAlgebra.P x) (TenseICRDLAlgebra.P y)

namespace TenseICRDLCon

section

variable {L : Type*} [TenseICRDLAlgebra L]

@[ext]
theorem ext {θ₁ θ₂ : TenseICRDLCon L} (h : ∀ x y, θ₁.r x y ↔ θ₂.r x y) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; congr; exact ResiduatedCon.ext h

instance instPartialOrder : PartialOrder (TenseICRDLCon L) where
  le θ₁ θ₂ := ∀ ⦃x y : L⦄, θ₁.r x y → θ₂.r x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 _ _ h := h2 (h1 h)
  le_antisymm _ _ h1 h2 := ext fun _ _ ↦ ⟨@h1 _ _, @h2 _ _⟩

lemma himp (θ : TenseICRDLCon L) {w x y z : L} (h1 : θ.r w x) (h2 : θ.r y z) :
    θ.r (w ⇨ y) (x ⇨ z) :=
  θ.ldiv h1 h2

lemma neg (θ : TenseICRDLCon L) {x y : L} (h : θ.r x y) :
    θ.r (ICRDLAlgebra.neg x) (ICRDLAlgebra.neg y) :=
  θ.himp h (θ.refl ⊥)

end

end TenseICRDLCon

/-- A congruence on a `TenseDRLAlgebra A`: a residuated-lattice congruence (`ResiduatedCon A`)
compatible with `inv`, `G`, and `H`. -/
structure TenseDRLCon (A : Type*) [TenseDRLAlgebra A] extends ResiduatedCon A where
  map_inv' {x y : A} : r x y → r (DRLAlgebra.inv x) (DRLAlgebra.inv y)
  map_G' {x y : A} : r x y → r (TenseDRLAlgebra.G x) (TenseDRLAlgebra.G y)
  map_H' {x y : A} : r x y → r (TenseDRLAlgebra.H x) (TenseDRLAlgebra.H y)

namespace TenseDRLCon

section

variable {A : Type*} [TenseDRLAlgebra A]

@[ext]
theorem ext {γ₁ γ₂ : TenseDRLCon A} (h : ∀ x y, γ₁.r x y ↔ γ₂.r x y) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr; exact ResiduatedCon.ext h

instance instPartialOrder : PartialOrder (TenseDRLCon A) where
  le γ₁ γ₂ := ∀ ⦃x y : A⦄, γ₁.r x y → γ₂.r x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 _ _ h := h2 (h1 h)
  le_antisymm _ _ h1 h2 := ext fun _ _ ↦ ⟨@h1 _ _, @h2 _ _⟩

lemma himp (γ : TenseDRLCon A) {w x y z : A} (h1 : γ.r w x) (h2 : γ.r y z) :
    γ.r (w ⇨ y) (x ⇨ z) :=
  γ.ldiv h1 h2

lemma map_F (γ : TenseDRLCon A) {x y : A} (h : γ.r x y) :
    γ.r (TenseDRLAlgebra.F x) (TenseDRLAlgebra.F y) :=
  γ.map_inv' (γ.map_G' (γ.map_inv' h))

lemma map_P (γ : TenseDRLCon A) {x y : A} (h : γ.r x y) :
    γ.r (TenseDRLAlgebra.P x) (TenseDRLAlgebra.P y) :=
  γ.map_inv' (γ.map_H' (γ.map_inv' h))

end

end TenseDRLCon

/-- Canonical order isomorphism identifying `TenseDRLCon A` with `TenseICRDLCon A` (where `A`
carries `TenseDRLAlgebra.toStrongTenseICRDLAlgebra A`). -/
def tenseDRLConEquivICRDLCon (A : Type*) [TenseDRLAlgebra A] :
    let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra A
    TenseDRLCon A ≃o TenseICRDLCon A :=
  let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra A
  { toFun γ :=
      { toResiduatedCon := γ.toResiduatedCon
        map_G' := γ.map_G'
        map_H' := γ.map_H'
        map_F' := γ.map_F
        map_P' := γ.map_P }
    invFun θ :=
      { toResiduatedCon := θ.toResiduatedCon
        map_inv' {x y} h := by
          rw [DRLAlgebra.inv_eq_neg, DRLAlgebra.inv_eq_neg]
          exact θ.neg h
        map_G' := θ.map_G'
        map_H' := θ.map_H' }
    left_inv γ := TenseDRLCon.ext fun _ _ ↦ Iff.rfl
    right_inv θ := TenseICRDLCon.ext fun _ _ ↦ Iff.rfl
    map_rel_iff' := Iff.rfl }

/-! ### Lemmas 29–30 and Theorem 31: Congruence Isomorphism `Con(L) ≃o Con(K(L))` -/

section KalmanCongruences

variable {L : Type*} [StrongTenseICRDLAlgebra L]

/-- For a congruence `θ` of a meet-compatible tense ICRDL-algebra `L`, the coordinatewise relation
`(a, b) γ_θ (x, y) ↔ (a, x) ∈ θ ∧ (b, y) ∈ θ` is a congruence of the Kalman algebra `K(L)`. -/
def gammaOfTheta (θ : TenseICRDLCon L) : TenseDRLCon (KalmanAlgebra L) where
  r u v := θ.r u.fst v.fst ∧ θ.r u.snd v.snd
  iseqv :=
    ⟨fun u ↦ ⟨θ.refl u.fst, θ.refl u.snd⟩,
     fun h ↦ ⟨θ.symm h.1, θ.symm h.2⟩,
     fun h1 h2 ↦ ⟨θ.trans h1.1 h2.1, θ.trans h1.2 h2.2⟩⟩
  inf hw hy := ⟨θ.inf hw.1 hy.1, θ.sup hw.2 hy.2⟩
  sup hw hy := ⟨θ.sup hw.1 hy.1, θ.inf hw.2 hy.2⟩
  mul' hw hy :=
    ⟨θ.mul hw.1 hy.1, θ.inf (θ.himp hw.1 hy.2) (θ.himp hy.1 hw.2)⟩
  ldiv' hw hy :=
    ⟨θ.inf (θ.himp hw.1 hy.1) (θ.himp hy.2 hw.2), θ.mul hw.1 hy.2⟩
  rdiv' hw hy :=
    ⟨θ.inf (θ.himp hy.1 hw.1) (θ.himp hw.2 hy.2), θ.mul hy.1 hw.2⟩
  map_inv' h := ⟨h.2, h.1⟩
  map_G' h := ⟨θ.map_G' h.1, θ.map_F' h.2⟩
  map_H' h := ⟨θ.map_H' h.1, θ.map_P' h.2⟩

@[simp] lemma gammaOfTheta_r_iff (θ : TenseICRDLCon L) {u v : KalmanAlgebra L} :
    (gammaOfTheta θ).r u v ↔ θ.r u.fst v.fst ∧ θ.r u.snd v.snd := Iff.rfl

/-- Positive embedding `a ↦ (a, 0)` into `KalmanAlgebra L`. -/
def posElem (a : L) : KalmanAlgebra L := ⟨a, ⊥, mul_bot a⟩

/-- Negative embedding `b ↦ (0, b)` into `KalmanAlgebra L`. -/
def negElem (b : L) : KalmanAlgebra L := ⟨⊥, b, bot_mul b⟩

@[simp] lemma posElem_fst (a : L) : (posElem a).fst = a := rfl
@[simp] lemma posElem_snd (a : L) : (posElem a).snd = ⊥ := rfl
@[simp] lemma negElem_fst (b : L) : (negElem b).fst = ⊥ := rfl
@[simp] lemma negElem_snd (b : L) : (negElem b).snd = b := rfl

/-- For a congruence `γ` of the Kalman algebra `K(L)`, the pullback relation
`(a, b) ∈ θ^γ ↔ (a, 0) γ (b, 0)` is a congruence of `L`. -/
def thetaOfGamma (γ : TenseDRLCon (KalmanAlgebra L)) : TenseICRDLCon L where
  r a b := γ.r (posElem a) (posElem b)
  iseqv :=
    ⟨fun a ↦ γ.refl (posElem a),
     fun h ↦ γ.symm h,
     fun h1 h2 ↦ γ.trans h1 h2⟩
  inf {a₁ b₁ a₂ b₂} h1 h2 := by
    have h := γ.inf h1 h2
    have eq1 : posElem a₁ ⊓ posElem a₂ = posElem (a₁ ⊓ a₂) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    have eq2 : posElem b₁ ⊓ posElem b₂ = posElem (b₁ ⊓ b₂) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    rwa [eq1, eq2] at h
  sup {a₁ b₁ a₂ b₂} h1 h2 := by
    have h := γ.sup h1 h2
    have eq1 : posElem a₁ ⊔ posElem a₂ = posElem (a₁ ⊔ a₂) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    have eq2 : posElem b₁ ⊔ posElem b₂ = posElem (b₁ ⊔ b₂) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    rwa [eq1, eq2] at h
  mul' {a₁ b₁ a₂ b₂} h1 h2 := by
    have hmul := γ.mul h1 h2
    have hsup := γ.sup hmul (γ.refl DRLAlgebra.center)
    have eq1 : (posElem a₁ * posElem a₂) ⊔ DRLAlgebra.center = posElem (a₁ * a₂) :=
      KalmanAlgebra.ext (by simp [posElem]) (by simp [posElem])
    have eq2 : (posElem b₁ * posElem b₂) ⊔ DRLAlgebra.center = posElem (b₁ * b₂) :=
      KalmanAlgebra.ext (by simp [posElem]) (by simp [posElem])
    rwa [eq1, eq2] at hsup
  ldiv' {a₁ b₁ a₂ b₂} h1 h2 := by
    have hhimp := γ.himp h1 h2
    have eq1 : posElem a₁ ⇨ posElem a₂ = posElem (a₁ ⇨ a₂) :=
      KalmanAlgebra.ext (by simp [posElem]) (by simp [posElem])
    have eq2 : posElem b₁ ⇨ posElem b₂ = posElem (b₁ ⇨ b₂) :=
      KalmanAlgebra.ext (by simp [posElem]) (by simp [posElem])
    rwa [eq1, eq2] at hhimp
  rdiv' {a₁ b₁ a₂ b₂} h1 h2 := by
    have hhimp := γ.himp h2 h1
    have eq1 : posElem a₂ ⇨ posElem a₁ = posElem (a₂ ⇨ a₁) :=
      KalmanAlgebra.ext (by simp [posElem]) (by simp [posElem])
    have eq2 : posElem b₂ ⇨ posElem b₁ = posElem (b₂ ⇨ b₁) :=
      KalmanAlgebra.ext (by simp [posElem]) (by simp [posElem])
    rwa [eq1, eq2] at hhimp
  map_G' {a b} h := by
    have hG := γ.map_G' h
    have eq1 : TenseDRLAlgebra.G (posElem a) = posElem (TenseICRDLAlgebra.G a) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    have eq2 : TenseDRLAlgebra.G (posElem b) = posElem (TenseICRDLAlgebra.G b) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    rwa [eq1, eq2] at hG
  map_H' {a b} h := by
    have hH := γ.map_H' h
    have eq1 : TenseDRLAlgebra.H (posElem a) = posElem (TenseICRDLAlgebra.H a) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    have eq2 : TenseDRLAlgebra.H (posElem b) = posElem (TenseICRDLAlgebra.H b) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    rwa [eq1, eq2] at hH
  map_F' {a b} h := by
    have hF := γ.map_F h
    have eq1 : TenseDRLAlgebra.F (posElem a) = posElem (TenseICRDLAlgebra.F a) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    have eq2 : TenseDRLAlgebra.F (posElem b) = posElem (TenseICRDLAlgebra.F b) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    rwa [eq1, eq2] at hF
  map_P' {a b} h := by
    have hP := γ.map_P h
    have eq1 : TenseDRLAlgebra.P (posElem a) = posElem (TenseICRDLAlgebra.P a) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    have eq2 : TenseDRLAlgebra.P (posElem b) = posElem (TenseICRDLAlgebra.P b) :=
      KalmanAlgebra.ext rfl (by simp [posElem])
    rwa [eq1, eq2] at hP

@[simp] lemma thetaOfGamma_r_iff (γ : TenseDRLCon (KalmanAlgebra L)) {a b : L} :
    (thetaOfGamma γ).r a b ↔ γ.r (posElem a) (posElem b) := Iff.rfl

/-- Helper: if `u.fst ≡_θ v.fst` and `u.snd ≡_θ v.snd` for `θ = thetaOfGamma γ`, then
`γ.r (u ⇨ v) ⊤`. -/
private lemma kalman_r_himp_top {γ : TenseDRLCon (KalmanAlgebra L)} {u v : KalmanAlgebra L}
    (h1 : γ.r (posElem u.fst) (posElem v.fst))
    (h2 : γ.r (posElem u.snd) (posElem v.snd)) :
    γ.r (u ⇨ v) ⊤ := by
  let θ := thetaOfGamma γ
  have h1' : θ.r u.fst v.fst := h1
  have h2' : θ.r u.snd v.snd := h2
  have hw_fst : θ.r (u ⇨ v).fst ⊤ := by
    have hq1 : θ.r (u.fst ⇨ v.fst) ⊤ := by
      have h := θ.himp h1' (θ.refl v.fst)
      rwa [ICRDLAlgebra.himp_self] at h
    have hq2 : θ.r (v.snd ⇨ u.snd) ⊤ := by
      have h := θ.himp (θ.symm h2') (θ.refl u.snd)
      rwa [ICRDLAlgebra.himp_self] at h
    have hinf := θ.inf hq1 hq2
    rwa [top_inf_eq] at hinf
  have hw_snd : θ.r (ICRDLAlgebra.neg (u ⇨ v).snd) ⊤ := by
    have hmul : θ.r (u.fst * v.snd) ⊥ := by
      have h := θ.mul h1' (θ.refl v.snd)
      rwa [v.mul_eq_bot] at h
    have hneg := θ.himp hmul (θ.refl ⊥)
    rwa [← neg_def, ← neg_def, neg_bot] at hneg
  have htop_pos : posElem (⊤ : L) = (⊤ : KalmanAlgebra L) := rfl
  have hγ1 : γ.r ((u ⇨ v) ⊔ DRLAlgebra.center) ⊤ := by
    have heq : (u ⇨ v) ⊔ DRLAlgebra.center = posElem (u ⇨ v).fst :=
      KalmanAlgebra.ext (sup_bot_eq _) (inf_bot_eq _)
    rw [heq, ← htop_pos]
    exact hw_fst
  have hγ2 : γ.r (DRLAlgebra.center ⇨ (u ⇨ v)) ⊤ := by
    have heq : DRLAlgebra.center ⇨ (u ⇨ v) = posElem (ICRDLAlgebra.neg (u ⇨ v).snd) :=
      KalmanAlgebra.ext
        (by simp [neg_def])
        (by rw [KalmanAlgebra.himp_snd, KalmanAlgebra.center_fst, bot_mul, posElem_snd])
    rw [heq, ← htop_pos]
    exact hw_snd
  have hmul := γ.mul hγ1 hγ2
  have htop_mul : (⊤ : KalmanAlgebra L) * ⊤ = ⊤ := mul_one 1
  rw [htop_mul] at hmul
  have hsup := γ.sup hmul (γ.refl (u ⇨ v))
  rwa [sup_of_le_right (DRLAlgebra.sup_center_mul_center_himp_le (u ⇨ v)), top_sup_eq] at hsup

variable (L) in
/-- Order isomorphism between the congruence lattices `Con(L)` and `Con(K(L))`, sending `θ` to
`γ_θ` with inverse `γ ↦ θ^γ`. -/
def conKalmanOrderIso :
    TenseICRDLCon L ≃o TenseDRLCon (KalmanAlgebra L) where
  toFun := gammaOfTheta
  invFun := thetaOfGamma
  left_inv θ := TenseICRDLCon.ext fun a b ↦ by
    rw [thetaOfGamma_r_iff, gammaOfTheta_r_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, θ.refl ⊥⟩⟩
  right_inv γ := by
    apply TenseDRLCon.ext
    intro u v
    rw [gammaOfTheta_r_iff, thetaOfGamma_r_iff, thetaOfGamma_r_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have huv := kalman_r_himp_top (γ := γ) h1 h2
      have hvu := kalman_r_himp_top (γ := γ) (γ.symm h1) (γ.symm h2)
      have hbiresid : γ.r (ResiduatedLattice.biresid u v ⊓ 1) 1 := by
        have hinf := γ.inf huv hvu
        have h1_eq : (1 : KalmanAlgebra L) = ⊤ := rfl
        have hb_eq : ResiduatedLattice.biresid u v = (u ⇨ v) ⊓ (v ⇨ u) := by
          rw [ResiduatedLattice.biresid_def, CommResiduatedLattice.ldiv_eq_himp,
            CommResiduatedLattice.ldiv_eq_himp]
        rw [hb_eq, h1_eq, inf_top_eq]
        rwa [top_inf_eq] at hinf
      exact γ.toResiduatedCon.r_biresid_inf_one_iff.mp hbiresid
    · intro huv
      have h1 := γ.sup huv (γ.refl DRLAlgebra.center)
      have eq_u1 : u ⊔ DRLAlgebra.center = posElem u.fst :=
        KalmanAlgebra.ext (by simp [posElem]) (by simp [posElem])
      have eq_v1 : v ⊔ DRLAlgebra.center = posElem v.fst :=
        KalmanAlgebra.ext (by simp [posElem]) (by simp [posElem])
      rw [eq_u1, eq_v1] at h1
      have h2 := γ.sup (γ.map_inv' huv) (γ.refl DRLAlgebra.center)
      have eq_u2 : DRLAlgebra.inv u ⊔ DRLAlgebra.center = posElem u.snd :=
        KalmanAlgebra.ext (by simp [posElem]) (by simp [posElem])
      have eq_v2 : DRLAlgebra.inv v ⊔ DRLAlgebra.center = posElem v.snd :=
        KalmanAlgebra.ext (by simp [posElem]) (by simp [posElem])
      rw [eq_u2, eq_v2] at h2
      exact ⟨h1, h2⟩
  map_rel_iff' {θ₁ θ₂} := by
    constructor
    · intro h a b hab
      exact (h (x := posElem a) (y := posElem b) ⟨hab, θ₁.refl ⊥⟩).1
    · intro h u v huv
      exact ⟨h huv.1, h huv.2⟩

end KalmanCongruences

/-! ### Tense Filters (Definition 32, Remark 33, Theorem 34, Corollary 35) -/

/-- A tense filter of a tense ICRDL-algebra `L`: a nonempty up-set closed under multiplication,
`G`, and `H`. -/
structure TenseFilter (L : Type*) [TenseICRDLAlgebra L] where
  /-- Underlying subset of `L`. -/
  carrier : Set L
  /-- Nonemptiness (equivalently `⊤ ∈ carrier`). -/
  top_mem' : (⊤ : L) ∈ carrier
  /-- Upward closure. -/
  mem_of_le' {x y : L} : x ∈ carrier → x ≤ y → y ∈ carrier
  /-- Multiplicative closure. -/
  mul_mem' {x y : L} : x ∈ carrier → y ∈ carrier → x * y ∈ carrier
  /-- Closure under `G`. -/
  G_mem' {x : L} : x ∈ carrier → TenseICRDLAlgebra.G x ∈ carrier
  /-- Closure under `H`. -/
  H_mem' {x : L} : x ∈ carrier → TenseICRDLAlgebra.H x ∈ carrier

namespace TenseFilter

section Basic

variable {L : Type*} [TenseICRDLAlgebra L]

instance : SetLike (TenseFilter L) L where
  coe := carrier
  coe_injective S T h := by cases S; cases T; congr

@[ext]
theorem ext {S T : TenseFilter L} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

instance instPartialOrder : PartialOrder (TenseFilter L) :=
  PartialOrder.lift (fun S : TenseFilter L ↦ (S : Set L)) SetLike.coe_injective

@[simp] lemma le_iff {S T : TenseFilter L} : S ≤ T ↔ ∀ ⦃x : L⦄, x ∈ S → x ∈ T := Iff.rfl

@[simp] lemma top_mem (S : TenseFilter L) : (⊤ : L) ∈ S := S.top_mem'

lemma one_mem (S : TenseFilter L) : (1 : L) ∈ S := by
  rw [one_eq_top]; exact S.top_mem

lemma nonempty (S : TenseFilter L) : (S : Set L).Nonempty := ⟨⊤, S.top_mem⟩

lemma mem_of_le (S : TenseFilter L) {x y : L} (hx : x ∈ S) (hxy : x ≤ y) : y ∈ S :=
  S.mem_of_le' hx hxy

lemma mul_mem (S : TenseFilter L) {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
  S.mul_mem' hx hy

lemma inf_mem (S : TenseFilter L) {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  S.mem_of_le (S.mul_mem hx hy) (mul_le_inf x y)

lemma G_mem (S : TenseFilter L) {x : L} (hx : x ∈ S) : TenseICRDLAlgebra.G x ∈ S :=
  S.G_mem' hx

lemma H_mem (S : TenseFilter L) {x : L} (hx : x ∈ S) : TenseICRDLAlgebra.H x ∈ S :=
  S.H_mem' hx

/-- Every tense filter of a tense ICRDL-algebra is closed under `F` (since `G x ≤ F x`). -/
theorem F_mem (S : TenseFilter L) {x : L} (hx : x ∈ S) : TenseICRDLAlgebra.F x ∈ S :=
  S.mem_of_le (S.G_mem hx) (TenseICRDLAlgebra.G_le_F x)

/-- Every tense filter of a tense ICRDL-algebra is closed under `P` (since `H x ≤ P x`). -/
theorem P_mem (S : TenseFilter L) {x : L} (hx : x ∈ S) : TenseICRDLAlgebra.P x ∈ S :=
  S.mem_of_le (S.H_mem hx) (TenseICRDLAlgebra.H_le_P x)

/-- Construct a `TenseFilter` from a nonempty up-set closed under `*`, `G`, and `H`. -/
def ofNonempty (carrier : Set L) (hne : carrier.Nonempty)
    (hup : ∀ ⦃x y : L⦄, x ∈ carrier → x ≤ y → y ∈ carrier)
    (hmul : ∀ ⦃x y : L⦄, x ∈ carrier → y ∈ carrier → x * y ∈ carrier)
    (hG : ∀ ⦃x : L⦄, x ∈ carrier → TenseICRDLAlgebra.G x ∈ carrier)
    (hH : ∀ ⦃x : L⦄, x ∈ carrier → TenseICRDLAlgebra.H x ∈ carrier) : TenseFilter L where
  carrier := carrier
  top_mem' := let ⟨_, hx⟩ := hne; hup hx le_top
  mem_of_le' := @hup
  mul_mem' := @hmul
  G_mem' := @hG
  H_mem' := @hH

/-- Symmetric bi-implication product `x ∘ y := (x ⇨ y) * (y ⇨ x)`. -/
def symmMulHimp (x y : L) : L := (x ⇨ y) * (y ⇨ x)

lemma symmMulHimp_mem_iff (S : TenseFilter L) {x y : L} :
    symmMulHimp x y ∈ S ↔ x ⇨ y ∈ S ∧ y ⇨ x ∈ S := by
  constructor
  · intro h
    exact ⟨S.mem_of_le h (mul_le_left _ _), S.mem_of_le h (mul_le_right _ _)⟩
  · rintro ⟨h1, h2⟩
    exact S.mul_mem h1 h2

lemma symmMulHimp_mem_iff_biresid (S : TenseFilter L) {x y : L} :
    symmMulHimp x y ∈ S ↔ ResiduatedLattice.biresid x y ∈ S := by
  rw [symmMulHimp_mem_iff, ResiduatedLattice.biresid_def,
    CommResiduatedLattice.ldiv_eq_himp, CommResiduatedLattice.ldiv_eq_himp]
  exact ⟨fun ⟨h1, h2⟩ ↦ S.inf_mem h1 h2,
    fun h ↦ ⟨S.mem_of_le h inf_le_left, S.mem_of_le h inf_le_right⟩⟩

/-- Convert a `TenseFilter L` to its underlying `NormalDeductiveFilter L` (since `L` is
commutative and integral, left and right conjugates equal `x ⊓ 1 = x`). -/
def toNormalDeductiveFilter (S : TenseFilter L) : NormalDeductiveFilter L where
  carrier := S
  one_mem' := S.one_mem
  mem_of_le' hx hxy := S.mem_of_le hx hxy
  mul_mem' hx hy := S.mul_mem hx hy
  inf_mem' hx hy := S.inf_mem hx hy
  leftConj_mem' a {_} hx := by
    rw [ResiduatedLattice.leftConj_def, CommResiduatedLattice.ldiv_eq_himp, one_eq_top, inf_top_eq]
    exact S.mem_of_le hx (by
      rw [mul_comm]
      exact CommResiduatedLattice.le_himp_mul a _)
  rightConj_mem' a {_} hx := by
    rw [ResiduatedLattice.rightConj_def, CommResiduatedLattice.rdiv_eq_himp, one_eq_top, inf_top_eq]
    exact S.mem_of_le hx (CommResiduatedLattice.le_himp_mul a _)

@[simp] lemma mem_toNormalDeductiveFilter_iff (S : TenseFilter L) {x : L} :
    x ∈ S.toNormalDeductiveFilter ↔ x ∈ S := Iff.rfl

end Basic

end TenseFilter

section FilterConIso

variable {L : Type*} [TenseICRDLAlgebra L]

/-- Tense filter `S_θ := 1 / θ = {x ∈ L | θ.r x ⊤}` associated to a congruence `θ` of `L`. -/
def filterOfCon (θ : TenseICRDLCon L) : TenseFilter L where
  carrier := {x : L | θ.r x ⊤}
  top_mem' := θ.refl ⊤
  mem_of_le' {x y} hx hxy := by
    have hsup := θ.sup hx (θ.refl y)
    rwa [sup_of_le_right hxy, top_sup_eq] at hsup
  mul_mem' {x y} hx hy := by
    have hmul := θ.mul hx hy
    rwa [← one_eq_top, mul_one, one_eq_top] at hmul
  G_mem' {_} hx := by
    have hG := θ.map_G' hx
    rwa [TenseICRDLAlgebra.G_top] at hG
  H_mem' {_} hx := by
    have hH := θ.map_H' hx
    rwa [TenseICRDLAlgebra.H_top] at hH

@[simp] lemma mem_filterOfCon_iff (θ : TenseICRDLCon L) {x : L} :
    x ∈ filterOfCon θ ↔ θ.r x ⊤ := Iff.rfl

/-- Congruence `θ_S := {(x, y) | x ∘ y ∈ S}` associated to a tense filter `S` of `L`. -/
def conOfFilter (S : TenseFilter L) : TenseICRDLCon L where
  r x y := TenseFilter.symmMulHimp x y ∈ S
  iseqv :=
    { refl x := by
        change (x ⇨ x) * (x ⇨ x) ∈ S
        rw [ICRDLAlgebra.himp_self, ← one_eq_top, mul_one, one_eq_top]
        exact S.top_mem
      symm h := by
        change (_ ⇨ _) * (_ ⇨ _) ∈ S
        rwa [mul_comm]
      trans hxy hyz := by
        rw [TenseFilter.symmMulHimp_mem_iff_biresid, ← S.mem_toNormalDeductiveFilter_iff,
          ← S.toNormalDeductiveFilter.toCon_r_iff_biresid_mem] at hxy hyz ⊢
        exact S.toNormalDeductiveFilter.toCon.trans hxy hyz }
  inf hwx hyz := by
    rw [TenseFilter.symmMulHimp_mem_iff_biresid, ← S.mem_toNormalDeductiveFilter_iff,
      ← S.toNormalDeductiveFilter.toCon_r_iff_biresid_mem] at hwx hyz ⊢
    exact S.toNormalDeductiveFilter.toCon.inf hwx hyz
  sup hwx hyz := by
    rw [TenseFilter.symmMulHimp_mem_iff_biresid, ← S.mem_toNormalDeductiveFilter_iff,
      ← S.toNormalDeductiveFilter.toCon_r_iff_biresid_mem] at hwx hyz ⊢
    exact S.toNormalDeductiveFilter.toCon.sup hwx hyz
  mul' hwx hyz := by
    rw [TenseFilter.symmMulHimp_mem_iff_biresid, ← S.mem_toNormalDeductiveFilter_iff,
      ← S.toNormalDeductiveFilter.toCon_r_iff_biresid_mem] at hwx hyz ⊢
    exact S.toNormalDeductiveFilter.toCon.mul hwx hyz
  ldiv' hwx hyz := by
    rw [TenseFilter.symmMulHimp_mem_iff_biresid, ← S.mem_toNormalDeductiveFilter_iff,
      ← S.toNormalDeductiveFilter.toCon_r_iff_biresid_mem] at hwx hyz ⊢
    exact S.toNormalDeductiveFilter.toCon.ldiv hwx hyz
  rdiv' hwx hyz := by
    rw [TenseFilter.symmMulHimp_mem_iff_biresid, ← S.mem_toNormalDeductiveFilter_iff,
      ← S.toNormalDeductiveFilter.toCon_r_iff_biresid_mem] at hwx hyz ⊢
    exact S.toNormalDeductiveFilter.toCon.rdiv hwx hyz
  map_G' {x y} h := by
    rw [TenseFilter.symmMulHimp_mem_iff] at h ⊢
    exact ⟨S.mem_of_le (S.G_mem h.1) (TenseICRDLAlgebra.G_himp_le x y),
      S.mem_of_le (S.G_mem h.2) (TenseICRDLAlgebra.G_himp_le y x)⟩
  map_H' {x y} h := by
    rw [TenseFilter.symmMulHimp_mem_iff] at h ⊢
    exact ⟨S.mem_of_le (S.H_mem h.1) (TenseICRDLAlgebra.H_himp_le x y),
      S.mem_of_le (S.H_mem h.2) (TenseICRDLAlgebra.H_himp_le y x)⟩
  map_F' {x y} h := by
    rw [TenseFilter.symmMulHimp_mem_iff] at h ⊢
    exact ⟨S.mem_of_le (S.G_mem h.1) (TenseICRDLAlgebra.G_himp_le_F_himp x y),
      S.mem_of_le (S.G_mem h.2) (TenseICRDLAlgebra.G_himp_le_F_himp y x)⟩
  map_P' {x y} h := by
    rw [TenseFilter.symmMulHimp_mem_iff] at h ⊢
    exact ⟨S.mem_of_le (S.H_mem h.1) (TenseICRDLAlgebra.H_himp_le_P_himp x y),
      S.mem_of_le (S.H_mem h.2) (TenseICRDLAlgebra.H_himp_le_P_himp y x)⟩

@[simp] lemma conOfFilter_r_iff (S : TenseFilter L) {x y : L} :
    (conOfFilter S).r x y ↔ TenseFilter.symmMulHimp x y ∈ S := Iff.rfl

variable (L) in
/-- Mutually-inverse poset isomorphism between `Con(L)` and `tFi(L)` given by `θ ↦ S_θ` and
`S ↦ θ_S`. -/
def tenseICRDLConFilterIso :
    TenseICRDLCon L ≃o TenseFilter L where
  toFun := filterOfCon
  invFun := conOfFilter
  left_inv θ := by
    apply TenseICRDLCon.ext
    intro x y
    rw [conOfFilter_r_iff, TenseFilter.symmMulHimp_mem_iff_biresid, mem_filterOfCon_iff]
    have hb : θ.toResiduatedCon.r (ResiduatedLattice.biresid x y ⊓ 1) 1 ↔
        θ.toResiduatedCon.r x y := θ.toResiduatedCon.r_biresid_inf_one_iff
    simpa [one_eq_top] using hb
  right_inv S := by
    apply TenseFilter.ext
    intro x
    change (x ⇨ ⊤) * (⊤ ⇨ x) ∈ S ↔ x ∈ S
    rw [ICRDLAlgebra.himp_top, ICRDLAlgebra.top_himp, ← one_eq_top, one_mul]
  map_rel_iff' {θ₁ θ₂} := by
    constructor
    · intro h x y hxy
      have hmem : TenseFilter.symmMulHimp x y ∈ filterOfCon θ₁ := by
        rw [TenseFilter.symmMulHimp_mem_iff_biresid, mem_filterOfCon_iff]
        have hb := θ₁.toResiduatedCon.r_biresid_inf_one_iff.mpr hxy
        simpa [one_eq_top] using hb
      have hmem₂ : TenseFilter.symmMulHimp x y ∈ filterOfCon θ₂ := h hmem
      rw [TenseFilter.symmMulHimp_mem_iff_biresid, mem_filterOfCon_iff] at hmem₂
      have hb : θ₂.toResiduatedCon.r (ResiduatedLattice.biresid x y ⊓ 1) 1 := by
        simpa [one_eq_top] using hmem₂
      exact θ₂.toResiduatedCon.r_biresid_inf_one_iff.mp hb
    · intro h x hx
      exact h hx

/-- For every tense DRL-algebra `A`, `θ ↦ D_θ` and `D ↦ θ_D` establish a mutually-inverse poset
isomorphism between `Con(A)` and `tFi(A)`. -/
def tenseDRLConFilterIso (A : Type*) [TenseDRLAlgebra A] :
    let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra A
    TenseDRLCon A ≃o TenseFilter A :=
  let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra A
  (tenseDRLConEquivICRDLCon A).trans (tenseICRDLConFilterIso A)

end FilterConIso

/-! ### Lemmas 36–37 and Theorems 38–39: Round Trip Between Congruences and Tense Filters -/

section RoundTrip

variable {A : Type*} [TenseDRLAlgebra A]

/-- Restriction of a congruence `θ` of a tense DRL-algebra `A` to its upper cone `C(A)`:
`(x, y) ∈ w(θ) ↔ (x, y) ∈ θ ∩ C(A)²`. -/
def coneConOfDRL (θ : TenseDRLCon A) : TenseICRDLCon (ConeAlgebra A) where
  r x y := θ.r x.val y.val
  iseqv := ⟨fun x ↦ θ.refl x.val, fun h ↦ θ.symm h, fun h1 h2 ↦ θ.trans h1 h2⟩
  inf hw hy := θ.inf hw hy
  sup hw hy := θ.sup hw hy
  mul' hw hy := θ.sup (θ.mul hw hy) (θ.refl DRLAlgebra.center)
  ldiv' hw hy := by
    rw [CommResiduatedLattice.ldiv_eq_himp, CommResiduatedLattice.ldiv_eq_himp]
    exact θ.himp hw hy
  rdiv' hw hy := by
    rw [CommResiduatedLattice.rdiv_eq_himp, CommResiduatedLattice.rdiv_eq_himp]
    exact θ.himp hy hw
  map_G' h := θ.map_G' h
  map_H' h := θ.map_H' h
  map_F' h := θ.map_F h
  map_P' h := θ.map_P h

/-- Definitional characterization of `coneConOfDRL`: two cone elements are congruent modulo
`coneConOfDRL θ` if and only if their underlying elements in `A` are congruent modulo `θ`. -/
@[simp]
theorem coneConOfDRL_r_iff (θ : TenseDRLCon A) {x y : ConeAlgebra A} :
    (coneConOfDRL θ).r x y ↔ θ.r x.val y.val := Iff.rfl

/-- For every tense filter `D` of a tense DRL-algebra `A`, the intersection `S_D := D ∩ C(A)` is a
tense filter of the upper cone `C(A)`. -/
def coneFilterOfDRL
    (D : @TenseFilter A (TenseDRLAlgebra.toStrongTenseICRDLAlgebra A).toTenseICRDLAlgebra) :
    TenseFilter (ConeAlgebra A) :=
  let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra A
  { carrier := {x : ConeAlgebra A | x.val ∈ D}
    top_mem' := D.top_mem
    mem_of_le' hx hxy := D.mem_of_le hx hxy
    mul_mem' hx hy := D.mem_of_le (D.mul_mem hx hy) le_sup_left
    G_mem' hx := D.G_mem hx
    H_mem' hx := D.H_mem hx }

/-- The filter of `1` modulo the restricted cone congruence `coneConOfDRL θ` coincides with the
intersected filter `coneFilterOfDRL (tenseDRLConFilterIso A θ)`. -/
theorem filterOfCon_coneConOfDRL (θ : TenseDRLCon A) :
    filterOfCon (coneConOfDRL θ) = coneFilterOfDRL (tenseDRLConFilterIso A θ) :=
  TenseFilter.ext fun _ ↦ Iff.rfl

/-- Upper-cone projection `u ↦ u ⊔ c` into `ConeAlgebra A`. -/
def toConeSupCenter (u : A) : ConeAlgebra A := ⟨u ⊔ DRLAlgebra.center, le_sup_right⟩

/-- Upper-cone residual `u ↦ c ⇨ u` into `ConeAlgebra A`. -/
def toConeCenterHimp (u : A) : ConeAlgebra A :=
  ⟨DRLAlgebra.center ⇨ u, by
    rw [DRLAlgebra.himp_eq_inv_mul_inv]
    calc
      DRLAlgebra.center = DRLAlgebra.inv DRLAlgebra.center := DRLAlgebra.inv_center.symm
      _ ≤ DRLAlgebra.inv (DRLAlgebra.center * DRLAlgebra.inv u) :=
        DRLAlgebra.inv_antitone (mul_le_left _ _)⟩

/-- For every tense filter `S` of `C(A)`, the subset `D_S := {u ∈ A | u ⊔ c ∈ S ∧ c ⇨ u ∈ S}` is
a tense filter of `A`. -/
def drlFilterOfCone (S : TenseFilter (ConeAlgebra A)) :
    @TenseFilter A (TenseDRLAlgebra.toStrongTenseICRDLAlgebra A).toTenseICRDLAlgebra :=
  let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra A
  { carrier := {u : A | toConeSupCenter u ∈ S ∧ toConeCenterHimp u ∈ S}
    top_mem' := by
      refine ⟨?_, ?_⟩
      · have h1 : toConeSupCenter (⊤ : A) = ⊤ := ConeAlgebra.ext (top_sup_eq _)
        rw [h1]; exact S.top_mem
      · have h2 : toConeCenterHimp (⊤ : A) = ⊤ := ConeAlgebra.ext (ICRDLAlgebra.himp_top _)
        rw [h2]; exact S.top_mem
    mem_of_le' hu huv :=
      ⟨S.mem_of_le hu.1 (sup_le_sup_right huv _),
       S.mem_of_le hu.2 (himp_le_himp_left _ huv)⟩
    mul_mem' {u v} hu hv := by
      refine ⟨?_, ?_⟩
      · have hmul := S.mul_mem hu.1 hv.1
        have heq : toConeSupCenter u * toConeSupCenter v = toConeSupCenter (u * v) :=
          ConeAlgebra.ext (DRLAlgebra.sup_center_mul_sup_center_sup_center u v)
        rwa [heq] at hmul
      · have hp1 := S.mul_mem hu.1 hv.2
        have hp2 := S.mul_mem hv.1 hu.2
        have hp := S.mul_mem hp1 hp2
        refine S.mem_of_le hp ?_
        change ((((u ⊔ DRLAlgebra.center) * (DRLAlgebra.center ⇨ v)) ⊔ DRLAlgebra.center) *
          (((v ⊔ DRLAlgebra.center) * (DRLAlgebra.center ⇨ u)) ⊔ DRLAlgebra.center)) ⊔
          DRLAlgebra.center ≤ DRLAlgebra.center ⇨ (u * v)
        rw [DRLAlgebra.sup_center_mul_sup_center_sup_center]
        exact sup_le (DRLAlgebra.center_himp_mul_bound u v) (toConeCenterHimp (u * v)).center_le
    G_mem' {u} hu := by
      refine ⟨?_, ?_⟩
      · have hG := S.G_mem hu.1
        have heq :
            TenseICRDLAlgebra.G (toConeSupCenter u) = toConeSupCenter (TenseDRLAlgebra.G u) :=
          ConeAlgebra.ext (TenseDRLAlgebra.G_sup_center u)
        rwa [heq] at hG
      · have hG := S.G_mem hu.2
        refine S.mem_of_le hG ?_
        change TenseDRLAlgebra.G (DRLAlgebra.center ⇨ u) ≤
          DRLAlgebra.center ⇨ TenseDRLAlgebra.G u
        exact (TenseDRLAlgebra.G_himp_le DRLAlgebra.center u).trans
          (by rw [TenseDRLAlgebra.G_center])
    H_mem' {u} hu := by
      refine ⟨?_, ?_⟩
      · have hH := S.H_mem hu.1
        have heq :
            TenseICRDLAlgebra.H (toConeSupCenter u) = toConeSupCenter (TenseDRLAlgebra.H u) :=
          ConeAlgebra.ext (TenseDRLAlgebra.H_sup_center u)
        rwa [heq] at hH
      · have hH := S.H_mem hu.2
        refine S.mem_of_le hH ?_
        change TenseDRLAlgebra.H (DRLAlgebra.center ⇨ u) ≤
          DRLAlgebra.center ⇨ TenseDRLAlgebra.H u
        exact (TenseDRLAlgebra.H_himp_le DRLAlgebra.center u).trans
          (by rw [TenseDRLAlgebra.H_center]) }

variable (A) in
/-- For any tense DRL-algebra `A`, the assignments `D ↦ S_D` and `S ↦ D_S` establish a
mutually-inverse poset isomorphism between `tFi(A)` and `tFi(C(A))`. -/
def tenseFilterConeOrderIso :
    let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra A
    TenseFilter A ≃o TenseFilter (ConeAlgebra A) :=
  let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra A
  { toFun := coneFilterOfDRL
    invFun := drlFilterOfCone
    left_inv D := by
      apply TenseFilter.ext
      intro u
      change u ⊔ DRLAlgebra.center ∈ D ∧ DRLAlgebra.center ⇨ u ∈ D ↔ u ∈ D
      constructor
      · rintro ⟨hu1, hu2⟩
        exact D.mem_of_le (D.mul_mem hu1 hu2) (DRLAlgebra.sup_center_mul_center_himp_le u)
      · intro hu
        exact ⟨D.mem_of_le hu le_sup_left, D.mem_of_le hu (le_himp _ _)⟩
    right_inv S := by
      apply TenseFilter.ext
      intro x
      change toConeSupCenter x.val ∈ S ∧ toConeCenterHimp x.val ∈ S ↔ x ∈ S
      have hx1 : toConeSupCenter x.val = x := ConeAlgebra.ext (sup_of_le_left x.center_le)
      have hx2 : toConeCenterHimp x.val = ⊤ :=
        ConeAlgebra.ext (ICRDLAlgebra.himp_eq_top_iff.mpr x.center_le)
      rw [hx1, hx2]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, S.top_mem⟩⟩
    map_rel_iff' {D₁ D₂} := by
      constructor
      · intro h u hu
        have hu1 : toConeSupCenter u ∈ coneFilterOfDRL D₂ :=
          h (D₁.mem_of_le hu le_sup_left)
        have hu2 : toConeCenterHimp u ∈ coneFilterOfDRL D₂ :=
          h (D₁.mem_of_le hu (le_himp _ _))
        exact D₂.mem_of_le (D₂.mul_mem hu1 hu2) (DRLAlgebra.sup_center_mul_center_himp_le u)
      · intro h x hx
        exact h hx }

/-- Inverse congruence map reconstructing a congruence of `A` from a congruence `η` of `C(A)` via
its tense filter `D_{S_η}`. -/
def drlConOfCone (η : TenseICRDLCon (ConeAlgebra A)) : TenseDRLCon A :=
  (tenseDRLConFilterIso A).symm (drlFilterOfCone (filterOfCon η))

private lemma coneConOfDRL_eq_filterIso (θ : TenseDRLCon A) :
    coneConOfDRL θ =
      (tenseICRDLConFilterIso (ConeAlgebra A)).symm
        (tenseFilterConeOrderIso A (tenseDRLConFilterIso A θ)) := by
  apply (tenseICRDLConFilterIso (ConeAlgebra A)).injective
  rw [OrderIso.apply_symm_apply]
  exact filterOfCon_coneConOfDRL θ

variable (A) in
/-- Order isomorphism `w : Con(A) ≃o Con(C(A))` between the congruence lattice of a tense
DRL-algebra `A` and that of its upper cone `C(A)`, acting forward by restriction
`θ ↦ θ ∩ C(A)²`. -/
def conConeOrderIso : TenseDRLCon A ≃o TenseICRDLCon (ConeAlgebra A) :=
  let φ : TenseDRLCon A ≃o TenseICRDLCon (ConeAlgebra A) :=
    ((tenseDRLConFilterIso A).trans (tenseFilterConeOrderIso A)).trans
      (tenseICRDLConFilterIso (ConeAlgebra A)).symm
  { toFun := coneConOfDRL
    invFun := drlConOfCone
    left_inv θ := by
      change φ.symm (coneConOfDRL θ) = θ
      rw [coneConOfDRL_eq_filterIso]
      exact φ.left_inv θ
    right_inv η := by
      change coneConOfDRL (φ.symm η) = η
      rw [coneConOfDRL_eq_filterIso]
      exact φ.right_inv η
    map_rel_iff' {θ₁ θ₂} := by
      change coneConOfDRL θ₁ ≤ coneConOfDRL θ₂ ↔ θ₁ ≤ θ₂
      rw [coneConOfDRL_eq_filterIso, coneConOfDRL_eq_filterIso]
      exact φ.map_rel_iff' }

/-- Restriction formula for `conConeOrderIso`: `(conConeOrderIso A θ).r x y ↔ θ.r x.val y.val`. -/
@[simp]
theorem conConeOrderIso_r_iff (θ : TenseDRLCon A) {x y : ConeAlgebra A} :
    (conConeOrderIso A θ).r x y ↔ θ.r x.val y.val := Iff.rfl

end RoundTrip

section KalmanFilters

variable {L : Type*} [StrongTenseICRDLAlgebra L]

/-- Forward tense-filter map `S ↦ J_S = {(x, y) ∈ K(L) | x ∈ S ∧ ¬y ∈ S}` from `L` to `K(L)`. -/
def kalmanFilterOfICRDL (S : TenseFilter L) :
    @TenseFilter (KalmanAlgebra L)
      (TenseDRLAlgebra.toStrongTenseICRDLAlgebra (KalmanAlgebra L)).toTenseICRDLAlgebra :=
  let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra (KalmanAlgebra L)
  { carrier := {u : KalmanAlgebra L | u.fst ∈ S ∧ ICRDLAlgebra.neg u.snd ∈ S}
    top_mem' := ⟨S.top_mem, by rw [KalmanAlgebra.top_snd, neg_bot]; exact S.top_mem⟩
    mem_of_le' hu h :=
      ⟨S.mem_of_le hu.1 h.1, S.mem_of_le hu.2 (neg_antitone h.2)⟩
    mul_mem' {u v} hu hv := by
      refine ⟨S.mul_mem hu.1 hv.1, ?_⟩
      change ICRDLAlgebra.neg ((u.fst ⇨ v.snd) ⊓ (v.fst ⇨ u.snd)) ∈ S
      have hsub : u.fst * v.fst * (ICRDLAlgebra.neg u.snd * ICRDLAlgebra.neg v.snd) ≤
          ICRDLAlgebra.neg ((u.fst ⇨ v.snd) ⊓ (v.fst ⇨ u.snd)) := by
        rw [le_neg_iff]
        apply le_bot_iff.mp
        calc
          u.fst * v.fst * (ICRDLAlgebra.neg u.snd * ICRDLAlgebra.neg v.snd) *
              ((u.fst ⇨ v.snd) ⊓ (v.fst ⇨ u.snd))
              ≤ u.fst * v.fst * (ICRDLAlgebra.neg u.snd * ICRDLAlgebra.neg v.snd) *
                  (u.fst ⇨ v.snd) := ICRDLAlgebra.mul_le_mul_left _ inf_le_left
          _ = (u.fst * (u.fst ⇨ v.snd)) * ICRDLAlgebra.neg v.snd *
                (v.fst * ICRDLAlgebra.neg u.snd) := by ac_rfl
          _ ≤ (v.snd * ICRDLAlgebra.neg v.snd) * (v.fst * ICRDLAlgebra.neg u.snd) :=
                ICRDLAlgebra.mul_le_mul_right
                  (ICRDLAlgebra.mul_le_mul_right (CommResiduatedLattice.mul_himp_le _ _) _) _
          _ = ⊥ := by rw [mul_neg_self, bot_mul]
      exact S.mem_of_le (S.mul_mem (S.mul_mem hu.1 hv.1) (S.mul_mem hu.2 hv.2)) hsub
    G_mem' {u} hu :=
      ⟨S.G_mem hu.1, S.mem_of_le (S.G_mem hu.2) (TenseICRDLAlgebra.G_neg_le_neg_F u.snd)⟩
    H_mem' {u} hu :=
      ⟨S.H_mem hu.1, S.mem_of_le (S.H_mem hu.2) (TenseICRDLAlgebra.H_neg_le_neg_P u.snd)⟩ }

/-- Inverse tense-filter map `J ↦ S_J = {a ∈ L | (a, 0) ∈ J}` from `K(L)` to `L`. -/
def icrdlFilterOfKalman
    (J : @TenseFilter (KalmanAlgebra L)
      (TenseDRLAlgebra.toStrongTenseICRDLAlgebra (KalmanAlgebra L)).toTenseICRDLAlgebra) :
    TenseFilter L :=
  let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra (KalmanAlgebra L)
  { carrier := {a : L | posElem a ∈ J}
    top_mem' := J.top_mem
    mem_of_le' ha hab := J.mem_of_le ha ⟨hab, le_rfl⟩
    mul_mem' ha hb :=
      J.mem_of_le (J.mul_mem ha hb) ⟨le_rfl, bot_le⟩
    G_mem' {a} ha := by
      have hG := J.G_mem ha
      have heq : TenseICRDLAlgebra.G (posElem a) = posElem (TenseICRDLAlgebra.G a) :=
        KalmanAlgebra.ext rfl TenseICRDLAlgebra.F_bot
      rwa [heq] at hG
    H_mem' {a} ha := by
      have hH := J.H_mem ha
      have heq : TenseICRDLAlgebra.H (posElem a) = posElem (TenseICRDLAlgebra.H a) :=
        KalmanAlgebra.ext rfl TenseICRDLAlgebra.P_bot
      rwa [heq] at hH }

variable (L) in
/-- For every meet-compatible tense ICRDL-algebra `L`, the assignments
`S ↦ J_S = {(x, y) ∈ K(L) | x ∈ S ∧ ¬y ∈ S}` and `J ↦ S_J = {a ∈ L | (a, 0) ∈ J}` establish a
mutually-inverse poset isomorphism between `tFi(L)` and `tFi(K(L))`. -/
def tenseFilterKalmanOrderIso :
    let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra (KalmanAlgebra L)
    TenseFilter L ≃o TenseFilter (KalmanAlgebra L) :=
  let _ := TenseDRLAlgebra.toStrongTenseICRDLAlgebra (KalmanAlgebra L)
  { toFun := kalmanFilterOfICRDL
    invFun := icrdlFilterOfKalman
    left_inv S := by
      apply TenseFilter.ext
      intro a
      change a ∈ S ∧ ICRDLAlgebra.neg (⊥ : L) ∈ S ↔ a ∈ S
      rw [neg_bot]
      exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, S.top_mem⟩⟩
    right_inv J := by
      apply TenseFilter.ext
      intro u
      change posElem u.fst ∈ J ∧ posElem (ICRDLAlgebra.neg u.snd) ∈ J ↔ u ∈ J
      have h1 : u ⊔ DRLAlgebra.center = posElem u.fst :=
        KalmanAlgebra.ext (sup_bot_eq _) (inf_bot_eq _)
      have h2 : DRLAlgebra.center ⇨ u = posElem (ICRDLAlgebra.neg u.snd) :=
        KalmanAlgebra.ext
          (by simp [neg_def])
          (by rw [KalmanAlgebra.himp_snd, KalmanAlgebra.center_fst, bot_mul, posElem_snd])
      constructor
      · rintro ⟨hu1, hu2⟩
        rw [← h1] at hu1
        rw [← h2] at hu2
        exact J.mem_of_le (J.mul_mem hu1 hu2) (DRLAlgebra.sup_center_mul_center_himp_le u)
      · intro hu
        exact ⟨h1 ▸ J.mem_of_le hu le_sup_left, h2 ▸ J.mem_of_le hu (le_himp _ _)⟩
    map_rel_iff' {S₁ S₂} := by
      constructor
      · intro h a ha
        have hmem : posElem a ∈ kalmanFilterOfICRDL S₁ :=
          ⟨ha, by rw [posElem_snd, neg_bot]; exact S₁.top_mem⟩
        exact (h hmem).1
      · intro h u hu
        exact ⟨h hu.1, h hu.2⟩ }

end KalmanFilters

end Papers.arxiv_2312_10876
