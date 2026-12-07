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

public import Papers.arxiv_2312_10876.ICRDLCounterexamples
public import Papers.arxiv_2312_10876.TenseDRL
public import Papers.arxiv_2312_10876.TenseICRDLCounterexamples

/-!
# Kalman's Construction and Upper-Cone Algebras

This module formalizes the object-level constructions of Section 5 of Calomino, Pelaitay, and
Zuluaga Botero, *An alternative definition of tense operators on residuated lattices*
(`arXiv:2312.10876v1`):

- `KalmanAlgebra L`: Kalman's construction `K(L) = {(a, b) ∈ L × L | a * b = ⊥}` carrying a
  `DRLAlgebra` structure for every `ICRDLAlgebra L`.
- `KalmanAlgebra.G`, `KalmanAlgebra.H`, `KalmanAlgebra.F`, `KalmanAlgebra.P`: lifted tense
  operators on `KalmanAlgebra L` (Lemma 22).
- `KalmanAlgebra.instTenseDRLAlgebra`: for every `StrongTenseICRDLAlgebra L`, `K(L)` is a
  `TenseDRLAlgebra` (Lemma 23). Also includes a finite counterexample on
  `SixElemKalmanCounterexample` showing `(t4)` fails in `K(L)` without `(T4_inf)`, and a finite
  counterexample on `KalmanAlgebra ThreeChainAsymDual` showing the literal `F(x * y)` printing in
  Lemma 20 `(t8)` fails.
- `ConeAlgebra A`: the upper cone `C(A) = {x ∈ A | c ≤ x}` carrying a `StrongTenseICRDLAlgebra`
  structure for every `TenseDRLAlgebra A` (Lemma 24, object part).

Morphism classes, functors `K` and `C`, natural isomorphisms `α` and `β`, condition `(CK^\cdot)`,
and the categorical equivalence (Theorem 28) are formalized in `KalmanEquivalence.lean`.

## Main declarations

- `KalmanAlgebra`, `KalmanAlgebra.instDRLAlgebra`, `KalmanAlgebra.instTenseDRLAlgebra`.
- `sixElem_kalman_fails_t4`, `kalman_threeChain_fails_literal_t8`.
- `ConeAlgebra`, `ConeAlgebra.instICRDLAlgebra`, `ConeAlgebra.instStrongTenseICRDLAlgebra`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 5
(lines 496–627):

- Kalman DRL-algebra `K(L)` (lines 500–515): `KalmanAlgebra`, `KalmanAlgebra.instDRLAlgebra`.
- Lemma 22 (lines 526–535): `KalmanAlgebra.G`, `KalmanAlgebra.H`,
  `KalmanAlgebra.F`, `KalmanAlgebra.P`, `KalmanAlgebra.F_eq_inv_G_inv`,
  `KalmanAlgebra.P_eq_inv_H_inv`.
- Lemma 23 (lines 538–598): `KalmanAlgebra.instTenseDRLAlgebra`.
- Cone ICRDL-algebra `C(A)` and Lemma 24 object part (lines 603–627):
  `ConeAlgebra`, `ConeAlgebra.instICRDLAlgebra`, `ConeAlgebra.instStrongTenseICRDLAlgebra`.
-/

public section

namespace Papers.arxiv_2312_10876

open ICRDLAlgebra

/-! ### Kalman's DRL-Algebra `K(L)` -/

/-- Elements of Kalman's construction `K(L) = {(a, b) ∈ L × L | a * b = ⊥}` on an
ICRDL-algebra `L`. -/
@[ext]
structure KalmanAlgebra (L : Type*) [ICRDLAlgebra L] where
  /-- First (positive) coordinate in `L`. -/
  fst : L
  /-- Second (negative) coordinate in `L`. -/
  snd : L
  /-- Orthogonality condition `fst * snd = ⊥`. -/
  mul_eq_bot : fst * snd = ⊥

namespace KalmanAlgebra

section DRL

variable {L : Type*} [ICRDLAlgebra L]

instance [DecidableEq L] : DecidableEq (KalmanAlgebra L) := fun x y ↦
  if h1 : x.fst = y.fst then
    if h2 : x.snd = y.snd then isTrue (KalmanAlgebra.ext h1 h2)
    else isFalse fun h ↦ h2 (congrArg snd h)
  else isFalse fun h ↦ h1 (congrArg fst h)

/-- Componentwise order on `KalmanAlgebra L`, reversed in the second coordinate:
`x ≤ y ↔ x.fst ≤ y.fst ∧ y.snd ≤ x.snd`. -/
instance instLE : LE (KalmanAlgebra L) where
  le x y := x.fst ≤ y.fst ∧ y.snd ≤ x.snd

@[simp, grind =]
lemma le_iff {x y : KalmanAlgebra L} : x ≤ y ↔ x.fst ≤ y.fst ∧ y.snd ≤ x.snd := Iff.rfl

instance instPartialOrder : PartialOrder (KalmanAlgebra L) where
  le := (· ≤ ·)
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  le_antisymm _ _ h1 h2 := KalmanAlgebra.ext (le_antisymm h1.1 h2.1) (le_antisymm h2.2 h1.2)

/-- Join `(a, b) ⊔ (x, y) := (a ⊔ x, b ⊓ y)` on `KalmanAlgebra L`. -/
instance instMax : Max (KalmanAlgebra L) where
  max x y := ⟨x.fst ⊔ y.fst, x.snd ⊓ y.snd, by
    rw [ResiduatedLattice.sup_mul]
    exact sup_eq_bot_iff.mpr
      ⟨le_bot_iff.mp ((ICRDLAlgebra.mul_le_mul_left x.fst inf_le_left).trans x.mul_eq_bot.le),
       le_bot_iff.mp ((ICRDLAlgebra.mul_le_mul_left y.fst inf_le_right).trans y.mul_eq_bot.le)⟩⟩

/-- Meet `(a, b) ⊓ (x, y) := (a ⊓ x, b ⊔ y)` on `KalmanAlgebra L`. -/
instance instMin : Min (KalmanAlgebra L) where
  min x y := ⟨x.fst ⊓ y.fst, x.snd ⊔ y.snd, by
    rw [ResiduatedLattice.mul_sup]
    exact sup_eq_bot_iff.mpr
      ⟨le_bot_iff.mp ((ICRDLAlgebra.mul_le_mul_right inf_le_left x.snd).trans x.mul_eq_bot.le),
       le_bot_iff.mp ((ICRDLAlgebra.mul_le_mul_right inf_le_right y.snd).trans y.mul_eq_bot.le)⟩⟩

@[simp, grind =] lemma sup_fst (x y : KalmanAlgebra L) : (x ⊔ y).fst = x.fst ⊔ y.fst := rfl
@[simp, grind =] lemma sup_snd (x y : KalmanAlgebra L) : (x ⊔ y).snd = x.snd ⊓ y.snd := rfl
@[simp, grind =] lemma inf_fst (x y : KalmanAlgebra L) : (x ⊓ y).fst = x.fst ⊓ y.fst := rfl
@[simp, grind =] lemma inf_snd (x y : KalmanAlgebra L) : (x ⊓ y).snd = x.snd ⊔ y.snd := rfl

instance instDistribLattice : DistribLattice (KalmanAlgebra L) where
  sup := (· ⊔ ·)
  le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩
  le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ h1 h2 := ⟨sup_le h1.1 h2.1, le_inf h1.2 h2.2⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ h1 h2 := ⟨le_inf h1.1 h2.1, sup_le h1.2 h2.2⟩
  le_sup_inf x y z :=
    ⟨(sup_inf_left x.fst y.fst z.fst).ge, (inf_sup_left x.snd y.snd z.snd).le⟩

/-- Bottom element `⊥ := (⊥, ⊤)` of `KalmanAlgebra L`. -/
instance instBot : Bot (KalmanAlgebra L) where
  bot := ⟨⊥, ⊤, bot_mul ⊤⟩

/-- Top element `⊤ := (⊤, ⊥)` of `KalmanAlgebra L`. -/
instance instTop : Top (KalmanAlgebra L) where
  top := ⟨⊤, ⊥, mul_bot ⊤⟩

@[simp, grind =] lemma bot_fst : (⊥ : KalmanAlgebra L).fst = ⊥ := rfl
@[simp, grind =] lemma bot_snd : (⊥ : KalmanAlgebra L).snd = ⊤ := rfl
@[simp, grind =] lemma top_fst : (⊤ : KalmanAlgebra L).fst = ⊤ := rfl
@[simp, grind =] lemma top_snd : (⊤ : KalmanAlgebra L).snd = ⊥ := rfl

instance instBoundedOrder : BoundedOrder (KalmanAlgebra L) where
  le_top _ := ⟨le_top, bot_le⟩
  bot_le _ := ⟨bot_le, le_top⟩

/-- Kalman product `(a, b) * (x, y) := (a * x, (a ⇨ y) ⊓ (x ⇨ b))`. -/
instance instMul : Mul (KalmanAlgebra L) where
  mul x y := ⟨x.fst * y.fst, (x.fst ⇨ y.snd) ⊓ (y.fst ⇨ x.snd), by
    apply le_bot_iff.mp
    calc
      (x.fst * y.fst) * ((x.fst ⇨ y.snd) ⊓ (y.fst ⇨ x.snd))
          ≤ (x.fst * y.fst) * (x.fst ⇨ y.snd) := ICRDLAlgebra.mul_le_mul_left _ inf_le_left
      _ = (x.fst * (x.fst ⇨ y.snd)) * y.fst := by ac_rfl
      _ ≤ y.snd * y.fst :=
          ICRDLAlgebra.mul_le_mul_right (CommResiduatedLattice.mul_himp_le _ _) _
      _ = y.fst * y.snd := mul_comm _ _
      _ = ⊥ := y.mul_eq_bot⟩

/-- Monoid identity `1 := (⊤, ⊥)` of `KalmanAlgebra L`. -/
instance instOne : One (KalmanAlgebra L) where
  one := ⟨⊤, ⊥, mul_bot ⊤⟩

@[simp, grind =] lemma mul_fst (x y : KalmanAlgebra L) : (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] lemma mul_snd (x y : KalmanAlgebra L) :
    (x * y).snd = (x.fst ⇨ y.snd) ⊓ (y.fst ⇨ x.snd) := rfl
@[simp, grind =] lemma one_fst : (1 : KalmanAlgebra L).fst = ⊤ := rfl
@[simp, grind =] lemma one_snd : (1 : KalmanAlgebra L).snd = ⊥ := rfl

instance instCommMonoid : CommMonoid (KalmanAlgebra L) where
  mul_assoc x y z := by
    apply KalmanAlgebra.ext
    · exact mul_assoc x.fst y.fst z.fst
    · simp only [mul_fst, mul_snd]
      rw [← ICRDLAlgebra.himp_himp, ICRDLAlgebra.himp_inf, ICRDLAlgebra.himp_inf,
        ICRDLAlgebra.himp_comm_left z.fst x.fst y.snd, ICRDLAlgebra.himp_himp z.fst y.fst x.snd,
        mul_comm z.fst y.fst, inf_assoc]
  one_mul x := KalmanAlgebra.ext (by rw [mul_fst, one_fst, ← one_eq_top, one_mul]) (by
    simp only [mul_snd, one_fst, one_snd, ICRDLAlgebra.top_himp]
    exact inf_of_le_left (CommResiduatedLattice.mul_le_iff_le_himp.mp x.mul_eq_bot.le))
  mul_one x := KalmanAlgebra.ext (by rw [mul_fst, one_fst, ← one_eq_top, mul_one]) (by
    simp only [mul_snd, one_fst, one_snd, ICRDLAlgebra.top_himp]
    exact inf_of_le_right (CommResiduatedLattice.mul_le_iff_le_himp.mp x.mul_eq_bot.le))
  mul_comm x y := KalmanAlgebra.ext (mul_comm x.fst y.fst) (inf_comm _ _)

/-- Kalman residual implication `(a, b) ⇨ (x, y) := ((a ⇨ x) ⊓ (y ⇨ b), a * y)`. -/
instance instHImp : HImp (KalmanAlgebra L) where
  himp x y := ⟨(x.fst ⇨ y.fst) ⊓ (y.snd ⇨ x.snd), x.fst * y.snd, by
    apply le_bot_iff.mp
    calc
      ((x.fst ⇨ y.fst) ⊓ (y.snd ⇨ x.snd)) * (x.fst * y.snd)
          ≤ (x.fst ⇨ y.fst) * (x.fst * y.snd) := ICRDLAlgebra.mul_le_mul_right inf_le_left _
      _ = ((x.fst ⇨ y.fst) * x.fst) * y.snd := (mul_assoc _ _ _).symm
      _ ≤ y.fst * y.snd :=
          ICRDLAlgebra.mul_le_mul_right (CommResiduatedLattice.himp_mul_le _ _) _
      _ = ⊥ := y.mul_eq_bot⟩

@[simp, grind =] lemma himp_fst (x y : KalmanAlgebra L) :
    (x ⇨ y).fst = (x.fst ⇨ y.fst) ⊓ (y.snd ⇨ x.snd) := rfl
@[simp, grind =] lemma himp_snd (x y : KalmanAlgebra L) : (x ⇨ y).snd = x.fst * y.snd := rfl

instance instCommResiduatedLattice : CommResiduatedLattice (KalmanAlgebra L) where
  toCommMonoid := instCommMonoid
  mul_le_iff_le_himp {x y z} := by
    simp only [le_iff, mul_fst, mul_snd, himp_fst, himp_snd, le_inf_iff,
      ← CommResiduatedLattice.mul_le_iff_le_himp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      rwa [mul_comm]
    · rintro ⟨⟨h1, h3⟩, h2⟩
      refine ⟨h1, h2, ?_⟩
      rwa [mul_comm]

/-- Involutive negation `~(a, b) := (b, a)` on `KalmanAlgebra L`. -/
@[expose]
def invKalman (x : KalmanAlgebra L) : KalmanAlgebra L :=
  ⟨x.snd, x.fst, mul_comm x.snd x.fst ▸ x.mul_eq_bot⟩

/-- Center element `c := (⊥, ⊥)` of `KalmanAlgebra L`. -/
@[expose]
def centerKalman : KalmanAlgebra L :=
  ⟨⊥, ⊥, bot_mul ⊥⟩

@[simp, grind =] lemma invKalman_fst (x : KalmanAlgebra L) : (invKalman x).fst = x.snd := rfl
@[simp, grind =] lemma invKalman_snd (x : KalmanAlgebra L) : (invKalman x).snd = x.fst := rfl
@[simp, grind =] lemma centerKalman_fst : (centerKalman : KalmanAlgebra L).fst = ⊥ := rfl
@[simp, grind =] lemma centerKalman_snd : (centerKalman : KalmanAlgebra L).snd = ⊥ := rfl

/-- `KalmanAlgebra L` is a `DRLAlgebra` for every `ICRDLAlgebra L`. -/
instance instDRLAlgebra : DRLAlgebra (KalmanAlgebra L) where
  one_eq_top := rfl
  inv := invKalman
  center := centerKalman
  inv_inv x := KalmanAlgebra.ext rfl rfl
  inv_le_inv_iff := and_comm
  himp_eq_inv_mul_inv x y := KalmanAlgebra.ext rfl rfl
  inv_center := rfl
  leibniz x y := KalmanAlgebra.ext (by simp) (by
    simp only [inf_snd, mul_snd, centerKalman_snd, bot_le, sup_of_le_left, sup_snd, inf_fst,
      centerKalman_fst, inf_of_le_right, ICRDLAlgebra.bot_himp, le_top, inf_of_le_left]
    exact inf_comm _ _)

@[simp, grind =] lemma inv_fst (x : KalmanAlgebra L) : (DRLAlgebra.inv x).fst = x.snd := rfl
@[simp, grind =] lemma inv_snd (x : KalmanAlgebra L) : (DRLAlgebra.inv x).snd = x.fst := rfl
@[simp, grind =] lemma center_fst : (DRLAlgebra.center : KalmanAlgebra L).fst = ⊥ := rfl
@[simp, grind =] lemma center_snd : (DRLAlgebra.center : KalmanAlgebra L).snd = ⊥ := rfl

end DRL

/-! ### Tense Operators on `KalmanAlgebra L` (Lemmas 22 and 23) -/

section Tense

variable {L : Type*} [TenseICRDLAlgebra L]

/-- Lifted future necessity operator `G_K(a, b) := (G a, F b)` on `KalmanAlgebra L`. -/
@[expose]
def G (x : KalmanAlgebra L) : KalmanAlgebra L :=
  ⟨TenseICRDLAlgebra.G x.fst, TenseICRDLAlgebra.F x.snd, by
    apply le_bot_iff.mp
    calc
      TenseICRDLAlgebra.G x.fst * TenseICRDLAlgebra.F x.snd
          ≤ TenseICRDLAlgebra.F (x.fst * x.snd) := TenseICRDLAlgebra.G_mul_F_le _ _
      _ = TenseICRDLAlgebra.F ⊥ := by rw [x.mul_eq_bot]
      _ = ⊥ := TenseICRDLAlgebra.F_bot⟩

/-- Lifted past necessity operator `H_K(a, b) := (H a, P b)` on `KalmanAlgebra L`. -/
@[expose]
def H (x : KalmanAlgebra L) : KalmanAlgebra L :=
  ⟨TenseICRDLAlgebra.H x.fst, TenseICRDLAlgebra.P x.snd, by
    apply le_bot_iff.mp
    calc
      TenseICRDLAlgebra.H x.fst * TenseICRDLAlgebra.P x.snd
          ≤ TenseICRDLAlgebra.P (x.fst * x.snd) := TenseICRDLAlgebra.H_mul_P_le _ _
      _ = TenseICRDLAlgebra.P ⊥ := by rw [x.mul_eq_bot]
      _ = ⊥ := TenseICRDLAlgebra.P_bot⟩

/-- Lifted future possibility operator `F_K(a, b) := (F a, G b)` on `KalmanAlgebra L`. -/
@[expose]
def F (x : KalmanAlgebra L) : KalmanAlgebra L :=
  ⟨TenseICRDLAlgebra.F x.fst, TenseICRDLAlgebra.G x.snd, by
    apply le_bot_iff.mp
    calc
      TenseICRDLAlgebra.F x.fst * TenseICRDLAlgebra.G x.snd
          = TenseICRDLAlgebra.G x.snd * TenseICRDLAlgebra.F x.fst := mul_comm _ _
      _ ≤ TenseICRDLAlgebra.F (x.snd * x.fst) := TenseICRDLAlgebra.G_mul_F_le _ _
      _ = TenseICRDLAlgebra.F (x.fst * x.snd) := by rw [mul_comm]
      _ = TenseICRDLAlgebra.F ⊥ := by rw [x.mul_eq_bot]
      _ = ⊥ := TenseICRDLAlgebra.F_bot⟩

/-- Lifted past possibility operator `P_K(a, b) := (P a, H b)` on `KalmanAlgebra L`. -/
@[expose]
def P (x : KalmanAlgebra L) : KalmanAlgebra L :=
  ⟨TenseICRDLAlgebra.P x.fst, TenseICRDLAlgebra.H x.snd, by
    apply le_bot_iff.mp
    calc
      TenseICRDLAlgebra.P x.fst * TenseICRDLAlgebra.H x.snd
          = TenseICRDLAlgebra.H x.snd * TenseICRDLAlgebra.P x.fst := mul_comm _ _
      _ ≤ TenseICRDLAlgebra.P (x.snd * x.fst) := TenseICRDLAlgebra.H_mul_P_le _ _
      _ = TenseICRDLAlgebra.P (x.fst * x.snd) := by rw [mul_comm]
      _ = TenseICRDLAlgebra.P ⊥ := by rw [x.mul_eq_bot]
      _ = ⊥ := TenseICRDLAlgebra.P_bot⟩

@[simp, grind =] lemma G_fst (x : KalmanAlgebra L) : (G x).fst = TenseICRDLAlgebra.G x.fst := rfl
@[simp, grind =] lemma G_snd (x : KalmanAlgebra L) : (G x).snd = TenseICRDLAlgebra.F x.snd := rfl
@[simp, grind =] lemma H_fst (x : KalmanAlgebra L) : (H x).fst = TenseICRDLAlgebra.H x.fst := rfl
@[simp, grind =] lemma H_snd (x : KalmanAlgebra L) : (H x).snd = TenseICRDLAlgebra.P x.snd := rfl
@[simp, grind =] lemma F_fst (x : KalmanAlgebra L) : (F x).fst = TenseICRDLAlgebra.F x.fst := rfl
@[simp, grind =] lemma F_snd (x : KalmanAlgebra L) : (F x).snd = TenseICRDLAlgebra.G x.snd := rfl
@[simp, grind =] lemma P_fst (x : KalmanAlgebra L) : (P x).fst = TenseICRDLAlgebra.P x.fst := rfl
@[simp, grind =] lemma P_snd (x : KalmanAlgebra L) : (P x).snd = TenseICRDLAlgebra.H x.snd := rfl

/-- Identity `F_K(a, b) = ~G_K(~(a, b))` on `KalmanAlgebra L`. -/
theorem F_eq_inv_G_inv (x : KalmanAlgebra L) :
    F x = DRLAlgebra.inv (G (DRLAlgebra.inv x)) := rfl

theorem P_eq_inv_H_inv (x : KalmanAlgebra L) :
    P x = DRLAlgebra.inv (H (DRLAlgebra.inv x)) := rfl

end Tense

section StrongTense

variable {L : Type*} [StrongTenseICRDLAlgebra L]

/-- For every `StrongTenseICRDLAlgebra L`, `KalmanAlgebra L` is a `TenseDRLAlgebra`. -/
instance instTenseDRLAlgebra : TenseDRLAlgebra (KalmanAlgebra L) where
  toDRLAlgebra := instDRLAlgebra
  G := G
  H := H
  G_top := KalmanAlgebra.ext TenseICRDLAlgebra.G_top TenseICRDLAlgebra.F_bot
  H_top := KalmanAlgebra.ext TenseICRDLAlgebra.H_top TenseICRDLAlgebra.P_bot
  G_center := KalmanAlgebra.ext TenseICRDLAlgebra.G_bot TenseICRDLAlgebra.F_bot
  H_center := KalmanAlgebra.ext TenseICRDLAlgebra.H_bot TenseICRDLAlgebra.P_bot
  G_inf x y := KalmanAlgebra.ext (TenseICRDLAlgebra.G_inf _ _) (TenseICRDLAlgebra.F_sup _ _)
  H_inf x y := KalmanAlgebra.ext (TenseICRDLAlgebra.H_inf _ _) (TenseICRDLAlgebra.P_sup _ _)
  le_G_P x := ⟨TenseICRDLAlgebra.le_G_P x.fst, TenseICRDLAlgebra.F_H_le x.snd⟩
  le_H_F x := ⟨TenseICRDLAlgebra.le_H_F x.fst, TenseICRDLAlgebra.P_G_le x.snd⟩
  G_sup_le x y := ⟨TenseICRDLAlgebra.G_sup_le _ _, by
    calc
      TenseICRDLAlgebra.F x.snd ⊓ TenseICRDLAlgebra.G y.snd
          = TenseICRDLAlgebra.G y.snd ⊓ TenseICRDLAlgebra.F x.snd := inf_comm _ _
      _ ≤ TenseICRDLAlgebra.F (y.snd ⊓ x.snd) :=
          StrongTenseICRDLAlgebra.G_inf_F_le y.snd x.snd
      _ = TenseICRDLAlgebra.F (x.snd ⊓ y.snd) := by rw [inf_comm]⟩
  H_sup_le x y := ⟨TenseICRDLAlgebra.H_sup_le _ _, by
    calc
      TenseICRDLAlgebra.P x.snd ⊓ TenseICRDLAlgebra.H y.snd
          = TenseICRDLAlgebra.H y.snd ⊓ TenseICRDLAlgebra.P x.snd := inf_comm _ _
      _ ≤ TenseICRDLAlgebra.P (y.snd ⊓ x.snd) :=
          StrongTenseICRDLAlgebra.H_inf_P_le y.snd x.snd
      _ = TenseICRDLAlgebra.P (x.snd ⊓ y.snd) := by rw [inf_comm]⟩
  G_himp_le x y :=
    ⟨le_inf
      ((TenseICRDLAlgebra.gc_P_G.monotone_u inf_le_left).trans (TenseICRDLAlgebra.G_himp_le _ _))
      ((TenseICRDLAlgebra.gc_P_G.monotone_u inf_le_right).trans
        (TenseICRDLAlgebra.G_himp_le_F_himp _ _)),
     TenseICRDLAlgebra.G_mul_F_le _ _⟩
  H_himp_le x y :=
    ⟨le_inf
      ((TenseICRDLAlgebra.gc_F_H.monotone_u inf_le_left).trans (TenseICRDLAlgebra.H_himp_le _ _))
      ((TenseICRDLAlgebra.gc_F_H.monotone_u inf_le_right).trans
        (TenseICRDLAlgebra.H_himp_le_P_himp _ _)),
     TenseICRDLAlgebra.H_mul_P_le _ _⟩

@[simp, grind =] lemma tenseDRL_G_fst (x : KalmanAlgebra L) :
    (TenseDRLAlgebra.G x).fst = TenseICRDLAlgebra.G x.fst := rfl
@[simp, grind =] lemma tenseDRL_G_snd (x : KalmanAlgebra L) :
    (TenseDRLAlgebra.G x).snd = TenseICRDLAlgebra.F x.snd := rfl
@[simp, grind =] lemma tenseDRL_H_fst (x : KalmanAlgebra L) :
    (TenseDRLAlgebra.H x).fst = TenseICRDLAlgebra.H x.fst := rfl
@[simp, grind =] lemma tenseDRL_H_snd (x : KalmanAlgebra L) :
    (TenseDRLAlgebra.H x).snd = TenseICRDLAlgebra.P x.snd := rfl
@[simp, grind =] lemma tenseDRL_F_fst (x : KalmanAlgebra L) :
    (TenseDRLAlgebra.F x).fst = TenseICRDLAlgebra.F x.fst := rfl
@[simp, grind =] lemma tenseDRL_F_snd (x : KalmanAlgebra L) :
    (TenseDRLAlgebra.F x).snd = TenseICRDLAlgebra.G x.snd := rfl
@[simp, grind =] lemma tenseDRL_P_fst (x : KalmanAlgebra L) :
    (TenseDRLAlgebra.P x).fst = TenseICRDLAlgebra.P x.fst := rfl
@[simp, grind =] lemma tenseDRL_P_snd (x : KalmanAlgebra L) :
    (TenseDRLAlgebra.P x).snd = TenseICRDLAlgebra.H x.snd := rfl

end StrongTense

end KalmanAlgebra

/-! ### Counterexamples for Lemma 23 (`(t4)` without `(T4_inf)`) and Lemma 20 (`(t8)`) -/

section KalmanCounterexamples

/-- Decidable order on `KalmanAlgebra L` when `L` has decidable order. -/
local instance instDecidableLEKalman {L : Type*} [ICRDLAlgebra L] [DecidableLE L] :
    DecidableLE (KalmanAlgebra L) := fun x y ↦
  inferInstanceAs (Decidable (x.fst ≤ y.fst ∧ y.snd ≤ x.snd))

/-- The 6-element ICRDL-algebra `0 < {a, b} < c < d < 1` equipped with the drastic monoidal product
(`1 * x = x * 1 = x` and `x * y = 0` for `x, y < 1`) and modal operators `G = H = opG` and
`F = P = opF`. It satisfies all axioms `(T1)`–`(T6)` of `TenseICRDLAlgebra`, while
`G a ⊓ F b = a ⊓ d = a ≰ 0 = F (a ⊓ b)`, witnessing that `KalmanAlgebra L` can violate `(t4)`
without `(T4_inf)`. -/
inductive SixElemKalmanCounterexample : Type
  | zero | a | b | c | d | one
  deriving DecidableEq

namespace SixElemKalmanCounterexample

/-- Order relation `0 < {a, b} < c < d < 1`. -/
@[expose]
def le : SixElemKalmanCounterexample → SixElemKalmanCounterexample → Prop
  | zero, _ => True
  | _, one => True
  | a, a | a, c | a, d => True
  | b, b | b, c | b, d => True
  | c, c | c, d => True
  | d, d => True
  | _, _ => False

instance instDecidableRelLe : DecidableRel le := fun x y ↦ by
  cases x <;> cases y <;> unfold le <;> infer_instance

/-- Join on `SixElemKalmanCounterexample`. -/
@[expose]
def sup :
    SixElemKalmanCounterexample → SixElemKalmanCounterexample → SixElemKalmanCounterexample
  | zero, y => y
  | x, zero => x
  | one, _ | _, one => one
  | d, _ | _, d => d
  | a, a => a
  | b, b => b
  | _, _ => c

/-- Meet on `SixElemKalmanCounterexample`. -/
@[expose]
def inf :
    SixElemKalmanCounterexample → SixElemKalmanCounterexample → SixElemKalmanCounterexample
  | one, y => y
  | x, one => x
  | zero, _ | _, zero => zero
  | d, y => y
  | x, d => x
  | c, y => y
  | x, c => x
  | a, a => a
  | b, b => b
  | _, _ => zero

/-- Drastic monoidal product (`1 * x = x * 1 = x`, `x * y = 0` for `x, y < 1`). -/
@[expose]
def mul :
    SixElemKalmanCounterexample → SixElemKalmanCounterexample → SixElemKalmanCounterexample
  | one, y => y
  | x, one => x
  | _, _ => zero

/-- Residual implication of drastic product on `0 < {a, b} < c < d < 1`. -/
@[expose]
def himp :
    SixElemKalmanCounterexample → SixElemKalmanCounterexample → SixElemKalmanCounterexample
  | x, y => if le x y then one else if x = one then y else d

instance instDistribLattice : DistribLattice SixElemKalmanCounterexample where
  le := le
  le_refl x := by cases x <;> trivial
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable order instance on `SixElemKalmanCounterexample`. -/
local instance instDecidableLE : DecidableLE SixElemKalmanCounterexample := instDecidableRelLe

instance instBoundedOrder : BoundedOrder SixElemKalmanCounterexample where
  top := one
  bot := zero
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

instance instICRDLAlgebra : ICRDLAlgebra SixElemKalmanCounterexample where
  mul := mul
  one := one
  himp := himp
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> decide
  one_mul x := by cases x <;> decide
  mul_one x := by cases x <;> decide
  mul_comm x y := by cases x <;> cases y <;> decide
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide
  one_eq_top := rfl

/-- Right adjoint operator `G = H` (`0 ↦ 0, a ↦ a, b ↦ 0, c ↦ a, d ↦ d, 1 ↦ 1`). -/
@[expose]
def opG : SixElemKalmanCounterexample → SixElemKalmanCounterexample
  | zero | b => zero
  | a | c => a
  | d => d
  | one => one

/-- Left adjoint operator `F = P` (`0 ↦ 0, a ↦ a, b ↦ d, c ↦ d, d ↦ d, 1 ↦ 1`). -/
@[expose]
def opF : SixElemKalmanCounterexample → SixElemKalmanCounterexample
  | zero => zero
  | a => a
  | b | c | d => d
  | one => one

instance instTenseICRDLAlgebra : TenseICRDLAlgebra SixElemKalmanCounterexample where
  G := opG
  H := opG
  F := opF
  P := opF
  P_le_iff_le_G {x y} := by cases x <;> cases y <;> decide
  F_le_iff_le_H {x y} := by cases x <;> cases y <;> decide
  G_bot := rfl
  H_bot := rfl
  G_mul_F_le x y := by cases x <;> cases y <;> decide
  H_mul_P_le x y := by cases x <;> cases y <;> decide
  G_sup_le x y := by cases x <;> cases y <;> decide
  H_sup_le x y := by cases x <;> cases y <;> decide
  G_himp_le x y := by cases x <;> cases y <;> decide
  H_himp_le x y := by cases x <;> cases y <;> decide

end SixElemKalmanCounterexample

/-- Decidable order instance on `SixElemKalmanCounterexample` outside its namespace. -/
local instance instDecidableLESixElemKalmanCounterexample :
    DecidableLE SixElemKalmanCounterexample :=
  SixElemKalmanCounterexample.instDecidableRelLe

/-- Disproof of `(t4)` in `KalmanAlgebra L` for general tense ICRDL-algebras without `(T4_inf)`:
`SixElemKalmanCounterexample` is a genuine 6-element `TenseICRDLAlgebra`, yet in
`KalmanAlgebra SixElemKalmanCounterexample`, for `u = (0, b)` and `v = (0, a)`,
`G_K (u ⊔ v) = (0, 0) ≰ (0, a) = G_K u ⊔ F_K v`. -/
theorem sixElem_kalman_fails_t4 :
    ∃ u v : KalmanAlgebra SixElemKalmanCounterexample,
      ¬(KalmanAlgebra.G (u ⊔ v) ≤ KalmanAlgebra.G u ⊔ KalmanAlgebra.F v) := by
  refine ⟨⟨.zero, .b, rfl⟩, ⟨.zero, .a, rfl⟩, ?_⟩
  decide

/-- Asymmetric 3-element Heyting chain `0 < mid < 1` with `(G = opG, H = id, F = id, P = opP)`,
providing a `StrongTenseICRDLAlgebra` whose Kalman tense DRL-algebra refutes the printed
inequality `P(x) * H(y) ≤ F(x * y)`. -/
inductive ThreeChainAsymDual : Type
  | zero | mid | one
  deriving DecidableEq

namespace ThreeChainAsymDual

/-- Order relation `zero < mid < one` on `ThreeChainAsymDual`. -/
@[expose]
def le : ThreeChainAsymDual → ThreeChainAsymDual → Prop
  | zero, _ => True
  | _, one => True
  | mid, mid => True
  | _, _ => False

instance instDecidableRelLe : DecidableRel le := fun x y ↦ by
  cases x <;> cases y <;> unfold le <;> infer_instance

/-- Join on `ThreeChainAsymDual`. -/
@[expose]
def sup : ThreeChainAsymDual → ThreeChainAsymDual → ThreeChainAsymDual
  | zero, y => y
  | x, zero => x
  | one, _ | _, one => one
  | mid, mid => mid

/-- Meet on `ThreeChainAsymDual`. -/
@[expose]
def inf : ThreeChainAsymDual → ThreeChainAsymDual → ThreeChainAsymDual
  | one, y => y
  | x, one => x
  | zero, _ | _, zero => zero
  | mid, mid => mid

/-- Heyting implication on `ThreeChainAsymDual`. -/
@[expose]
def himp : ThreeChainAsymDual → ThreeChainAsymDual → ThreeChainAsymDual
  | x, y => if le x y then one else y

instance instDistribLattice : DistribLattice ThreeChainAsymDual where
  le := le
  le_refl x := by cases x <;> trivial
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable order instance on `ThreeChainAsymDual`. -/
local instance instDecidableLE : DecidableLE ThreeChainAsymDual := instDecidableRelLe

instance instBoundedOrder : BoundedOrder ThreeChainAsymDual where
  top := one
  bot := zero
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

instance instICRDLAlgebra : ICRDLAlgebra ThreeChainAsymDual where
  mul := inf
  one := one
  himp := himp
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> decide
  one_mul x := by cases x <;> decide
  mul_one x := by cases x <;> decide
  mul_comm x y := by cases x <;> cases y <;> decide
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide
  one_eq_top := rfl

/-- Operator `G` on `ThreeChainAsymDual` (`zero ↦ zero, mid ↦ zero, one ↦ one`). -/
@[expose]
def opG : ThreeChainAsymDual → ThreeChainAsymDual
  | zero | mid => zero
  | one => one

/-- Left adjoint `P` of `opG` (`zero ↦ zero, mid ↦ one, one ↦ one`). -/
@[expose]
def opP : ThreeChainAsymDual → ThreeChainAsymDual
  | zero => zero
  | mid | one => one

instance instStrongTenseICRDLAlgebra : StrongTenseICRDLAlgebra ThreeChainAsymDual where
  G := opG
  H := id
  F := id
  P := opP
  P_le_iff_le_G {x y} := by cases x <;> cases y <;> decide
  F_le_iff_le_H := Iff.rfl
  G_bot := rfl
  H_bot := rfl
  G_mul_F_le x y := by cases x <;> cases y <;> decide
  H_mul_P_le x y := by cases x <;> cases y <;> decide
  G_sup_le x y := by cases x <;> cases y <;> decide
  H_sup_le x y := by cases x <;> cases y <;> decide
  G_himp_le x y := by cases x <;> cases y <;> decide
  H_himp_le x y := by cases x <;> cases y <;> decide
  G_inf_F_le x y := by cases x <;> cases y <;> decide
  H_inf_P_le x y := by cases x <;> cases y <;> decide

end ThreeChainAsymDual

/-- Decidable order instance on `ThreeChainAsymDual` outside its namespace. -/
local instance instDecidableLEThreeChainAsymDual : DecidableLE ThreeChainAsymDual :=
  ThreeChainAsymDual.instDecidableRelLe

/-- Disproof of the printed inequality `P(x) * H(y) ≤ F(x * y)` on the tense DRL-algebra
`KalmanAlgebra ThreeChainAsymDual`:
`P (mid, 0) * H (1, 0) = (1, 0) ≰ (mid, 0) = F ((mid, 0) * (1, 0))`. -/
theorem kalman_threeChain_fails_literal_t8 :
    ∃ x y : KalmanAlgebra ThreeChainAsymDual,
      ¬(TenseDRLAlgebra.P x * TenseDRLAlgebra.H y ≤ TenseDRLAlgebra.F (x * y)) := by
  refine ⟨⟨.mid, .zero, rfl⟩, ⟨.one, .zero, rfl⟩, ?_⟩
  decide

end KalmanCounterexamples

/-! ### Upper-Cone Construction `C(A)` (Lemma 24, Object Part) -/

/-- Upper-cone construction `C(A) = {x ∈ A | c ≤ x}` on a DRL-algebra `A`. -/
@[ext]
structure ConeAlgebra (A : Type*) [DRLAlgebra A] where
  /-- Underlying element of `A`. -/
  val : A
  /-- Membership condition `center ≤ val`. -/
  center_le : DRLAlgebra.center ≤ val

namespace ConeAlgebra

section ICRDL

variable {A : Type*} [DRLAlgebra A]

instance instLE : LE (ConeAlgebra A) where
  le x y := x.val ≤ y.val

@[simp, grind =] lemma le_iff {x y : ConeAlgebra A} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

instance instPartialOrder : PartialOrder (ConeAlgebra A) where
  le := (· ≤ ·)
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := ConeAlgebra.ext (le_antisymm h1 h2)

instance instMax : Max (ConeAlgebra A) where
  max x y := ⟨x.val ⊔ y.val, x.center_le.trans le_sup_left⟩

instance instMin : Min (ConeAlgebra A) where
  min x y := ⟨x.val ⊓ y.val, le_inf x.center_le y.center_le⟩

@[simp, grind =] lemma sup_val (x y : ConeAlgebra A) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp, grind =] lemma inf_val (x y : ConeAlgebra A) : (x ⊓ y).val = x.val ⊓ y.val := rfl

instance instDistribLattice : DistribLattice (ConeAlgebra A) where
  sup := (· ⊔ ·)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf := (· ⊓ ·)
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  le_sup_inf x y z := (sup_inf_left x.val y.val z.val).ge

instance instBot : Bot (ConeAlgebra A) where
  bot := ⟨DRLAlgebra.center, le_rfl⟩

instance instTop : Top (ConeAlgebra A) where
  top := ⟨⊤, le_top⟩

@[simp, grind =] lemma bot_val : (⊥ : ConeAlgebra A).val = DRLAlgebra.center := rfl
@[simp, grind =] lemma top_val : (⊤ : ConeAlgebra A).val = ⊤ := rfl

instance instBoundedOrder : BoundedOrder (ConeAlgebra A) where
  le_top _ := le_top
  bot_le x := x.center_le

/-- Cone product `x ·_C y := (x * y) ⊔ c` on `ConeAlgebra A`. -/
instance instMul : Mul (ConeAlgebra A) where
  mul x y := ⟨(x.val * y.val) ⊔ DRLAlgebra.center, le_sup_right⟩

instance instOne : One (ConeAlgebra A) where
  one := ⟨⊤, le_top⟩

@[simp, grind =] lemma mul_val (x y : ConeAlgebra A) :
    (x * y).val = (x.val * y.val) ⊔ DRLAlgebra.center := rfl
@[simp, grind =] lemma one_val : (1 : ConeAlgebra A).val = ⊤ := rfl

instance instCommMonoid : CommMonoid (ConeAlgebra A) where
  mul_assoc x y z := by
    apply ConeAlgebra.ext
    simp only [mul_val]
    have h1 : ((x.val * y.val) ⊔ DRLAlgebra.center) * z.val ⊔ DRLAlgebra.center =
        ((x.val * y.val) * z.val) ⊔ DRLAlgebra.center := by
      conv_lhs => rw [← sup_of_le_left z.center_le]
      exact DRLAlgebra.sup_center_mul_sup_center_sup_center (x.val * y.val) z.val
    have h2 : x.val * ((y.val * z.val) ⊔ DRLAlgebra.center) ⊔ DRLAlgebra.center =
        (x.val * (y.val * z.val)) ⊔ DRLAlgebra.center := by
      conv_lhs => rw [← sup_of_le_left x.center_le]
      exact DRLAlgebra.sup_center_mul_sup_center_sup_center x.val (y.val * z.val)
    rw [h1, h2, mul_assoc]
  one_mul x := ConeAlgebra.ext (by
    simp only [mul_val, one_val]
    rw [← one_eq_top, one_mul, sup_of_le_left x.center_le])
  mul_one x := ConeAlgebra.ext (by
    simp only [mul_val, one_val]
    rw [← one_eq_top, mul_one, sup_of_le_left x.center_le])
  mul_comm x y := ConeAlgebra.ext (by simp [mul_comm])

/-- Cone implication `x ⇨_C y := ~(x * ~y) = x ⇨ y` on `ConeAlgebra A`. -/
instance instHImp : HImp (ConeAlgebra A) where
  himp x y := ⟨x.val ⇨ y.val, by
    rw [DRLAlgebra.himp_eq_inv_mul_inv]
    calc
      DRLAlgebra.center = DRLAlgebra.inv DRLAlgebra.center := DRLAlgebra.inv_center.symm
      _ ≤ DRLAlgebra.inv (x.val * DRLAlgebra.inv y.val) :=
        DRLAlgebra.inv_antitone
          ((mul_le_right x.val _).trans (DRLAlgebra.inv_le_inv_iff.mp (by
            simpa [DRLAlgebra.inv_inv] using y.center_le)))⟩

@[simp, grind =] lemma himp_val (x y : ConeAlgebra A) : (x ⇨ y).val = x.val ⇨ y.val := rfl

instance instCommResiduatedLattice : CommResiduatedLattice (ConeAlgebra A) where
  mul_le_iff_le_himp {x y z} := by
    simp only [le_iff, mul_val, himp_val, sup_le_iff, z.center_le, and_true,
      CommResiduatedLattice.mul_le_iff_le_himp]

instance instICRDLAlgebra : ICRDLAlgebra (ConeAlgebra A) where
  one_eq_top := rfl

end ICRDL

section Tense

variable {A : Type*} [TenseDRLAlgebra A]

/-- Lifted `G` on `ConeAlgebra A`. -/
@[expose]
def G (x : ConeAlgebra A) : ConeAlgebra A :=
  ⟨TenseDRLAlgebra.G x.val,
    TenseDRLAlgebra.G_center.symm.trans_le (TenseDRLAlgebra.G_mono x.center_le)⟩

/-- Lifted `H` on `ConeAlgebra A`. -/
@[expose]
def H (x : ConeAlgebra A) : ConeAlgebra A :=
  ⟨TenseDRLAlgebra.H x.val,
    TenseDRLAlgebra.H_center.symm.trans_le (TenseDRLAlgebra.H_mono x.center_le)⟩

/-- Lifted `F` on `ConeAlgebra A`. -/
@[expose]
def F (x : ConeAlgebra A) : ConeAlgebra A :=
  ⟨TenseDRLAlgebra.F x.val,
    TenseDRLAlgebra.F_center.symm.trans_le (TenseDRLAlgebra.F_mono x.center_le)⟩

/-- Lifted `P` on `ConeAlgebra A`. -/
@[expose]
def P (x : ConeAlgebra A) : ConeAlgebra A :=
  ⟨TenseDRLAlgebra.P x.val,
    TenseDRLAlgebra.P_center.symm.trans_le (TenseDRLAlgebra.P_mono x.center_le)⟩

@[simp, grind =] lemma G_val (x : ConeAlgebra A) : (G x).val = TenseDRLAlgebra.G x.val := rfl
@[simp, grind =] lemma H_val (x : ConeAlgebra A) : (H x).val = TenseDRLAlgebra.H x.val := rfl
@[simp, grind =] lemma F_val (x : ConeAlgebra A) : (F x).val = TenseDRLAlgebra.F x.val := rfl
@[simp, grind =] lemma P_val (x : ConeAlgebra A) : (P x).val = TenseDRLAlgebra.P x.val := rfl

/-- For every `TenseDRLAlgebra A`, `ConeAlgebra A` is a `StrongTenseICRDLAlgebra`. -/
instance instStrongTenseICRDLAlgebra : StrongTenseICRDLAlgebra (ConeAlgebra A) where
  G := G
  H := H
  F := F
  P := P
  P_le_iff_le_G := TenseDRLAlgebra.P_le_iff_le_G
  F_le_iff_le_H := TenseDRLAlgebra.F_le_iff_le_H
  G_bot := ConeAlgebra.ext TenseDRLAlgebra.G_center
  H_bot := ConeAlgebra.ext TenseDRLAlgebra.H_center
  G_mul_F_le x y := by
    change (TenseDRLAlgebra.G x.val * TenseDRLAlgebra.F y.val) ⊔ DRLAlgebra.center ≤
      TenseDRLAlgebra.F ((x.val * y.val) ⊔ DRLAlgebra.center)
    rw [TenseDRLAlgebra.F_sup, TenseDRLAlgebra.F_center]
    exact sup_le_sup_right (TenseDRLAlgebra.G_mul_F_le x.val y.val) _
  H_mul_P_le x y := by
    change (TenseDRLAlgebra.H x.val * TenseDRLAlgebra.P y.val) ⊔ DRLAlgebra.center ≤
      TenseDRLAlgebra.P ((x.val * y.val) ⊔ DRLAlgebra.center)
    rw [TenseDRLAlgebra.P_sup, TenseDRLAlgebra.P_center]
    exact sup_le_sup_right (TenseDRLAlgebra.H_mul_P_le x.val y.val) _
  G_sup_le x y := TenseDRLAlgebra.G_sup_le x.val y.val
  H_sup_le x y := TenseDRLAlgebra.H_sup_le x.val y.val
  G_himp_le x y := TenseDRLAlgebra.G_himp_le x.val y.val
  H_himp_le x y := TenseDRLAlgebra.H_himp_le x.val y.val
  G_inf_F_le x y := TenseDRLAlgebra.G_inf_F_le x.val y.val
  H_inf_P_le x y := TenseDRLAlgebra.H_inf_P_le x.val y.val

@[simp, grind =] lemma tenseICRDL_G_val (x : ConeAlgebra A) :
    (TenseICRDLAlgebra.G x).val = TenseDRLAlgebra.G x.val := rfl
@[simp, grind =] lemma tenseICRDL_H_val (x : ConeAlgebra A) :
    (TenseICRDLAlgebra.H x).val = TenseDRLAlgebra.H x.val := rfl
@[simp, grind =] lemma tenseICRDL_F_val (x : ConeAlgebra A) :
    (TenseICRDLAlgebra.F x).val = TenseDRLAlgebra.F x.val := rfl
@[simp, grind =] lemma tenseICRDL_P_val (x : ConeAlgebra A) :
    (TenseICRDLAlgebra.P x).val = TenseDRLAlgebra.P x.val := rfl

end Tense

end ConeAlgebra

end Papers.arxiv_2312_10876
