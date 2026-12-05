module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Centers of
   quantum-Wajsberg algebras", arXiv:2311.02483v1, https://arxiv.org/abs/2311.02483. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_02483/README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.CompleteLattice.Defs

/-!
# Core Definitions for Centers of Quantum-Wajsberg Algebras

This module defines bundled subalgebras of a quantum-Wajsberg algebra together with the commuting
relation, the commutative (Wajsberg) center set, quasi-linearity, and the orthomodular (OML) center
set and operations studied in L. C. Ciungu, *Centers of quantum-Wajsberg algebras*
(`arXiv:2311.02483v1`), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_02483.QWSubalgebra`: bundled subalgebras of a `QuantumWajsbergAlgebra X`,
  closed under $0$, $1$, and $\to$ (and hence under ${}^*$, $\Cup$, $\Cap$, $\odot$, and $\oplus$),
  equipped with `SetLike`, `CompleteLattice`, and induced `QuantumWajsbergAlgebra` instances.
- `Papers.arxiv_2311_02483.Commutes`: elementwise commutation relation $x \mathcal{C} y$ defined
  by $x \Cap y = y \Cap x$.
- `Papers.arxiv_2311_02483.centerSet`: the commutative (Wajsberg) center
  $\mathcal{Z}(X) = \{x \in X \mid \forall y \in X,\; x \mathcal{C} y\}$.
- `Papers.arxiv_2311_02483.IsQuasiLinear`: quasi-linearity of a quantum-Wajsberg algebra
  ($\forall x, y \in X,\; x \nleq_Q y \to y \le x \land y \neq x$).
- `Papers.arxiv_2311_02483.omlCenterSet`, `Papers.arxiv_2311_02483.cupL`,
  `Papers.arxiv_2311_02483.capL`, `Papers.arxiv_2311_02483.leL`: the OML-center set
  $\mathcal{O}(X) = \{x \in X \mid x = x^* \to x\}$ and operations $x \Cup_L y = x^* \to y$,
  $x \Cap_L y = x \odot y$, and $x \le_L y \iff x^* \to y = y$.

## Source correspondence

Corresponds to core definitions in L. C. Ciungu, *Centers of quantum-Wajsberg algebras*
(`arXiv:2311.02483v1`):

- Subalgebras of quantum-Wajsberg algebras (Sections 3 and 5): `QWSubalgebra`.
- Definition 3.1: `Commutes`.
- Definition 3.2: `centerSet`.
- Definition 3.20: `IsQuasiLinear`.
- Section 5 inline definitions (`main.tex` lines 787, 833–835): `omlCenterSet`, `cupL`, `capL`,
  `leL`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_02483

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

/-! ### Bundled Subalgebras of Quantum-Wajsberg Algebras -/

/-- A bundled subalgebra of a quantum-Wajsberg algebra $X$, closed under $0$, $1$, and implication
$\to$ (and consequently under ${}^*$, $\Cup$, $\Cap$, $\odot$, and $\oplus$). -/
structure QWSubalgebra (X : Type*) [QuantumWajsbergAlgebra X] where
  /-- The underlying carrier subset of the subalgebra. -/
  carrier : Set X
  /-- Closure under the bottom element $0$. -/
  zero_mem' : (0 : X) ∈ carrier
  /-- Closure under the top element $1$. -/
  one_mem' : (1 : X) ∈ carrier
  /-- Closure under implication $\to$. -/
  imp_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → imp x y ∈ carrier

namespace QWSubalgebra

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- `SetLike` coercion from `QWSubalgebra X` to subsets of `X`. -/
instance instSetLike : SetLike (QWSubalgebra X) X where
  coe S := S.carrier
  coe_injective
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

/-- Subalgebras are partially ordered by set inclusion `S ≤ T ↔ (S : Set X) ⊆ T`. -/
instance instPartialOrder : PartialOrder (QWSubalgebra X) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

/-- Characterization of the inclusion order on `QWSubalgebra X`. -/
theorem le_def {S T : QWSubalgebra X} : S ≤ T ↔ (S : Set X) ⊆ T :=
  Iff.rfl

@[simp]
theorem mem_carrier {S : QWSubalgebra X} {x : X} : x ∈ S.carrier ↔ x ∈ S :=
  Iff.rfl

@[simp]
theorem mem_mk {s : Set X} {h0 h1 hi} {x : X} :
    x ∈ (⟨s, h0, h1, hi⟩ : QWSubalgebra X) ↔ x ∈ s :=
  Iff.rfl

@[simp]
theorem coe_mk (s : Set X) (h0 : (0 : X) ∈ s) (h1 : (1 : X) ∈ s)
    (hi : ∀ {x y : X}, x ∈ s → y ∈ s → imp x y ∈ s) :
    ((⟨s, h0, h1, hi⟩ : QWSubalgebra X) : Set X) = s :=
  rfl

/-- Two subalgebras of a quantum-Wajsberg algebra are equal if and only if they have the same
elements. -/
@[ext]
theorem ext {S T : QWSubalgebra X} (h : ∀ x : X, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- Every quantum-Wajsberg subalgebra contains $0$. -/
@[simp]
theorem zero_mem (S : QWSubalgebra X) : (0 : X) ∈ S :=
  S.zero_mem'

/-- Every quantum-Wajsberg subalgebra contains $1$. -/
@[simp]
theorem one_mem (S : QWSubalgebra X) : (1 : X) ∈ S :=
  S.one_mem'

/-- Every quantum-Wajsberg subalgebra is closed under implication $\to$. -/
theorem imp_mem (S : QWSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : imp x y ∈ S :=
  S.imp_mem' hx hy

/-- Every quantum-Wajsberg subalgebra is closed under complementation $x^* = x \to 0$. -/
theorem bCompl_mem (S : QWSubalgebra X) {x : X} (hx : x ∈ S) : bCompl x ∈ S := by
  rw [bCompl_def]
  exact S.imp_mem hx S.zero_mem

/-- Every quantum-Wajsberg subalgebra is closed under the derived join $\Cup$. -/
theorem cup_mem (S : QWSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : cup x y ∈ S := by
  rw [cup_def]
  exact S.imp_mem (S.imp_mem hx hy) hy

/-- Every quantum-Wajsberg subalgebra is closed under the derived meet $\Cap$. -/
theorem cap_mem (S : QWSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : cap x y ∈ S := by
  rw [cap_eq_bCompl_cup_bCompl]
  exact S.bCompl_mem (S.cup_mem (S.bCompl_mem hx) (S.bCompl_mem hy))

/-- Every quantum-Wajsberg subalgebra is closed under the derived multiplication $\odot$. -/
theorem odot_mem (S : QWSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : odot x y ∈ S := by
  rw [odot_def]
  exact S.bCompl_mem (S.imp_mem hx (S.bCompl_mem hy))

/-- Every quantum-Wajsberg subalgebra is closed under the derived addition $\oplus$. -/
theorem oplus_mem (S : QWSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : oplus x y ∈ S := by
  rw [oplus_def]
  exact S.imp_mem (S.bCompl_mem hx) hy

/-- The improper subalgebra `⊤` with carrier `Set.univ`. -/
instance instTop : Top (QWSubalgebra X) where
  top :=
    { carrier := Set.univ
      zero_mem' := trivial
      one_mem' := trivial
      imp_mem' := fun _ _ ↦ trivial }

@[simp]
theorem mem_top (x : X) : x ∈ (⊤ : QWSubalgebra X) :=
  trivial

@[simp, grind =]
theorem coe_top : ((⊤ : QWSubalgebra X) : Set X) = Set.univ :=
  rfl

/-- A subalgebra equals `⊤` if and only if it contains every element of `X`. -/
theorem eq_top_iff {S : QWSubalgebra X} : S = ⊤ ↔ ∀ x : X, x ∈ S :=
  ⟨fun h x ↦ h ▸ mem_top x, fun h ↦ ext fun x ↦ ⟨fun _ ↦ mem_top x, fun _ ↦ h x⟩⟩

/-- The least subalgebra `⊥` consisting of the constants $\{0, 1\}$. -/
instance instBot : Bot (QWSubalgebra X) where
  bot :=
    { carrier := {0, 1}
      zero_mem' := Or.inl rfl
      one_mem' := Or.inr rfl
      imp_mem' := by
        rintro x y (rfl | rfl) hy
        · rw [zero_imp]
          exact Or.inr rfl
        · rwa [one_imp] }

@[simp, grind =]
theorem mem_bot {x : X} : x ∈ (⊥ : QWSubalgebra X) ↔ x = 0 ∨ x = 1 :=
  Iff.rfl

@[simp, grind =]
theorem coe_bot : ((⊥ : QWSubalgebra X) : Set X) = {0, 1} :=
  rfl

/-- A subalgebra equals `⊥` if and only if every element of `S` is $0$ or $1$. -/
theorem eq_bot_iff {S : QWSubalgebra X} : S = ⊥ ↔ ∀ x ∈ S, x = 0 ∨ x = 1 := by
  refine ⟨fun h x hx ↦ mem_bot.mp (h ▸ hx), fun h ↦ ext fun x ↦ ⟨h x, ?_⟩⟩
  rintro (rfl | rfl)
  · exact S.zero_mem
  · exact S.one_mem

/-- Binary intersection of quantum-Wajsberg subalgebras. -/
instance instInf : Min (QWSubalgebra X) where
  min S T :=
    { carrier := S.carrier ∩ T.carrier
      zero_mem' := ⟨S.zero_mem, T.zero_mem⟩
      one_mem' := ⟨S.one_mem, T.one_mem⟩
      imp_mem' := fun hx hy ↦ ⟨S.imp_mem hx.1 hy.1, T.imp_mem hx.2 hy.2⟩ }

@[simp, grind =]
theorem mem_inf {S T : QWSubalgebra X} {x : X} : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T :=
  Iff.rfl

@[simp, grind =]
theorem coe_inf (S T : QWSubalgebra X) : ((S ⊓ T : QWSubalgebra X) : Set X) = (S : Set X) ∩ T :=
  rfl

/-- Arbitrary infimum (intersection) of a family of quantum-Wajsberg subalgebras. -/
instance instInfSet : InfSet (QWSubalgebra X) where
  sInf s :=
    { carrier := ⋂ S ∈ s, (S : Set X)
      zero_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.zero_mem
      one_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.one_mem
      imp_mem' := fun hx hy ↦
        Set.mem_iInter₂.mpr fun S hS ↦
          S.imp_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS) }

@[simp, grind =]
theorem mem_sInf {s : Set (QWSubalgebra X)} {x : X} :
    x ∈ sInf s ↔ ∀ S ∈ s, x ∈ S :=
  Set.mem_iInter₂

@[simp, grind =]
theorem coe_sInf (s : Set (QWSubalgebra X)) :
    ((sInf s : QWSubalgebra X) : Set X) = ⋂ S ∈ s, (S : Set X) :=
  rfl

/-- Complete lattice structure on `QWSubalgebra X` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (QWSubalgebra X) where
  __ := instPartialOrder
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le S := by
    rintro x (rfl | rfl)
    · exact S.zero_mem
    · exact S.one_mem
  inf := (· ⊓ ·)
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ hST hSU _ hx := ⟨hST hx, hSU hx⟩
  sInf := sInf
  isGLB_sInf _ :=
    ⟨fun _ hS _ hx ↦ mem_sInf.mp hx _ hS, fun _ hB _ hx ↦ mem_sInf.mpr fun _ hS ↦ hB hS hx⟩
  sSup s := sInf {T : QWSubalgebra X | ∀ S ∈ s, S ≤ T}
  isLUB_sSup _ :=
    ⟨fun _ hS _ hx ↦ mem_sInf.mpr fun _ hT ↦ hT _ hS hx,
      fun _ hT _ hx ↦ mem_sInf.mp hx _ hT⟩
  sup S T := sInf {U : QWSubalgebra X | S ≤ U ∧ T ≤ U}
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ hU ↦ hU.1 hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ hU ↦ hU.2 hx
  sup_le _ _ _ hSU hTU _ hx := mem_sInf.mp hx _ ⟨hSU, hTU⟩

/-- Default element `⊤` of `QWSubalgebra X`. -/
instance instInhabited : Inhabited (QWSubalgebra X) :=
  ⟨⊤⟩

/-- Canonical induced bounded BE algebra structure on `S : QWSubalgebra X`. -/
instance instBoundedBEAlgebra (S : QWSubalgebra X) : BoundedBEAlgebra S where
  toLE := Subtype.instLE
  one := ⟨1, S.one_mem⟩
  zero := ⟨0, S.zero_mem⟩
  imp x y := ⟨imp x.1 y.1, S.imp_mem x.2 y.2⟩
  imp_self x := Subtype.ext (BEAlgebra.imp_self x.1)
  imp_one x := Subtype.ext (imp_one x.1)
  one_imp x := Subtype.ext (one_imp x.1)
  imp_left_comm x y z := Subtype.ext (imp_left_comm x.1 y.1 z.1)
  le_iff_imp_eq_one x y :=
    (le_iff_imp_eq_one x.1 y.1).trans ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  zero_le x := zero_le x.1

@[simp]
theorem coe_zero (S : QWSubalgebra X) : ((0 : S) : X) = 0 :=
  rfl

@[simp]
theorem coe_one (S : QWSubalgebra X) : ((1 : S) : X) = 1 :=
  rfl

@[simp, grind =]
theorem coe_imp {S : QWSubalgebra X} (x y : S) :
    ((imp x y : S) : X) = imp (x : X) (y : X) :=
  rfl

@[simp, grind =]
theorem coe_bCompl {S : QWSubalgebra X} (x : S) :
    ((bCompl x : S) : X) = bCompl (x : X) := by
  rw [bCompl_def, bCompl_def, coe_imp, coe_zero]

@[simp, grind =]
theorem coe_cup {S : QWSubalgebra X} (x y : S) :
    ((cup x y : S) : X) = cup (x : X) (y : X) := by
  rw [cup_def, cup_def, coe_imp, coe_imp]

/-- Canonical induced involutive BE algebra structure on `S : QWSubalgebra X`. -/
instance instInvolutiveBEAlgebra (S : QWSubalgebra X) : InvolutiveBEAlgebra S where
  bCompl_bCompl x := Subtype.ext (by rw [coe_bCompl, coe_bCompl, bCompl_bCompl])

@[simp, grind =]
theorem coe_cap {S : QWSubalgebra X} (x y : S) :
    ((cap x y : S) : X) = cap (x : X) (y : X) := by
  rw [cap_def, cap_def, coe_bCompl, coe_imp, coe_imp, coe_bCompl, coe_bCompl]

@[simp, grind =]
theorem coe_odot {S : QWSubalgebra X} (x y : S) :
    ((odot x y : S) : X) = odot (x : X) (y : X) := by
  rw [odot_def, odot_def, coe_bCompl, coe_imp, coe_bCompl]

@[simp, grind =]
theorem coe_oplus {S : QWSubalgebra X} (x y : S) :
    ((oplus x y : S) : X) = oplus (x : X) (y : X) := by
  rw [oplus_def, oplus_def, coe_imp, coe_bCompl]

@[grind =]
theorem coe_le_coe {S : QWSubalgebra X} {x y : S} : (x : X) ≤ (y : X) ↔ x ≤ y :=
  Iff.rfl

@[simp, grind =]
theorem coe_leQ_coe {S : QWSubalgebra X} {x y : S} :
    leQ x y ↔ leQ (x : X) (y : X) := by
  rw [leQ_iff, leQ_iff, Subtype.ext_iff, coe_cap]

/-- Canonical induced quantum-Wajsberg algebra structure on `S : QWSubalgebra X`. -/
instance instQuantumWajsbergAlgebra (S : QWSubalgebra X) : QuantumWajsbergAlgebra S where
  imp_cap_cap x y z := Subtype.ext (by simp only [coe_imp, coe_cap, imp_cap_cap])

end QWSubalgebra

/-! ### Commuting Elements, the Wajsberg-Center Set, and Quasi-Linearity -/

section CenterDefs

/-- Two elements $x, y$ of a quantum-Wajsberg algebra *commute* ($x \mathcal{C} y$) if
$x \Cap y = y \Cap x$. -/
def Commutes {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) : Prop :=
  cap x y = cap y x

theorem commutes_def {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    Commutes x y = (cap x y = cap y x) := by
  rfl

@[simp, grind =]
theorem commutes_iff {X : Type*} [QuantumWajsbergAlgebra X] {x y : X} :
    Commutes x y ↔ cap x y = cap y x :=
  Iff.rfl

/-- The *commutative center* (or *Wajsberg-center* carrier set) $\mathcal{Z}(X)$ of a
quantum-Wajsberg algebra $X$, consisting of all elements that commute with every element of $X$. -/
def centerSet (X : Type*) [QuantumWajsbergAlgebra X] : Set X :=
  {x : X | ∀ y : X, Commutes x y}

theorem centerSet_def (X : Type*) [QuantumWajsbergAlgebra X] :
    centerSet X = {x : X | ∀ y : X, Commutes x y} := by
  rfl

@[simp, grind =]
theorem mem_centerSet_iff {X : Type*} [QuantumWajsbergAlgebra X] {x : X} :
    x ∈ centerSet X ↔ ∀ y : X, Commutes x y :=
  Iff.rfl

/-- A quantum-Wajsberg algebra $X$ is *quasi-linear* if for all $x, y \in X$, $x \nleq_Q y$ implies
$y < x$ with respect to the BE implication relation ($y \le x$ and $y \neq x$). -/
def IsQuasiLinear (X : Type*) [QuantumWajsbergAlgebra X] : Prop :=
  ∀ x y : X, ¬ leQ x y → y ≤ x ∧ y ≠ x

theorem isQuasiLinear_def (X : Type*) [QuantumWajsbergAlgebra X] :
    IsQuasiLinear X = ∀ x y : X, ¬ leQ x y → y ≤ x ∧ y ≠ x := by
  rfl

@[simp, grind =]
theorem isQuasiLinear_iff {X : Type*} [QuantumWajsbergAlgebra X] :
    IsQuasiLinear X ↔ ∀ x y : X, ¬ leQ x y → y ≤ x ∧ y ≠ x :=
  Iff.rfl

end CenterDefs

/-! ### The OML-Center Set and Operations $\Cup_L$, $\Cap_L$, and $\le_L$ -/

section OMLDefs

/-- Carrier set $\mathcal{O}(X) = \{x \in X \mid x = x^* \to x\}$ of the orthomodular (OML) center
of a quantum-Wajsberg algebra $X$. -/
def omlCenterSet (X : Type*) [QuantumWajsbergAlgebra X] : Set X :=
  {x : X | x = imp (bCompl x) x}

theorem omlCenterSet_def (X : Type*) [QuantumWajsbergAlgebra X] :
    omlCenterSet X = {x : X | x = imp (bCompl x) x} := by
  rfl

@[simp, grind =]
theorem mem_omlCenterSet_iff {X : Type*} [QuantumWajsbergAlgebra X] {x : X} :
    x ∈ omlCenterSet X ↔ x = imp (bCompl x) x :=
  Iff.rfl

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Orthomodular-center join operation $x \Cup_L y := x^* \to y$ on a quantum-Wajsberg algebra. -/
def cupL (x y : X) : X :=
  imp (bCompl x) y

theorem cupL_def (x y : X) : cupL x y = imp (bCompl x) y := by
  rfl

/-- Orthomodular-center meet operation $x \Cap_L y := x \odot y$ on a quantum-Wajsberg algebra. -/
def capL (x y : X) : X :=
  odot x y

theorem capL_def (x y : X) : capL x y = odot x y := by
  rfl

/-- Orthomodular-center order relation $x \le_L y \iff x^* \to y = y$ on a quantum-Wajsberg
algebra. -/
def leL (x y : X) : Prop :=
  imp (bCompl x) y = y

theorem leL_def (x y : X) : leL x y = (imp (bCompl x) y = y) := by
  rfl

@[simp, grind =]
theorem leL_iff {x y : X} : leL x y ↔ imp (bCompl x) y = y :=
  Iff.rfl

end OMLDefs

end Papers.arxiv_2311_02483

end
