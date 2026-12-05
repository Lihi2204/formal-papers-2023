module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Bell, Daniel Smertnig, Hellis Tamm,
   "Duality of Lattices Associated to Left and Right Quotients", arXiv:2306.02491,
   https://arxiv.org/abs/2306.02491, DOI: https://doi.org/10.4204/EPTCS.386.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2306_02491.LatticeDuality

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.OfMap

/-!
# Boolean Semimodules, the Im–Khovanov Pairing, and Quotient–Atom Matrices

This module formalizes Section 7 (and the quotient–atom matrix from Section 4) of Bell, Smertnig,
and Tamm, *Duality of Lattices Associated to Left and Right Quotients* (`arXiv:2306.02491`).

## Main definitions

* `BooleanSemiring`: the two-element Boolean semiring `𝔹 = ({0, 1}, +, ·)` with `1 + 1 = 1`
  (Figure 6, `fig:T`).
* `AsJoinSemilattice`, `OfJoinSemilattice`: correspondence between Boolean semimodules
  (`Module BooleanSemiring M`) and join-semilattices with a least element (`SemilatticeSup` +
  `OrderBot`).
* `finiteBooleanSemimoduleDualIso`: for any finite Boolean semimodule `M`, the dual semimodule
  `M* = Hom_𝔹(M, 𝔹)` is order-isomorphic to the dual semilattice `Mᵒᵈ` (`main.tex:978`).
* `imKhovanovPairing`: the `𝔹`-bilinear Im–Khovanov pairing
  `⟨·, ·⟩_L : Language α →ₗ[𝔹] Language α →ₗ[𝔹] 𝔹` (`main.tex:981-989`).
* `orthCompl`: the orthogonal complement `Y^⊥ = {w ∈ Σ* | ⟨Y, {w}⟩_L = 0}` (`main.tex:1014`).
* `quotientAtomMatrix`, `rightQuotientAtomMatrix`: the quotient–atom matrix and its right-sided
  analog (`main.tex:768-793`).

## Main results

* `imKhovanovPairing_atom_eq_one_iff_right`, `imKhovanovPairing_atom_eq_one_iff_left`
  (Equation `eq:pairing1`).
* `psi_eq_biSup_imKhovanov`, `phi_eq_biSup_orthCompl` (Proposition 11, `main.tex:1015-1022`).
* `quotientAtomMatrix_apply_eq_imKhovanov` (Proposition 12, `main.tex:1048-1050`).
* `rightQuotientAtomMatrix_eq_transpose` (`main.tex:793`).
-/

public section

namespace Papers.arxiv_2306_02491

universe u v

variable {α : Type u}

/-! ### The Boolean Semiring `𝔹` -/

/-- The Boolean semiring `𝔹 = {0, 1}` with disjunction as addition (`1 + 1 = 1`) and conjunction
as multiplication (Section 7, Figure 6). -/
@[ext]
structure BooleanSemiring where
  /-- Underlying truth value (`false` for `0`, `true` for `1`). -/
  toBool : Bool
  deriving DecidableEq

/-- `BooleanSemiring` is equivalent to `Bool`. -/
def booleanSemiringEquivBool : BooleanSemiring ≃ Bool where
  toFun b := b.toBool
  invFun b := ⟨b⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeBooleanSemiring : Fintype BooleanSemiring :=
  Fintype.ofEquiv Bool booleanSemiringEquivBool.symm

instance instCommSemiringBooleanSemiring : CommSemiring BooleanSemiring where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.toBool || b.toBool⟩
  mul a b := ⟨a.toBool && b.toBool⟩
  add_assoc a b c := by
    cases a with | mk x => cases b with | mk y => cases c with | mk z =>
    cases x <;> cases y <;> cases z <;> rfl
  zero_add a := by cases a with | mk x => cases x <;> rfl
  add_zero a := by cases a with | mk x => cases x <;> rfl
  add_comm a b := by
    cases a with | mk x => cases b with | mk y => cases x <;> cases y <;> rfl
  nsmul n a := if n = 0 then ⟨false⟩ else a
  nsmul_zero a := rfl
  nsmul_succ n a := by
    cases n with
    | zero => cases a with | mk x => cases x <;> rfl
    | succ k => cases a with | mk x => cases x <;> rfl
  left_distrib a b c := by
    cases a with | mk x => cases b with | mk y => cases c with | mk z =>
    cases x <;> cases y <;> cases z <;> rfl
  right_distrib a b c := by
    cases a with | mk x => cases b with | mk y => cases c with | mk z =>
    cases x <;> cases y <;> cases z <;> rfl
  zero_mul a := by cases a with | mk x => cases x <;> rfl
  mul_zero a := by cases a with | mk x => cases x <;> rfl
  mul_assoc a b c := by
    cases a with | mk x => cases b with | mk y => cases c with | mk z =>
    cases x <;> cases y <;> cases z <;> rfl
  one_mul a := by cases a with | mk x => cases x <;> rfl
  mul_one a := by cases a with | mk x => cases x <;> rfl
  mul_comm a b := by
    cases a with | mk x => cases b with | mk y => cases x <;> cases y <;> rfl

instance instLinearOrderBooleanSemiring : LinearOrder BooleanSemiring :=
  LinearOrder.lift' BooleanSemiring.toBool fun _ _ h ↦ BooleanSemiring.ext h

instance instBoundedOrderBooleanSemiring : BoundedOrder BooleanSemiring where
  bot := 0
  top := 1
  bot_le a := by cases a with | mk x => cases x <;> decide
  le_top a := by cases a with | mk x => cases x <;> decide

instance instIdemCommSemiringBooleanSemiring : IdemCommSemiring BooleanSemiring where
  sup := (· + ·)
  le_sup_left a b := by
    cases a with | mk x => cases b with | mk y => cases x <;> cases y <;> decide
  le_sup_right a b := by
    cases a with | mk x => cases b with | mk y => cases x <;> cases y <;> decide
  sup_le a b c hab hbc := by
    cases a with | mk x => cases b with | mk y => cases c with | mk z =>
    cases x <;> cases y <;> cases z <;>
      first | decide | exact absurd hab (by decide) | exact absurd hbc (by decide)
  add_eq_sup _ _ := rfl

instance instNontrivialBooleanSemiring : Nontrivial BooleanSemiring :=
  ⟨⟨0, 1, by decide⟩⟩

/-- In `𝔹`, `0` has `toBool = false`. -/
@[simp]
theorem BooleanSemiring.zero_toBool : (0 : BooleanSemiring).toBool = false := by
  rfl

/-- In `𝔹`, `1` has `toBool = true`. -/
@[simp]
theorem BooleanSemiring.one_toBool : (1 : BooleanSemiring).toBool = true := by
  rfl

/-- Every element of `𝔹` is either `0` or `1`. -/
theorem BooleanSemiring.eq_zero_or_eq_one (b : BooleanSemiring) : b = 0 ∨ b = 1 := by
  cases b with
  | mk v =>
    cases v
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Addition in `𝔹` is idempotent: `1 + 1 = 1`. -/
@[simp]
theorem BooleanSemiring.one_add_one : (1 : BooleanSemiring) + 1 = 1 := by
  rfl

/-- `a + b = 0` in `𝔹` iff both `a = 0` and `b = 0`. -/
theorem BooleanSemiring.add_eq_zero_iff {a b : BooleanSemiring} :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rcases eq_zero_or_eq_one a with rfl | rfl <;>
  rcases eq_zero_or_eq_one b with rfl | rfl <;> decide

/-- `a + b = 1` in `𝔹` iff `a = 1` or `b = 1`. -/
theorem BooleanSemiring.add_eq_one_iff {a b : BooleanSemiring} :
    a + b = 1 ↔ a = 1 ∨ b = 1 := by
  rcases eq_zero_or_eq_one a with rfl | rfl <;>
  rcases eq_zero_or_eq_one b with rfl | rfl <;> decide

/-- `a ≠ 0` iff `a = 1` in `𝔹`. -/
theorem BooleanSemiring.ne_zero_iff_eq_one {a : BooleanSemiring} : a ≠ 0 ↔ a = 1 := by
  rcases eq_zero_or_eq_one a with rfl | rfl <;> decide

/-- `a ≤ b` in `𝔹` iff `a = 1 → b = 1`. -/
theorem BooleanSemiring.le_iff_eq_one {a b : BooleanSemiring} :
    a ≤ b ↔ (a = 1 → b = 1) := by
  rcases eq_zero_or_eq_one a with rfl | rfl <;>
  rcases eq_zero_or_eq_one b with rfl | rfl <;> decide

/-! ### Boolean Semimodules, Join-Semilattices, and Dual Semimodules -/

/-- Every element of a Boolean semimodule is additively idempotent (`m + m = m`, `main.tex:971`). -/
theorem booleanSemimodule_add_self {M : Type v} [AddCommMonoid M] [Module BooleanSemiring M]
    (m : M) : m + m = m := by
  calc
    m + m = (1 : BooleanSemiring) • m + (1 : BooleanSemiring) • m := by simp
    _ = ((1 : BooleanSemiring) + 1) • m := (add_smul 1 1 m).symm
    _ = (1 : BooleanSemiring) • m := by rw [BooleanSemiring.one_add_one]
    _ = m := one_smul _ m

/-- Wrapper viewing a Boolean semimodule `M` as a join-semilattice with bottom (`m ≤ n ↔ m + n = n`,
`m ⊔ n = m + n`, `⊥ = 0`). -/
@[ext]
structure AsJoinSemilattice (M : Type v) where
  /-- The underlying element of the Boolean semimodule. -/
  of : M

/-- A Boolean semimodule carries a join-semilattice structure with bottom (`main.tex:971`). -/
instance instSemilatticeSupAsJoinSemilattice {M : Type v} [AddCommMonoid M]
    [Module BooleanSemiring M] : SemilatticeSup (AsJoinSemilattice M) where
  le x y := x.of + y.of = y.of
  le_refl x := booleanSemimodule_add_self x.of
  le_trans x y z hxy hyz := by
    calc
      x.of + z.of = x.of + (y.of + z.of) := by rw [hyz]
      _ = (x.of + y.of) + z.of := (add_assoc _ _ _).symm
      _ = y.of + z.of := by rw [hxy]
      _ = z.of := hyz
  le_antisymm x y hxy hyx := by
    ext1
    calc
      x.of = y.of + x.of := hyx.symm
      _ = x.of + y.of := add_comm _ _
      _ = y.of := hxy
  sup x y := ⟨x.of + y.of⟩
  le_sup_left x y := by
    change x.of + (x.of + y.of) = x.of + y.of
    rw [← add_assoc, booleanSemimodule_add_self]
  le_sup_right x y := by
    change y.of + (x.of + y.of) = x.of + y.of
    rw [add_comm x.of y.of, ← add_assoc, booleanSemimodule_add_self]
  sup_le x y z hxz hyz := by
    change (x.of + y.of) + z.of = z.of
    rw [add_assoc, hyz, hxz]

/-- The zero element of a Boolean semimodule is the least element of its join-semilattice. -/
instance instOrderBotAsJoinSemilattice {M : Type v} [AddCommMonoid M]
    [Module BooleanSemiring M] : OrderBot (AsJoinSemilattice M) where
  bot := ⟨0⟩
  bot_le x := zero_add x.of

/-- Order characterization on `AsJoinSemilattice M`. -/
@[simp]
theorem AsJoinSemilattice.le_iff {M : Type v} [AddCommMonoid M] [Module BooleanSemiring M]
    {x y : AsJoinSemilattice M} : x ≤ y ↔ x.of + y.of = y.of := by
  rfl

/-- Wrapper viewing a join-semilattice with bottom `Λ` as a Boolean semimodule (`main.tex:971`). -/
@[ext]
structure OfJoinSemilattice (Λ : Type v) where
  /-- The underlying element of the join-semilattice. -/
  of : Λ

/-- Any join-semilattice with bottom carries an additive commutative monoid structure via `⊔` and
`⊥`. -/
instance instAddCommMonoidOfJoinSemilattice {Λ : Type v} [SemilatticeSup Λ] [OrderBot Λ] :
    AddCommMonoid (OfJoinSemilattice Λ) where
  zero := ⟨⊥⟩
  add x y := ⟨x.of ⊔ y.of⟩
  add_assoc x y z := by ext1; exact sup_assoc x.of y.of z.of
  zero_add x := by ext1; exact bot_sup_eq x.of
  add_zero x := by ext1; exact sup_bot_eq x.of
  add_comm x y := by ext1; exact sup_comm x.of y.of
  nsmul n x := if n = 0 then ⟨⊥⟩ else x
  nsmul_zero _ := rfl
  nsmul_succ n x := by
    cases n with
    | zero => ext1; exact (bot_sup_eq x.of).symm
    | succ k => ext1; exact (sup_idem x.of).symm

/-- Any join-semilattice with bottom carries a Boolean semimodule structure (`main.tex:971`). -/
instance instModuleBooleanSemiringOfJoinSemilattice {Λ : Type v} [SemilatticeSup Λ] [OrderBot Λ] :
    Module BooleanSemiring (OfJoinSemilattice Λ) where
  smul b x := if b.toBool then x else 0
  one_smul _ := rfl
  mul_smul a b x := by
    rcases BooleanSemiring.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl <;> rfl
  smul_zero b := by
    rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl <;> rfl
  smul_add b x y := by
    rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl
    · exact (add_zero (0 : OfJoinSemilattice Λ)).symm
    · rfl
  add_smul a b x := by
    rcases BooleanSemiring.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl
    · exact (add_zero (0 : OfJoinSemilattice Λ)).symm
    · exact (zero_add x).symm
    · exact (add_zero x).symm
    · ext1; exact (sup_idem x.of).symm
  zero_smul _ := rfl

private theorem finset_sum_add_mem {M : Type v} [AddCommMonoid M] [Module BooleanSemiring M]
    {s : Finset M} {m : M} (hm : m ∈ s) :
    m + ∑ x ∈ s, x = ∑ x ∈ s, x := by
  classical
  rw [← Finset.add_sum_erase s (fun x ↦ x) hm, ← add_assoc, booleanSemimodule_add_self]

private theorem finset_sum_le {M : Type v} [AddCommMonoid M]
    {s : Finset M} {a : M} (h : ∀ x ∈ s, x + a = a) :
    (∑ x ∈ s, x) + a = a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, add_assoc, ih (fun y hy ↦ h y (Finset.mem_insert_of_mem hy)),
      h x (Finset.mem_insert_self x t)]

/-- **Dual semimodule isomorphism** (`main.tex:978`): for any finite Boolean semimodule `M`,
viewed as a join-semilattice, its dual `M* = Hom_𝔹(M, 𝔹)` is order-isomorphic to the dual
semilattice `Mᵒᵈ`. -/
noncomputable def finiteBooleanSemimoduleDualIso (M : Type v) [AddCommMonoid M]
    [Module BooleanSemiring M] [Finite M] :
    AsJoinSemilattice (Module.Dual BooleanSemiring M) ≃o (AsJoinSemilattice M)ᵒᵈ := by
  classical
  have : Fintype M := Fintype.ofFinite M
  let ofElem : M → Module.Dual BooleanSemiring M := fun a ↦
    { toFun := fun m ↦ if m + a = a then 0 else 1
      map_add' := fun m₁ m₂ ↦ by
        by_cases h1 : m₁ + a = a <;> by_cases h2 : m₂ + a = a
        · have h12 : (m₁ + m₂) + a = a := by rw [add_assoc, h2, h1]
          simp [h1, h2, h12]
        · have h12 : ¬ (m₁ + m₂) + a = a := by
            intro h
            apply h2
            calc
              m₂ + a = m₂ + ((m₁ + m₂) + a) := by rw [h]
              _ = (m₁ + (m₂ + m₂)) + a := by ac_rfl
              _ = (m₁ + m₂) + a := by rw [booleanSemimodule_add_self]
              _ = a := h
          simp [h1, h2, h12]
        · have h12 : ¬ (m₁ + m₂) + a = a := by
            intro h
            apply h1
            calc
              m₁ + a = m₁ + ((m₁ + m₂) + a) := by rw [h]
              _ = ((m₁ + m₁) + m₂) + a := by ac_rfl
              _ = (m₁ + m₂) + a := by rw [booleanSemimodule_add_self]
              _ = a := h
          simp [h1, h2, h12]
        · have h12 : ¬ (m₁ + m₂) + a = a := by
            intro h
            apply h1
            calc
              m₁ + a = m₁ + ((m₁ + m₂) + a) := by rw [h]
              _ = ((m₁ + m₁) + m₂) + a := by ac_rfl
              _ = (m₁ + m₂) + a := by rw [booleanSemimodule_add_self]
              _ = a := h
          simp [h1, h2, h12]
      map_smul' := fun b m ↦ by
        rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl
        · simp
        · simp }
  let toElem : Module.Dual BooleanSemiring M → M := fun f ↦
    ∑ m ∈ Finset.univ.filter (fun x : M ↦ f x = 0), m
  have hmap_toElem : ∀ (f : Module.Dual BooleanSemiring M), f (toElem f) = 0 := by
    intro f
    dsimp only [toElem]
    rw [map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    exact (Finset.mem_filter.mp hm).2
  have hle_toElem_iff : ∀ (f : Module.Dual BooleanSemiring M) (m : M),
      m + toElem f = toElem f ↔ f m = 0 := by
    intro f m
    constructor
    · intro h
      have hf := congrArg f h
      rw [map_add, hmap_toElem, add_zero] at hf
      exact hf
    · intro hm
      exact finset_sum_add_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
  refine
    { toFun := fun f ↦ OrderDual.toDual ⟨toElem f.of⟩
      invFun := fun a ↦ ⟨ofElem (OrderDual.ofDual a).of⟩
      left_inv := fun f ↦ by
        apply AsJoinSemilattice.ext
        apply LinearMap.ext
        intro m
        change (if m + toElem f.of = toElem f.of then (0 : BooleanSemiring) else 1) = f.of m
        rw [hle_toElem_iff]
        rcases BooleanSemiring.eq_zero_or_eq_one (f.of m) with h | h <;> simp [h]
      right_inv := fun a ↦ by
        rcases a with ⟨a'⟩
        apply OrderDual.ext
        apply AsJoinSemilattice.ext
        change toElem (ofElem a') = a'
        have hle1 : toElem (ofElem a') + a' = a' := by
          apply finset_sum_le
          intro x hx
          have hfx := (Finset.mem_filter.mp hx).2
          dsimp only [ofElem, LinearMap.coe_mk, AddHom.coe_mk] at hfx
          by_contra hne
          rw [ite_eq_right hne] at hfx
          exact one_ne_zero hfx
        have hle2 : a' + toElem (ofElem a') = toElem (ofElem a') := by
          apply finset_sum_add_mem
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ a', ?_⟩
          dsimp only [ofElem, LinearMap.coe_mk, AddHom.coe_mk]
          rw [booleanSemimodule_add_self, ite_eq_left rfl]
        calc
          toElem (ofElem a') = a' + toElem (ofElem a') := hle2.symm
          _ = toElem (ofElem a') + a' := add_comm _ _
          _ = a' := hle1
      map_rel_iff' := fun {f g} ↦ by
        change OrderDual.toDual (⟨toElem f.of⟩ : AsJoinSemilattice M) ≤
            OrderDual.toDual ⟨toElem g.of⟩ ↔ f ≤ g
        rw [OrderDual.toDual_le_toDual, AsJoinSemilattice.le_iff, AsJoinSemilattice.le_iff]
        change toElem g.of + toElem f.of = toElem f.of ↔ f.of + g.of = g.of
        constructor
        · intro h
          ext m
          change (f.of m + g.of m).toBool = (g.of m).toBool
          apply congrArg BooleanSemiring.toBool
          rcases BooleanSemiring.eq_zero_or_eq_one (g.of m) with hg | hg
          · have hm_g : m + toElem g.of = toElem g.of := (hle_toElem_iff g.of m).mpr hg
            have hm_f : m + toElem f.of = toElem f.of := by
              calc
                m + toElem f.of = m + (toElem g.of + toElem f.of) := by rw [h]
                _ = (m + toElem g.of) + toElem f.of := (add_assoc _ _ _).symm
                _ = toElem g.of + toElem f.of := by rw [hm_g]
                _ = toElem f.of := h
            have hf : f.of m = 0 := (hle_toElem_iff f.of m).mp hm_f
            simp [hf, hg]
          · rcases BooleanSemiring.eq_zero_or_eq_one (f.of m) with hf | hf <;> simp [hf, hg]
        · intro h
          apply finset_sum_le
          intro x hx
          have hgx : g.of x = 0 := (Finset.mem_filter.mp hx).2
          have hfg := congrArg (fun φ : Module.Dual BooleanSemiring M ↦ φ x) h
          change f.of x + g.of x = g.of x at hfg
          rw [hgx, add_zero] at hfg
          exact (hle_toElem_iff f.of x).mpr hfg }

/-! ### The Im–Khovanov Pairing on `Language α` -/

/-- `Language α` (with `+ = ⊔`, `0 = ⊥`) is a Boolean semimodule (`main.tex:980`). -/
instance instModuleBooleanSemiringLanguage : Module BooleanSemiring (Language α) where
  smul b A := if b.toBool then A else 0
  one_smul _ := rfl
  mul_smul a b A := by
    rcases BooleanSemiring.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl <;> rfl
  smul_zero b := by
    rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl <;> rfl
  smul_add b A B := by
    rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl
    · exact (add_zero (0 : Language α)).symm
    · rfl
  add_smul a b A := by
    rcases BooleanSemiring.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl
    · exact (add_zero (0 : Language α)).symm
    · exact (zero_add A).symm
    · exact (add_zero A).symm
    · exact (Language.add_self A).symm
  zero_smul _ := rfl

/-- The `𝔹`-bilinear Im–Khovanov pairing `⟨A, B⟩_L` (`main.tex:981-989`), taking value `1` iff
there exist `w ∈ A` and `v ∈ B` with `wv ∈ L`. -/
noncomputable def imKhovanovPairing (L : Language α) :
    Language α →ₗ[BooleanSemiring] Language α →ₗ[BooleanSemiring] BooleanSemiring := by
  classical
  refine
    { toFun := fun A ↦
        { toFun := fun B ↦ if ∃ w ∈ A, ∃ v ∈ B, w ++ v ∈ L then 1 else 0
          map_add' := fun B₁ B₂ ↦ by
            by_cases h1 : ∃ w ∈ A, ∃ v ∈ B₁, w ++ v ∈ L <;>
            by_cases h2 : ∃ w ∈ A, ∃ v ∈ B₂, w ++ v ∈ L
            · have h12 : ∃ w ∈ A, ∃ v ∈ B₁ + B₂, w ++ v ∈ L := by
                rcases h1 with ⟨w, hw, v, hv, hwv⟩
                exact ⟨w, hw, v, (Language.mem_add B₁ B₂ v).mpr (Or.inl hv), hwv⟩
              simp [h1, h2, h12]
            · have h12 : ∃ w ∈ A, ∃ v ∈ B₁ + B₂, w ++ v ∈ L := by
                rcases h1 with ⟨w, hw, v, hv, hwv⟩
                exact ⟨w, hw, v, (Language.mem_add B₁ B₂ v).mpr (Or.inl hv), hwv⟩
              simp [h1, h2, h12]
            · have h12 : ∃ w ∈ A, ∃ v ∈ B₁ + B₂, w ++ v ∈ L := by
                rcases h2 with ⟨w, hw, v, hv, hwv⟩
                exact ⟨w, hw, v, (Language.mem_add B₁ B₂ v).mpr (Or.inr hv), hwv⟩
              simp [h1, h2, h12]
            · have h12 : ¬ ∃ w ∈ A, ∃ v ∈ B₁ + B₂, w ++ v ∈ L := by
                rintro ⟨w, hw, v, hv, hwv⟩
                rcases (Language.mem_add B₁ B₂ v).mp hv with hv1 | hv2
                · exact h1 ⟨w, hw, v, hv1, hwv⟩
                · exact h2 ⟨w, hw, v, hv2, hwv⟩
              simp [h1, h2, h12]
          map_smul' := fun b B ↦ by
            rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl
            · simp
            · simp }
      map_add' := fun A₁ A₂ ↦ by
        apply LinearMap.ext
        intro B
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        by_cases h1 : ∃ w ∈ A₁, ∃ v ∈ B, w ++ v ∈ L <;>
        by_cases h2 : ∃ w ∈ A₂, ∃ v ∈ B, w ++ v ∈ L
        · have h12 : ∃ w ∈ A₁ + A₂, ∃ v ∈ B, w ++ v ∈ L := by
            rcases h1 with ⟨w, hw, v, hv, hwv⟩
            exact ⟨w, (Language.mem_add A₁ A₂ w).mpr (Or.inl hw), v, hv, hwv⟩
          simp [h1, h2, h12]
        · have h12 : ∃ w ∈ A₁ + A₂, ∃ v ∈ B, w ++ v ∈ L := by
            rcases h1 with ⟨w, hw, v, hv, hwv⟩
            exact ⟨w, (Language.mem_add A₁ A₂ w).mpr (Or.inl hw), v, hv, hwv⟩
          simp [h1, h2, h12]
        · have h12 : ∃ w ∈ A₁ + A₂, ∃ v ∈ B, w ++ v ∈ L := by
            rcases h2 with ⟨w, hw, v, hv, hwv⟩
            exact ⟨w, (Language.mem_add A₁ A₂ w).mpr (Or.inr hw), v, hv, hwv⟩
          simp [h1, h2, h12]
        · have h12 : ¬ ∃ w ∈ A₁ + A₂, ∃ v ∈ B, w ++ v ∈ L := by
            rintro ⟨w, hw, v, hv, hwv⟩
            rcases (Language.mem_add A₁ A₂ w).mp hw with hw1 | hw2
            · exact h1 ⟨w, hw1, v, hv, hwv⟩
            · exact h2 ⟨w, hw2, v, hv, hwv⟩
          simp [h1, h2, h12]
      map_smul' := fun b A ↦ by
        apply LinearMap.ext
        intro B
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        rcases BooleanSemiring.eq_zero_or_eq_one b with rfl | rfl
        · simp
        · simp }

/-- Characterization of when `⟨A, B⟩_L = 1`. -/
theorem imKhovanovPairing_eq_one_iff (L A B : Language α) :
    imKhovanovPairing L A B = 1 ↔ ∃ w ∈ A, ∃ v ∈ B, w ++ v ∈ L := by
  classical
  change (if ∃ w ∈ A, ∃ v ∈ B, w ++ v ∈ L then (1 : BooleanSemiring) else 0) = 1 ↔ _
  by_cases h : ∃ w ∈ A, ∃ v ∈ B, w ++ v ∈ L
  · simp [h]
  · simp [h]

/-- Characterization of when `⟨A, B⟩_L = 0`. -/
theorem imKhovanovPairing_eq_zero_iff (L A B : Language α) :
    imKhovanovPairing L A B = 0 ↔ ∀ w ∈ A, ∀ v ∈ B, w ++ v ∉ L := by
  rw [← not_iff_not, ← ne_eq, BooleanSemiring.ne_zero_iff_eq_one, imKhovanovPairing_eq_one_iff]
  push Not
  rfl

/-- **Equation (`eq:pairing1`)** (`main.tex:1002`):
`⟨B_i, A_j⟩_L = 1 ↔ B_i ⊆ R_j ↔ A_j ⊆ L_i`. -/
theorem imKhovanovPairing_atom_eq_one_iff_left (L : Language α)
    (K : LeftQuotient L) (R : RightQuotient L) :
    imKhovanovPairing L (rightAtomOf L K) (leftAtomOf L R) = 1 ↔ leftAtomOf L R ≤ K.val := by
  rw [imKhovanovPairing_eq_one_iff, leftAtomOf_le_leftQuotient_iff_exists]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [mem_rightAtomOf] at hu
    refine ⟨v, hv, ?_⟩
    rw [← hu, Language.mem_leftQuotient]
    exact huv
  · rintro ⟨v, hv, hvK⟩
    rcases language_ne_bot_iff.mp (rightAtomOf_ne_bot L K) with ⟨u, hu⟩
    refine ⟨u, hu, v, hv, ?_⟩
    rw [mem_rightAtomOf] at hu
    rw [← hu, Language.mem_leftQuotient] at hvK
    exact hvK

/-- **Equation (`eq:pairing1`, right-sided form)** (`main.tex:1002`):
`⟨B_i, A_j⟩_L = 1 ↔ B_i ⊆ R_j`. -/
theorem imKhovanovPairing_atom_eq_one_iff_right (L : Language α)
    (K : LeftQuotient L) (R : RightQuotient L) :
    imKhovanovPairing L (rightAtomOf L K) (leftAtomOf L R) = 1 ↔ rightAtomOf L K ≤ R.val :=
  (imKhovanovPairing_atom_eq_one_iff_left L K R).trans (leftAtomOf_le_leftQuotient_iff R K)

/-- Pairing a right atom `B_i` with any language `X` vanishes iff `X ∩ L_i = ∅`
(`main.tex:1004-1005`). -/
theorem imKhovanovPairing_rightAtom_eq_zero_iff (L : Language α)
    (K : LeftQuotient L) (X : Language α) :
    imKhovanovPairing L (rightAtomOf L K) X = 0 ↔ Disjoint X K.val := by
  rw [imKhovanovPairing_eq_zero_iff, language_disjoint_iff]
  constructor
  · intro h v hvX hvK
    rcases language_ne_bot_iff.mp (rightAtomOf_ne_bot L K) with ⟨u, hu⟩
    have hu' : L.leftQuotient u = K.val := mem_rightAtomOf.mp hu
    rw [← hu', Language.mem_leftQuotient] at hvK
    exact h u hu v hvX hvK
  · intro h u hu v hvX huv
    have hu' : L.leftQuotient u = K.val := mem_rightAtomOf.mp hu
    have hvK : v ∈ K.val := by
      rw [← hu', Language.mem_leftQuotient]
      exact huv
    exact h v hvX hvK

/-- Pairing any language `Z` with a left atom `A_j` vanishes iff `Z ∩ R_j = ∅`
(`main.tex:1005-1006`). -/
theorem imKhovanovPairing_leftAtom_eq_zero_iff (L : Language α)
    (Z : Language α) (R : RightQuotient L) :
    imKhovanovPairing L Z (leftAtomOf L R) = 0 ↔ Disjoint Z R.val := by
  rw [imKhovanovPairing_eq_zero_iff, language_disjoint_iff]
  constructor
  · intro h u huZ huR
    rcases language_ne_bot_iff.mp (leftAtomOf_ne_bot L R) with ⟨v, hv⟩
    have hv' : rightQuotient L v = R.val := mem_leftAtomOf.mp hv
    rw [← hv', mem_rightQuotient] at huR
    exact h u huZ v hv huR
  · intro h u huZ v hv huv
    have hv' : rightQuotient L v = R.val := mem_leftAtomOf.mp hv
    have huR : u ∈ R.val := by
      rw [← hv', mem_rightQuotient]
      exact huv
    exact h u huZ huR

/-- The orthogonal complement `Y^⊥ = {w ∈ Σ* | ⟨Y, {w}⟩_L = 0}` (`main.tex:1014`). -/
def orthCompl (L : Language α) (Y : Language α) : Language α :=
  { w | imKhovanovPairing L Y {w} = 0 }

/-- Membership characterization for `orthCompl`. -/
@[simp]
theorem mem_orthCompl (L : Language α) (Y : Language α) (w : List α) :
    w ∈ orthCompl L Y ↔ imKhovanovPairing L Y {w} = 0 := by
  rfl

/-- The orthogonal complement of the right atom `B_k` is the complement `L_kᶜ` of the left quotient
`L_k`. -/
theorem orthCompl_rightAtomOf (L : Language α) (K : LeftQuotient L) :
    orthCompl L (rightAtomOf L K) = K.valᶜ := by
  ext w
  rw [mem_orthCompl, imKhovanovPairing_rightAtom_eq_zero_iff, language_disjoint_iff,
    mem_compl_language]
  constructor
  · intro h hwK
    exact h w (Set.mem_singleton w) hwK
  · intro hwK x hx hxK
    have hx' : x = w := Set.mem_singleton_iff.mp hx
    subst hx'
    exact hwK hxK

/-! ### Proposition 11 (`main.tex:1015-1022`) -/

/-- **Proposition 11 (1)** (`main.tex:1017-1018`):
for `X ∈ Latt(L, ∪, L)`, `Ψ(X) = ⋃_{k : ⟨B_k, Xᶜ⟩_L = 1} B_k`. -/
theorem psi_eq_biSup_imKhovanov (L : Language α) (X : LeftUnionLattice L) :
    (psi L X).carrier =
      ⨆ (K : LeftQuotient L) (_ : imKhovanovPairing L (rightAtomOf L K) X.carrierᶜ = 1),
        rightAtomOf L K := by
  rw [psi_carrier_eq_biSup_rightAtom]
  have hiff : ∀ K : LeftQuotient L,
      ¬ K.val ≤ X.carrier ↔ imKhovanovPairing L (rightAtomOf L K) X.carrierᶜ = 1 := by
    intro K
    rw [← BooleanSemiring.ne_zero_iff_eq_one, ne_eq, imKhovanovPairing_rightAtom_eq_zero_iff,
      language_disjoint_iff]
    constructor
    · intro hKnX hdisj
      apply hKnX
      rw [language_le_iff]
      intro w hwK
      by_contra hwX
      exact hdisj w hwX hwK
    · intro hndisj hKX
      apply hndisj
      intro w hwX hwK
      exact hwX (language_le_iff.mp hKX w hwK)
  ext u
  simp only [mem_iSup_prop_language, hiff]

/-- **Proposition 11 (2)** (`main.tex:1019-1020`):
for `Z ∈ Latt(L, ∩, L)`, `Φ(Z) = ⋃_{k : Z ∩ B_k^⊥ = ∅} B_k`. -/
theorem phi_eq_biSup_orthCompl (L : Language α) (Z : LeftInterLattice L) :
    (phi L Z).carrier =
      ⨆ (K : LeftQuotient L) (_ : Disjoint Z.carrier (orthCompl L (rightAtomOf L K))),
        rightAtomOf L K := by
  rw [phi_carrier_eq_biSup_rightAtom]
  have hiff : ∀ K : LeftQuotient L,
      Z.carrier ≤ K.val ↔ Disjoint Z.carrier (orthCompl L (rightAtomOf L K)) := by
    intro K
    rw [orthCompl_rightAtomOf, language_disjoint_iff, language_le_iff]
    constructor
    · intro h w hwZ hwK
      exact hwK (h w hwZ)
    · intro h w hwZ
      by_contra hwK
      exact h w hwZ hwK
  ext u
  simp only [mem_iSup_prop_language, hiff]

/-! ### Quotient–Atom Matrix and Proposition 12 (`main.tex:768-793`, `1048-1050`) -/

/-- The quotient–atom matrix of `L` (`main.tex:768-774`) over the Boolean semiring `𝔹`:
the `(K, R)`-entry is `1` iff `A_R ⊆ L_K` (equivalently `K` appears uncomplemented in the left
atomic intersection defining `A_R`). -/
noncomputable def quotientAtomMatrix (L : Language α) :
    Matrix (LeftQuotient L) (RightQuotient L) BooleanSemiring := by
  classical
  exact Matrix.of fun K R ↦ if leftAtomOf L R ≤ K.val then 1 else 0

/-- The right-sided quotient–atom matrix of `L` (`main.tex:793`): the `(R, K)`-entry is `1` iff
`B_K ⊆ R`. -/
noncomputable def rightQuotientAtomMatrix (L : Language α) :
    Matrix (RightQuotient L) (LeftQuotient L) BooleanSemiring := by
  classical
  exact Matrix.of fun R K ↦ if rightAtomOf L K ≤ R.val then 1 else 0

/-- **Proposition 12** (`main.tex:1048-1050`):
the `(i, j)`-entry of the quotient–atom matrix is `⟨B_i, A_j⟩_L`. -/
theorem quotientAtomMatrix_apply_eq_imKhovanov (L : Language α)
    (K : LeftQuotient L) (R : RightQuotient L) :
    quotientAtomMatrix L K R = imKhovanovPairing L (rightAtomOf L K) (leftAtomOf L R) := by
  classical
  change (if leftAtomOf L R ≤ K.val then (1 : BooleanSemiring) else 0) = _
  by_cases h : leftAtomOf L R ≤ K.val
  · rw [ite_eq_left h]
    exact ((imKhovanovPairing_atom_eq_one_iff_left L K R).mpr h).symm
  · rw [ite_eq_right h]
    rcases BooleanSemiring.eq_zero_or_eq_one
        (imKhovanovPairing L (rightAtomOf L K) (leftAtomOf L R)) with h0 | h1
    · exact h0.symm
    · exact absurd ((imKhovanovPairing_atom_eq_one_iff_left L K R).mp h1) h

/-- The right quotient–atom matrix is the transpose of the quotient–atom matrix (`main.tex:793`). -/
theorem rightQuotientAtomMatrix_eq_transpose (L : Language α) :
    rightQuotientAtomMatrix L = (quotientAtomMatrix L).transpose := by
  classical
  apply Matrix.ext
  intro R K
  change (if rightAtomOf L K ≤ R.val then (1 : BooleanSemiring) else 0) =
    (if leftAtomOf L R ≤ K.val then 1 else 0)
  simp only [leftAtomOf_le_leftQuotient_iff]

end Papers.arxiv_2306_02491

end
