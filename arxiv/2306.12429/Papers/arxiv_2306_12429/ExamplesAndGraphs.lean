module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "On semi-Peano algebras",
   arXiv:2306.12429 (v1), https://arxiv.org/abs/2306.12429. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2306_12429.Decomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples, Unarisations, Graph Properties of Cyclic Presentations, and Counterexamples

This module formalizes the concrete algebraic examples, component unarisations, graph-theoretic
and quotient properties of cyclic unary semi-Peano presentations, and boundary counterexamples for
Carles Cardó's *"On semi-Peano algebras"* (`arXiv:2306.12429v1`), proved in Lean with standard
Lean axioms.

## Main declarations

- `freeIdemMagmaLift`, `freeIdemMagma_universal`, `freeIdemMagma_coprod_universal`: universal
  mapping and coproduct properties realizing `FreeIdemMagma` (`⟨a, b | a ≈ a + a⟩`) as `I * F`.
- `diamond`, `diamondLeft`, `diamondRight`, `instIsJonssonTarskiDiamond`, `diamondUnary2Equiv`,
  `diamondUnary1Equiv`, `diamondUnary2_one_fixed`, `diamondUnary2_two_fixed`,
  `diamondUnary1_one_fixed`: Cantor-type bijection on `ℕ+`, Jónsson–Tarski maps, `U₂(G)`, `U₁(G)`.
- `peanoCycleSet`, `closure_singleton_peanoQuotient_eq_top_iff`,
  `exists_ne_one_smul_eq_self_iff_mem_peanoCycleSet`,
  `isPeano_proper_substructure_of_isCyclicUnary`, `peanoQuotientPowHom`, `hexagonToTriangleHom`,
  `eq_bot_of_isClosed_isBalanced_of_isPrimitiveWord`, `eq_bot_of_isClosed_isBalanced_pentagon`:
  unique cycle and generators of `PeanoQuotient F ω`, freeness of proper subalgebras, maps
  `P/ω^p → P/ω^q` (`P/(fgh)^2 → P/fgh`), and primitive semi-Peano quotients (`P/fg^2f^2`).
- `subsingleton_isSemiPeano_of_isEmpty_functions`, `infinite_monounary_isSemiPeano`,
  `top_not_isBalancedCongruence_of_nontrivial`, `not_isTrans_orbitRel_termBool`,
  `not_isTrans_orbitRel_fin3`, `isCoprodIrreducible_intSucc`: boundary counterexamples and
  repaired characterizations documented in `README.md#formalization-notes`.

## Source correspondence & errata

- Specification file: `SEMIPEANO.tex` (`arXiv:2306.12429v1`),
  Section 1 and Section 3, plus boundary notes in `README.md#formalization-notes`.
-/

public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2306_12429

universe u v w w'

private lemma unary_arity_eq_one {F : Type u} {n : ℕ} (f : (unaryLanguage F).Functions n) :
    n = 1 :=
  match n, f with | 0, f => f.elim | 1, _ => rfl | _ + 2, f => f.elim

private lemma isSemiPeano_mkUnaryStructure {F : Type u} {U : Type w} (op : F → U → U)
    (hinj : ∀ {f g : F} {x y : U}, op f x = op g y → f = g ∧ x = y) :
    @IsSemiPeano (unaryLanguage F) U (mkUnaryStructure op) := by
  let _ : (unaryLanguage F).Structure U := mkUnaryStructure op
  refine ⟨fun f g x y h ↦ ?_⟩
  obtain rfl := unary_arity_eq_one f; obtain rfl := unary_arity_eq_one g
  let f' : F := f; let g' : F := g
  have hf_eq : Structure.funMap (L := unaryLanguage F) f x = op f' (x 0) :=
    (funMap_unaryLanguage_eq f' x).trans (unaryOp_mkUnaryStructure op f' (x 0))
  have hg_eq : Structure.funMap (L := unaryLanguage F) g y = op g' (y 0) :=
    (funMap_unaryLanguage_eq g' y).trans (unaryOp_mkUnaryStructure op g' (y 0))
  obtain ⟨hf, hx0⟩ := hinj (hf_eq.symm.trans (h.trans hg_eq))
  exact ⟨congrArg (Sigma.mk 1) hf,
    congrArg (Sigma.mk 1) (funext fun i ↦ by fin_cases i; exact hx0)⟩

/-! ### Universal Coproduct Property of `FreeIdemMagma` (`I * F ≅ ⟨a, b | a ≈ a + a⟩`) -/

section FreeIdemMagmaUniversal

/-- For any idempotent `m_a : M` and any `m_b : M`, `freeIdemCong` lies in the kernel of the term
evaluation map sending `true ↦ m_a` and `false ↦ m_b`. -/
theorem freeIdemCong_le_ker_evalHom {M : Type w} [magmaLanguage.Structure M] (m_a m_b : M)
    (ha : Structure.funMap (L := magmaLanguage) magmaSymbol ![m_a, m_a] = m_a) :
    freeIdemCong ≤ Congruence.ker
      (Term.evalHom fun b : Bool ↦ match b with | true => m_a | false => m_b) := by
  let val : Bool → M := fun b ↦ match b with | true => m_a | false => m_b
  rw [freeIdemCong_def, Congruence.principal_le_iff, Congruence.ker_rel, freeIdemGenPair_def]
  change Term.evalHom (L := magmaLanguage) val (Term.var true) =
    Term.evalHom (L := magmaLanguage) val (Term.func magmaSymbol ![Term.var true, Term.var true])
  rw [Term.evalHom_var, ← Term.funMap_termStructure,
    (Term.evalHom (L := magmaLanguage) val).map_fun]
  have hvec : (Term.evalHom (L := magmaLanguage) val ∘ ![Term.var true, Term.var true]) =
      ![m_a, m_a] := by ext i; fin_cases i <;> exact Term.evalHom_var val true
  rw [hvec]; exact ha.symm

/-- Universal magma homomorphism out of `FreeIdemMagma` (`freeIdemA ↦ m_a`, `freeIdemB ↦ m_b`). -/
def freeIdemMagmaLift {M : Type w} [magmaLanguage.Structure M] (m_a m_b : M)
    (ha : Structure.funMap (L := magmaLanguage) magmaSymbol ![m_a, m_a] = m_a) :
    FreeIdemMagma →[magmaLanguage] M :=
  freeIdemCong.lift (Term.evalHom fun b : Bool ↦ match b with | true => m_a | false => m_b)
    (freeIdemCong_le_ker_evalHom m_a m_b ha)

/-- Definitional unfolding of `freeIdemMagmaLift`. -/
theorem freeIdemMagmaLift_def {M : Type w} [magmaLanguage.Structure M] (m_a m_b : M)
    (ha : Structure.funMap (L := magmaLanguage) magmaSymbol ![m_a, m_a] = m_a) :
    freeIdemMagmaLift m_a m_b ha =
      freeIdemCong.lift (Term.evalHom fun b : Bool ↦ match b with | true => m_a | false => m_b)
        (freeIdemCong_le_ker_evalHom m_a m_b ha) := by rfl

/-- `freeIdemMagmaLift` maps `freeIdemA` to `m_a`. -/
@[simp, grind =]
theorem freeIdemMagmaLift_freeIdemA {M : Type w} [magmaLanguage.Structure M] (m_a m_b : M)
    (ha : Structure.funMap (L := magmaLanguage) magmaSymbol ![m_a, m_a] = m_a) :
    freeIdemMagmaLift m_a m_b ha freeIdemA = m_a := by rfl

/-- `freeIdemMagmaLift` maps `freeIdemB` to `m_b`. -/
@[simp, grind =]
theorem freeIdemMagmaLift_freeIdemB {M : Type w} [magmaLanguage.Structure M] (m_a m_b : M)
    (ha : Structure.funMap (L := magmaLanguage) magmaSymbol ![m_a, m_a] = m_a) :
    freeIdemMagmaLift m_a m_b ha freeIdemB = m_b := by rfl

/-- Homomorphisms out of `FreeIdemMagma` agreeing on `freeIdemA` and `freeIdemB` coincide. -/
theorem freeIdemMagma_hom_ext {M : Type w} [magmaLanguage.Structure M]
    {Φ Ψ : FreeIdemMagma →[magmaLanguage] M}
    (ha : Φ freeIdemA = Ψ freeIdemA) (hb : Φ freeIdemB = Ψ freeIdemB) : Φ = Ψ := by
  have hcomp : Φ.comp freeIdemCong.quotMk = Ψ.comp freeIdemCong.quotMk := Term.hom_ext fun b ↦ by
    cases b
    · change Φ (freeIdemCong.quotMk (Term.var false)) = Ψ (freeIdemCong.quotMk (Term.var false))
      rw [Congruence.coe_quotMk, ← freeIdemB_def, hb]
    · change Φ (freeIdemCong.quotMk (Term.var true)) = Ψ (freeIdemCong.quotMk (Term.var true))
      rw [Congruence.coe_quotMk, ← freeIdemA_def, ha]
  ext q; obtain ⟨t, rfl⟩ := freeIdemCong.quotMk_surjective q; exact DFunLike.congr_fun hcomp t

/-- Universal mapping property of `FreeIdemMagma` (`⟨a, b | a ≈ a + a⟩`). -/
theorem freeIdemMagma_universal {M : Type w} [magmaLanguage.Structure M] (m_a m_b : M)
    (ha : Structure.funMap (L := magmaLanguage) magmaSymbol ![m_a, m_a] = m_a) :
    ∃! Φ : FreeIdemMagma →[magmaLanguage] M, Φ freeIdemA = m_a ∧ Φ freeIdemB = m_b :=
  ⟨freeIdemMagmaLift m_a m_b ha, ⟨by simp, by simp⟩, fun _ ⟨h₁, h₂⟩ ↦
    freeIdemMagma_hom_ext (h₁.trans (by simp)) (h₂.trans (by simp))⟩

/-- Trivial one-element magma structure on `Unit`. -/
@[instance_reducible]
def trivialMagmaStructure : magmaLanguage.Structure Unit := magmaStructure fun _ _ ↦ ()

/-- Definitional unfolding of `trivialMagmaStructure`. -/
theorem trivialMagmaStructure_def :
    trivialMagmaStructure = magmaStructure (fun _ _ : Unit ↦ ()) := by rfl

section TrivialMagmaCoprod
/-- Local `magmaLanguage.Structure Unit` instance for the trivial magma. -/
local instance instStructureTrivialMagma : magmaLanguage.Structure Unit := trivialMagmaStructure

/-- The trivial one-element magma `Unit` is a semi-Peano magma. -/
theorem isSemiPeano_trivialMagma : IsSemiPeano magmaLanguage Unit := by
  have _ : IsJonssonTarski Unit (fun _ _ ↦ ()) id id :=
    ⟨fun ⟨⟩ ↦ rfl, fun ⟨⟩ ⟨⟩ ↦ rfl, fun ⟨⟩ ⟨⟩ ↦ rfl⟩
  exact jonssonTarski_reduct_isSemiPeano (fun _ _ ↦ ()) id id

/-- Canonical coproduct injection from the trivial magma `Unit` into `FreeIdemMagma`. -/
def freeIdemMagmaInl : Unit →[magmaLanguage] FreeIdemMagma where
  toFun _ := freeIdemA
  map_fun' {n} f x := match n, f with
    | 0, f => f.elim
    | 1, f => f.elim
    | 2, f => by
      obtain rfl : f = magmaSymbol := by cases f; rfl
      have hvec : ((fun _ : Unit ↦ freeIdemA) ∘ x) = ![freeIdemA, freeIdemA] := by
        ext i; fin_cases i <;> rfl
      rw [hvec, ← freeIdemMul_def, freeIdemMul_self_left]
    | _ + 3, f => f.elim
  map_rel' r _ := r.elim

/-- Evaluating `freeIdemMagmaInl` yields `freeIdemA`. -/
@[simp, grind =]
theorem freeIdemMagmaInl_apply (u : Unit) : freeIdemMagmaInl u = freeIdemA := by rfl

/-- Canonical coproduct injection from `magmaLanguage.Term Unit` into `FreeIdemMagma`. -/
def freeIdemMagmaInr : magmaLanguage.Term Unit →[magmaLanguage] FreeIdemMagma :=
  Term.evalHom fun _ ↦ freeIdemB

/-- Definitional unfolding of `freeIdemMagmaInr`. -/
theorem freeIdemMagmaInr_def :
    freeIdemMagmaInr = Term.evalHom (fun _ : Unit ↦ freeIdemB) := by rfl

/-- `freeIdemMagmaInr` sends `Term.var ()` to `freeIdemB`. -/
@[simp, grind =]
theorem freeIdemMagmaInr_var : freeIdemMagmaInr (Term.var ()) = freeIdemB := by rfl

/-- Categorical coproduct universal property (`I * F ≅ ⟨a, b | a ≈ a + a⟩`). -/
theorem freeIdemMagma_coprod_universal {M : Type w} [magmaLanguage.Structure M]
    (φI : Unit →[magmaLanguage] M) (φF : magmaLanguage.Term Unit →[magmaLanguage] M) :
    ∃! Φ : FreeIdemMagma →[magmaLanguage] M,
      Φ.comp freeIdemMagmaInl = φI ∧ Φ.comp freeIdemMagmaInr = φF := by
  have ha : Structure.funMap (L := magmaLanguage) magmaSymbol ![φI (), φI ()] = φI () := by
    have hvec : (φI ∘ ![(), ()]) = ![φI (), φI ()] := by ext i; fin_cases i <;> rfl
    rw [← hvec, ← φI.map_fun]
  refine ⟨freeIdemMagmaLift (φI ()) (φF (Term.var ())) ha, ⟨?_, ?_⟩, fun Ψ ⟨hI, hF⟩ ↦
    freeIdemMagma_hom_ext (DFunLike.congr_fun hI ()) (DFunLike.congr_fun hF (Term.var ()))⟩
  · ext ⟨⟩; exact freeIdemMagmaLift_freeIdemA (φI ()) (φF (Term.var ())) ha
  · exact Term.hom_ext fun ⟨⟩ ↦ freeIdemMagmaLift_freeIdemB (φI ()) (φF (Term.var ())) ha
end TrivialMagmaCoprod

end FreeIdemMagmaUniversal

/-! ### Cantor-Type Groupoid `(ℕ+; diamond)` and Its Two Unarisations -/

section DiamondGroupoid

private lemma diamond_poly_nat (r t : ℕ) :
    (r + 1) ^ 2 + (t + 1) ^ 2 + 2 * (r + 1) * (t + 1) - (r + 1) - 3 * (t + 1) + 2 =
      (r + t) * (r + t + 1) + 2 * (r + 1) := by
  have h : (r + 1) ^ 2 + (t + 1) ^ 2 + 2 * (r + 1) * (t + 1) + 2 =
      (r + t) * (r + t + 1) + 2 * (r + 1) + (r + 1) + 3 * (t + 1) := by ring
  omega

private lemma diamond_pos_aux (x y : ℕ+) :
    0 < ((x : ℕ) ^ 2 + (y : ℕ) ^ 2 + 2 * (x : ℕ) * (y : ℕ) - (x : ℕ) - 3 * (y : ℕ) + 2) / 2 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero x)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero y)
  rw [hr, ht, Nat.succ_eq_add_one, Nat.succ_eq_add_one, diamond_poly_nat]; omega

/-- Cantor-type bijection `x ⋄ y = (x^2 + y^2 + 2xy - x - 3y + 2) / 2` on `ℕ+` (`PNat`). -/
def diamond (x y : ℕ+) : ℕ+ :=
  ⟨((x : ℕ) ^ 2 + (y : ℕ) ^ 2 + 2 * (x : ℕ) * (y : ℕ) - (x : ℕ) - 3 * (y : ℕ) + 2) / 2,
    diamond_pos_aux x y⟩

/-- Natural-number value of `diamond x y`. -/
@[simp, grind =]
theorem diamond_coe_nat (x y : ℕ+) :
    (diamond x y : ℕ) =
      ((x : ℕ) ^ 2 + (y : ℕ) ^ 2 + 2 * (x : ℕ) * (y : ℕ) - (x : ℕ) - 3 * (y : ℕ) + 2) / 2 := by
  rfl

/-- Triangular-number representation `(diamond x y : ℕ) = (x + y - 2)(x + y - 1) / 2 + x`. -/
theorem diamond_val_eq (x y : ℕ+) :
    (diamond x y : ℕ) = ((x : ℕ) + (y : ℕ) - 2) * ((x : ℕ) + (y : ℕ) - 1) / 2 + (x : ℕ) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero x)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero y)
  rw [diamond_coe_nat, hr, ht, Nat.succ_eq_add_one, Nat.succ_eq_add_one, diamond_poly_nat,
    (show r + 1 + (t + 1) - 2 = r + t by omega), (show r + 1 + (t + 1) - 1 = r + t + 1 by omega),
    Nat.add_mul_div_left _ _ Nat.zero_lt_two]

private lemma two_mul_diamond_succ (r t : ℕ) {x y : ℕ+} (hr : (x : ℕ) = r + 1)
    (ht : (y : ℕ) = t + 1) : 2 * (diamond x y : ℕ) = (r + t) * (r + t + 1) + 2 * (r + 1) := by
  have hdvd : 2 ∣ (r + t) * (r + t + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + t))
  rw [diamond_val_eq, hr, ht, (show r + 1 + (t + 1) - 2 = r + t by omega),
    (show r + 1 + (t + 1) - 1 = r + t + 1 by omega), mul_add, Nat.mul_div_cancel' hdvd]

/-- Exact integer polynomial identity `2 * (x ⋄ y) = x^2 + y^2 + 2xy - x - 3y + 2`. -/
theorem diamond_coe_int (x y : ℕ+) :
    2 * ((diamond x y : ℕ) : ℤ) =
      ((x : ℕ) : ℤ) ^ 2 + ((y : ℕ) : ℤ) ^ 2 + 2 * ((x : ℕ) : ℤ) * ((y : ℕ) : ℤ) -
        ((x : ℕ) : ℤ) - 3 * ((y : ℕ) : ℤ) + 2 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero x)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero y)
  have hmul := two_mul_diamond_succ r t hr ht
  have hcast : 2 * ((diamond x y : ℕ) : ℤ) = ((2 * (diamond x y : ℕ) : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hcast, hmul, hr, ht]; push_cast; ring

/-- First non-trivial fixed-point relation `1 ⋄ 1 = 1` in `(ℕ+; diamond)`. -/
@[simp, grind =]
theorem diamond_one_one : diamond 1 1 = 1 := PNat.eq (by simp)

/-- Second non-trivial fixed-point relation `1 ⋄ 2 = 2` in `(ℕ+; diamond)`. -/
@[simp, grind =]
theorem diamond_one_two : diamond 1 2 = 2 := PNat.eq (by simp)

/-- Monotonicity in the second argument: `x ≤ a ⋄ x` for all `a, x : ℕ+`. -/
theorem le_diamond_right (a x : ℕ+) : x ≤ diamond a x := by
  rw [← PNat.coe_le_coe]
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero a)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero x)
  rw [Nat.succ_eq_add_one] at hr ht
  have hmul := two_mul_diamond_succ r t hr ht
  rcases t with _ | t <;> nlinarith

/-- Exact characterization of right fixed points: `a ⋄ x = x ↔ a = 1 ∧ (x = 1 ∨ x = 2)`. -/
@[simp]
theorem diamond_eq_right_iff (a x : ℕ+) :
    diamond a x = x ↔ a = 1 ∧ (x = 1 ∨ x = 2) := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hx⟩ ↦ by rcases hx with rfl | rfl <;> rw [ha] <;> simp⟩
  have hval : (diamond a x : ℕ) = (x : ℕ) := congrArg PNat.val h
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero a)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero x)
  rw [Nat.succ_eq_add_one] at hr ht
  have hmul := two_mul_diamond_succ r t hr ht
  rcases t with _ | _ | t
  · obtain rfl : r = 0 := by nlinarith
    exact ⟨PNat.eq (by simp [hr]), Or.inl (PNat.eq (by simp [ht]))⟩
  · obtain rfl : r = 0 := by nlinarith
    exact ⟨PNat.eq (by simp [hr]), Or.inr (PNat.eq (by simp [ht]))⟩
  · exfalso; nlinarith

/-- Whenever `(a, x) ≠ (1, 1)` and `(a, x) ≠ (1, 2)`, `x < a ⋄ x` strictly. -/
theorem lt_diamond_right_of_ne {a x : ℕ+} (h1 : ¬ (a = 1 ∧ x = 1))
    (h2 : ¬ (a = 1 ∧ x = 2)) : x < diamond a x := by
  refine lt_of_le_of_ne (le_diamond_right a x) fun hEq ↦ ?_
  rcases (diamond_eq_right_iff a x).mp hEq.symm with ⟨ha, hx1 | hx2⟩
  · exact h1 ⟨ha, hx1⟩
  · exact h2 ⟨ha, hx2⟩

/-- Monotonicity in the first argument: `x ≤ x ⋄ a` for all `x, a : ℕ+`. -/
theorem le_diamond_left (x a : ℕ+) : x ≤ diamond x a := by
  rw [← PNat.coe_le_coe, diamond_val_eq]; omega

/-- Exact characterization of left fixed points: `x ⋄ a = x ↔ x = 1 ∧ a = 1`. -/
@[simp]
theorem diamond_eq_left_iff (x a : ℕ+) : diamond x a = x ↔ x = 1 ∧ a = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, ha⟩ ↦ by rw [hx, ha, diamond_one_one]⟩
  have hval : (diamond x a : ℕ) = (x : ℕ) := congrArg PNat.val h
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero x)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero a)
  rw [Nat.succ_eq_add_one] at hr ht
  have hmul := two_mul_diamond_succ r t hr ht
  obtain rfl : r = 0 := by nlinarith
  obtain rfl : t = 0 := by nlinarith
  exact ⟨PNat.eq (by simp [hr]), PNat.eq (by simp [ht])⟩

/-- Whenever `(x, a) ≠ (1, 1)`, `x < x ⋄ a` strictly. -/
theorem lt_diamond_left_of_ne {x a : ℕ+} (h : ¬ (x = 1 ∧ a = 1)) : x < diamond x a :=
  lt_of_le_of_ne (le_diamond_left x a) fun hEq ↦ h ((diamond_eq_left_iff x a).mp hEq.symm)

private def cantorUnpair : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
    let p := cantorUnpair m
    if p.2 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private lemma cantorUnpair_spec (m : ℕ) :
    (cantorUnpair m).2 ≤ (cantorUnpair m).1 ∧
      (cantorUnpair m).1 * ((cantorUnpair m).1 + 1) / 2 + (cantorUnpair m).2 = m := by
  induction m with
  | zero => exact ⟨le_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨hle, hm⟩ := ih
    have hstep : cantorUnpair (m + 1) =
        if (cantorUnpair m).2 < (cantorUnpair m).1 then
          ((cantorUnpair m).1, (cantorUnpair m).2 + 1)
        else ((cantorUnpair m).1 + 1, 0) := rfl
    rw [hstep]; split_ifs with hlt <;> dsimp only
    · exact ⟨by omega, by omega⟩
    · refine ⟨Nat.zero_le _, ?_⟩
      set s := (cantorUnpair m).1
      rw [(show (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) by ring),
        Nat.add_mul_div_left _ _ Nat.zero_lt_two]
      omega

private lemma cantorUnpair_tri {s r : ℕ} (hr : r ≤ s) :
    cantorUnpair (s * (s + 1) / 2 + r) = (s, r) := by
  obtain ⟨hle, hsum⟩ := cantorUnpair_spec (s * (s + 1) / 2 + r)
  set s₁ := (cantorUnpair (s * (s + 1) / 2 + r)).1
  set r₁ := (cantorUnpair (s * (s + 1) / 2 + r)).2
  have h1 := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self s₁))
  have h2 := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self s))
  have hmul : s₁ * (s₁ + 1) + 2 * r₁ = s * (s + 1) + 2 * r := by omega
  rcases lt_trichotomy s₁ s with hlt | hs | hgt
  · exfalso
    have := Nat.mul_le_mul (show s₁ + 1 ≤ s from hlt) (by omega : s₁ + 2 ≤ s + 1); nlinarith
  · rw [hs] at hmul; exact Prod.ext hs (by omega)
  · exfalso
    have := Nat.mul_le_mul (show s + 1 ≤ s₁ from hgt) (by omega : s + 2 ≤ s₁ + 1); nlinarith

private lemma cantorUnpair_diamond_sub_one (x y : ℕ+) :
    cantorUnpair ((diamond x y : ℕ) - 1) = ((x : ℕ) - 1 + ((y : ℕ) - 1), (x : ℕ) - 1) := by
  have hx : 0 < (x : ℕ) := PNat.pos x; have hy : 0 < (y : ℕ) := PNat.pos y
  set r := (x : ℕ) - 1; set s := ((x : ℕ) - 1) + ((y : ℕ) - 1)
  have hm : (diamond x y : ℕ) - 1 = s * (s + 1) / 2 + r := by
    rw [diamond_val_eq, (show (x : ℕ) + (y : ℕ) - 2 = s by omega),
      (show (x : ℕ) + (y : ℕ) - 1 = s + 1 by omega)]
    omega
  rw [hm, cantorUnpair_tri (by omega : r ≤ s)]

/-- Left Jónsson–Tarski projection on `ℕ+` inverse to `diamond`. -/
def diamondLeft (n : ℕ+) : ℕ+ := ⟨(cantorUnpair ((n : ℕ) - 1)).2 + 1, Nat.succ_pos _⟩

/-- Right Jónsson–Tarski projection on `ℕ+` inverse to `diamond`. -/
def diamondRight (n : ℕ+) : ℕ+ :=
  ⟨(cantorUnpair ((n : ℕ) - 1)).1 - (cantorUnpair ((n : ℕ) - 1)).2 + 1, Nat.succ_pos _⟩

/-- `(ℕ+; diamond, diamondLeft, diamondRight)` is a Jónsson–Tarski algebra. -/
instance instIsJonssonTarskiDiamond : IsJonssonTarski ℕ+ diamond diamondLeft diamondRight where
  add_proj n := by
    apply PNat.eq; obtain ⟨hle, hsum⟩ := cantorUnpair_spec ((n : ℕ) - 1)
    have hn : 0 < (n : ℕ) := PNat.pos n
    set p := cantorUnpair ((n : ℕ) - 1)
    have hl : (diamondLeft n : ℕ) = p.2 + 1 := rfl
    have hr : (diamondRight n : ℕ) = p.1 - p.2 + 1 := rfl
    rw [diamond_val_eq, hl, hr, (show p.2 + 1 + (p.1 - p.2 + 1) - 2 = p.1 by omega),
      (show p.2 + 1 + (p.1 - p.2 + 1) - 1 = p.1 + 1 by omega)]
    omega
  proj_left x y := by
    apply PNat.eq; have hx : 0 < (x : ℕ) := PNat.pos x
    change (cantorUnpair ((diamond x y : ℕ) - 1)).2 + 1 = (x : ℕ)
    rw [cantorUnpair_diamond_sub_one]; omega
  proj_right x y := by
    apply PNat.eq; have hy : 0 < (y : ℕ) := PNat.pos y
    change (cantorUnpair ((diamond x y : ℕ) - 1)).1 -
      (cantorUnpair ((diamond x y : ℕ) - 1)).2 + 1 = (y : ℕ)
    rw [cantorUnpair_diamond_sub_one]; omega

/-- Left projection identity `diamondLeft (x ⋄ y) = x`. -/
@[simp, grind =]
theorem diamondLeft_diamond (x y : ℕ+) : diamondLeft (diamond x y) = x :=
  IsJonssonTarski.proj_left (add := diamond) (β := diamondRight) x y

/-- Right projection identity `diamondRight (x ⋄ y) = y`. -/
@[simp, grind =]
theorem diamondRight_diamond (x y : ℕ+) : diamondRight (diamond x y) = y :=
  IsJonssonTarski.proj_right (add := diamond) (α := diamondLeft) x y

/-- Reconstruction identity `(diamondLeft n) ⋄ (diamondRight n) = n`. -/
@[simp, grind =]
theorem diamond_diamondLeft_diamondRight (n : ℕ+) :
    diamond (diamondLeft n) (diamondRight n) = n :=
  IsJonssonTarski.add_proj (add := diamond) n

/-- `diamond` defines a bijection `ℕ+ × ℕ+ → ℕ+`. -/
theorem diamond_bijective : Function.Bijective (fun p : ℕ+ × ℕ+ ↦ diamond p.1 p.2) :=
  jonssonTarski_add_bijective diamond diamondLeft diamondRight

/-- Injective cancellation for `diamond` in both coordinates. -/
@[simp, grind =]
theorem diamond_eq_diamond_iff {x₁ y₁ x₂ y₂ : ℕ+} :
    diamond x₁ y₁ = diamond x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ Prod.mk.inj (diamond_bijective.1 h), fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

/-- The binary groupoid `(ℕ+; diamond)` is a semi-Peano magma. -/
theorem isSemiPeano_diamondMagma : @IsSemiPeano magmaLanguage ℕ+ (magmaStructure diamond) :=
  jonssonTarski_reduct_isSemiPeano diamond diamondLeft diamondRight

/-- Binary tuple representation `(Fin 2 → ℕ+) → ℕ+` of `diamond` for `IsGenJonssonTarski`. -/
def diamondTuple (v : Fin 2 → ℕ+) : ℕ+ := diamond (v 0) (v 1)

/-- Definitional unfolding of `diamondTuple`. -/
theorem diamondTuple_def : diamondTuple = fun v : Fin 2 → ℕ+ ↦ diamond (v 0) (v 1) := by rfl

/-- Evaluation of `diamondTuple`. -/
@[simp, grind =]
theorem diamondTuple_apply (v : Fin 2 → ℕ+) : diamondTuple v = diamond (v 0) (v 1) := by rfl

/-- Coordinate projection family `Fin 2 → ℕ+ → ℕ+` associated to `diamondTuple`. -/
def diamondProj : Fin 2 → ℕ+ → ℕ+ := ![diamondLeft, diamondRight]

/-- Definitional unfolding of `diamondProj`. -/
theorem diamondProj_def : diamondProj = ![diamondLeft, diamondRight] := by rfl

/-- `(ℕ+; diamondTuple, diamondProj)` is a 2-ary generalized Jónsson–Tarski algebra. -/
instance instIsGenJonssonTarskiDiamondTuple :
    IsGenJonssonTarski 2 ℕ+ diamondTuple diamondProj where
  proj_fun x i := by fin_cases i <;> dsimp [diamondProj, diamondTuple] <;> simp
  fun_proj a := by dsimp [diamondProj, diamondTuple]; exact diamond_diamondLeft_diamondRight a

/-- Both component unarisations `U_k(G)` (`k ∈ Fin 2`) of `(ℕ+; ⋄)` are semi-Peano algebras. -/
theorem isSemiPeano_unarisation_diamondTuple (k : Fin 2) :
    @IsSemiPeano (unarisationLanguage 2 k ℕ+) ℕ+ (unarisationStructure diamondTuple k) :=
  unarisation_genJonssonTarski_isSemiPeano diamondTuple diamondProj k

end DiamondGroupoid

/-! ### Second-Component Unarisation `U₂(G) ≅ P/⋄₁ ⨿ P/⋄₁` -/

/-- `(unaryLanguage ℕ+)`-structure on `ℕ+` for `U₂(G)`, interpreting `a : ℕ+` as `x ↦ a ⋄ x`. -/
@[instance_reducible]
def diamondUnary2Structure : (unaryLanguage ℕ+).Structure ℕ+ := mkUnaryStructure diamond

/-- Definitional unfolding of `diamondUnary2Structure`. -/
theorem diamondUnary2Structure_def : diamondUnary2Structure = mkUnaryStructure diamond := by rfl

/-- Evaluation of `unaryOp a x` in `diamondUnary2Structure`. -/
@[simp, grind =]
theorem unaryOp_diamondUnary2 (a x : ℕ+) :
    @unaryOp ℕ+ ℕ+ diamondUnary2Structure a x = diamond a x :=
  unaryOp_mkUnaryStructure diamond a x

private theorem smul_peanoGen_eq_of_smul_eq_of_pow {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U] {ω : FreeMonoid F} {a : U}
    (hpow : ∀ χ : FreeMonoid F, χ • a = a → ∃ m : ℕ, χ = ω ^ m)
    {φ ψ : FreeMonoid F} (hEq : φ • a = ψ • a) :
    φ • peanoGen F ω = ψ • peanoGen F ω := by
  have hstep : ∀ {φ₁ ψ₁ : FreeMonoid F}, φ₁.toList.length ≤ ψ₁.toList.length →
      φ₁ • a = ψ₁ • a → φ₁ • peanoGen F ω = ψ₁ • peanoGen F ω := fun {φ₁ ψ₁} hle h ↦ by
    obtain ⟨hpref, hdiv⟩ := prefix_of_smul_eq h hle
    obtain ⟨m, hm⟩ := hpow (wordPrefixDiv φ₁ ψ₁) hdiv.symm
    rw [← mul_wordPrefixDiv hpref, hm, mul_smul_unary, pow_smul_peanoGen]
  rcases le_total φ.toList.length ψ.toList.length with hle | hle
  · exact hstep hle hEq
  · exact (hstep hle hEq.symm).symm

private theorem peanoQuotientLift_injective_of_pow {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U] {ω : FreeMonoid F} {a : U}
    (hfix : ω • a = a) (hpow : ∀ χ : FreeMonoid F, χ • a = a → ∃ m : ℕ, χ = ω ^ m) :
    Function.Injective (peanoQuotientLift a hfix) := fun u₁ u₂ hEq ↦ by
  obtain ⟨φ, rfl⟩ := exists_smul_peanoGen u₁; obtain ⟨ψ, rfl⟩ := exists_smul_peanoGen u₂
  rw [peanoQuotientLift_smul, peanoQuotientLift_smul, peanoQuotientLift_peanoGen] at hEq
  exact smul_peanoGen_eq_of_smul_eq_of_pow hpow hEq

section DiamondSecondUnarisation
/-- Local `(unaryLanguage ℕ+).Structure ℕ+` instance for `U₂(G)`. -/
local instance instStructureDiamondUnary2 : (unaryLanguage ℕ+).Structure ℕ+ :=
  diamondUnary2Structure

/-- `U₂(G)` (`(ℕ+; {⋄_a}_{a ∈ ℕ+})`) is a unary semi-Peano algebra. -/
theorem isSemiPeano_diamondUnary2 : IsSemiPeano (unaryLanguage ℕ+) ℕ+ :=
  isSemiPeano_mkUnaryStructure diamond fun h ↦ diamond_eq_diamond_iff.mp h

/-- Local `IsSemiPeano` instance for `U₂(G)`. -/
local instance instIsSemiPeanoDiamondUnary2 : IsSemiPeano (unaryLanguage ℕ+) ℕ+ :=
  isSemiPeano_diamondUnary2

/-- Unary fixed-point relation `⋄_1(1) = 1` in `U₂(G)`. -/
theorem diamondUnary2_one_fixed : (FreeMonoid.of (1 : ℕ+)) • (1 : ℕ+) = 1 := by
  rw [of_smul_unary, unaryOp_diamondUnary2, diamond_one_one]

/-- Unary fixed-point relation `⋄_1(2) = 2` in `U₂(G)`. -/
theorem diamondUnary2_two_fixed : (FreeMonoid.of (1 : ℕ+)) • (2 : ℕ+) = 2 := by
  rw [of_smul_unary, unaryOp_diamondUnary2, diamond_one_two]

private theorem diamondUnary2_two_le_smul (φ : FreeMonoid ℕ+) {x : ℕ+} (hx : 2 ≤ x) :
    2 ≤ φ • x := by
  induction φ using FreeMonoid.inductionOn' with
  | one => exact hx
  | of_mul a ψ ih =>
    rw [mul_smul_unary, of_smul_unary, unaryOp_diamondUnary2]
    exact ih.trans (le_diamond_right a (ψ • x))

private theorem diamondUnary2_smul_one_ne_two (φ : FreeMonoid ℕ+) : φ • (1 : ℕ+) ≠ 2 := by
  induction φ using FreeMonoid.inductionOn' with
  | one => decide
  | of_mul a ψ ih =>
    rw [mul_smul_unary, of_smul_unary, unaryOp_diamondUnary2]
    exact fun h ↦ ih (diamond_eq_diamond_iff.mp (h.trans diamond_one_two.symm)).2

private theorem diamondUnary2_smul_eq_self_pow (φ : FreeMonoid ℕ+) {k : ℕ+}
    (hk : diamond 1 k = k) (h : φ • k = k) : ∃ m : ℕ, φ = (FreeMonoid.of (1 : ℕ+)) ^ m := by
  induction φ using FreeMonoid.inductionOn' with
  | one => exact ⟨0, rfl⟩
  | of_mul a ψ ih =>
    rw [mul_smul_unary, of_smul_unary, unaryOp_diamondUnary2] at h
    obtain ⟨rfl, hψ⟩ := diamond_eq_diamond_iff.mp (h.trans hk.symm)
    obtain ⟨m, rfl⟩ := ih hψ
    exact ⟨m + 1, (pow_succ' (FreeMonoid.of (1 : ℕ+)) m).symm⟩

/-- `1` does not lie in the cyclic subalgebra `⟨2⟩` of `U₂(G)`. -/
theorem diamondUnary2_one_notMem_closure_two :
    (1 : ℕ+) ∉ Substructure.closure (unaryLanguage ℕ+) {(2 : ℕ+)} := by
  rw [mem_closure_singleton_unary_iff]
  rintro ⟨φ, hφ⟩; exact absurd (hφ ▸ diamondUnary2_two_le_smul φ le_rfl) (by decide)

/-- `2` does not lie in the cyclic subalgebra `⟨1⟩` of `U₂(G)`. -/
theorem diamondUnary2_two_notMem_closure_one :
    (2 : ℕ+) ∉ Substructure.closure (unaryLanguage ℕ+) {(1 : ℕ+)} := by
  rw [mem_closure_singleton_unary_iff]; rintro ⟨φ, hφ⟩; exact diamondUnary2_smul_one_ne_two φ hφ

/-- The carrier sets of the cyclic subalgebras `⟨1⟩` and `⟨2⟩` of `U₂(G)` are disjoint. -/
theorem diamondUnary2_disjoint_closures :
    Disjoint (Substructure.closure (unaryLanguage ℕ+) {(1 : ℕ+)} : Set ℕ+)
      (Substructure.closure (unaryLanguage ℕ+) {(2 : ℕ+)} : Set ℕ+) := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  rw [SetLike.mem_coe, mem_closure_singleton_unary_iff] at hz1 hz2
  obtain ⟨φ, rfl⟩ := hz1; obtain ⟨ψ, hψ⟩ := hz2
  rcases le_total φ.toList.length ψ.toList.length with hle | hle
  · obtain ⟨_, h1⟩ := prefix_of_smul_eq hψ.symm hle
    exact diamondUnary2_one_notMem_closure_two
      ((mem_closure_singleton_unary_iff 2 1).mpr ⟨wordPrefixDiv φ ψ, h1.symm⟩)
  · obtain ⟨_, h2⟩ := prefix_of_smul_eq hψ hle
    exact diamondUnary2_two_notMem_closure_one
      ((mem_closure_singleton_unary_iff 1 2).mpr ⟨wordPrefixDiv ψ φ, h2.symm⟩)

private theorem diamondUnary2_mem_closure_one_or_two (n : ℕ+) :
    n ∈ Substructure.closure (unaryLanguage ℕ+) {(1 : ℕ+)} ∨
      n ∈ Substructure.closure (unaryLanguage ℕ+) {(2 : ℕ+)} := by
  suffices ∀ (m : ℕ) (n : ℕ+), (n : ℕ) = m →
      n ∈ Substructure.closure (unaryLanguage ℕ+) {(1 : ℕ+)} ∨
        n ∈ Substructure.closure (unaryLanguage ℕ+) {(2 : ℕ+)} from this (n : ℕ) n rfl
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
  intro n rfl
  set a := diamondLeft n; set x := diamondRight n
  have hn : diamond a x = n := diamond_diamondLeft_diamondRight n
  by_cases h11 : a = 1 ∧ x = 1
  · rw [← hn, h11.1, h11.2, diamond_one_one]; exact Or.inl (Substructure.subset_closure rfl)
  · by_cases h12 : a = 1 ∧ x = 2
    · rw [← hn, h12.1, h12.2, diamond_one_two]; exact Or.inr (Substructure.subset_closure rfl)
    · have hlt : (x : ℕ) < (n : ℕ) := by rw [← hn]; exact lt_diamond_right_of_ne h11 h12
      rcases ih (x : ℕ) hlt x rfl with hx1 | hx2
      · obtain ⟨φ, hφ⟩ := (mem_closure_singleton_unary_iff 1 x).mp hx1
        refine Or.inl ((mem_closure_singleton_unary_iff 1 n).mpr ⟨FreeMonoid.of a * φ, ?_⟩)
        rw [mul_smul_unary, of_smul_unary, unaryOp_diamondUnary2, hφ, hn]
      · obtain ⟨φ, hφ⟩ := (mem_closure_singleton_unary_iff 2 x).mp hx2
        refine Or.inr ((mem_closure_singleton_unary_iff 2 n).mpr ⟨FreeMonoid.of a * φ, ?_⟩)
        rw [mul_smul_unary, of_smul_unary, unaryOp_diamondUnary2, hφ, hn]

/-- `ℕ+` decomposes as the union of the disjoint cyclic subalgebras `⟨1⟩` and `⟨2⟩` in `U₂(G)`. -/
theorem diamondUnary2_union_closures :
    (Substructure.closure (unaryLanguage ℕ+) {(1 : ℕ+)} : Set ℕ+) ∪
      (Substructure.closure (unaryLanguage ℕ+) {(2 : ℕ+)} : Set ℕ+) = Set.univ :=
  Set.eq_univ_iff_forall.mpr diamondUnary2_mem_closure_one_or_two

/-- `{1, 2}` generates `U₂(G)`. -/
theorem diamondUnary2_closure_pair :
    Substructure.closure (unaryLanguage ℕ+) ({1, 2} : Set ℕ+) = ⊤ := by
  ext n; simp only [Substructure.mem_top, iff_true]
  rcases diamondUnary2_mem_closure_one_or_two n with h1 | h2
  · exact Substructure.closure_mono (by simp) h1
  · exact Substructure.closure_mono (by simp) h2

/-- Coproduct homomorphism `P/⋄₁ ⨿ P/⋄₁ → U₂(G)` sending the generators to `1` and `2`. -/
def diamondUnary2FromCoprodHom :
    PeanoQuotient ℕ+ (FreeMonoid.of 1) ⊕ PeanoQuotient ℕ+ (FreeMonoid.of 1) →[unaryLanguage ℕ+]
      ℕ+ :=
  binaryCoprodLift (peanoQuotientLift (1 : ℕ+) diamondUnary2_one_fixed)
    (peanoQuotientLift (2 : ℕ+) diamondUnary2_two_fixed)

/-- Definitional unfolding of `diamondUnary2FromCoprodHom`. -/
theorem diamondUnary2FromCoprodHom_def :
    diamondUnary2FromCoprodHom =
      binaryCoprodLift (peanoQuotientLift (1 : ℕ+) diamondUnary2_one_fixed)
        (peanoQuotientLift (2 : ℕ+) diamondUnary2_two_fixed) := by rfl

private theorem diamondUnary2_lift_one_ne_two (u v : PeanoQuotient ℕ+ (FreeMonoid.of 1)) :
    peanoQuotientLift (1 : ℕ+) diamondUnary2_one_fixed u ≠
      peanoQuotientLift (2 : ℕ+) diamondUnary2_two_fixed v := by
  obtain ⟨φ, rfl⟩ := exists_smul_peanoGen u; obtain ⟨ψ, rfl⟩ := exists_smul_peanoGen v
  rw [peanoQuotientLift_smul, peanoQuotientLift_smul, peanoQuotientLift_peanoGen,
    peanoQuotientLift_peanoGen]
  exact fun h ↦ Set.disjoint_left.mp diamondUnary2_disjoint_closures
    ((mem_closure_singleton_unary_iff 1 _).mpr ⟨φ, rfl⟩)
    (h ▸ (mem_closure_singleton_unary_iff 2 _).mpr ⟨ψ, rfl⟩)

private theorem diamondUnary2FromCoprodHom_bijective :
    Function.Bijective diamondUnary2FromCoprodHom := by
  refine ⟨?_, fun n ↦ ?_⟩
  · rintro (u₁ | v₁) (u₂ | v₂) hEq
    · exact congrArg Sum.inl (peanoQuotientLift_injective_of_pow diamondUnary2_one_fixed
        (fun χ hχ ↦ diamondUnary2_smul_eq_self_pow χ diamond_one_one hχ) hEq)
    · exact (diamondUnary2_lift_one_ne_two u₁ v₂ hEq).elim
    · exact (diamondUnary2_lift_one_ne_two u₂ v₁ hEq.symm).elim
    · exact congrArg Sum.inr (peanoQuotientLift_injective_of_pow diamondUnary2_two_fixed
        (fun χ hχ ↦ diamondUnary2_smul_eq_self_pow χ diamond_one_two hχ) hEq)
  · rcases diamondUnary2_mem_closure_one_or_two n with hn1 | hn2
    · obtain ⟨φ, rfl⟩ := (mem_closure_singleton_unary_iff 1 n).mp hn1
      exact ⟨Sum.inl (φ • peanoGen ℕ+ (FreeMonoid.of 1)),
        by simp [diamondUnary2FromCoprodHom_def, peanoQuotientLift_smul]⟩
    · obtain ⟨φ, rfl⟩ := (mem_closure_singleton_unary_iff 2 n).mp hn2
      exact ⟨Sum.inr (φ • peanoGen ℕ+ (FreeMonoid.of 1)),
        by simp [diamondUnary2FromCoprodHom_def, peanoQuotientLift_smul]⟩

/-- Isomorphism `U₂(G) ≃[unaryLanguage ℕ+] P/⋄₁ ⨿ P/⋄₁` for the second unarisation. -/
noncomputable def diamondUnary2Equiv :
    ℕ+ ≃[unaryLanguage ℕ+]
      PeanoQuotient ℕ+ (FreeMonoid.of 1) ⊕ PeanoQuotient ℕ+ (FreeMonoid.of 1) :=
  ({ _root_.Equiv.ofBijective diamondUnary2FromCoprodHom diamondUnary2FromCoprodHom_bijective with
    map_fun' := diamondUnary2FromCoprodHom.map_fun, map_rel' := fun r _ ↦ r.elim } :
      _ ≃[unaryLanguage ℕ+] ℕ+).symm

/-- `diamondUnary2Equiv.symm` sends `Sum.inl (peanoGen ℕ+ ⋄₁)` to `1`. -/
@[simp, grind =]
theorem diamondUnary2Equiv_symm_inl_peanoGen :
    diamondUnary2Equiv.symm (Sum.inl (peanoGen ℕ+ (FreeMonoid.of 1))) = 1 := by
  change diamondUnary2FromCoprodHom (Sum.inl (peanoGen ℕ+ (FreeMonoid.of 1))) = 1
  rw [diamondUnary2FromCoprodHom_def, binaryCoprodLift_apply_inl, peanoQuotientLift_peanoGen]

/-- `diamondUnary2Equiv.symm` sends `Sum.inr (peanoGen ℕ+ ⋄₁)` to `2`. -/
@[simp, grind =]
theorem diamondUnary2Equiv_symm_inr_peanoGen :
    diamondUnary2Equiv.symm (Sum.inr (peanoGen ℕ+ (FreeMonoid.of 1))) = 2 := by
  change diamondUnary2FromCoprodHom (Sum.inr (peanoGen ℕ+ (FreeMonoid.of 1))) = 2
  rw [diamondUnary2FromCoprodHom_def, binaryCoprodLift_apply_inr, peanoQuotientLift_peanoGen]
end DiamondSecondUnarisation

/-! ### First-Component Unarisation `U₁(G) ≅ P/⋄̃₁` -/

/-- `(unaryLanguage ℕ+)`-structure on `ℕ+` for `U₁(G)`, interpreting `a : ℕ+` as `x ↦ x ⋄ a`. -/
@[instance_reducible]
def diamondUnary1Structure : (unaryLanguage ℕ+).Structure ℕ+ :=
  mkUnaryStructure fun a x ↦ diamond x a

/-- Definitional unfolding of `diamondUnary1Structure`. -/
theorem diamondUnary1Structure_def :
    diamondUnary1Structure = mkUnaryStructure (fun a x : ℕ+ ↦ diamond x a) := by rfl

/-- Evaluation of `unaryOp a x` in `diamondUnary1Structure`. -/
@[simp, grind =]
theorem unaryOp_diamondUnary1 (a x : ℕ+) :
    @unaryOp ℕ+ ℕ+ diamondUnary1Structure a x = diamond x a :=
  unaryOp_mkUnaryStructure (fun a x ↦ diamond x a) a x

section DiamondFirstUnarisation
/-- Local `(unaryLanguage ℕ+).Structure ℕ+` instance for `U₁(G)`. -/
local instance instStructureDiamondUnary1 : (unaryLanguage ℕ+).Structure ℕ+ :=
  diamondUnary1Structure

/-- `U₁(G)` (`(ℕ+; {⋄̃_a}_{a ∈ ℕ+})`) is a unary semi-Peano algebra. -/
theorem isSemiPeano_diamondUnary1 : IsSemiPeano (unaryLanguage ℕ+) ℕ+ :=
  isSemiPeano_mkUnaryStructure (fun a x ↦ diamond x a) fun h ↦ (diamond_eq_diamond_iff.mp h).symm

/-- Local `IsSemiPeano` instance for `U₁(G)`. -/
local instance instIsSemiPeanoDiamondUnary1 : IsSemiPeano (unaryLanguage ℕ+) ℕ+ :=
  isSemiPeano_diamondUnary1

/-- Unary fixed-point relation `⋄̃_1(1) = 1` in `U₁(G)`. -/
theorem diamondUnary1_one_fixed : (FreeMonoid.of (1 : ℕ+)) • (1 : ℕ+) = 1 := by
  rw [of_smul_unary, unaryOp_diamondUnary1, diamond_one_one]

/-- In `U₁(G)`, `1` generates all of `ℕ+`. -/
theorem diamondUnary1_closure_one : Substructure.closure (unaryLanguage ℕ+) {(1 : ℕ+)} = ⊤ := by
  ext n; simp only [Substructure.mem_top, iff_true]
  suffices ∀ (m : ℕ) (n : ℕ+), (n : ℕ) = m →
      n ∈ Substructure.closure (unaryLanguage ℕ+) {(1 : ℕ+)} from this (n : ℕ) n rfl
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
  intro n rfl; set x := diamondLeft n; set a := diamondRight n
  have hn : diamond x a = n := diamond_diamondLeft_diamondRight n
  by_cases h11 : x = 1 ∧ a = 1
  · rw [← hn, h11.1, h11.2, diamond_one_one]; exact Substructure.subset_closure rfl
  · have hlt : (x : ℕ) < (n : ℕ) := by rw [← hn]; exact lt_diamond_left_of_ne h11
    obtain ⟨φ, hφ⟩ := (mem_closure_singleton_unary_iff 1 x).mp (ih (x : ℕ) hlt x rfl)
    exact (mem_closure_singleton_unary_iff 1 n).mpr
      ⟨FreeMonoid.of a * φ, by rw [mul_smul_unary, of_smul_unary, unaryOp_diamondUnary1, hφ, hn]⟩

private theorem diamondUnary1_smul_one_eq_one_pow (φ : FreeMonoid ℕ+) (h : φ • (1 : ℕ+) = 1) :
    ∃ m : ℕ, φ = (FreeMonoid.of (1 : ℕ+)) ^ m := by
  induction φ using FreeMonoid.inductionOn' with
  | one => exact ⟨0, rfl⟩
  | of_mul a ψ ih =>
    rw [mul_smul_unary, of_smul_unary, unaryOp_diamondUnary1] at h
    obtain ⟨hψ, rfl⟩ := diamond_eq_diamond_iff.mp (h.trans diamond_one_one.symm)
    obtain ⟨m, rfl⟩ := ih hψ; exact ⟨m + 1, (pow_succ' (FreeMonoid.of (1 : ℕ+)) m).symm⟩

/-- Homomorphism `P/⋄̃₁ → U₁(G)` sending `peanoGen ℕ+ ⋄̃₁` to `1`. -/
def diamondUnary1FromQuotientHom : PeanoQuotient ℕ+ (FreeMonoid.of 1) →[unaryLanguage ℕ+] ℕ+ :=
  peanoQuotientLift (1 : ℕ+) diamondUnary1_one_fixed

/-- Definitional unfolding of `diamondUnary1FromQuotientHom`. -/
theorem diamondUnary1FromQuotientHom_def :
    diamondUnary1FromQuotientHom = peanoQuotientLift (1 : ℕ+) diamondUnary1_one_fixed := by rfl

private theorem diamondUnary1FromQuotientHom_bijective :
    Function.Bijective diamondUnary1FromQuotientHom := by
  refine ⟨peanoQuotientLift_injective_of_pow diamondUnary1_one_fixed
    diamondUnary1_smul_one_eq_one_pow, fun n ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := (mem_closure_singleton_unary_iff 1 n).mp
    (diamondUnary1_closure_one ▸ Substructure.mem_top n)
  exact ⟨φ • peanoGen ℕ+ (FreeMonoid.of 1),
    by simp [diamondUnary1FromQuotientHom_def, peanoQuotientLift_smul]⟩

/-- Isomorphism `U₁(G) ≃[unaryLanguage ℕ+] P/⋄̃₁` for the first unarisation of `(ℕ+; ⋄)`. -/
noncomputable def diamondUnary1Equiv :
    ℕ+ ≃[unaryLanguage ℕ+] PeanoQuotient ℕ+ (FreeMonoid.of 1) :=
  ({ _root_.Equiv.ofBijective diamondUnary1FromQuotientHom
      diamondUnary1FromQuotientHom_bijective with
    map_fun' := diamondUnary1FromQuotientHom.map_fun, map_rel' := fun r _ ↦ r.elim } :
      _ ≃[unaryLanguage ℕ+] ℕ+).symm

/-- `diamondUnary1Equiv.symm` sends `peanoGen ℕ+ ⋄̃₁` to `1`. -/
@[simp, grind =]
theorem diamondUnary1Equiv_symm_peanoGen :
    diamondUnary1Equiv.symm (peanoGen ℕ+ (FreeMonoid.of 1)) = 1 := by
  change diamondUnary1FromQuotientHom (peanoGen ℕ+ (FreeMonoid.of 1)) = 1
  rw [diamondUnary1FromQuotientHom_def, peanoQuotientLift_peanoGen]
end DiamondFirstUnarisation

/-! ### Graph Cycles, Proper Subalgebras, Epimorphisms, and Primitive Quotients -/

section GraphAndQuotientProperties

private lemma toList_length_pow_aux {F : Type u} (ω : FreeMonoid F) (n : ℕ) :
    (ω ^ n).toList.length = n * ω.toList.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', FreeMonoid.toList_mul, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma isSuffix_of_append_eq_of_le {α : Type*} {l₁ l₂ r₁ r₂ : List α}
    (h : l₁ ++ l₂ = r₁ ++ r₂) (hle : l₂.length ≤ r₂.length) : l₂ <:+ r₂ := by
  have hr : l₂.reverse ++ l₁.reverse = r₂.reverse ++ r₁.reverse := by
    simpa using congrArg List.reverse h
  set k := l₂.reverse.length
  have hlen : k ≤ r₂.reverse.length := by simp [k, hle]
  have ht : l₂.reverse = r₂.reverse.take k := by
    have h1 := congrArg (List.take k) hr
    rwa [List.take_left, List.take_append_of_le_length hlen] at h1
  rw [← List.reverse_prefix]
  exact ⟨r₂.reverse.drop k, by rw [ht]; exact List.take_append_drop k r₂.reverse⟩

/-- Vertices on the generating cycle of `PeanoQuotient F ω`, traced by suffixes of `ω`. -/
def peanoCycleSet (F : Type u) (ω : FreeMonoid F) : Set (PeanoQuotient F ω) :=
  {x : PeanoQuotient F ω | ∃ ψ : FreeMonoid F, IsWordSuffix ψ ω ∧ ψ • peanoGen F ω = x}

/-- Definitional unfolding of `peanoCycleSet`. -/
theorem peanoCycleSet_def (F : Type u) (ω : FreeMonoid F) :
    peanoCycleSet F ω =
      {x : PeanoQuotient F ω | ∃ ψ : FreeMonoid F, IsWordSuffix ψ ω ∧ ψ • peanoGen F ω = x} := by
  rfl

/-- Membership characterization for `peanoCycleSet F ω`. -/
@[simp, grind =]
theorem mem_peanoCycleSet_iff {F : Type u} {ω : FreeMonoid F} {x : PeanoQuotient F ω} :
    x ∈ peanoCycleSet F ω ↔ ∃ ψ : FreeMonoid F, IsWordSuffix ψ ω ∧ ψ • peanoGen F ω = x := by rfl

/-- `peanoGen F ω` belongs to `peanoCycleSet F ω`. -/
theorem peanoGen_mem_peanoCycleSet (F : Type u) (ω : FreeMonoid F) :
    peanoGen F ω ∈ peanoCycleSet F ω :=
  mem_peanoCycleSet_iff.mpr ⟨1, (isWordSuffix_def 1 ω).mpr ⟨ω, mul_one ω⟩, one_smul_unary _⟩

/-- Every suffix vertex `ψ • peanoGen F ω` (`IsWordSuffix ψ ω`) generates `PeanoQuotient F ω`. -/
theorem isWordSuffix_generates_peanoQuotient {F : Type u} {ω ψ : FreeMonoid F}
    (h : IsWordSuffix ψ ω) :
    Substructure.closure (unaryLanguage F) {ψ • peanoGen F ω} = ⊤ := by
  obtain ⟨χ, hχ⟩ := (isWordSuffix_def ψ ω).mp h
  have ha_mem : peanoGen F ω ∈ Substructure.closure (unaryLanguage F) {ψ • peanoGen F ω} :=
    (mem_closure_singleton_unary_iff _ _).mpr ⟨χ, by rw [← mul_smul_unary, hχ, peanoQuotient_rel]⟩
  exact top_unique (peanoGen_closure_eq_top F ω ▸
    Substructure.closure_le.mpr (Set.singleton_subset_iff.mpr ha_mem))

/-- Every vertex on `peanoCycleSet F ω` is an alternative generator of `PeanoQuotient F ω`. -/
theorem peanoCycleSet_generates {F : Type u} {ω : FreeMonoid F} {x : PeanoQuotient F ω}
    (hx : x ∈ peanoCycleSet F ω) : Substructure.closure (unaryLanguage F) {x} = ⊤ := by
  obtain ⟨ψ, hψ, rfl⟩ := mem_peanoCycleSet_iff.mp hx
  exact isWordSuffix_generates_peanoQuotient hψ

private theorem suffix_pow_mem_peanoCycleSet {F : Type u} {ω : FreeMonoid F} :
    ∀ (n : ℕ) {α ψ : FreeMonoid F}, α * ψ = ω ^ n → ψ • peanoGen F ω ∈ peanoCycleSet F ω
  | 0, α, ψ, h => by
    have hlen : α.toList.length + ψ.toList.length = 0 := by
      simpa using congrArg (fun w : FreeMonoid F ↦ w.toList.length) h
    obtain rfl : ψ = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero (by omega))
    simpa using peanoGen_mem_peanoCycleSet F ω
  | n + 1, α, ψ, h => by
    rw [pow_succ] at h
    have hlist : α.toList ++ ψ.toList = (ω ^ n).toList ++ ω.toList := congrArg FreeMonoid.toList h
    rcases le_or_gt ψ.toList.length ω.toList.length with hle | hgt
    · exact mem_peanoCycleSet_iff.mpr
        ⟨ψ, isWordSuffix_iff_toList_isSuffix.mpr (isSuffix_of_append_eq_of_le hlist hle), rfl⟩
    · obtain ⟨ψ₁, hψ₁⟩ := (isWordSuffix_def ω ψ).mp
        (isWordSuffix_iff_toList_isSuffix.mpr (isSuffix_of_append_eq_of_le hlist.symm hgt.le))
      have h' : α * ψ₁ = ω ^ n := mul_right_cancel (b := ω) (by rw [mul_assoc, hψ₁, h])
      rw [← hψ₁, mul_smul_unary, peanoQuotient_rel]
      exact suffix_pow_mem_peanoCycleSet n h'

/-- `x : PeanoQuotient F ω` generates `PeanoQuotient F ω` iff `x ∈ peanoCycleSet F ω`. -/
theorem closure_singleton_peanoQuotient_eq_top_iff {F : Type u} {ω : FreeMonoid F}
    {x : PeanoQuotient F ω} :
    Substructure.closure (unaryLanguage F) {x} = ⊤ ↔ x ∈ peanoCycleSet F ω := by
  refine ⟨fun htop ↦ ?_, peanoCycleSet_generates⟩
  obtain ⟨ψ, rfl⟩ := exists_smul_peanoGen x
  obtain ⟨α, hα⟩ := (mem_closure_singleton_unary_iff _ (peanoGen F ω)).mp
    (htop ▸ Substructure.mem_top _)
  rw [← mul_smul_unary] at hα
  obtain ⟨n, hn⟩ := smul_peanoGen_eq_self hα; exact suffix_pow_mem_peanoCycleSet n hn

/-- Uniqueness of the cycle in `PeanoQuotient F ω` when `ω ≠ 1`. -/
theorem exists_ne_one_smul_eq_self_iff_mem_peanoCycleSet {F : Type u} {ω : FreeMonoid F}
    (hω : ω ≠ 1) {x : PeanoQuotient F ω} :
    (∃ φ : FreeMonoid F, φ ≠ 1 ∧ φ • x = x) ↔ x ∈ peanoCycleSet F ω := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨φ, hφ1, hφx⟩; obtain ⟨α, rfl⟩ := exists_smul_peanoGen x
    suffices ∀ (k : ℕ) (α : FreeMonoid F), α.toList.length = k →
        φ • (α • peanoGen F ω) = α • peanoGen F ω →
        α • peanoGen F ω ∈ peanoCycleSet F ω from this α.toList.length α rfl hφx
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro α hk hfix
    obtain ⟨n, hn⟩ := smul_peanoGen_eq_smul
      (show α • peanoGen F ω = (φ * α) • peanoGen F ω by rw [mul_smul_unary, hfix]) (by simp)
    have hn_pos : 0 < n := by
      by_contra hn0; obtain rfl : n = 0 := by omega
      simp only [pow_zero, mul_one] at hn
      exact hφ1 (mul_right_cancel (b := α) (by simpa using hn))
    have hlist : φ.toList ++ α.toList = α.toList ++ (ω ^ n).toList :=
      congrArg FreeMonoid.toList hn
    rcases le_or_gt α.toList.length (ω ^ n).toList.length with hle | hgt
    · obtain ⟨β, hβ⟩ := (isWordSuffix_def α (ω ^ n)).mp
        (isWordSuffix_iff_toList_isSuffix.mpr (isSuffix_of_append_eq_of_le hlist hle))
      exact suffix_pow_mem_peanoCycleSet n hβ
    · obtain ⟨α₁, hα₁⟩ := (isWordSuffix_def (ω ^ n) α).mp
        (isWordSuffix_iff_toList_isSuffix.mpr (isSuffix_of_append_eq_of_le hlist.symm hgt.le))
      have hωlen : 0 < ω.toList.length := List.length_pos_of_ne_nil fun h ↦ hω (FreeMonoid.ext h)
      have hpowlen : 0 < (ω ^ n).toList.length := by
        rw [toList_length_pow_aux]; exact Nat.mul_pos hn_pos hωlen
      have hlt : α₁.toList.length < k := by
        have hsum := congrArg (fun w : FreeMonoid F ↦ w.toList.length) hα₁
        simp only [FreeMonoid.toList_mul, List.length_append] at hsum; omega
      have hsmul : α • peanoGen F ω = α₁ • peanoGen F ω := by
        rw [← hα₁, mul_smul_unary, pow_smul_peanoGen]
      rw [hsmul] at hfix ⊢; exact ih α₁.toList.length hlt α₁ rfl hfix
  · obtain ⟨ψ, hψ, rfl⟩ := mem_peanoCycleSet_iff.mp hx
    obtain ⟨χ, hχ⟩ := (isWordSuffix_def ψ ω).mp hψ
    refine ⟨ψ * χ, fun h1 ↦ hω ?_, ?_⟩
    · have hlen := congrArg (fun w : FreeMonoid F ↦ w.toList.length) h1
      have hlen' := congrArg (fun w : FreeMonoid F ↦ w.toList.length) hχ
      simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
        List.length_nil] at hlen hlen'
      exact FreeMonoid.ext (List.eq_nil_of_length_eq_zero (by omega))
    · rw [← mul_smul_unary, mul_assoc, mul_smul_unary, hχ, peanoQuotient_rel]

/-- When `ω = 1`, `PeanoQuotient F 1` has no nontrivial directed cycles. -/
theorem not_exists_ne_one_smul_eq_self_peanoQuotient_one {F : Type u}
    (x : PeanoQuotient F 1) : ¬ ∃ φ : FreeMonoid F, φ ≠ 1 ∧ φ • x = x := by
  rintro ⟨φ, hφ, hfix⟩
  obtain ⟨n, hn⟩ := wordConjugate_pow_of_smul_eq_self hfix
  rw [one_pow, wordConjugate_def] at hn; obtain ⟨α, hα⟩ := hn
  rw [mul_one, ← one_mul α] at hα
  exact hφ (mul_right_cancel (b := α) (by simpa using hα))

/-- Every proper substructure (`S ≠ ⊤`) of a cyclic unary semi-Peano algebra is Peano. -/
theorem isPeano_proper_substructure_of_isCyclicUnary {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    (hcyc : IsCyclicUnary (F := F) U) (S : (unaryLanguage F).Substructure U) (hS : S ≠ ⊤) :
    IsPeano (unaryLanguage F) S where
  toIsSemiPeano := Substructure.instIsSemiPeano S
  closure_indecomposable := by
    obtain ⟨a, ha_top⟩ := (isCyclicUnary_def U).mp hcyc
    have ha_not_mem : a ∉ S := fun haS ↦
      hS (top_unique (ha_top ▸ Substructure.closure_le.mpr (Set.singleton_subset_iff.mpr haS)))
    have hmain : ∀ (φ : FreeMonoid F) (s : S), φ • a = s.1 →
        s ∈ Substructure.closure (unaryLanguage F)
          {x : S | ¬ IsDecomposable (unaryLanguage F) x} := by
      intro φ; induction φ using FreeMonoid.inductionOn' with
      | one => intro s hs; rw [one_smul_unary] at hs; exact False.elim (ha_not_mem (hs ▸ s.2))
      | of_mul g ψ ih =>
        intro s hs; classical
        by_cases hdec : IsDecomposable (unaryLanguage F) s
        · obtain ⟨n, f, x, hx⟩ := (isDecomposable_iff (unaryLanguage F) s).mp hdec
          obtain rfl := unary_arity_eq_one f
          have hx_vec : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
          have hu : unaryOp (F := F) f (x 0).1 = s.1 := by
            have hsub := congrArg Subtype.val hx
            rw [funMap_unaryLanguage_eq (F := F) f x] at hsub
            exact (hom_map_unaryOp S.subtype.toHom f (x 0)).symm.trans hsub
          rw [mul_smul_unary, of_smul_unary] at hs
          obtain ⟨_, hψ⟩ := unaryOp_eq_unaryOp_iff.mp (hs.trans hu.symm)
          rw [← hx, hx_vec]; exact Substructure.fun_mem _ f (fun _ ↦ x 0) fun _ ↦ ih (x 0) hψ
        · exact Substructure.subset_closure hdec
    ext s; simp only [Substructure.mem_top, iff_true]
    obtain ⟨φ, hφ⟩ :=
      (mem_closure_singleton_unary_iff a s.1).mp (ha_top ▸ Substructure.mem_top s.1)
    exact hmain φ s hφ

/-- Every proper substructure of a cyclic unary semi-Peano algebra is isomorphic to a free term
algebra. -/
theorem proper_substructure_equiv_term_of_isCyclicUnary {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [IsSemiPeano (unaryLanguage F) U]
    (hcyc : IsCyclicUnary (F := F) U) (S : (unaryLanguage F).Substructure U) (hS : S ≠ ⊤) :
    Nonempty (S ≃[unaryLanguage F]
      (unaryLanguage F).Term {x : S // ¬ IsDecomposable (unaryLanguage F) x}) := by
  let _ : IsPeano (unaryLanguage F) S := isPeano_proper_substructure_of_isCyclicUnary hcyc S hS
  exact ⟨(peanoEquivTerm (unaryLanguage F) S).symm⟩

/-- Every proper substructure of `PeanoQuotient F ω` is a Peano algebra. -/
theorem isPeano_proper_substructure_peanoQuotient {F : Type u} {ω : FreeMonoid F}
    (S : (unaryLanguage F).Substructure (PeanoQuotient F ω)) (hS : S ≠ ⊤) :
    IsPeano (unaryLanguage F) S :=
  isPeano_proper_substructure_of_isCyclicUnary (isCyclicUnary_peanoQuotient F ω) S hS

/-- Every proper substructure of `PeanoQuotient F ω` is isomorphic to a free term algebra. -/
theorem proper_substructure_peanoQuotient_equiv_term {F : Type u} {ω : FreeMonoid F}
    (S : (unaryLanguage F).Substructure (PeanoQuotient F ω)) (hS : S ≠ ⊤) :
    Nonempty (S ≃[unaryLanguage F]
      (unaryLanguage F).Term {x : S // ¬ IsDecomposable (unaryLanguage F) x}) :=
  proper_substructure_equiv_term_of_isCyclicUnary (isCyclicUnary_peanoQuotient F ω) S hS

/-- When `q ∣ p`, `ω ^ p` fixes `peanoGen F (ω ^ q)`. -/
theorem pow_smul_peanoGen_of_dvd {F : Type u} (ω : FreeMonoid F) {q p : ℕ} (h : q ∣ p) :
    (ω ^ p) • peanoGen F (ω ^ q) = peanoGen F (ω ^ q) := by
  obtain ⟨k, rfl⟩ := h; rw [pow_mul, pow_smul_peanoGen]

/-- Canonical epimorphism `PeanoQuotient F (ω ^ p) → PeanoQuotient F (ω ^ q)` when `q ∣ p`. -/
def peanoQuotientPowHom {F : Type u} (ω : FreeMonoid F) {q p : ℕ} (h : q ∣ p) :
    PeanoQuotient F (ω ^ p) →[unaryLanguage F] PeanoQuotient F (ω ^ q) :=
  peanoQuotientLift (peanoGen F (ω ^ q)) (pow_smul_peanoGen_of_dvd ω h)

/-- Definitional unfolding of `peanoQuotientPowHom`. -/
theorem peanoQuotientPowHom_def {F : Type u} (ω : FreeMonoid F) {q p : ℕ} (h : q ∣ p) :
    peanoQuotientPowHom ω h =
      peanoQuotientLift (peanoGen F (ω ^ q)) (pow_smul_peanoGen_of_dvd ω h) := by rfl

/-- `peanoQuotientPowHom ω h` maps `peanoGen F (ω ^ p)` to `peanoGen F (ω ^ q)`. -/
@[simp, grind =]
theorem peanoQuotientPowHom_peanoGen {F : Type u} (ω : FreeMonoid F) {q p : ℕ} (h : q ∣ p) :
    peanoQuotientPowHom ω h (peanoGen F (ω ^ p)) = peanoGen F (ω ^ q) := by
  rw [peanoQuotientPowHom_def, peanoQuotientLift_peanoGen]

/-- `peanoQuotientPowHom ω h` maps `φ • peanoGen F (ω ^ p)` to `φ • peanoGen F (ω ^ q)`. -/
@[simp, grind =]
theorem peanoQuotientPowHom_smul_peanoGen {F : Type u} (ω : FreeMonoid F) {q p : ℕ}
    (h : q ∣ p) (φ : FreeMonoid F) :
    peanoQuotientPowHom ω h (φ • peanoGen F (ω ^ p)) = φ • peanoGen F (ω ^ q) := by
  rw [hom_map_smul, peanoQuotientPowHom_peanoGen]

/-- For `q ∣ p`, `peanoQuotientPowHom ω h` is surjective. -/
theorem peanoQuotientPowHom_surjective {F : Type u} (ω : FreeMonoid F) {q p : ℕ} (h : q ∣ p) :
    Function.Surjective (peanoQuotientPowHom ω h) := fun y ↦ by
  obtain ⟨φ, rfl⟩ := exists_smul_peanoGen y
  exact ⟨φ • peanoGen F (ω ^ p), peanoQuotientPowHom_smul_peanoGen ω h φ⟩

/-- First isomorphism realization of `PeanoQuotient F (ω ^ q)` as a quotient of `P/ω^p`. -/
noncomputable def peanoQuotientPowQuotientEquiv {F : Type u} (ω : FreeMonoid F) {q p : ℕ}
    (h : q ∣ p) :
    (Congruence.ker (peanoQuotientPowHom ω h)).Quotient ≃[unaryLanguage F]
      PeanoQuotient F (ω ^ q) :=
  Congruence.quotientKerEquivOfSurjective (peanoQuotientPowHom ω h)
    (peanoQuotientPowHom_surjective ω h)

/-- Defining word `f * g * h` over `Fin 3` (`0, 1, 2`) for Figure 3 (`Peano/fgh`). -/
def triangleWord : FreeMonoid (Fin 3) := FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2

/-- Definitional unfolding of `triangleWord`. -/
theorem triangleWord_def :
    triangleWord = FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 := by rfl

/-- Defining word `(f * g * h)^2` over `Fin 3` for Figure 2 (`Peano/(fgh)^2`). -/
def hexagonWord : FreeMonoid (Fin 3) := triangleWord ^ 2

/-- Definitional unfolding of `hexagonWord`. -/
theorem hexagonWord_def : hexagonWord = triangleWord ^ 2 := by rfl

/-- `hexagonWord` fixes `peanoGen (Fin 3) triangleWord`. -/
theorem hexagonWord_smul_triangleGen :
    hexagonWord • peanoGen (Fin 3) triangleWord = peanoGen (Fin 3) triangleWord := by
  rw [hexagonWord_def, pow_smul_peanoGen]

/-- Canonical quotient epimorphism `Peano/(fgh)^2 → Peano/fgh` relating Figures 2 and 3. -/
def hexagonToTriangleHom :
    PeanoQuotient (Fin 3) hexagonWord →[unaryLanguage (Fin 3)]
      PeanoQuotient (Fin 3) triangleWord :=
  peanoQuotientLift (peanoGen (Fin 3) triangleWord) hexagonWord_smul_triangleGen

/-- Definitional unfolding of `hexagonToTriangleHom`. -/
theorem hexagonToTriangleHom_def :
    hexagonToTriangleHom =
      peanoQuotientLift (peanoGen (Fin 3) triangleWord) hexagonWord_smul_triangleGen := by rfl

/-- `hexagonToTriangleHom` maps the hexagon generator to the triangle generator. -/
@[simp, grind =]
theorem hexagonToTriangleHom_peanoGen :
    hexagonToTriangleHom (peanoGen (Fin 3) hexagonWord) = peanoGen (Fin 3) triangleWord := by
  rw [hexagonToTriangleHom_def, peanoQuotientLift_peanoGen]

/-- `hexagonToTriangleHom` is surjective (`Peano/fgh` is a quotient of `Peano/(fgh)^2`). -/
theorem hexagonToTriangleHom_surjective : Function.Surjective hexagonToTriangleHom := fun y ↦ by
  obtain ⟨φ, rfl⟩ := exists_smul_peanoGen y
  exact ⟨φ • peanoGen (Fin 3) hexagonWord, by rw [hom_map_smul, hexagonToTriangleHom_peanoGen]⟩

/-- `hexagonToTriangleHom` is a proper quotient (not injective). -/
theorem hexagonToTriangleHom_not_injective : ¬ Function.Injective hexagonToTriangleHom := by
  intro hinj
  have hmap : hexagonToTriangleHom (triangleWord • peanoGen (Fin 3) hexagonWord) =
      hexagonToTriangleHom (peanoGen (Fin 3) hexagonWord) := by
    rw [hom_map_smul, hexagonToTriangleHom_peanoGen, peanoQuotient_rel]
  obtain ⟨n, hn⟩ := smul_peanoGen_eq_self (hinj hmap)
  have hlen := congrArg (fun w : FreeMonoid (Fin 3) ↦ w.toList.length) hn
  rw [hexagonWord_def, toList_length_pow_aux, toList_length_pow_aux,
    (show triangleWord.toList.length = 3 by simp [triangleWord_def])] at hlen
  omega

/-- A word `ω : FreeMonoid F` is *primitive* when `ω ≠ 1` and `ω = u ^ k` forces `k = 1`. -/
def IsPrimitiveWord {F : Type u} (ω : FreeMonoid F) : Prop :=
  ω ≠ 1 ∧ ∀ (u : FreeMonoid F) (k : ℕ), ω = u ^ k → k = 1

/-- Definitional unfolding of `IsPrimitiveWord`. -/
theorem isPrimitiveWord_def {F : Type u} (ω : FreeMonoid F) :
    IsPrimitiveWord ω = (ω ≠ 1 ∧ ∀ (u : FreeMonoid F) (k : ℕ), ω = u ^ k → k = 1) := by rfl

/-- Characterization of `IsPrimitiveWord ω`. -/
@[simp, grind =]
theorem isPrimitiveWord_iff {F : Type u} {ω : FreeMonoid F} :
    IsPrimitiveWord ω ↔ ω ≠ 1 ∧ ∀ (u : FreeMonoid F) (k : ℕ), ω = u ^ k → k = 1 := by rfl

/-- For primitive `ω`, every closed and balanced congruence on `PeanoQuotient F ω` is `⊥`. -/
theorem eq_bot_of_isClosed_isBalanced_of_isPrimitiveWord {F : Type u} {ω : FreeMonoid F}
    (hprim : IsPrimitiveWord ω) {θ : (unaryLanguage F).Congruence (PeanoQuotient F ω)}
    (hc : IsClosedCongruence θ) (hb : IsBalancedCongruence θ) : θ = ⊥ := by
  classical
  obtain ⟨hω1, hpow1⟩ := isPrimitiveWord_iff.mp hprim
  let _ : IsSemiPeano (unaryLanguage F) θ.Quotient := (isSemiPeano_quotient_iff θ).mpr ⟨hc, hb⟩
  set c : θ.Quotient := θ.quotMk (peanoGen F ω)
  have hωc : ω • c = c := by rw [← hom_map_smul, peanoQuotient_rel]
  have hωlen : 0 < ω.toList.length := List.length_pos_of_ne_nil fun h ↦ hω1 (FreeMonoid.ext h)
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ u : FreeMonoid F, u.toList.length = m ∧ u • c = c :=
    ⟨ω.toList.length, hωlen, ω, rfl, hωc⟩
  obtain ⟨hm₀_pos, u, hu_len, hu_fix⟩ := Nat.find_spec hex
  have hdiv_pow : ∀ φ : FreeMonoid F, φ • c = c → ∃ k : ℕ, φ = u ^ k := by
    suffices ∀ (l : ℕ) (φ : FreeMonoid F), φ.toList.length = l → φ • c = c →
        ∃ k : ℕ, φ = u ^ k from fun φ hφ ↦ this φ.toList.length φ rfl hφ
    intro l; induction l using Nat.strong_induction_on with | ind l ih =>
    intro φ hl hφ
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · exact ⟨0, FreeMonoid.ext (List.eq_nil_of_length_eq_zero hl)⟩
    · have hle : Nat.find hex ≤ l := by
        by_contra hlt; exact Nat.find_min hex (Nat.lt_of_not_ge hlt) ⟨hl_pos, φ, hl, hφ⟩
      obtain ⟨hpref, hdiv⟩ :=
        prefix_of_smul_eq (hu_fix.trans hφ.symm) (hu_len.trans_le (hl ▸ hle))
      have hlt_len : (wordPrefixDiv u φ).toList.length < l := by
        rw [length_wordPrefixDiv hpref, hl, hu_len]; exact Nat.sub_lt hl_pos hm₀_pos
      obtain ⟨k, hk⟩ := ih _ hlt_len (wordPrefixDiv u φ) rfl hdiv.symm
      exact ⟨k + 1, by rw [← mul_wordPrefixDiv hpref, hk, ← pow_succ']⟩
  obtain ⟨k₀, hk₀⟩ := hdiv_pow ω hωc
  have hu_eq : u = ω := by have hk1 := hpow1 u k₀ hk₀; subst hk1; simpa using hk₀.symm
  refine le_bot_iff.mp fun x y hxy ↦ ?_
  obtain ⟨φ, rfl⟩ := exists_smul_peanoGen x; obtain ⟨ψ, rfl⟩ := exists_smul_peanoGen y
  rw [Congruence.bot_rel]
  exact smul_peanoGen_eq_of_smul_eq_of_pow (fun χ hχ ↦ hu_eq ▸ hdiv_pow χ hχ)
    (by rw [← hom_map_smul, ← hom_map_smul]; exact θ.quotMk_eq_iff.mpr hxy)

/-- For primitive `ω`, every surjective homomorphism from `PeanoQuotient F ω` onto a semi-Peano
algebra is bijective. -/
theorem bijective_of_surjective_isSemiPeano_of_isPrimitiveWord {F : Type u} {ω : FreeMonoid F}
    (hprim : IsPrimitiveWord ω) {V : Type w} [(unaryLanguage F).Structure V]
    [IsSemiPeano (unaryLanguage F) V] {Φ : PeanoQuotient F ω →[unaryLanguage F] V}
    (hsurj : Function.Surjective Φ) : Function.Bijective Φ := by
  refine ⟨fun x y hxy ↦ ?_, hsurj⟩
  obtain ⟨hc, hb⟩ := (isSemiPeano_of_surjective_iff hsurj).mp inferInstance
  have hker : Congruence.ker Φ x y := (Congruence.ker_rel Φ).mpr hxy
  rwa [eq_bot_of_isClosed_isBalanced_of_isPrimitiveWord hprim hc hb, Congruence.bot_rel] at hker

/-- Defining word `f * g^2 * f^2` over `Bool` (`f = false, g = true`) for Figure 1. -/
def pentagonWord : FreeMonoid Bool :=
  FreeMonoid.of false * FreeMonoid.of true ^ 2 * FreeMonoid.of false ^ 2

/-- Definitional unfolding of `pentagonWord`. -/
theorem pentagonWord_def :
    pentagonWord = FreeMonoid.of false * FreeMonoid.of true ^ 2 * FreeMonoid.of false ^ 2 := by
  rfl

/-- `pentagonWord` (`f * g^2 * f^2`) is primitive. -/
theorem isPrimitiveWord_pentagonWord : IsPrimitiveWord pentagonWord := by
  rw [isPrimitiveWord_iff]
  have hlist : pentagonWord.toList = [false, true, true, false, false] := by
    simp [pentagonWord_def, sq]
  refine ⟨fun h1 ↦ (by have h := congrArg FreeMonoid.toList h1; rw [hlist] at h; cases h), ?_⟩
  intro u k hk
  have hlen : 5 = k * u.toList.length := by
    have h := congrArg (fun w : FreeMonoid Bool ↦ w.toList.length) hk
    rwa [hlist, toList_length_pow_aux] at h
  rcases hm : u.toList.length with _ | _ | m
  · rw [hm] at hlen; omega
  · rw [hm] at hlen; obtain rfl : k = 5 := by omega
    rcases hu : u.toList with _ | ⟨b, _ | _⟩
    · simp [hu] at hm
    · have hl := congrArg FreeMonoid.toList hk
      rw [hlist, FreeMonoid.ext hu] at hl; cases b <;> simp [pow_succ] at hl
    · simp [hu] at hm
  · rw [hm] at hlen
    rcases k with _ | _ | _ | k
    · omega
    · rfl
    · omega
    · nlinarith

/-- Every closed and balanced congruence on `PeanoQuotient Bool pentagonWord` equals `⊥`. -/
theorem eq_bot_of_isClosed_isBalanced_pentagon
    {θ : (unaryLanguage Bool).Congruence (PeanoQuotient Bool pentagonWord)}
    (hc : IsClosedCongruence θ) (hb : IsBalancedCongruence θ) : θ = ⊥ :=
  eq_bot_of_isClosed_isBalanced_of_isPrimitiveWord isPrimitiveWord_pentagonWord hc hb

/-- Every surjective homomorphism from `PeanoQuotient Bool pentagonWord` onto any semi-Peano
algebra is bijective. -/
theorem pentagon_surjective_hom_bijective {V : Type w} [(unaryLanguage Bool).Structure V]
    [IsSemiPeano (unaryLanguage Bool) V]
    {Φ : PeanoQuotient Bool pentagonWord →[unaryLanguage Bool] V}
    (hsurj : Function.Surjective Φ) : Function.Bijective Φ :=
  bijective_of_surjective_isSemiPeano_of_isPrimitiveWord isPrimitiveWord_pentagonWord hsurj

/-- `PeanoQuotient Bool pentagonWord` is nontrivial. -/
theorem nontrivial_peanoQuotient_pentagon : Nontrivial (PeanoQuotient Bool pentagonWord) := by
  refine ⟨⟨peanoGen Bool pentagonWord, FreeMonoid.of false • peanoGen Bool pentagonWord, ?_⟩⟩
  intro hEq; obtain ⟨n, hn⟩ := smul_peanoGen_eq_self hEq.symm
  have hlen := congrArg (fun w : FreeMonoid Bool ↦ w.toList.length) hn
  rw [toList_length_pow_aux, (show pentagonWord.toList.length = 5 by simp [pentagonWord_def, sq]),
    (show (FreeMonoid.of false).toList.length = 1 from rfl)] at hlen
  omega

/-- Outside `SP`, `PeanoQuotient Bool pentagonWord` has non-semi-Peano congruence `⊤ ≠ ⊥`. -/
theorem pentagon_top_congruence_ne_bot_and_not_semiPeano :
    (⊤ : (unaryLanguage Bool).Congruence (PeanoQuotient Bool pentagonWord)) ≠ ⊥ ∧
      ¬ IsSemiPeano (unaryLanguage Bool)
        (⊤ : (unaryLanguage Bool).Congruence (PeanoQuotient Bool pentagonWord)).Quotient := by
  have _ : Nontrivial (PeanoQuotient Bool pentagonWord) := nontrivial_peanoQuotient_pentagon
  refine ⟨(Congruence.bot_ne_top_iff.mpr inferInstance).symm, fun hSP ↦ ?_⟩
  obtain ⟨_, hb⟩ := (isSemiPeano_quotient_iff
    (⊤ : (unaryLanguage Bool).Congruence (PeanoQuotient Bool pentagonWord))).mp hSP
  cases hb.eq_of_funMap (L := unaryLanguage Bool) (n := 1) false true
    (x := fun _ ↦ peanoGen Bool pentagonWord) (y := fun _ ↦ peanoGen Bool pentagonWord)
    (Congruence.top_rel _ _)

end GraphAndQuotientProperties

/-! ### Boundary Counterexamples and Repaired Characterizations (`README.md#formalization-notes`) -/

section SourceErrataCounterexamples

private lemma equiv_map_smul {F : Type u} {U : Type w} {V : Type w'}
    [(unaryLanguage F).Structure U] [(unaryLanguage F).Structure V]
    (e : U ≃[unaryLanguage F] V) (φ : FreeMonoid F) (u : U) : e (φ • u) = φ • e u :=
  hom_map_smul e.toHom φ u

/-- Erratum 1a: Over any signature with no function symbols, every structure is semi-Peano. -/
theorem subsingleton_isSemiPeano_of_isEmpty_functions {L : Language.{u, v}} {A : Type w}
    [L.Structure A] [∀ n, IsEmpty (L.Functions n)] : IsSemiPeano L A where
  inj_pair f _ _ _ _ := isEmptyElim f

/-- Canonical structure on `Unit` over `Language.empty`. -/
@[instance_reducible]
def unitEmptyLanguageStructure : Language.empty.Structure Unit where
  funMap f _ := isEmptyElim f
  RelMap r _ := isEmptyElim r

/-- Definitional unfolding of `unitEmptyLanguageStructure`. -/
theorem unitEmptyLanguageStructure_def :
    unitEmptyLanguageStructure =
      { funMap := fun f _ ↦ isEmptyElim f, RelMap := fun r _ ↦ isEmptyElim r } := by rfl

section EmptyLangUnit
/-- Local `Language.empty.Structure Unit` instance for `EmptyLangUnit`. -/
local instance instStructureUnitEmptyLanguage : Language.empty.Structure Unit :=
  unitEmptyLanguageStructure

/-- Concrete 1-element semi-Peano algebra over `Language.empty` with zero operations. -/
theorem unit_emptyLanguage_isSemiPeano :
    IsSemiPeano Language.empty Unit ∧ Subsingleton Unit ∧ Nonempty Unit ∧
      ¬ Nonempty (Σ k, Language.empty.Functions k) :=
  ⟨subsingleton_isSemiPeano_of_isEmpty_functions, inferInstance, ⟨()⟩,
    fun ⟨⟨_, f⟩⟩ ↦ isEmptyElim f⟩
end EmptyLangUnit

/-- Mono-unary structure `(ℕ; Nat.succ)` over `unaryLanguage Unit`. -/
@[instance_reducible]
def natSuccStructure : (unaryLanguage Unit).Structure ℕ := mkUnaryStructure fun _ ↦ Nat.succ

/-- Definitional unfolding of `natSuccStructure`. -/
theorem natSuccStructure_def :
    natSuccStructure = mkUnaryStructure (fun _ : Unit ↦ Nat.succ) := by rfl

section NatSuccCounterexample
/-- Local `(unaryLanguage Unit).Structure ℕ` instance for `(ℕ; Nat.succ)`. -/
local instance instStructureNatSucc : (unaryLanguage Unit).Structure ℕ := natSuccStructure

/-- Erratum 1b: `(ℕ; Nat.succ)` is a nontrivial mono-unary semi-Peano algebra that is infinite. -/
theorem infinite_monounary_isSemiPeano :
    IsSemiPeano (unaryLanguage Unit) ℕ ∧ Nontrivial ℕ ∧
      Subsingleton (Σ k, (unaryLanguage Unit).Functions k) ∧
      (∀ n, (unaryLanguage Unit).Functions n → n = 1) ∧ ¬ Finite ℕ := by
  refine ⟨isSemiPeano_mkUnaryStructure (fun _ ↦ Nat.succ) fun h ↦ ⟨rfl, Nat.succ.inj h⟩,
    inferInstance, ⟨fun ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ ↦ ?_⟩, fun _ f ↦ unary_arity_eq_one f,
    not_finite_iff_infinite.mpr inferInstance⟩
  obtain rfl := unary_arity_eq_one f₁; obtain rfl := unary_arity_eq_one f₂
  cases f₁; cases f₂; rfl
end NatSuccCounterexample

/-- Erratum 2a: When `F` is nontrivial and `U` is nonempty, `⊤` is not balanced. -/
theorem top_not_isBalancedCongruence_of_nontrivial {F : Type u} {U : Type w}
    [(unaryLanguage F).Structure U] [Nontrivial F] [Nonempty U] :
    ¬ IsBalancedCongruence (⊤ : (unaryLanguage F).Congruence U) := by
  intro hb; obtain ⟨f, g, hfg⟩ := exists_pair_ne F; obtain ⟨u₀⟩ := ‹Nonempty U›
  exact hfg (hb.eq_of_funMap (L := unaryLanguage F) (n := 1) f g
    (x := fun _ ↦ u₀) (y := fun _ ↦ u₀) (Congruence.top_rel _ _))

/-- Erratum 2b: On `(unaryLanguage Bool).Term Unit`, `sInf ∅ = ⊤` is closed yet not balanced. -/
theorem empty_sInf_not_isBalancedCongruence :
    (∀ θ ∈ (∅ : Set ((unaryLanguage Bool).Congruence ((unaryLanguage Bool).Term Unit))),
      IsClosedCongruence θ ∧ IsBalancedCongruence θ) ∧
    IsClosedCongruence
      (sInf (∅ : Set ((unaryLanguage Bool).Congruence ((unaryLanguage Bool).Term Unit)))) ∧
    ¬ IsBalancedCongruence
      (sInf (∅ : Set ((unaryLanguage Bool).Congruence ((unaryLanguage Bool).Term Unit)))) :=
  ⟨fun _ h ↦ False.elim h, isClosedCongruence_sInf fun _ h ↦ False.elim h,
    by rw [sInf_empty]; exact top_not_isBalancedCongruence_of_nontrivial⟩

/-- Erratum 2c: `spConGen` of a clash pair equals `⊤` and is not balanced. -/
theorem spConGen_clash_eq_top_and_not_balanced :
    spConGen (L := unaryLanguage Bool)
      ({(FreeMonoid.of false • Term.var (), FreeMonoid.of true • Term.var ())} :
        Set ((unaryLanguage Bool).Term Unit × (unaryLanguage Bool).Term Unit)) = ⊤ ∧
    ¬ IsBalancedCongruence (spConGen (L := unaryLanguage Bool)
      ({(FreeMonoid.of false • Term.var (), FreeMonoid.of true • Term.var ())} :
        Set ((unaryLanguage Bool).Term Unit × (unaryLanguage Bool).Term Unit))) := by
  set R : Set ((unaryLanguage Bool).Term Unit × (unaryLanguage Bool).Term Unit) :=
    {(FreeMonoid.of false • Term.var (), FreeMonoid.of true • Term.var ())}
  have htop : spConGen (L := unaryLanguage Bool) R = ⊤ := by
    rw [spConGen_def]
    suffices {θ : (unaryLanguage Bool).Congruence ((unaryLanguage Bool).Term Unit) |
        IsClosedCongruence θ ∧ IsBalancedCongruence θ ∧ ∀ p ∈ R, θ p.1 p.2} = ∅ by
      rw [this, sInf_empty]
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hb, hR⟩; cases hb.eq_of_funMap (L := unaryLanguage Bool) (n := 1) false true
      (x := fun _ ↦ Term.var ()) (y := fun _ ↦ Term.var ()) (hR _ rfl)
  exact ⟨htop, htop ▸ top_not_isBalancedCongruence_of_nontrivial⟩

/-- Erratum 3a: On `(unaryLanguage Bool).Term Unit`, `UnaryOrbitRel` is not transitive. -/
theorem not_isTrans_orbitRel_termBool :
    ¬ IsTrans ((unaryLanguage Bool).Term Unit) (UnaryOrbitRel (F := Bool)) := fun htr ↦ by
  obtain ⟨φ, hxz | hzx⟩ := unaryOrbitRel_iff.mp (htr.trans
    (FreeMonoid.of false • Term.var ()) (Term.var ()) (FreeMonoid.of true • Term.var ())
    (unaryOrbitRel_iff.mpr ⟨FreeMonoid.of false, Or.inr rfl⟩)
    (unaryOrbitRel_iff.mpr ⟨FreeMonoid.of true, Or.inl rfl⟩))
  · rw [← mul_smul_unary] at hxz
    have hw := congrArg FreeMonoid.toList (smul_var_injective hxz).1
    rcases hφ : φ.toList with _ | ⟨_, _ | _⟩ <;> simp [hφ] at hw
  · rw [← mul_smul_unary] at hzx
    have hw := congrArg FreeMonoid.toList (smul_var_injective hzx).1
    rcases hφ : φ.toList with _ | ⟨_, _ | _⟩ <;> simp [hφ] at hw

/-- On `(unaryLanguage Bool).Term Unit`, `UnaryOrbitRel` is not an equivalence relation. -/
theorem not_equivalence_orbitRel_termBool :
    ¬ Equivalence (UnaryOrbitRel (F := Bool) (U := (unaryLanguage Bool).Term Unit)) :=
  fun heqv ↦ not_isTrans_orbitRel_termBool heqv.isTrans

/-- Three-element mono-unary structure on `Fin 3` mapping every element to `2`. -/
@[instance_reducible]
def fin3ConstTwoStructure : (unaryLanguage Unit).Structure (Fin 3) := mkUnaryStructure fun _ _ ↦ 2

/-- Definitional unfolding of `fin3ConstTwoStructure`. -/
theorem fin3ConstTwoStructure_def :
    fin3ConstTwoStructure = mkUnaryStructure (fun _ (_ : Fin 3) ↦ (2 : Fin 3)) := by rfl

section Fin3ConstTwoCounterexample
/-- Local `(unaryLanguage Unit).Structure (Fin 3)` instance for `(Fin 3; const 2)`. -/
local instance instStructureFin3ConstTwo : (unaryLanguage Unit).Structure (Fin 3) :=
  fin3ConstTwoStructure

/-- Erratum 3b: On `(Fin 3; const 2)`, `UnaryOrbitRel` is not transitive. -/
theorem not_isTrans_orbitRel_fin3 :
    ¬ IsTrans (Fin 3) (UnaryOrbitRel (F := Unit)) := by
  have hsmul : ∀ (φ : FreeMonoid Unit) (u : Fin 3), φ • u = u ∨ φ • u = 2 := fun φ u ↦ by
    induction φ using FreeMonoid.inductionOn' with
    | one => exact Or.inl rfl
    | of_mul _ _ _ => right; rw [mul_smul_unary, of_smul_unary]; rfl
  intro htr
  obtain ⟨φ, h01 | h10⟩ := unaryOrbitRel_iff.mp (htr.trans (0 : Fin 3) 2 1
    (unaryOrbitRel_iff.mpr ⟨FreeMonoid.of (), Or.inl rfl⟩)
    (unaryOrbitRel_iff.mpr ⟨FreeMonoid.of (), Or.inr rfl⟩))
  · rcases hsmul φ 0 with h | h <;> omega
  · rcases hsmul φ 1 with h | h <;> omega

/-- On `(Fin 3; const 2)`, `UnaryOrbitRel` is not an equivalence relation. -/
theorem not_equivalence_orbitRel_fin3 :
    ¬ Equivalence (UnaryOrbitRel (F := Unit) (U := Fin 3)) :=
  fun heqv ↦ not_isTrans_orbitRel_fin3 heqv.isTrans
end Fin3ConstTwoCounterexample

/-- Mono-unary successor structure `(ℤ; (· + 1))` over `unaryLanguage Unit`. -/
@[instance_reducible]
def intSuccStructure : (unaryLanguage Unit).Structure ℤ := mkUnaryStructure fun _ z ↦ z + 1

/-- Definitional unfolding of `intSuccStructure`. -/
theorem intSuccStructure_def :
    intSuccStructure = mkUnaryStructure (fun _ (z : ℤ) ↦ z + 1) := by rfl

section IntSuccCounterexample
/-- Local `(unaryLanguage Unit).Structure ℤ` instance for `(ℤ; (· + 1))`. -/
local instance instStructureIntSucc : (unaryLanguage Unit).Structure ℤ := intSuccStructure

private theorem intSucc_smul_eq (φ : FreeMonoid Unit) (z : ℤ) :
    φ • z = z + (φ.toList.length : ℤ) := by
  induction φ using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul f ψ ih =>
    rw [mul_smul_unary, of_smul_unary]
    change (ψ • z) + 1 = z + ((FreeMonoid.of f * ψ).toList.length : ℤ)
    rw [ih]; simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.length_cons, Nat.cast_add, Nat.cast_one]; omega

private theorem intSucc_orbit_zero (z : ℤ) :
    (∃ φ : FreeMonoid Unit, φ • (0 : ℤ) = z) ∨ (∃ φ : FreeMonoid Unit, φ • z = 0) := by
  rcases le_or_gt 0 z with hz | hz
  · refine Or.inl ⟨(FreeMonoid.of ()) ^ z.toNat, ?_⟩
    rw [intSucc_smul_eq, toList_length_pow_aux,
      show (FreeMonoid.of ()).toList.length = 1 from rfl, mul_one, zero_add]
    exact Int.toNat_of_nonneg hz
  · refine Or.inr ⟨(FreeMonoid.of ()) ^ (-z).toNat, ?_⟩
    rw [intSucc_smul_eq, toList_length_pow_aux,
      show (FreeMonoid.of ()).toList.length = 1 from rfl, mul_one]
    have := Int.toNat_of_nonneg (by omega : 0 ≤ -z); omega

/-- `(ℤ; (· + 1))` is a mono-unary semi-Peano algebra. -/
theorem isSemiPeano_intSucc : IsSemiPeano (unaryLanguage Unit) ℤ :=
  isSemiPeano_mkUnaryStructure (fun _ z ↦ z + 1) fun h ↦ ⟨rfl, by omega⟩

/-- Erratum 4a: `(ℤ; (· + 1))` is not cyclic. -/
theorem not_isCyclicUnary_intSucc : ¬ IsCyclicUnary (F := Unit) ℤ := by
  intro hcyc; obtain ⟨a, ha⟩ := isCyclicUnary_iff_exists_smul.mp hcyc
  obtain ⟨φ, hφ⟩ := ha (a - 1); rw [intSucc_smul_eq] at hφ; omega

/-- Erratum 4b: `(ℤ; (· + 1))` is coproduct-irreducible despite not being cyclic. -/
theorem isCoprodIrreducible_intSucc : IsCoprodIrreducible (F := Unit) ℤ := by
  rw [isCoprodIrreducible_def]; intro U V _ _ ⟨e⟩
  rcases he0 : e 0 with u₀ | v₀
  · refine Or.inr ⟨fun v ↦ ?_⟩
    rcases intSucc_orbit_zero (e.symm (Sum.inr v)) with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
    · have h1 := congrArg e hφ
      rw [equiv_map_smul, he0, smul_inl, e.apply_symm_apply] at h1; cases h1
    · have h1 := congrArg e hφ
      rw [equiv_map_smul, e.apply_symm_apply, smul_inr, he0] at h1; cases h1
  · refine Or.inl ⟨fun u ↦ ?_⟩
    rcases intSucc_orbit_zero (e.symm (Sum.inl u)) with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
    · have h1 := congrArg e hφ
      rw [equiv_map_smul, he0, smul_inr, e.apply_symm_apply] at h1; cases h1
    · have h1 := congrArg e hφ
      rw [equiv_map_smul, e.apply_symm_apply, smul_inl, he0] at h1; cases h1

/-- Erratum 4c: `(ℤ; (· + 1))` has no minimal generating set. -/
theorem intSucc_no_minimal_generating_set (A : Set ℤ)
    (hA : Substructure.closure (unaryLanguage Unit) A = ⊤) :
    ∃ a ∈ A, Substructure.closure (unaryLanguage Unit) (A \ {a}) = ⊤ := by
  obtain ⟨a, ha, _, _⟩ := (mem_closure_unary_iff A 0).mp (hA ▸ Substructure.mem_top 0)
  obtain ⟨b, hb, φ, hφ⟩ :=
    (mem_closure_unary_iff A (a - 1)).mp (hA ▸ Substructure.mem_top (a - 1))
  rw [intSucc_smul_eq] at hφ
  have hb_mem : b ∈ A \ {a} := ⟨hb, fun hba : b = a ↦ by omega⟩
  have ha_cl : a ∈ Substructure.closure (unaryLanguage Unit) (A \ {a}) := by
    refine (mem_closure_unary_iff (A \ {a}) a).mpr ⟨b, hb_mem, FreeMonoid.of () * φ, ?_⟩
    rw [intSucc_smul_eq]; simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.singleton_append, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
  refine ⟨a, ha, top_unique (hA ▸ Substructure.closure_le.mpr fun z hz ↦ ?_)⟩
  by_cases hza : z = a
  · exact hza ▸ ha_cl
  · exact Substructure.subset_closure ⟨hz, hza⟩

/-- `(ℤ; (· + 1))` admits no `IsMinimalGeneratingSet`. -/
theorem not_isMinimalGeneratingSet_intSucc (A : Set ℤ) :
    ¬ IsMinimalGeneratingSet (unaryLanguage Unit) A := by
  intro hmin
  obtain ⟨hgen, hsub⟩ := isMinimalGeneratingSet_iff.mp hmin
  obtain ⟨a, ha, hdiff⟩ := intSucc_no_minimal_generating_set A (isGeneratingSet_iff.mp hgen)
  have hEq : A \ {a} = A := hsub (A \ {a}) Set.sdiff_subset (isGeneratingSet_iff.mpr hdiff)
  have ha' : a ∈ A \ {a} := hEq.symm ▸ ha
  exact ha'.2 rfl
end IntSuccCounterexample

end SourceErrataCounterexamples

end Papers.arxiv_2306_12429
