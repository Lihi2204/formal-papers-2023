module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import PaperLib.Algebra.NonAssociative.MultiplicationAlgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2301_00388.KantorAlgebras
public import TauCeti.RingTheory.Jacobson.NonUnital

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Subsection 2.2: The Multiplication Algebra of $W_2$

Formalization of Subsection 2.2 of *Conservative algebras of $2$-dimensional algebras, V*
(`arXiv:2301.00388v1`, lines 727–943) by Ivan Kaygorodov, Dolores Martín Barquero, and
Cándido Martín González, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_00388.w2_e0_mul_e0` .. `w2_e5_mul_e5`, `w2_e3_mul_all`: multiplication table
  of $W_2(R)$ over any commutative ring $R$.
- `Papers.arxiv_2301_00388.w2_stronglyConnected_of_three_ne_zero`: strong connectedness of the
  basis graph of $W_2(\mathbb{F})$ when $\mathrm{char}(\mathbb{F}) \neq 3$.
- `Papers.arxiv_2301_00388.w2Char3Ideal`, `w2_char3_ideal`: $5$-dimensional ideal in char $3$.
- `Papers.arxiv_2301_00388.nilpotent_twoSidedIdeal_le_jacobson`,
  `nilpotent_twoSidedIdeal_le_nonUnitalJacobson`, `jacobson_le_ker_of_semisimple`: Remark
  `\label{fooo}`.
- `Papers.arxiv_2301_00388.w2_mulAlg_eq_top_and_isSimple`: Theorem `\label{siri}`, (A)–(B).
- `Papers.arxiv_2301_00388.w2Char3TraceRadical`, `w2Char3Subalgebra`, `w2_char3_structure`:
  Theorem `\label{siri}`, case (C) ($\mathrm{char}(\mathbb{F}) = 3$).
-/

public section

namespace Papers.arxiv_2301_00388

open NonAssocAlgebra

/-! ### 1. Multiplication table, basis graph, and characteristic-3 ideal of $W_2$ -/

section W2Table
variable {R : Type*} [CommRing R]

theorem w2_e0_mul_e0 : w2Basis R 0 * w2Basis R 0 = -w2Basis R 0 := by ext i; fin_cases i <;> simp
theorem w2_e0_mul_e1 : w2Basis R 0 * w2Basis R 1 = (-3 : R) • w2Basis R 1 := by
  ext i; fin_cases i <;> simp
theorem w2_e0_mul_e2 : w2Basis R 0 * w2Basis R 2 = w2Basis R 2 := by ext i; fin_cases i <;> simp
theorem w2_e0_mul_e3 : w2Basis R 0 * w2Basis R 3 = (3 : R) • w2Basis R 3 := by
  ext i; fin_cases i <;> simp
theorem w2_e0_mul_e4 : w2Basis R 0 * w2Basis R 4 = -w2Basis R 4 := by ext i; fin_cases i <;> simp
theorem w2_e0_mul_e5 : w2Basis R 0 * w2Basis R 5 = w2Basis R 5 := by ext i; fin_cases i <;> simp
theorem w2_e1_mul_e0 : w2Basis R 1 * w2Basis R 0 = (3 : R) • w2Basis R 1 := by
  ext i; fin_cases i <;> simp
theorem w2_e1_mul_e1 : w2Basis R 1 * w2Basis R 1 = 0 := by ext i; fin_cases i <;> simp
theorem w2_e1_mul_e2 : w2Basis R 1 * w2Basis R 2 = (2 : R) • w2Basis R 0 := by
  ext i; fin_cases i <;> simp
theorem w2_e1_mul_e3 : w2Basis R 1 * w2Basis R 3 = w2Basis R 2 := by ext i; fin_cases i <;> simp
theorem w2_e1_mul_e4 : w2Basis R 1 * w2Basis R 4 = 0 := by ext i; fin_cases i <;> simp
theorem w2_e1_mul_e5 : w2Basis R 1 * w2Basis R 5 = -w2Basis R 4 := by ext i; fin_cases i <;> simp
theorem w2_e2_mul_e0 : w2Basis R 2 * w2Basis R 0 = (-2 : R) • w2Basis R 2 := by
  ext i; fin_cases i <;> simp
theorem w2_e2_mul_e1 : w2Basis R 2 * w2Basis R 1 = -w2Basis R 0 := by ext i; fin_cases i <;> simp
theorem w2_e2_mul_e2 : w2Basis R 2 * w2Basis R 2 = (-3 : R) • w2Basis R 3 := by
  ext i; fin_cases i <;> simp
theorem w2_e2_mul_e3 : w2Basis R 2 * w2Basis R 3 = 0 := by ext i; fin_cases i <;> simp
theorem w2_e2_mul_e4 : w2Basis R 2 * w2Basis R 4 = w2Basis R 5 := by ext i; fin_cases i <;> simp
theorem w2_e2_mul_e5 : w2Basis R 2 * w2Basis R 5 = 0 := by ext i; fin_cases i <;> simp
theorem w2_e3_mul_all (j : Fin 6) : w2Basis R 3 * w2Basis R j = 0 := by
  ext i; fin_cases i <;> fin_cases j <;> simp
theorem w2_e4_mul_e0 : w2Basis R 4 * w2Basis R 0 = (-2 : R) • w2Basis R 0 := by
  ext i; fin_cases i <;> simp
theorem w2_e4_mul_e1 : w2Basis R 4 * w2Basis R 1 = (-3 : R) • w2Basis R 1 := by
  ext i; fin_cases i <;> simp
theorem w2_e4_mul_e2 : w2Basis R 4 * w2Basis R 2 = -w2Basis R 2 := by ext i; fin_cases i <;> simp
theorem w2_e4_mul_e3 : w2Basis R 4 * w2Basis R 3 = 0 := by ext i; fin_cases i <;> simp
theorem w2_e4_mul_e4 : w2Basis R 4 * w2Basis R 4 = (-2 : R) • w2Basis R 4 := by
  ext i; fin_cases i <;> simp
theorem w2_e4_mul_e5 : w2Basis R 4 * w2Basis R 5 = -w2Basis R 5 := by ext i; fin_cases i <;> simp
theorem w2_e5_mul_e0 : w2Basis R 5 * w2Basis R 0 = (2 : R) • w2Basis R 2 := by
  ext i; fin_cases i <;> simp
theorem w2_e5_mul_e1 : w2Basis R 5 * w2Basis R 1 = w2Basis R 0 := by ext i; fin_cases i <;> simp
theorem w2_e5_mul_e2 : w2Basis R 5 * w2Basis R 2 = (3 : R) • w2Basis R 3 := by
  ext i; fin_cases i <;> simp
theorem w2_e5_mul_e3 : w2Basis R 5 * w2Basis R 3 = 0 := by ext i; fin_cases i <;> simp
theorem w2_e5_mul_e4 : w2Basis R 5 * w2Basis R 4 = -w2Basis R 5 := by ext i; fin_cases i <;> simp
theorem w2_e5_mul_e5 : w2Basis R 5 * w2Basis R 5 = 0 := by ext i; fin_cases i <;> simp

end W2Table

private theorem basisLe_of_mulRight {F A ι : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A] (b : Module.Basis ι F A)
    {i j k : ι} {c : F} (hc : c ≠ 0) (hmul : b i * b j = c • b k) : basisLe b i k :=
  (basisLe_def b i k).mpr ⟨c⁻¹ • LinearMap.mulRight F (b j),
    SMulMemClass.smul_mem c⁻¹ (mulRight_mem_unitalMulAlg _), by simp [hmul, smul_smul, hc]⟩

private theorem basisLe_of_mulLeft {F A ι : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A] (b : Module.Basis ι F A)
    {i j k : ι} {c : F} (hc : c ≠ 0) (hmul : b j * b i = c • b k) : basisLe b i k :=
  (basisLe_def b i k).mpr ⟨c⁻¹ • LinearMap.mulLeft F (b j),
    SMulMemClass.smul_mem c⁻¹ (mulLeft_mem_unitalMulAlg _), by simp [hmul, smul_smul, hc]⟩

/-- When $\mathrm{char}(\mathbb{F}) \neq 3$, the basis graph of $W_2(\mathbb{F})$ relative to
`w2Basis F` is strongly connected. -/
theorem w2_stronglyConnected_of_three_ne_zero {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    ∀ i j : Fin 6, basisLe (w2Basis F) i j := by
  have hn1F : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h01 := basisLe_of_mulRight (w2Basis F) (neg_ne_zero.mpr h3) w2_e0_mul_e1
  have h12 := basisLe_of_mulRight (w2Basis F) one_ne_zero (by simpa using w2_e1_mul_e3)
  have h23 := basisLe_of_mulRight (w2Basis F) (neg_ne_zero.mpr h3) w2_e2_mul_e2
  have h32 := basisLe_of_mulLeft (w2Basis F) one_ne_zero (by simpa using w2_e1_mul_e3)
  have h20 := basisLe_of_mulRight (w2Basis F) hn1F (by simpa using w2_e2_mul_e1)
  have h04 := basisLe_of_mulRight (w2Basis F) hn1F (by simpa using w2_e0_mul_e4)
  have h45 := basisLe_of_mulLeft (w2Basis F) one_ne_zero (by simpa using w2_e2_mul_e4)
  have h50 := basisLe_of_mulRight (w2Basis F) one_ne_zero (by simpa using w2_e5_mul_e1)
  intro i j
  have h0j : basisLe (w2Basis F) 0 j := by
    fin_cases j <;> first
      | exact basisLe_refl _ 0 | exact h01 | exact basisLe_trans _ h01 h12
      | exact basisLe_trans _ (basisLe_trans _ h01 h12) h23 | exact h04
      | exact basisLe_trans _ h04 h45
  have hi0 : basisLe (w2Basis F) i 0 := by
    fin_cases i <;> first
      | exact basisLe_refl _ 0 | exact basisLe_trans _ h12 h20 | exact h20
      | exact basisLe_trans _ h32 h20 | exact basisLe_trans _ h45 h50 | exact h50
  exact basisLe_trans _ hi0 h0j

/-- In characteristic $3$, the $5$-dimensional ideal
$I = \bigoplus_{i \neq 2} \mathbb{F} e_i$ of $W_2(\mathbb{F})$. -/
noncomputable def w2Char3Ideal (F : Type*) [Field F] : Submodule F (W2 F) :=
  Submodule.span F {w2Basis F 0, w2Basis F 2, w2Basis F 3, w2Basis F 4, w2Basis F 5}

theorem w2Char3Ideal_def (F : Type*) [Field F] : w2Char3Ideal F =
    Submodule.span F {w2Basis F 0, w2Basis F 2, w2Basis F 3, w2Basis F 4, w2Basis F 5} := (rfl)

@[simp] theorem mem_w2Char3Ideal_iff {F : Type*} [Field F] (x : W2 F) :
    x ∈ w2Char3Ideal F ↔ x.toFun 1 = 0 := by
  rw [w2Char3Ideal_def]; constructor
  · intro hx; induction hx using Submodule.span_induction with
    | mem _ hy => rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ ha => simp [ha]
  · intro h1
    rw [show x = x.toFun 0 • w2Basis F 0 + x.toFun 2 • w2Basis F 2 + x.toFun 3 • w2Basis F 3 +
      x.toFun 4 • w2Basis F 4 + x.toFun 5 • w2Basis F 5 by ext i; fin_cases i <;> simp [h1]]
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- In characteristic $3$, `w2Char3Ideal F` is a $5$-dimensional two-sided ideal with
$W_2(\mathbb{F}) = I \oplus \mathbb{F} e_2$, zero-product quotient $W_2(\mathbb{F})/I$, and
non-strongly-connected basis graph. -/
theorem w2_char3_ideal {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    IsTwoSidedIdealSubmodule F (w2Char3Ideal F) ∧ Module.finrank F (w2Char3Ideal F) = 5 ∧
    IsCompl (w2Char3Ideal F) (Submodule.span F {w2Basis F 1}) ∧
    (∀ a b : W2 F, a * b ∈ w2Char3Ideal F) ∧ (¬ ∀ i j : Fin 6, basisLe (w2Basis F) i j) := by
  have hmul : ∀ a b : W2 F, a * b ∈ w2Char3Ideal F := fun a b ↦ by
    rw [mem_w2Char3Ideal_iff, W2.mul_toFun_one]
    linear_combination (-(a.toFun 0 * b.toFun 1) + a.toFun 1 * b.toFun 0 -
      a.toFun 4 * b.toFun 1) * h3
  have hideal : IsTwoSidedIdealSubmodule F (w2Char3Ideal F) :=
    ⟨fun a _ _ ↦ hmul a _, fun _ _ a ↦ hmul _ a⟩
  have hcompl : IsCompl (w2Char3Ideal F) (Submodule.span F {w2Basis F 1}) := by
    rw [isCompl_iff]; constructor
    · rw [disjoint_iff, eq_bot_iff]; intro x hx
      simp only [Submodule.mem_inf, mem_w2Char3Ideal_iff, Submodule.mem_span_singleton] at hx
      rcases hx with ⟨hx1, c, rfl⟩; simp [show c = 0 by simpa using hx1]
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      rw [show x = (x - x.toFun 1 • w2Basis F 1) + x.toFun 1 • w2Basis F 1 from
        (sub_add_cancel _ _).symm]
      exact Submodule.add_mem_sup ((mem_w2Char3Ideal_iff _).mpr (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hdim : Module.finrank F (w2Char3Ideal F) = 5 := by
    have := Module.Finite.of_basis (w2Basis F)
    have h1 : Module.finrank F (Submodule.span F {w2Basis F 1}) = 1 :=
      finrank_span_singleton fun h ↦ by simpa using congrArg (fun x : W2 F ↦ x.toFun 1) h
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (w2Char3Ideal F) (Submodule.span F {w2Basis F 1})
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, h1,
      Module.finrank_eq_card_basis (w2Basis F), Fintype.card_fin] at hsum; omega
  refine ⟨hideal, hdim, hcompl, hmul, fun hsc ↦ ?_⟩
  obtain ⟨T, hT, hT01⟩ := (basisLe_def (w2Basis F) 0 1).mp (hsc 0 1)
  have h1m : w2Basis F 1 ∈ w2Char3Ideal F :=
    hT01 ▸ apply_mem_of_mem_unitalMulAlg hideal hT ((mem_w2Char3Ideal_iff _).mpr (by simp))
  rw [mem_w2Char3Ideal_iff] at h1m; simp at h1m

/-! ### 2. Remark `\label{fooo}`: nilpotent ideals and semisimple quotients -/

section JacobsonRemark

/-- Left-associated product `f 0 * f 1 * ⋯ * f n` of `n + 1` elements in a multiplicative
structure. -/
def nonUnitalFinProd {A : Type*} [Mul A] : ∀ {n : ℕ}, (Fin (n + 1) → A) → A
  | 0, f => f 0
  | _ + 1, f => nonUnitalFinProd (fun i ↦ f i.castSucc) * f (Fin.last _)

@[simp] theorem nonUnitalFinProd_zero {A : Type*} [Mul A] (f : Fin 1 → A) :
    nonUnitalFinProd f = f 0 := (rfl)

@[simp] theorem nonUnitalFinProd_succ {A : Type*} [Mul A] {n : ℕ} (f : Fin (n + 2) → A) :
    nonUnitalFinProd f = nonUnitalFinProd (fun i ↦ f i.castSucc) * f (Fin.last (n + 1)) := (rfl)

private lemma nonUnitalFinProd_snoc {A : Type*} [Mul A] {n : ℕ} (f : Fin (n + 1) → A) (a : A) :
    nonUnitalFinProd (Fin.snoc f a) = nonUnitalFinProd f * a := by
  rw [nonUnitalFinProd_succ, Fin.snoc_last]; congr 1; congr 1; funext i; simp

/-- **Remark `\label{fooo}` (unital nilpotent ideals)**: the Jacobson radical of a unital ring `A`
contains every nilpotent two-sided ideal. -/
theorem nilpotent_twoSidedIdeal_le_jacobson {A : Type*} [Ring A] (I : TwoSidedIdeal A)
    (hI : IsNilpotent I.asIdeal) : I.asIdeal ≤ Ring.jacobson A := by
  intro x hx; refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ?_
  rcases hI with ⟨n, hn⟩
  have hpow : (y * x) ^ n ∈ I.asIdeal ^ n := Ideal.pow_mem_pow (I.mul_mem_left y x hx) n
  rw [hn] at hpow; exact ⟨n, Ideal.mem_bot.mp hpow⟩

private lemma nonUnitalPow_unitization_mem {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (I : TwoSidedIdeal A) (a : A) (ha : a ∈ I) (r : R) (b : A) :
    ∀ k : ℕ, ((r • a + b * a : A) : Unitization R A) ^ (k + 1) ∈
      (Unitization.inr : A → Unitization R A) '' (Submodule.span R
        {x : A | ∃ f : Fin (k + 1) → A, (∀ i, f i ∈ I) ∧ nonUnitalFinProd f = x} :
          Submodule R A) := by
  let P : ℕ → Submodule R A := fun k ↦
    Submodule.span R {x : A | ∃ f : Fin (k + 1) → A, (∀ i, f i ∈ I) ∧ nonUnitalFinProd f = x}
  intro k; induction k with
  | zero => exact ⟨r • a + b * a, add_mem (Submodule.smul_mem _ r (Submodule.subset_span
      ⟨fun _ ↦ a, fun _ ↦ ha, rfl⟩)) (Submodule.subset_span
      ⟨fun _ ↦ b * a, fun _ ↦ I.mul_mem_left b a ha, rfl⟩), by simp⟩
  | succ k ih =>
    rcases ih with ⟨y, hy, hyEq⟩
    have hmul : ∀ u ∈ P k, u * (r • a + b * a) ∈ P (k + 1) := by
      intro u hu; induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨f, hf, rfl⟩
        rw [mul_add, mul_smul_comm]
        exact add_mem (Submodule.smul_mem _ r (Submodule.subset_span ⟨Fin.snoc f a,
          Fin.lastCases (by simpa using ha) (fun j ↦ by simpa using hf j),
          nonUnitalFinProd_snoc f a⟩)) (Submodule.subset_span ⟨Fin.snoc f (b * a),
          Fin.lastCases (by simpa using I.mul_mem_left b a ha) (fun j ↦ by simpa using hf j),
          nonUnitalFinProd_snoc f (b * a)⟩)
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
      | smul s _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ s h
    exact ⟨y * (r • a + b * a), hmul y hy, by rw [pow_succ, ← hyEq, ← Unitization.inr_mul]⟩

/-- **Remark `\label{fooo}` (non-unital nilpotent ideals)**: in a non-unital `R`-algebra `A`,
every nilpotent two-sided ideal `I` (where all `(n + 1)`-fold products vanish) is contained in
`TauCeti.nonUnitalJacobson R A`. -/
theorem nilpotent_twoSidedIdeal_le_nonUnitalJacobson {R A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (I : TwoSidedIdeal A)
    (hI : ∃ n : ℕ, ∀ f : Fin (n + 1) → A, (∀ k, f k ∈ I) → nonUnitalFinProd f = 0) :
    I ≤ TauCeti.nonUnitalJacobson R A := by
  intro a ha; rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul]
  intro r b; rcases hI with ⟨n, hn⟩
  have hmem := nonUnitalPow_unitization_mem I a ha r b n
  rw [show Submodule.span R {x : A | ∃ f : Fin (n + 1) → A,
      (∀ i, f i ∈ I) ∧ nonUnitalFinProd f = x} = ⊥ from by
    rw [eq_bot_iff, Submodule.span_le]; rintro x ⟨f, hf, rfl⟩; simp [hn f hf]] at hmem
  rcases hmem with ⟨y, hy, hyEq⟩; rw [(Submodule.mem_bot R).mp hy, Unitization.inr_zero] at hyEq
  rw [← Unitization.isQuasiregular_inr_iff (R := R), isQuasiregular_iff_isUnit]
  exact IsNilpotent.isUnit_one_add ⟨n + 1, hyEq.symm⟩

/-- **Remark `\label{fooo}` (semisimple quotients, unital)**: if `f : A →+* B` is surjective and
`Ring.jacobson B = ⊥` (e.g. `IsSemisimpleRing B`), then `Ring.jacobson A ≤ RingHom.ker f`. -/
theorem ringJacobson_le_ker_of_surjective {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (hf : Function.Surjective f) (hB : Ring.jacobson B = ⊥) :
    Ring.jacobson A ≤ RingHom.ker f := fun x hx ↦ RingHom.mem_ker.mpr <| Ideal.mem_bot.mp <|
  hB ▸ TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ by
    obtain ⟨a, rfl⟩ := hf y
    simpa [map_add, map_one, map_mul] using
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx a).map f

/-- **Remark `\label{fooo}` (semisimple quotients, non-unital)**: if `f : A →ₙ+* B` is a
surjective non-unital ring homomorphism into a unital ring `B` with `Ring.jacobson B = ⊥`
(in particular `[IsSemisimpleRing B]`), then `TauCeti.nonUnitalJacobson R A` is contained in
the kernel of `f`. -/
theorem jacobson_le_ker_of_semisimple {R A B : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [Ring B]
    (f : A →ₙ+* B) (hf : Function.Surjective f) (hB : Ring.jacobson B = ⊥) :
    ∀ a ∈ TauCeti.nonUnitalJacobson R A, f a = 0 := by
  intro a ha; rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul] at ha
  exact Ideal.mem_bot.mp <| hB ▸ TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr
    fun y ↦ by obtain ⟨b, rfl⟩ := hf y; simpa [isQuasiregular_iff_isUnit] using (ha 0 b).map f

/-- If `Ring.jacobson B₁ = ⊥` and `Ring.jacobson B₂ = ⊥`, then `Ring.jacobson (B₁ × B₂) = ⊥`. -/
theorem jacobson_prod_eq_bot {B₁ B₂ : Type*} [Ring B₁] [Ring B₂]
    (h₁ : Ring.jacobson B₁ = ⊥) (h₂ : Ring.jacobson B₂ = ⊥) :
    Ring.jacobson (B₁ × B₂) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Ideal.mem_bot]; ext1
  · exact Ideal.mem_bot.mp <| h₁ ▸ TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr
      fun y ↦ by simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx
        (y, 0)).map (RingHom.fst B₁ B₂)
  · exact Ideal.mem_bot.mp <| h₂ ▸ TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr
      fun y ↦ by simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx
        (0, y)).map (RingHom.snd B₁ B₂)

end JacobsonRemark

/-! ### 3. Theorem `\label{siri}`, cases (A) and (B): $\mathrm{char}(\mathbb{F}) \neq 3$ -/

private theorem w2_matrixUnit_col_closure {F : Type*} [Field F]
    (hsc : ∀ a b : Fin 6, basisLe (w2Basis F) a b) {i j : Fin 6}
    (hij : basisMatrixUnit (w2Basis F) i j ∈ mulAlg F (W2 F)) (k : Fin 6) :
    basisMatrixUnit (w2Basis F) i k ∈ mulAlg F (W2 F) := by
  obtain ⟨T, hT, hTjk⟩ := (basisLe_def (w2Basis F) j k).mp (hsc j k)
  have hcomp : T * basisMatrixUnit (w2Basis F) i j = basisMatrixUnit (w2Basis F) i k := by
    apply (w2Basis F).ext; intro m
    rw [mul_apply_eq_comp, basisMatrixUnit_apply, basisMatrixUnit_apply]; split_ifs <;> simp [hTjk]
  exact hcomp ▸ mul_mem_mulAlg_of_unital_left hT hij

private lemma w2_mulLeft_e0 {F : Type*} [Field F] : LinearMap.mulLeft F (w2Basis F 0) =
    -basisMatrixUnit (w2Basis F) 0 0 + (-3 : F) • basisMatrixUnit (w2Basis F) 1 1 +
      basisMatrixUnit (w2Basis F) 2 2 + (3 : F) • basisMatrixUnit (w2Basis F) 3 3 -
      basisMatrixUnit (w2Basis F) 4 4 + basisMatrixUnit (w2Basis F) 5 5 := by
  apply (w2Basis F).ext; intro m; fin_cases m <;>
    simp [w2_e0_mul_e0, w2_e0_mul_e1, w2_e0_mul_e2, w2_e0_mul_e3, w2_e0_mul_e4, w2_e0_mul_e5]

private lemma w2_mulLeft_e1 {F : Type*} [Field F] : LinearMap.mulLeft F (w2Basis F 1) =
    (3 : F) • basisMatrixUnit (w2Basis F) 0 1 + (2 : F) • basisMatrixUnit (w2Basis F) 2 0 +
      basisMatrixUnit (w2Basis F) 3 2 - basisMatrixUnit (w2Basis F) 5 4 := by
  apply (w2Basis F).ext; intro m; fin_cases m <;>
    simp [w2_e1_mul_e0, w2_e1_mul_e1, w2_e1_mul_e2, w2_e1_mul_e3, w2_e1_mul_e4, w2_e1_mul_e5]

private lemma w2_mulLeft_e2 {F : Type*} [Field F] : LinearMap.mulLeft F (w2Basis F 2) =
    (-2 : F) • basisMatrixUnit (w2Basis F) 0 2 - basisMatrixUnit (w2Basis F) 1 0 +
      (-3 : F) • basisMatrixUnit (w2Basis F) 2 3 + basisMatrixUnit (w2Basis F) 4 5 := by
  apply (w2Basis F).ext; intro m; fin_cases m <;>
    simp [w2_e2_mul_e0, w2_e2_mul_e1, w2_e2_mul_e2, w2_e2_mul_e3, w2_e2_mul_e4, w2_e2_mul_e5]

private lemma w2_mulLeft_e4 {F : Type*} [Field F] : LinearMap.mulLeft F (w2Basis F 4) =
    (-2 : F) • basisMatrixUnit (w2Basis F) 0 0 + (-3 : F) • basisMatrixUnit (w2Basis F) 1 1 -
      basisMatrixUnit (w2Basis F) 2 2 + (-2 : F) • basisMatrixUnit (w2Basis F) 4 4 -
      basisMatrixUnit (w2Basis F) 5 5 := by
  apply (w2Basis F).ext; intro m; fin_cases m <;>
    simp [w2_e4_mul_e0, w2_e4_mul_e1, w2_e4_mul_e2, w2_e4_mul_e3, w2_e4_mul_e4, w2_e4_mul_e5]

private lemma w2_mulRight_e1 {F : Type*} [Field F] : LinearMap.mulRight F (w2Basis F 1) =
    (-3 : F) • basisMatrixUnit (w2Basis F) 0 1 - basisMatrixUnit (w2Basis F) 2 0 +
      (-3 : F) • basisMatrixUnit (w2Basis F) 4 1 + basisMatrixUnit (w2Basis F) 5 0 := by
  apply (w2Basis F).ext; intro m; fin_cases m <;>
    simp [w2_e0_mul_e1, w2_e1_mul_e1, w2_e2_mul_e1, w2_e3_mul_all, w2_e4_mul_e1, w2_e5_mul_e1]

private lemma w2_mulRight_e3 {F : Type*} [Field F] : LinearMap.mulRight F (w2Basis F 3) =
    (3 : F) • basisMatrixUnit (w2Basis F) 0 3 + basisMatrixUnit (w2Basis F) 1 2 := by
  apply (w2Basis F).ext; intro m; fin_cases m <;>
    simp [w2_e0_mul_e3, w2_e1_mul_e3, w2_e2_mul_e3, w2_e3_mul_all, w2_e4_mul_e3, w2_e5_mul_e3]

private theorem w2_char2_matrixUnits {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    ∀ i : Fin 6, ∃ j : Fin 6, basisMatrixUnit (w2Basis F) i j ∈ mulAlg F (W2 F) := by
  let E := basisMatrixUnit (w2Basis F)
  let L : Fin 6 → Module.End F (W2 F) := fun i ↦ LinearMap.mulLeft F (w2Basis F i)
  let R : Fin 6 → Module.End F (W2 F) := fun i ↦ LinearMap.mulRight F (w2Basis F i)
  have hLm (i : Fin 6) : L i ∈ mulAlg F (W2 F) := mulLeft_mem_mulAlg _
  have hRm (i : Fin 6) : R i ∈ mulAlg F (W2 F) := mulRight_mem_mulAlg _
  let eqm {x y : Module.End F (W2 F)} (hy : y ∈ mulAlg F (W2 F)) (h : x = y) :
      x ∈ mulAlg F (W2 F) := h ▸ hy
  have hsc := w2_stronglyConnected_of_three_ne_zero fun h3 ↦
    one_ne_zero (by linear_combination h3 - h2 : (1 : F) = 0)
  have col := @w2_matrixUnit_col_closure F _ hsc
  have h3 : (3 : F) = 1 := by linear_combination h2
  have hn2 : (-2 : F) = 0 := by linear_combination -h2
  have hn3 : (-3 : F) = 1 := by linear_combination -2 * h2
  have hneg : ∀ x : Module.End F (W2 F), -x = x := fun x ↦ by
    rw [← neg_one_smul F x, show (-1 : F) = 1 from by linear_combination -h2, one_smul]
  have hsub : ∀ x y : Module.End F (W2 F), x - y = x + y := fun x y ↦ by rw [sub_eq_add_neg, hneg]
  have hL0 : L 0 = E 0 0 + E 1 1 + E 2 2 + E 3 3 + E 4 4 + E 5 5 := by
    simpa [L, E, hn3, h3, hneg, hsub] using w2_mulLeft_e0 (F := F)
  have hL1 : L 1 = E 0 1 + E 3 2 + E 5 4 := by
    simpa [L, E, h3, h2, hsub] using w2_mulLeft_e1 (F := F)
  have hL4 : L 4 = E 1 1 + E 2 2 + E 5 5 := by
    simpa [L, E, hn2, hn3, hsub] using w2_mulLeft_e4 (F := F)
  have hR1 : R 1 = E 0 1 + E 2 0 + E 4 1 + E 5 0 := by
    simpa [R, E, hn3, hsub] using w2_mulRight_e1 (F := F)
  have hR3 : R 3 = E 0 3 + E 1 2 := by simpa [R, E, h3] using w2_mulRight_e3 (F := F)
  have hE31 : E 3 1 ∈ mulAlg F (W2 F) := eqm (mul_mem (mul_mem (hRm 1) (hRm 1)) (hLm 1))
    (by rw [hR1, hL1]; simp [add_mul, mul_add, basisMatrixUnit_mul, E])
  have hE51 : E 5 1 ∈ mulAlg F (W2 F) := eqm (sub_mem (mul_mem (hRm 1) (hLm 1)) (col hE31 0))
    (by rw [hR1, hL1]; simp [add_mul, mul_add, basisMatrixUnit_mul, E])
  have hE01 : E 0 1 ∈ mulAlg F (W2 F) :=
    eqm (sub_mem (sub_mem (hLm 1) (col hE31 2)) (col hE51 4)) (by rw [hL1]; abel)
  have hE12 : E 1 2 ∈ mulAlg F (W2 F) := eqm (sub_mem (hRm 3) (col hE01 3)) (by rw [hR3]; abel)
  have hE11 := col hE12 1
  have hE55 := col hE51 5
  have hE22 : E 2 2 ∈ mulAlg F (W2 F) := eqm (sub_mem (sub_mem (hLm 4) hE11) hE55)
    (by rw [hL4]; abel)
  have hE44 : E 4 4 ∈ mulAlg F (W2 F) := eqm (sub_mem (sub_mem (sub_mem (sub_mem (sub_mem (hLm 0)
    (col hE01 0)) hE11) hE22) (col hE31 3)) hE55) (by rw [hL0]; abel)
  intro i; fin_cases i <;> first
    | exact ⟨1, hE01⟩ | exact ⟨2, hE12⟩ | exact ⟨2, hE22⟩
    | exact ⟨1, hE31⟩ | exact ⟨4, hE44⟩ | exact ⟨1, hE51⟩

/-- **Theorem `\label{siri}` (cases A and B)**: if $\mathrm{char}(\mathbb{F}) \neq 3$, then
$\mathcal{M}(W_2(\mathbb{F})) = \mathrm{End}_{\mathbb{F}}(W_2(\mathbb{F}))$, and hence
$W_2(\mathbb{F})$ is simple. -/
theorem w2_mulAlg_eq_top_and_isSimple {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    mulAlg F (W2 F) = ⊤ ∧ NonAssocAlgebra.IsSimple F (W2 F) := by
  have hsc := w2_stronglyConnected_of_three_ne_zero h3
  have htop : mulAlg F (W2 F) = ⊤ := by
    refine mulAlg_eq_top_of_forall_exists_basisMatrixUnit (w2Basis F) hsc ?_
    by_cases h2 : (2 : F) = 0
    · exact w2_char2_matrixUnits h2
    · let E := basisMatrixUnit (w2Basis F)
      let L : Fin 6 → Module.End F (W2 F) := fun i ↦ LinearMap.mulLeft F (w2Basis F i)
      let R : Fin 6 → Module.End F (W2 F) := fun i ↦ LinearMap.mulRight F (w2Basis F i)
      have hLm (i : Fin 6) : L i ∈ mulAlg F (W2 F) := mulLeft_mem_mulAlg _
      have hRm (i : Fin 6) : R i ∈ mulAlg F (W2 F) := mulRight_mem_mulAlg _
      have col := @w2_matrixUnit_col_closure F _ hsc
      let sm {x : Module.End F (W2 F)} (c : F) (hx : x ∈ mulAlg F (W2 F)) :=
        SMulMemClass.smul_mem c hx
      let eqm {x y : Module.End F (W2 F)} (hy : y ∈ mulAlg F (W2 F)) (h : x = y) :
          x ∈ mulAlg F (W2 F) := h ▸ hy
      have h6 : (6 : F)⁻¹ * (2 * 3) = 1 := by
        rw [show (2 : F) * 3 = 6 from by norm_num, inv_mul_cancel₀
          (by rw [show (6 : F) = 2 * 3 from by norm_num]; exact mul_ne_zero h2 h3)]
      have hE31 : E 3 1 ∈ mulAlg F (W2 F) :=
        eqm (sm (6 : F)⁻¹ (mul_mem (mul_mem (hLm 1) (hLm 1)) (hLm 1))) (by
          simp [L, w2_mulLeft_e1, add_mul, mul_add, sub_mul, mul_sub, basisMatrixUnit_mul,
            smul_smul, E, h6])
      have hE13 : E 1 3 ∈ mulAlg F (W2 F) :=
        eqm (sm (-6 : F)⁻¹ (mul_mem (mul_mem (hLm 2) (hLm 2)) (hLm 2))) (by
          simp [L, w2_mulLeft_e2, add_mul, mul_add, sub_mul, mul_sub, basisMatrixUnit_mul,
            smul_smul, E, h6])
      have hE21 : E 2 1 ∈ mulAlg F (W2 F) :=
        eqm (sm (-6 : F)⁻¹ (mul_mem (mul_mem (hLm 1) (hLm 1))
            (mul_mem (mul_mem (hLm 4) (hLm 4)) (hLm 4)))) (by
          simp [L, w2_mulLeft_e1, w2_mulLeft_e4, add_mul, mul_add, sub_mul, mul_sub,
            basisMatrixUnit_mul, smul_smul, E, h6])
      have hR1sq : R 1 * R 1 = (3 : F) • E 2 1 - (3 : F) • E 5 1 := by
        simp [R, w2_mulRight_e1, add_mul, mul_add, sub_mul, mul_sub, basisMatrixUnit_mul, E]; module
      have hE51 : E 5 1 ∈ mulAlg F (W2 F) :=
        eqm (sm (3 : F)⁻¹ (sub_mem (sm _ hE21) (mul_mem (hRm 1) (hRm 1))))
          (by rw [hR1sq, sub_sub_cancel, smul_smul, inv_mul_cancel₀ h3, one_smul])
      have hE20 := col hE21 0
      have hE01 : E 0 1 ∈ mulAlg F (W2 F) :=
        eqm (sm (3 : F)⁻¹ (add_mem (sub_mem (sub_mem (hLm 1) (sm _ hE20)) (col hE31 2))
            (col hE51 4))) (by
          rw [show L 1 = LinearMap.mulLeft F (w2Basis F 1) from rfl, w2_mulLeft_e1,
            show ((3 : F) • E 0 1 + (2 : F) • E 2 0 + E 3 2 - E 5 4) -
              (2 : F) • E 2 0 - E 3 2 + E 5 4 = (3 : F) • E 0 1 by abel,
            smul_smul, inv_mul_cancel₀ h3, one_smul])
      have hE41 : E 4 1 ∈ mulAlg F (W2 F) :=
        eqm (sm (-3 : F)⁻¹ (sub_mem (add_mem (add_mem (hRm 1) (sm _ hE01)) hE20) (col hE51 0)))
          (by
            rw [show R 1 = LinearMap.mulRight F (w2Basis F 1) from rfl, w2_mulRight_e1,
              show ((-3 : F) • E 0 1 - E 2 0 + (-3 : F) • E 4 1 + E 5 0) +
                (3 : F) • E 0 1 + E 2 0 - E 5 0 = (-3 : F) • E 4 1 by module,
              smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr h3), one_smul])
      intro i; fin_cases i <;> first
        | exact ⟨1, hE01⟩ | exact ⟨3, hE13⟩ | exact ⟨1, hE21⟩
        | exact ⟨1, hE31⟩ | exact ⟨1, hE41⟩ | exact ⟨1, hE51⟩
  exact ⟨htop, isSimple_of_mulAlg_eq_top htop⟩

/-! ### 4. Theorem `\label{siri}`, case (C): characteristic $3$ -/

private abbrev M2Pair (F : Type*) := Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F

private noncomputable def w2Char3Ambient (F : Type*) [Field F] :
    NonUnitalSubalgebra F (Module.End F (W2 F)) where
  carrier := {T : Module.End F (W2 F) |
    (∀ i : Fin 6, (T (w2Basis F i)).toFun 1 = 0 ∧ (T (w2Basis F i)).toFun 3 = 0) ∧
    (T (w2Basis F 0 + w2Basis F 4)).toFun 4 = (T (w2Basis F 0 + w2Basis F 4)).toFun 0 ∧
    (T (w2Basis F 0 + w2Basis F 4)).toFun 5 = (T (w2Basis F 0 + w2Basis F 4)).toFun 2 ∧
    (T (w2Basis F 2 + w2Basis F 5)).toFun 4 = (T (w2Basis F 2 + w2Basis F 5)).toFun 0 ∧
    (T (w2Basis F 2 + w2Basis F 5)).toFun 5 = (T (w2Basis F 2 + w2Basis F 5)).toFun 2}
  zero_mem' := ⟨fun _ ↦ ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  add_mem' {A B} hA hB :=
    ⟨fun i ↦ ⟨by simp [(hA.1 i).1, (hB.1 i).1], by simp [(hA.1 i).2, (hB.1 i).2]⟩,
      by rw [LinearMap.add_apply, W2.add_toFun, W2.add_toFun, hA.2.1, hB.2.1],
      by rw [LinearMap.add_apply, W2.add_toFun, W2.add_toFun, hA.2.2.1, hB.2.2.1],
      by rw [LinearMap.add_apply, W2.add_toFun, W2.add_toFun, hA.2.2.2.1, hB.2.2.2.1],
      by rw [LinearMap.add_apply, W2.add_toFun, W2.add_toFun, hA.2.2.2.2, hB.2.2.2.2]⟩
  smul_mem' r {A} hA :=
    ⟨fun i ↦ ⟨by simp [(hA.1 i).1], by simp [(hA.1 i).2]⟩,
      by rw [LinearMap.smul_apply, W2.smul_toFun, W2.smul_toFun, hA.2.1],
      by rw [LinearMap.smul_apply, W2.smul_toFun, W2.smul_toFun, hA.2.2.1],
      by rw [LinearMap.smul_apply, W2.smul_toFun, W2.smul_toFun, hA.2.2.2.1],
      by rw [LinearMap.smul_apply, W2.smul_toFun, W2.smul_toFun, hA.2.2.2.2]⟩
  mul_mem' {A B} hA hB := by
    have hA_img : ∀ y : W2 F, (A y).toFun 1 = 0 ∧ (A y).toFun 3 = 0 := fun y ↦ by
      rw [← (w2Basis F).sum_repr y, map_sum, Fin.sum_univ_six]; refine ⟨?_, ?_⟩ <;>
        simp [(hA.1 0).1, (hA.1 1).1, (hA.1 2).1, (hA.1 3).1, (hA.1 4).1, (hA.1 5).1,
          (hA.1 0).2, (hA.1 1).2, (hA.1 2).2, (hA.1 3).2, (hA.1 4).2, (hA.1 5).2]
    have hinv : ∀ v : W2 F,
        (v.toFun 1 = 0 ∧ v.toFun 3 = 0 ∧ v.toFun 4 = v.toFun 0 ∧ v.toFun 5 = v.toFun 2) →
        (A v).toFun 4 = (A v).toFun 0 ∧ (A v).toFun 5 = (A v).toFun 2 := fun v ⟨h1, h3, h4, h5⟩ ↦ by
      have hv : v = v.toFun 0 • (w2Basis F 0 + w2Basis F 4) +
          v.toFun 2 • (w2Basis F 2 + w2Basis F 5) := by ext j; fin_cases j <;> simp [h1, h3, h4, h5]
      rw [hv, map_add, map_smul, map_smul]
      exact ⟨by rw [W2.add_toFun, W2.smul_toFun, W2.smul_toFun, W2.add_toFun, W2.smul_toFun,
          W2.smul_toFun, hA.2.1, hA.2.2.2.1],
        by rw [W2.add_toFun, W2.smul_toFun, W2.smul_toFun, W2.add_toFun, W2.smul_toFun,
          W2.smul_toFun, hA.2.2.1, hA.2.2.2.2]⟩
    have hAB0 := hinv _ ⟨by simp [(hB.1 0).1, (hB.1 4).1], by simp [(hB.1 0).2, (hB.1 4).2],
      hB.2.1, hB.2.2.1⟩
    have hAB2 := hinv _ ⟨by simp [(hB.1 2).1, (hB.1 5).1], by simp [(hB.1 2).2, (hB.1 5).2],
      hB.2.2.2.1, hB.2.2.2.2⟩
    exact ⟨fun i ↦ hA_img (B (w2Basis F i)), hAB0.1, hAB0.2, hAB2.1, hAB2.2⟩

private lemma w2Char3_mulAlg_le_ambient {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    mulAlg F (W2 F) ≤ w2Char3Ambient F := by
  have h2 : (2 : F) = -1 := by linear_combination h3
  have hn3 : ∀ x : F, -x - 2 * x = 0 := fun x ↦ by linear_combination -x * h3
  rw [mulAlg_def, NonUnitalAlgebra.adjoin_le_iff]
  rintro T hT; rw [mem_mulGeneratorSet_iff] at hT; rcases hT with ⟨a, rfl | rfl⟩
  · refine ⟨fun i ↦ ⟨by fin_cases i <;> simp [h3], by fin_cases i <;> simp [h3]⟩,
      by simp, by simp [h2]; ring, by simp [h2], by simp⟩
  · refine ⟨fun i ↦ ⟨by fin_cases i <;> simp [h3], by fin_cases i <;> simp [h3]⟩,
      by simp [hn3], by simp [h2], by simp [h2], by simp⟩

private noncomputable def w2Char3LiftEnd {F : Type*} [Field F] (P : M2Pair F) :
    Module.End F (W2 F) where
  toFun x := let a := x.toFun; ⟨fun
    | ⟨0, _⟩ => P.1 0 0 * a 0 + P.1 0 1 * a 2 | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => P.1 1 0 * a 0 + P.1 1 1 * a 2 | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => P.1 0 0 * a 0 + P.1 0 1 * a 2 + P.2 0 0 * (a 4 - a 0) + P.2 0 1 * (a 5 - a 2)
    | ⟨5, _⟩ => P.1 1 0 * a 0 + P.1 1 1 * a 2 + P.2 1 0 * (a 4 - a 0) + P.2 1 1 * (a 5 - a 2)⟩
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

@[simp] private lemma w2Char3LiftEnd_0 {F : Type*} [Field F] (P : M2Pair F) (x : W2 F) :
    (w2Char3LiftEnd P x).toFun 0 = P.1 0 0 * x.toFun 0 + P.1 0 1 * x.toFun 2 := rfl
@[simp] private lemma w2Char3LiftEnd_1 {F : Type*} [Field F] (P : M2Pair F) (x : W2 F) :
    (w2Char3LiftEnd P x).toFun 1 = 0 := rfl
@[simp] private lemma w2Char3LiftEnd_2 {F : Type*} [Field F] (P : M2Pair F) (x : W2 F) :
    (w2Char3LiftEnd P x).toFun 2 = P.1 1 0 * x.toFun 0 + P.1 1 1 * x.toFun 2 := rfl
@[simp] private lemma w2Char3LiftEnd_3 {F : Type*} [Field F] (P : M2Pair F) (x : W2 F) :
    (w2Char3LiftEnd P x).toFun 3 = 0 := rfl
@[simp] private lemma w2Char3LiftEnd_4 {F : Type*} [Field F] (P : M2Pair F) (x : W2 F) :
    (w2Char3LiftEnd P x).toFun 4 = P.1 0 0 * x.toFun 0 + P.1 0 1 * x.toFun 2 +
      P.2 0 0 * (x.toFun 4 - x.toFun 0) + P.2 0 1 * (x.toFun 5 - x.toFun 2) := rfl
@[simp] private lemma w2Char3LiftEnd_5 {F : Type*} [Field F] (P : M2Pair F) (x : W2 F) :
    (w2Char3LiftEnd P x).toFun 5 = P.1 1 0 * x.toFun 0 + P.1 1 1 * x.toFun 2 +
      P.2 1 0 * (x.toFun 4 - x.toFun 0) + P.2 1 1 * (x.toFun 5 - x.toFun 2) := rfl

private noncomputable def w2Char3RadEnd {F : Type*} [Field F] (v : Fin 12 → F) :
    Module.End F (W2 F) where
  toFun x := let a := x.toFun; ⟨fun
    | ⟨0, _⟩ => v 0 * a 1 + v 4 * a 3 + v 8 * (a 0 - a 4) + v 10 * (a 2 - a 5) | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => v 1 * a 1 + v 5 * a 3 + v 9 * (a 0 - a 4) + v 11 * (a 2 - a 5) | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => v 2 * a 1 + v 6 * a 3 + v 8 * (a 0 - a 4) + v 10 * (a 2 - a 5)
    | ⟨5, _⟩ => v 3 * a 1 + v 7 * a 3 + v 9 * (a 0 - a 4) + v 11 * (a 2 - a 5)⟩
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

@[simp] private lemma w2Char3RadEnd_0 {F : Type*} [Field F] (v : Fin 12 → F) (x : W2 F) :
    (w2Char3RadEnd v x).toFun 0 = v 0 * x.toFun 1 + v 4 * x.toFun 3 +
      v 8 * (x.toFun 0 - x.toFun 4) + v 10 * (x.toFun 2 - x.toFun 5) := rfl
@[simp] private lemma w2Char3RadEnd_1 {F : Type*} [Field F] (v : Fin 12 → F) (x : W2 F) :
    (w2Char3RadEnd v x).toFun 1 = 0 := rfl
@[simp] private lemma w2Char3RadEnd_2 {F : Type*} [Field F] (v : Fin 12 → F) (x : W2 F) :
    (w2Char3RadEnd v x).toFun 2 = v 1 * x.toFun 1 + v 5 * x.toFun 3 +
      v 9 * (x.toFun 0 - x.toFun 4) + v 11 * (x.toFun 2 - x.toFun 5) := rfl
@[simp] private lemma w2Char3RadEnd_3 {F : Type*} [Field F] (v : Fin 12 → F) (x : W2 F) :
    (w2Char3RadEnd v x).toFun 3 = 0 := rfl
@[simp] private lemma w2Char3RadEnd_4 {F : Type*} [Field F] (v : Fin 12 → F) (x : W2 F) :
    (w2Char3RadEnd v x).toFun 4 = v 2 * x.toFun 1 + v 6 * x.toFun 3 +
      v 8 * (x.toFun 0 - x.toFun 4) + v 10 * (x.toFun 2 - x.toFun 5) := rfl
@[simp] private lemma w2Char3RadEnd_5 {F : Type*} [Field F] (v : Fin 12 → F) (x : W2 F) :
    (w2Char3RadEnd v x).toFun 5 = v 3 * x.toFun 1 + v 7 * x.toFun 3 +
      v 9 * (x.toFun 0 - x.toFun 4) + v 11 * (x.toFun 2 - x.toFun 5) := rfl

private lemma w2Char3LiftEnd_eq {F : Type*} [Field F] (P : M2Pair F) :
    let E := basisMatrixUnit (w2Basis F)
    P.1 0 0 • (E 0 0 + E 4 4 + (E 0 4 - E 4 4)) + P.1 1 1 • (E 2 2 + E 5 5 + (E 2 5 - E 5 5)) +
      P.1 1 0 • (E 0 2 + E 4 5 + (E 0 5 - E 4 5)) + P.1 0 1 • (E 2 0 + E 5 4 + (E 2 4 - E 5 4)) -
      P.2 0 0 • (E 0 4 - E 4 4) - P.2 1 1 • (E 2 5 - E 5 5) -
      P.2 1 0 • (E 0 5 - E 4 5) - P.2 0 1 • (E 2 4 - E 5 4) = w2Char3LiftEnd P := by
  intro E; apply (w2Basis F).ext; intro m; ext j
  fin_cases m <;> fin_cases j <;> simp [E, basisMatrixUnit_apply] <;> ring

private lemma w2Char3RadEnd_eq {F : Type*} [Field F] (v : Fin 12 → F) :
    let E := basisMatrixUnit (w2Basis F)
    v 0 • E 1 0 + v 1 • E 1 2 + v 2 • E 1 4 + v 3 • E 1 5 +
      v 4 • E 3 0 + v 5 • E 3 2 + v 6 • E 3 4 + v 7 • E 3 5 +
      v 8 • ((E 0 0 - E 4 0) + (E 0 4 - E 4 4)) + v 9 • ((E 0 2 - E 4 2) + (E 0 5 - E 4 5)) +
      v 10 • ((E 2 0 - E 5 0) + (E 2 4 - E 5 4)) + v 11 • ((E 2 2 - E 5 2) + (E 2 5 - E 5 5)) =
      w2Char3RadEnd v := by
  intro E; apply (w2Basis F).ext; intro m; ext j
  fin_cases m <;> fin_cases j <;> simp [E, basisMatrixUnit_apply]

private lemma w2Char3_lift_and_rad_mem_mulAlg {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    (∀ P : M2Pair F, w2Char3LiftEnd P ∈ mulAlg F (W2 F)) ∧
    (∀ v : Fin 12 → F, w2Char3RadEnd v ∈ mulAlg F (W2 F)) := by
  let E := basisMatrixUnit (w2Basis F)
  let L : Fin 6 → Module.End F (W2 F) := fun i ↦ LinearMap.mulLeft F (w2Basis F i)
  let R : Fin 6 → Module.End F (W2 F) := fun i ↦ LinearMap.mulRight F (w2Basis F i)
  have hLm (i : Fin 6) : L i ∈ mulAlg F (W2 F) := mulLeft_mem_mulAlg _
  have hRm (i : Fin 6) : R i ∈ mulAlg F (W2 F) := mulRight_mem_mulAlg _
  let sm {x : Module.End F (W2 F)} (c : F) (hx : x ∈ mulAlg F (W2 F)) :=
    SMulMemClass.smul_mem c hx
  let eqm {x y : Module.End F (W2 F)} (hy : y ∈ mulAlg F (W2 F)) (h : x = y) :
      x ∈ mulAlg F (W2 F) := h ▸ hy
  have h2 : (2 : F) = -1 := by linear_combination h3
  have hn2 : (-2 : F) = 1 := by linear_combination -h3
  have hn3 : (-3 : F) = 0 := by linear_combination -h3
  have hL0 : L 0 = -E 0 0 + E 2 2 - E 4 4 + E 5 5 := by simp [L, w2_mulLeft_e0, h3, E]
  have hL1 : L 1 = -E 2 0 + E 3 2 - E 5 4 := by simp [L, w2_mulLeft_e1, h3, h2, E]
  have hL2 : L 2 = E 0 2 - E 1 0 + E 4 5 := by simp [L, w2_mulLeft_e2, hn2, hn3, E]
  have hR0 : R 0 = -(E 0 0 - E 4 0) + (E 2 2 - E 5 2) := by
    apply (w2Basis F).ext; intro m; fin_cases m <;> simp [R, w2_e0_mul_e0, w2_e1_mul_e0,
      w2_e2_mul_e0, w2_e3_mul_all, w2_e4_mul_e0, w2_e5_mul_e0, h3, h2, E]
  have hR1 : R 1 = -(E 2 0 - E 5 0) := by simp [R, w2_mulRight_e1, hn3, E]; abel
  have hR2 : R 2 = (E 0 2 - E 4 2) - E 1 0 := by
    apply (w2Basis F).ext; intro m; fin_cases m <;> simp [R, w2_e0_mul_e2, w2_e1_mul_e2,
      w2_e2_mul_e2, w2_e3_mul_all, w2_e4_mul_e2, w2_e5_mul_e2, h3, h2, E]
  have hR3 : R 3 = E 1 2 := by simp [R, w2_mulRight_e3, h3, E]
  have hR4 : R 4 = -(E 0 4 - E 4 4) + (E 2 5 - E 5 5) := by
    apply (w2Basis F).ext; intro m; fin_cases m <;> simp [R, w2_e0_mul_e4, w2_e1_mul_e4,
      w2_e2_mul_e4, w2_e3_mul_all, w2_e4_mul_e4, w2_e5_mul_e4, hn2, E]
  have hR5 : R 5 = (E 0 5 - E 4 5) - E 1 4 := by
    apply (w2Basis F).ext; intro m; fin_cases m <;> simp [R, w2_e0_mul_e5, w2_e1_mul_e5,
      w2_e2_mul_e5, w2_e3_mul_all, w2_e4_mul_e5, w2_e5_mul_e5, E]
  have hcol : ∀ i : Fin 6, E i 2 ∈ mulAlg F (W2 F) →
      E i 0 ∈ mulAlg F (W2 F) ∧ E i 5 ∈ mulAlg F (W2 F) ∧ E i 4 ∈ mulAlg F (W2 F) :=
    fun i hi2 ↦ by
      have hi0 : E i 0 ∈ mulAlg F (W2 F) := by
        simpa [hR1, sub_mul, basisMatrixUnit_mul, E] using neg_mem (mul_mem (hRm 1) hi2)
      exact ⟨hi0,
        by simpa [hR4, add_mul, sub_mul, basisMatrixUnit_mul, E] using mul_mem (hRm 4) hi2,
        by simpa [hR4, add_mul, sub_mul, basisMatrixUnit_mul, E] using
          neg_mem (mul_mem (hRm 4) hi0)⟩
  have hE12 : E 1 2 ∈ mulAlg F (W2 F) := hR3 ▸ hRm 3
  obtain ⟨hE10, hE15, hE14⟩ := hcol 1 hE12
  have hA3 : E 0 2 + E 4 5 ∈ mulAlg F (W2 F) := eqm (add_mem (hLm 2) hE10) (by rw [hL2]; abel)
  have hB3 : E 0 2 - E 4 2 ∈ mulAlg F (W2 F) := eqm (add_mem (hRm 2) hE10) (by rw [hR2]; abel)
  have hC2 : E 0 5 - E 4 5 ∈ mulAlg F (W2 F) := eqm (add_mem (hRm 5) hE14) (by rw [hR5]; abel)
  have hB2 : E 2 0 - E 5 0 ∈ mulAlg F (W2 F) := eqm (neg_mem (hRm 1)) (by rw [hR1]; abel)
  have hB1 : E 2 2 - E 5 2 ∈ mulAlg F (W2 F) := by
    simpa [add_mul, mul_sub, basisMatrixUnit_mul, E] using mul_mem hA3 hB2
  have hB0 : E 0 0 - E 4 0 ∈ mulAlg F (W2 F) := eqm (sub_mem hB1 (hRm 0)) (by rw [hR0]; abel)
  have hE32_eq : -(L 1 + L 0 * L 1) = (-2 : F) • E 3 2 := by
    rw [hL1, hL0]
    suffices -E 3 2 + -E 2 0 + (-E 3 2 + E 2 0) = (-2 : F) • E 3 2 by
      simpa [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, basisMatrixUnit_mul, E]
    rw [neg_smul, two_smul]; abel
  have hE32 : E 3 2 ∈ mulAlg F (W2 F) := (hE32_eq.trans (by rw [hn2, one_smul])) ▸
    neg_mem (add_mem (hLm 1) (mul_mem (hLm 0) (hLm 1)))
  have hA2 : E 2 0 + E 5 4 ∈ mulAlg F (W2 F) := eqm (sub_mem hE32 (hLm 1)) (by rw [hL1]; abel)
  obtain ⟨hE30, hE35, hE34⟩ := hcol 3 hE32
  have hA1 : E 2 2 + E 5 5 ∈ mulAlg F (W2 F) := by
    simpa [add_mul, mul_add, basisMatrixUnit_mul, E] using mul_mem hA3 hA2
  have hA0 : E 0 0 + E 4 4 ∈ mulAlg F (W2 F) := by
    simpa [add_mul, mul_add, basisMatrixUnit_mul, E] using mul_mem hA2 hA3
  have hC0 : E 0 4 - E 4 4 ∈ mulAlg F (W2 F) := by
    simpa [add_mul, mul_sub, basisMatrixUnit_mul, E] using mul_mem hA2 hC2
  have hC1 : E 2 5 - E 5 5 ∈ mulAlg F (W2 F) := eqm (add_mem (hRm 4) hC0) (by rw [hR4]; abel)
  have hC3 : E 2 4 - E 5 4 ∈ mulAlg F (W2 F) := by
    simpa [add_mul, mul_sub, basisMatrixUnit_mul, E] using mul_mem hA2 hC1
  constructor
  · intro P; rw [← w2Char3LiftEnd_eq P]
    exact sub_mem (sub_mem (sub_mem (sub_mem (add_mem (add_mem (add_mem
      (sm _ (add_mem hA0 hC0)) (sm _ (add_mem hA1 hC1)))
      (sm _ (add_mem hA3 hC2))) (sm _ (add_mem hA2 hC3)))
      (sm _ hC0)) (sm _ hC1)) (sm _ hC2)) (sm _ hC3)
  · intro v; rw [← w2Char3RadEnd_eq v]
    exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
      (add_mem (add_mem (sm _ hE10) (sm _ hE12)) (sm _ hE14)) (sm _ hE15))
      (sm _ hE30)) (sm _ hE32)) (sm _ hE34)) (sm _ hE35))
      (sm _ (add_mem hB0 hC0))) (sm _ (add_mem hB3 hC2)))
      (sm _ (add_mem hB2 hC3))) (sm _ (add_mem hB1 hC1))

private def w2Char3MatIdx (i : Fin 2) : Fin 6 := if i = 0 then 0 else 2
private def w2Char3TailIdx (i : Fin 2) : Fin 6 := if i = 0 then 4 else 5
private noncomputable def w2Char3V01 (F : Type*) [Field F] (j : Fin 2) : W2 F :=
  if j = 0 then w2Basis F 0 + w2Basis F 4 else w2Basis F 2 + w2Basis F 5

private noncomputable def w2Char3QuotMap {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    mulAlg F (W2 F) →ₙₐ[F] M2Pair F where
  toFun T :=
    (Matrix.of fun i j ↦ (T.1 (w2Char3V01 F j)).toFun (w2Char3MatIdx i),
     Matrix.of fun i j ↦ (T.1 (w2Basis F (w2Char3TailIdx j))).toFun (w2Char3TailIdx i) -
       (T.1 (w2Basis F (w2Char3TailIdx j))).toFun (w2Char3MatIdx i))
  map_zero' := by ext i j <;> simp
  map_add' S T := by ext i j <;> simp [sub_add_sub_comm]
  map_smul' r T := by ext i j <;> simp [mul_sub]
  map_mul' S T := by
    have hS := w2Char3_mulAlg_le_ambient h3 S.2; have hT := w2Char3_mulAlg_le_ambient h3 T.2
    ext i j
    · change (S.1 (T.1 (w2Char3V01 F j))).toFun (w2Char3MatIdx i) =
        ∑ k : Fin 2, (S.1 (w2Char3V01 F k)).toFun (w2Char3MatIdx i) *
          (T.1 (w2Char3V01 F j)).toFun (w2Char3MatIdx k)
      have hTv : T.1 (w2Char3V01 F j) = (T.1 (w2Char3V01 F j)).toFun 0 • w2Char3V01 F 0 +
          (T.1 (w2Char3V01 F j)).toFun 2 • w2Char3V01 F 1 := by
        fin_cases j
        · have h1 : (T.1 (w2Char3V01 F 0)).toFun 1 = 0 := by
            simp [w2Char3V01, (hT.1 0).1, (hT.1 4).1]
          have h3' : (T.1 (w2Char3V01 F 0)).toFun 3 = 0 := by
            simp [w2Char3V01, (hT.1 0).2, (hT.1 4).2]
          have := hT.2.1; have := hT.2.2.1; ext m; fin_cases m <;> simp_all [w2Char3V01]
        · have h1 : (T.1 (w2Char3V01 F 1)).toFun 1 = 0 := by
            simp [w2Char3V01, (hT.1 2).1, (hT.1 5).1]
          have h3' : (T.1 (w2Char3V01 F 1)).toFun 3 = 0 := by
            simp [w2Char3V01, (hT.1 2).2, (hT.1 5).2]
          have := hT.2.2.2.1; have := hT.2.2.2.2; ext m; fin_cases m <;> simp_all [w2Char3V01]
      conv_lhs => rw [hTv, map_add, map_smul, map_smul]
      fin_cases i <;> simp [w2Char3MatIdx, Fin.sum_univ_two] <;> ring
    · change (S.1 (T.1 (w2Basis F (w2Char3TailIdx j)))).toFun (w2Char3TailIdx i) -
          (S.1 (T.1 (w2Basis F (w2Char3TailIdx j)))).toFun (w2Char3MatIdx i) =
        ∑ k : Fin 2,
          ((S.1 (w2Basis F (w2Char3TailIdx k))).toFun (w2Char3TailIdx i) -
            (S.1 (w2Basis F (w2Char3TailIdx k))).toFun (w2Char3MatIdx i)) *
          ((T.1 (w2Basis F (w2Char3TailIdx j))).toFun (w2Char3TailIdx k) -
            (T.1 (w2Basis F (w2Char3TailIdx j))).toFun (w2Char3MatIdx k))
      have hT13 := hT.1 (w2Char3TailIdx j)
      have hTu : T.1 (w2Basis F (w2Char3TailIdx j)) =
          (T.1 (w2Basis F (w2Char3TailIdx j))).toFun 0 • w2Char3V01 F 0 +
          (T.1 (w2Basis F (w2Char3TailIdx j))).toFun 2 • w2Char3V01 F 1 +
          ((T.1 (w2Basis F (w2Char3TailIdx j))).toFun 4 -
            (T.1 (w2Basis F (w2Char3TailIdx j))).toFun 0) • w2Basis F 4 +
          ((T.1 (w2Basis F (w2Char3TailIdx j))).toFun 5 -
            (T.1 (w2Basis F (w2Char3TailIdx j))).toFun 2) • w2Basis F 5 := by
        ext m; fin_cases m <;> simp [w2Char3V01, hT13.1, hT13.2]
      have hSv0 : (S.1 (w2Char3V01 F 0)).toFun 4 = (S.1 (w2Char3V01 F 0)).toFun 0 := hS.2.1
      have hSv1 : (S.1 (w2Char3V01 F 0)).toFun 5 = (S.1 (w2Char3V01 F 0)).toFun 2 := hS.2.2.1
      have hSv2 : (S.1 (w2Char3V01 F 1)).toFun 4 = (S.1 (w2Char3V01 F 1)).toFun 0 := hS.2.2.2.1
      have hSv3 : (S.1 (w2Char3V01 F 1)).toFun 5 = (S.1 (w2Char3V01 F 1)).toFun 2 := hS.2.2.2.2
      conv_lhs => rw [hTu, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      fin_cases i
      · simp [w2Char3TailIdx, w2Char3MatIdx, Fin.sum_univ_two, hSv0, hSv2]; ring
      · simp [w2Char3TailIdx, w2Char3MatIdx, Fin.sum_univ_two, hSv1, hSv3]; ring

private noncomputable def w2Char3MatLift {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    M2Pair F →ₙₐ[F] mulAlg F (W2 F) where
  toFun P := ⟨w2Char3LiftEnd P, (w2Char3_lift_and_rad_mem_mulAlg h3).1 P⟩
  map_zero' := by ext1; apply (w2Basis F).ext; intro m; ext j; fin_cases m <;> fin_cases j <;> simp
  map_add' P Q := by
    ext1; apply (w2Basis F).ext; intro m; ext j; fin_cases m <;> fin_cases j <;> simp <;> ring
  map_smul' r P := by
    ext1; apply (w2Basis F).ext; intro m; ext j; fin_cases m <;> fin_cases j <;> simp <;> ring
  map_mul' P Q := by
    ext1; apply (w2Basis F).ext; intro m; ext j; fin_cases m <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_apply_eq_comp] <;> ring

private lemma w2Char3QuotMap_lift {F : Type*} [Field F] (h3 : (3 : F) = 0) (P : M2Pair F) :
    w2Char3QuotMap h3 (w2Char3MatLift h3 P) = P := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [w2Char3QuotMap, w2Char3MatLift, w2Char3V01, w2Char3MatIdx, w2Char3TailIdx]

/-- In characteristic $3$, the trace-bilinear radical
$\mathcal{M}(W_2)^\bot = \{T \in \mathcal{M}(W_2) \mid \forall U \in \mathcal{M}(W_2),
\mathrm{tr}(TU) = 0\}$ as a non-unital subalgebra (two-sided ideal) of $\mathcal{M}(W_2)$. -/
noncomputable def w2Char3TraceRadical (F : Type*) [Field F] :
    NonUnitalSubalgebra F (mulAlg F (W2 F)) where
  carrier := {T : mulAlg F (W2 F) |
    ∀ U : mulAlg F (W2 F), LinearMap.trace F (W2 F) (T.1 * U.1) = 0}
  zero_mem' U := by simp
  add_mem' {a b} ha hb U := by
    change LinearMap.trace F (W2 F) ((a.1 + b.1) * U.1) = 0
    rw [add_mul, map_add, ha U, hb U, add_zero]
  smul_mem' r {a} ha U := by
    change LinearMap.trace F (W2 F) ((r • a.1) * U.1) = 0
    rw [smul_mul_assoc, map_smul, ha U, smul_zero]
  mul_mem' {a b} ha _ U := by
    change LinearMap.trace F (W2 F) ((a.1 * b.1) * U.1) = 0; rw [mul_assoc]; exact ha (b * U)

@[simp] theorem mem_w2Char3TraceRadical_iff {F : Type*} [Field F] {T : mulAlg F (W2 F)} :
    T ∈ w2Char3TraceRadical F ↔
      ∀ U : mulAlg F (W2 F), LinearMap.trace F (W2 F) (T.1 * U.1) = 0 := Iff.rfl

/-- In characteristic $3$, the $8$-dimensional semisimple subalgebra
$S \cong M_2(\mathbb{F}) \oplus M_2(\mathbb{F})$ of $\mathcal{M}(W_2(\mathbb{F}))$. -/
noncomputable def w2Char3Subalgebra {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    NonUnitalSubalgebra F (mulAlg F (W2 F)) :=
  (w2Char3MatLift h3).range

private noncomputable def w2Char3RadCoords {F : Type*} [Field F] (T : Module.End F (W2 F)) :
    Fin 12 → F
  | ⟨0, _⟩ => (T (w2Basis F 1)).toFun 0  | ⟨1, _⟩ => (T (w2Basis F 1)).toFun 2
  | ⟨2, _⟩ => (T (w2Basis F 1)).toFun 4  | ⟨3, _⟩ => (T (w2Basis F 1)).toFun 5
  | ⟨4, _⟩ => (T (w2Basis F 3)).toFun 0  | ⟨5, _⟩ => (T (w2Basis F 3)).toFun 2
  | ⟨6, _⟩ => (T (w2Basis F 3)).toFun 4  | ⟨7, _⟩ => (T (w2Basis F 3)).toFun 5
  | ⟨8, _⟩ => -(T (w2Basis F 4)).toFun 0 | ⟨9, _⟩ => -(T (w2Basis F 4)).toFun 2
  | ⟨10, _⟩ => -(T (w2Basis F 5)).toFun 0 | ⟨11, _⟩ => -(T (w2Basis F 5)).toFun 2

private lemma w2Char3RadCoords_radEnd {F : Type*} [Field F] (v : Fin 12 → F) :
    w2Char3RadCoords (w2Char3RadEnd v) = v := by
  funext k; fin_cases k <;> simp [w2Char3RadCoords]

private lemma mem_ker_w2Char3QuotMap_iff {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (T : mulAlg F (W2 F)) :
    w2Char3QuotMap h3 T = 0 ↔ T.1 = w2Char3RadEnd (w2Char3RadCoords T.1) := by
  constructor
  · intro h0; have hAmb := w2Char3_mulAlg_le_ambient h3 T.2
    have hq1 : ∀ i j, (w2Char3QuotMap h3 T).1 i j = 0 := fun i j ↦ by rw [h0]; rfl
    have hq2 : ∀ i j, (w2Char3QuotMap h3 T).2 i j = 0 := fun i j ↦ by rw [h0]; rfl
    have hV0 : T.1 (w2Basis F 0) = -T.1 (w2Basis F 4) := eq_neg_of_add_eq_zero_left <| by
      rw [← map_add]; ext j; fin_cases j <;> first
        | exact hq1 0 0 | (simp [(hAmb.1 0).1, (hAmb.1 4).1]; done) | exact hq1 1 0
        | (simp [(hAmb.1 0).2, (hAmb.1 4).2]; done) | exact hAmb.2.1.trans (hq1 0 0)
        | exact hAmb.2.2.1.trans (hq1 1 0)
    have hV2 : T.1 (w2Basis F 2) = -T.1 (w2Basis F 5) := eq_neg_of_add_eq_zero_left <| by
      rw [← map_add]; ext j; fin_cases j <;> first
        | exact hq1 0 1 | (simp [(hAmb.1 2).1, (hAmb.1 5).1]; done) | exact hq1 1 1
        | (simp [(hAmb.1 2).2, (hAmb.1 5).2]; done) | exact hAmb.2.2.2.1.trans (hq1 0 1)
        | exact hAmb.2.2.2.2.trans (hq1 1 1)
    have ht4 : (T.1 (w2Basis F 4)).toFun 4 = (T.1 (w2Basis F 4)).toFun 0 ∧
        (T.1 (w2Basis F 4)).toFun 5 = (T.1 (w2Basis F 4)).toFun 2 :=
      ⟨sub_eq_zero.mp (hq2 0 0), sub_eq_zero.mp (hq2 1 0)⟩
    have ht5 : (T.1 (w2Basis F 5)).toFun 4 = (T.1 (w2Basis F 5)).toFun 0 ∧
        (T.1 (w2Basis F 5)).toFun 5 = (T.1 (w2Basis F 5)).toFun 2 :=
      ⟨sub_eq_zero.mp (hq2 0 1), sub_eq_zero.mp (hq2 1 1)⟩
    apply (w2Basis F).ext; intro m; ext j; fin_cases m <;> fin_cases j <;>
      simp [w2Char3RadCoords, hV0, hV2, (hAmb.1 1).1, (hAmb.1 1).2,
        (hAmb.1 3).1, (hAmb.1 3).2, (hAmb.1 4).1, (hAmb.1 4).2, (hAmb.1 5).1, (hAmb.1 5).2,
        ht4.1, ht4.2, ht5.1, ht5.2]
  · intro hrad; ext i j <;> fin_cases i <;> fin_cases j <;>
      · dsimp [w2Char3QuotMap]; rw [hrad]; simp [w2Char3V01, w2Char3MatIdx, w2Char3TailIdx]

private lemma w2Char3RadEnd_trace_zero {F : Type*} [Field F] (v : Fin 12 → F) :
    LinearMap.trace F (W2 F) (w2Char3RadEnd v) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace F (w2Basis F), Matrix.trace, Fin.sum_univ_six]
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply]

private lemma w2Char3TraceRadical_eq_ker {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (T : mulAlg F (W2 F)) : T ∈ w2Char3TraceRadical F ↔ w2Char3QuotMap h3 T = 0 := by
  rw [mem_w2Char3TraceRadical_iff]; constructor
  · intro htr
    let M := w2Char3QuotMap h3 T; let R := T - w2Char3MatLift h3 M
    have hRker : w2Char3QuotMap h3 R = 0 := by simp [R, M, w2Char3QuotMap_lift]
    have hRtr : ∀ U : mulAlg F (W2 F), LinearMap.trace F (W2 F) (R.1 * U.1) = 0 := fun U ↦ by
      have hRU := (mem_ker_w2Char3QuotMap_iff h3 (R * U)).mp (by rw [map_mul, hRker, zero_mul])
      change LinearMap.trace F (W2 F) (R * U).1 = 0; rw [hRU, w2Char3RadEnd_trace_zero]
    have htrace_lift : ∀ P : M2Pair F, LinearMap.trace F (W2 F) (w2Char3MatLift h3 P).1 =
        P.1 0 0 + P.1 1 1 + P.2 0 0 + P.2 1 1 := fun P ↦ by
      rw [LinearMap.trace_eq_matrix_trace F (w2Basis F), Matrix.trace, Fin.sum_univ_six]
      simp [Matrix.diag_apply, LinearMap.toMatrix_apply, w2Char3MatLift]
    have hpair : ∀ N : M2Pair F,
        (M * N).1 0 0 + (M * N).1 1 1 + (M * N).2 0 0 + (M * N).2 1 1 = 0 := fun N ↦ by
      rw [← htrace_lift (M * N), ← show (w2Char3MatLift h3 M).1 * (w2Char3MatLift h3 N).1 =
          (w2Char3MatLift h3 (M * N)).1 by rw [← MulMemClass.coe_mul, ← map_mul],
        show (w2Char3MatLift h3 M).1 * (w2Char3MatLift h3 N).1 =
          T.1 * (w2Char3MatLift h3 N).1 - R.1 * (w2Char3MatLift h3 N).1 by simp [R, sub_mul],
        map_sub, htr _, hRtr _, sub_zero]
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
    · have h0 := hpair (Matrix.of fun a b ↦ if a = j ∧ b = i then 1 else 0, 0)
      fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using h0
    · have h0 := hpair (0, Matrix.of fun a b ↦ if a = j ∧ b = i then 1 else 0)
      fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using h0
  · intro hT U
    have hTU := (mem_ker_w2Char3QuotMap_iff h3 (T * U)).mp (by rw [map_mul, hT, zero_mul])
    change LinearMap.trace F (W2 F) (T * U).1 = 0; rw [hTU, w2Char3RadEnd_trace_zero]

private lemma w2Char3TraceRadical_cube_zero {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (A B C : w2Char3TraceRadical F) : A * B * C = 0 := by
  have hA := (mem_ker_w2Char3QuotMap_iff h3 A.1).mp ((w2Char3TraceRadical_eq_ker h3 A.1).mp A.2)
  have hB := (mem_ker_w2Char3QuotMap_iff h3 B.1).mp ((w2Char3TraceRadical_eq_ker h3 B.1).mp B.2)
  have hC := w2Char3_mulAlg_le_ambient h3 C.1.2
  apply Subtype.ext; apply Subtype.ext; apply (w2Basis F).ext; intro m
  change A.1.1 (B.1.1 (C.1.1 (w2Basis F m))) = 0; rw [hA, hB]
  ext j; fin_cases j <;> simp [(hC.1 m).1, (hC.1 m).2]

/-- **Theorem `\label{siri}` (case C: characteristic $3$)**:
1. $I = \bigoplus_{i \neq 2} \mathbb{F} e_i$ is a $5$-dimensional two-sided ideal with
   $W_2(\mathbb{F}) = I \oplus \mathbb{F} e_2$ and $(W_2(\mathbb{F})/I)^2 = 0$;
2. $\dim_{\mathbb{F}} \mathcal{M}(W_2(\mathbb{F})) = 20$ and $\mathrm{id} \notin \mathcal{M}$;
3. $\mathcal{M}^\bot$ has dimension $12$, satisfies $(\mathcal{M}^\bot)^2 \neq 0$ and
   $(\mathcal{M}^\bot)^3 = 0$ (hence $(\mathcal{M}^\bot)^4 = 0$), and coincides with
   $\mathrm{rad}(\mathcal{M}(W_2(\mathbb{F})))$;
4. $\mathcal{M}(W_2(\mathbb{F})) = \mathcal{M}^\bot \oplus S$ with
   $S \simeq_{\mathrm{nalg}} M_2(\mathbb{F}) \times M_2(\mathbb{F})$ of dimension $8$ and a
   surjective homomorphism
   $\mathcal{M}(W_2(\mathbb{F})) \twoheadrightarrow M_2(\mathbb{F}) \times M_2(\mathbb{F})$
   with kernel $\mathrm{rad}(\mathcal{M}(W_2(\mathbb{F})))$. -/
theorem w2_char3_structure {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    IsTwoSidedIdealSubmodule F (w2Char3Ideal F) ∧ Module.finrank F (w2Char3Ideal F) = 5 ∧
    IsCompl (w2Char3Ideal F) (Submodule.span F {w2Basis F 1}) ∧
    (∀ a b : W2 F, a * b ∈ w2Char3Ideal F) ∧ (¬ ∀ i j : Fin 6, basisLe (w2Basis F) i j) ∧
    Module.finrank F (mulAlg F (W2 F)) = 20 ∧ (1 : Module.End F (W2 F)) ∉ mulAlg F (W2 F) ∧
    Module.finrank F (w2Char3TraceRadical F) = 12 ∧
    (∃ x y : w2Char3TraceRadical F, x * y ≠ 0) ∧
    (∀ x y z : w2Char3TraceRadical F, x * y * z = 0) ∧
    (∀ w x y z : w2Char3TraceRadical F, w * x * y * z = 0) ∧
    (∀ x : mulAlg F (W2 F),
      x ∈ TauCeti.nonUnitalJacobson F (mulAlg F (W2 F)) ↔ x ∈ w2Char3TraceRadical F) ∧
    Module.finrank F (w2Char3Subalgebra h3) = 8 ∧
    Nonempty (w2Char3Subalgebra h3 ≃ₙₐ[F]
      Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) ∧
    IsCompl (w2Char3TraceRadical F).toSubmodule (w2Char3Subalgebra h3).toSubmodule ∧
    ∃ q : mulAlg F (W2 F) →ₙₐ[F] Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F,
      Function.Surjective q ∧ ∀ x : mulAlg F (W2 F), q x = 0 ↔ x ∈ w2Char3TraceRadical F := by
  have hid := w2_char3_ideal h3
  have hone : (1 : Module.End F (W2 F)) ∉ mulAlg F (W2 F) := fun h1 ↦ by
    have h11 := ((w2Char3_mulAlg_le_ambient h3 h1).1 1).1; simp at h11
  let radMk : (Fin 12 → F) → w2Char3TraceRadical F := fun v ↦
    ⟨⟨w2Char3RadEnd v, (w2Char3_lift_and_rad_mem_mulAlg h3).2 v⟩,
      (w2Char3TraceRadical_eq_ker h3 _).mpr ((mem_ker_w2Char3QuotMap_iff h3 _).mpr
        (congrArg w2Char3RadEnd (w2Char3RadCoords_radEnd v).symm))⟩
  let e : w2Char3TraceRadical F ≃ₗ[F] (Fin 12 → F) :=
    { toFun := fun T ↦ w2Char3RadCoords T.1.1, invFun := radMk
      left_inv := fun T ↦ Subtype.ext <| Subtype.ext <|
        ((mem_ker_w2Char3QuotMap_iff h3 T.1).mp ((w2Char3TraceRadical_eq_ker h3 T.1).mp T.2)).symm
      right_inv := w2Char3RadCoords_radEnd
      map_add' := fun S T ↦ by funext k; fin_cases k <;> simp [w2Char3RadCoords] <;> ring
      map_smul' := fun r T ↦ by funext k; fin_cases k <;> simp [w2Char3RadCoords] }
  have hdim12 : Module.finrank F (w2Char3TraceRadical F) = 12 := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hsq_ne : ∃ x y : w2Char3TraceRadical F, x * y ≠ 0 := by
    refine ⟨radMk (Pi.single 8 1), radMk (Pi.single 0 1), fun h0 ↦ ?_⟩
    have hval := congrArg (fun z : w2Char3TraceRadical F ↦ (z.1.1 (w2Basis F 1)).toFun 0) h0
    simp [radMk] at hval
  have hcube := w2Char3TraceRadical_cube_zero h3
  have hfour : ∀ w x y z : w2Char3TraceRadical F, w * x * y * z = 0 := fun w x y z ↦ by
    rw [hcube w x y, zero_mul]
  have hjac : ∀ x : mulAlg F (W2 F),
      x ∈ TauCeti.nonUnitalJacobson F (mulAlg F (W2 F)) ↔ x ∈ w2Char3TraceRadical F := fun x ↦ by
    constructor
    · intro hx; rw [w2Char3TraceRadical_eq_ker h3]
      exact jacobson_le_ker_of_semisimple (w2Char3QuotMap h3)
        (fun P ↦ ⟨w2Char3MatLift h3 P, w2Char3QuotMap_lift h3 P⟩) (jacobson_prod_eq_bot
          (IsSemisimpleRing.jacobson_eq_bot (Matrix (Fin 2) (Fin 2) F))
          (IsSemisimpleRing.jacobson_eq_bot (Matrix (Fin 2) (Fin 2) F))) x hx
    · intro hx
      let I : TwoSidedIdeal (mulAlg F (W2 F)) := TwoSidedIdeal.mk'
        (w2Char3TraceRadical F : Set (mulAlg F (W2 F))) (zero_mem _) (fun ha hb ↦ add_mem ha hb)
        (fun ha ↦ neg_mem ha)
        (fun {a b} hb ↦ (w2Char3TraceRadical_eq_ker h3 (a * b)).mpr <| by
          rw [map_mul, (w2Char3TraceRadical_eq_ker h3 b).mp hb, mul_zero])
        (fun {a b} ha ↦ (w2Char3TraceRadical_eq_ker h3 (a * b)).mpr <| by
          rw [map_mul, (w2Char3TraceRadical_eq_ker h3 a).mp ha, zero_mul])
      exact nilpotent_twoSidedIdeal_le_nonUnitalJacobson I ⟨2, fun f hf ↦ congrArg Subtype.val
        (hcube ⟨f 0, by simpa [I] using hf 0⟩ ⟨f 1, by simpa [I] using hf 1⟩
          ⟨f 2, by simpa [I] using hf 2⟩)⟩ (by simpa [I] using hx)
  have hequiv : w2Char3Subalgebra h3 ≃ₙₐ[F] M2Pair F :=
    { toFun := fun T ↦ w2Char3QuotMap h3 T.1, invFun := fun P ↦ ⟨w2Char3MatLift h3 P, ⟨P, rfl⟩⟩
      left_inv := fun ⟨_, P, rfl⟩ ↦ Subtype.ext (congrArg (w2Char3MatLift h3)
        (w2Char3QuotMap_lift h3 P))
      right_inv := w2Char3QuotMap_lift h3
      map_mul' := fun S T ↦ map_mul (w2Char3QuotMap h3) S.1 T.1
      map_add' := fun S T ↦ map_add (w2Char3QuotMap h3) S.1 T.1
      map_smul' := fun r T ↦ map_smul (w2Char3QuotMap h3) r T.1 }
  let hequivLin : w2Char3Subalgebra h3 ≃ₗ[F] M2Pair F :=
    { toFun := hequiv, invFun := hequiv.symm, left_inv := hequiv.left_inv,
      right_inv := hequiv.right_inv, map_add' := hequiv.map_add', map_smul' := hequiv.map_smul' }
  have hdim8 : Module.finrank F (w2Char3Subalgebra h3) = 8 := by
    rw [hequivLin.finrank_eq, Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin]
    norm_num
  have hcompl : IsCompl (w2Char3TraceRadical F).toSubmodule (w2Char3Subalgebra h3).toSubmodule := by
    rw [isCompl_iff]; constructor
    · rw [disjoint_iff, eq_bot_iff]; rintro T ⟨hTr, ⟨P, hTP⟩⟩
      have hq0 := (w2Char3TraceRadical_eq_ker h3 T).mp hTr
      rw [← (show w2Char3MatLift h3 P = T from hTP), w2Char3QuotMap_lift] at hq0
      subst hq0; rw [← hTP, map_zero]; rfl
    · rw [codisjoint_iff, eq_top_iff]; intro T _
      rw [show T = (T - w2Char3MatLift h3 (w2Char3QuotMap h3 T)) +
          w2Char3MatLift h3 (w2Char3QuotMap h3 T) from (sub_add_cancel _ _).symm]
      refine Submodule.add_mem_sup ?_ ⟨w2Char3QuotMap h3 T, rfl⟩
      rw [NonUnitalSubalgebra.mem_toSubmodule, w2Char3TraceRadical_eq_ker h3, map_sub,
        w2Char3QuotMap_lift, sub_self]
  have hdim20 : Module.finrank F (mulAlg F (W2 F)) = 20 := by
    have := e.symm.finiteDimensional; have := hequivLin.symm.finiteDimensional
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (w2Char3TraceRadical F).toSubmodule (w2Char3Subalgebra h3).toSubmodule
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
    change Module.finrank F (mulAlg F (W2 F)) =
      Module.finrank F (w2Char3TraceRadical F) + Module.finrank F (w2Char3Subalgebra h3) at hsum
    omega
  refine ⟨hid.1, hid.2.1, hid.2.2.1, hid.2.2.2.1, hid.2.2.2.2, hdim20, hone, hdim12,
    hsq_ne, hcube, hfour, hjac, hdim8, ⟨hequiv⟩, hcompl,
    w2Char3QuotMap h3, fun P ↦ ⟨w2Char3MatLift h3 P, w2Char3QuotMap_lift h3 P⟩,
    fun T ↦ (w2Char3TraceRadical_eq_ker h3 T).symm⟩

end Papers.arxiv_2301_00388
