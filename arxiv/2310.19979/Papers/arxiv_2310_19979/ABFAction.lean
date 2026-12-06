module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979v2,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19979.ChebyshevIdentities
public import Papers.arxiv_2310_19979.WheelDiagram
public import TauCeti.KnotTheory.PDCode.Alexander.Basic

/-!
# Alexander-Burau-Fox Module and 3-Braid Recurrences

Formalizes Section 3 (Definitions 3.1–3.2, Lemmas 3.4–3.6, Corollary 3.9, Lemma 3.13,
Proposition 3.14, and Proposition 3.16) of Christiana, Guo, and Przytycki (`arXiv:2310.19979v2`):
- `ABFModule D` (`D.AlexanderModule` over `ℤ[T;T⁻¹]`) and `ReducedABFModule D base`,
- Specialization of `ABFModule D` at `t = -1` to `FoxColoringGroup D.toPDCode`,
- The 3-braid ABF representation on `(Fin 3 → M)`, the invariant relation
  `t² (a' - a) + t (b' - b) + (c' - c) = 0`, and the recursive polynomials
  `P_n^a, P_n^c, Q_n^a, Q_n^c` for `(σ₁ σ₂⁻¹)^n` (Lemmas 3.4, 3.5, 3.6),
- Closed-form expressions in terms of Chebyshev polynomials `S_n(z)` at `z = 1 - t - t⁻¹`
  (Corollary 3.9, Lemma 3.13),
- The `2 × 2` ABF presentation matrix `A_n` (Proposition 3.14) and determinant of the reduced
  matrix `A'_n` (Proposition 3.16).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_19979

open TauCeti TauCeti.BraidGroup TauCeti.OrientedPDCode LaurentPolynomial Finset Matrix

section ABFDefinitions

/-- Generators of the Alexander-Burau-Fox presentation of an oriented PD-code (Definition 3.1). -/
abbrev ABFGen {m : ℕ} (D : OrientedPDCode m) : Type :=
  Fin (4 * m) ⊕ Fin D.crossinglessComponentCount

/-- The Alexander-Burau-Fox module `ABF(D)` over `ℤ[T;T⁻¹]` (Definition 3.1), realized via
`TauCeti.OrientedPDCode.AlexanderModule`. -/
abbrev ABFModule {m : ℕ} (D : OrientedPDCode m) : Type :=
  D.AlexanderModule

/-- The generator of `ABFModule D` indexed by a diagram arc `a : PDArc D.toPDCode`. -/
def alexanderArcGenerator {m : ℕ} (D : OrientedPDCode m) :
    PDArc D.toPDCode → ABFModule D :=
  Quotient.lift D.alexanderGenerator fun _ _ h ↦ by
    induction h with
    | rel _ _ hr =>
      cases hr with
      | edgePair h => exact (D.alexanderGenerator_edgePair h).symm
      | over i slot hs => exact (D.alexanderGenerator_crossing_add_two_of_isOver hs).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

@[simp]
theorem alexanderArcGenerator_pdArcMk {m : ℕ} (D : OrientedPDCode m) (g : ABFGen D) :
    alexanderArcGenerator D (pdArcMk D.toPDCode g) = D.alexanderGenerator g := by rfl

/-- The reduced Alexander-Burau-Fox module `ABF^{red}(D)` obtained by setting one base generator
to zero (Definition 3.2). -/
abbrev ReducedABFModule {m : ℕ} (D : OrientedPDCode m) (base : ABFGen D) : Type :=
  D.AlexanderModule ⧸ Submodule.span ℤ[T;T⁻¹] ({D.alexanderGenerator base} : Set D.AlexanderModule)

/-- Canonical `ℤ[T;T⁻¹]`-linear isomorphism `ABF(D) / ⟨a_s⟩ ≃ ker(ε)` with the augmentation
kernel. -/
def reducedABFModuleEquivKerAug {m : ℕ} (D : OrientedPDCode m) (base : ABFGen D) :
    ReducedABFModule D base ≃ₗ[ℤ[T;T⁻¹]] LinearMap.ker D.alexanderAugmentation where
  toFun :=
    (Submodule.span ℤ[T;T⁻¹] ({D.alexanderGenerator base} : Set D.AlexanderModule)).liftQ
      ({ toFun := fun x ↦
           ⟨x - D.alexanderAugmentation x • D.alexanderGenerator base, by
             simp [LinearMap.mem_ker]⟩
         map_add' := fun x y ↦ by
           ext; simp [add_smul]; abel
         map_smul' := fun r x ↦ by
           ext; simp [mul_smul, smul_sub] } :
        D.AlexanderModule →ₗ[ℤ[T;T⁻¹]] LinearMap.ker D.alexanderAugmentation)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (by simp))
  invFun y := Submodule.Quotient.mk y.1
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      symm
      rw [Submodule.liftQ_apply, Submodule.Quotient.eq]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have : x - (x - D.alexanderAugmentation x • D.alexanderGenerator base) =
          D.alexanderAugmentation x • D.alexanderGenerator base := by abel
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  right_inv y := by
    ext
    rw [Submodule.liftQ_apply]
    simp [LinearMap.mem_ker.1 y.2]
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      induction y using Submodule.Quotient.induction_on with
      | H y =>
        rw [← Submodule.Quotient.mk_add, Submodule.liftQ_apply, Submodule.liftQ_apply,
          Submodule.liftQ_apply, map_add]
  map_smul' r x := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.liftQ_apply, Submodule.liftQ_apply, map_smul,
        RingHom.id_apply]

/-- Independence of `ReducedABFModule D base` from the choice of base arc generator. -/
def reducedABFModuleEquivOfBase {m : ℕ} (D : OrientedPDCode m) (s t : ABFGen D) :
    ReducedABFModule D s ≃ₗ[ℤ[T;T⁻¹]] ReducedABFModule D t :=
  (reducedABFModuleEquivKerAug D s).trans (reducedABFModuleEquivKerAug D t).symm

/-- The literal sum-of-all-arcs quotient `M(D) / ⟨∑_{a ∈ arcs(D)} a⟩` of Definition 3.2.
On `D_2 = wheelDiagram 2`, there are `4` distinct arcs (`card (PDArc D_2) = 4`), so the
augmentation of the sum of all arcs is `4`, yielding a quotient that surjects onto `ℤ / 4ℤ` (at
`t = -1`) and is not isomorphic to `ABF^{red}(D_2)` obtained by setting one arc to zero. -/
abbrev sumZeroReducedABFModule {m : ℕ} (D : OrientedPDCode m) : Type :=
  D.AlexanderModule ⧸
    Submodule.span ℤ[T;T⁻¹]
      ({∑ a : PDArc D.toPDCode, alexanderArcGenerator D a} : Set D.AlexanderModule)

theorem alexanderAugmentation_sum_all_wheelDiagram_two :
    (wheelDiagram 2).alexanderAugmentation
      (∑ g : ABFGen (wheelDiagram 2), (wheelDiagram 2).alexanderGenerator g) = 16 := by
  have hc : (wheelDiagram 2).crossinglessComponentCount = 0 :=
    crossinglessComponentCount_wheelDiagram (by omega)
  have hlen : (wheelBraidWord 2).length = 4 := by rw [length_wheelBraidWord]
  rw [map_sum]
  simp only [alexanderAugmentation_alexanderGenerator, Finset.sum_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, hc, hlen]
  norm_num

/-- Ring homomorphism `ℤ[T;T⁻¹] →+* ℤ` evaluating `T ↦ -1`. -/
def evalNegOne : ℤ[T;T⁻¹] →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : Units ℤ)

theorem evalNegOne_def :
    evalNegOne = LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : Units ℤ) := by rfl

@[simp]
theorem evalNegOne_T (n : ℤ) : evalNegOne (T n) = ((-1 : Units ℤ) ^ n : Units ℤ) := by
  simp [evalNegOne]

theorem evalNegOne_T_one : evalNegOne (T 1) = -1 := by
  simp

theorem evalNegOne_T_neg_one : evalNegOne (T (-1)) = -1 := by
  simp

section ABFSpecialize

/-- Local `ℤ[T;T⁻¹]`-module structure on `FoxColoringGroup D.toPDCode` via `T ↦ -1`. -/
local instance instModuleLaurentFoxColoring {m : ℕ} (D : OrientedPDCode m) :
    Module ℤ[T;T⁻¹] (FoxColoringGroup D.toPDCode) :=
  Module.compHom (FoxColoringGroup D.toPDCode) evalNegOne

/-- At `t = -1`, `ABFModule D` specializes via `evalNegOne` to `FoxColoringGroup D.toPDCode`
(Section 3, Remark before Definition 3.1). -/
def abfToFoxSpecialize {m : ℕ} (D : OrientedPDCode m) :
    ABFModule D →ₛₗ[evalNegOne] FoxColoringGroup D.toPDCode :=
  let lift : D.AlexanderModule →ₗ[ℤ[T;T⁻¹]] FoxColoringGroup D.toPDCode :=
    D.alexanderLift
      (fun g ↦ foxColoringGenerator D.toPDCode g)
      (fun h ↦ foxColoringGenerator_edgePair D.toPDCode h)
      (fun i slot ↦ by
        change foxColoringGenerator D.toPDCode (.inl (D.toPDCode.crossing i (slot + 2))) =
          evalNegOne (D.alexanderWeight i slot) •
            foxColoringGenerator D.toPDCode (.inl (D.toPDCode.crossing i slot)) +
          evalNegOne (1 - D.alexanderWeight i slot) •
            foxColoringGenerator D.toPDCode (.inl (D.toPDCode.crossing i (slot + 1)))
        have hw : evalNegOne (D.alexanderWeight i slot) =
            if D.toPDCode.isOver i slot then 1 else -1 := by
          rw [D.alexanderWeight_def]
          have hsign : D.crossingSign i = 1 ∨ D.crossingSign i = -1 := by
            rw [D.crossingSign_def]; split_ifs <;> simp
          split_ifs with ho hdir
          · simp
          · simp only [evalNegOne_T, zpow_neg]
            rcases hsign with hs | hs <;> simp [hs]
          · simp only [evalNegOne_T]
            rcases hsign with hs | hs <;> simp [hs]
        rw [map_sub, map_one, hw]
        cases ho : D.toPDCode.isOver i slot
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
          have hcr := foxColoringGenerator_crossing_of_not_isOver D.toPDCode i slot ho
          have h11 : (1 : ℤ) + 1 = 2 := rfl
          rw [h11]
          change foxColoringGenerator D.toPDCode (.inl (D.toPDCode.crossing i (slot + 2))) =
            (-1 : ℤ) • foxColoringGenerator D.toPDCode (.inl (D.toPDCode.crossing i slot)) +
            (2 : ℤ) • foxColoringGenerator D.toPDCode (.inl (D.toPDCode.crossing i (slot + 1)))
          simp only [neg_smul, two_zsmul] at hcr ⊢
          rw [← sub_eq_zero] at hcr ⊢
          rw [← neg_eq_zero]
          convert hcr using 1
          abel
        · simp only [↓reduceIte, sub_self, zero_smul, add_zero, one_smul]
          exact foxColoringGenerator_crossing_of_isOver D.toPDCode i slot ho)
  { toFun := lift.toFun
    map_add' := lift.map_add'
    map_smul' := lift.map_smul' }

@[simp]
theorem abfToFoxSpecialize_alexanderGenerator {m : ℕ} (D : OrientedPDCode m) (g : ABFGen D) :
    abfToFoxSpecialize D (D.alexanderGenerator g) = foxColoringGenerator D.toPDCode g :=
  D.alexanderLift_alexanderGenerator _ _ _ g

end ABFSpecialize

end ABFDefinitions

section ABFBraidAction

variable {R : Type*} [CommRing R] (t tInv : R)

/-- The parameter `z = 1 - t - t⁻¹` of Section 3. -/
def abfZ : R := 1 - t - tInv

theorem abfZ_def : abfZ t tInv = 1 - t - tInv := by rfl

/-- Chebyshev polynomial of the second kind evaluated at `z = 1 - t - t⁻¹`. -/
def abfS (n : ℤ) : R := chebS (abfZ t tInv) n

theorem abfS_def (n : ℤ) : abfS t tInv n = chebS (abfZ t tInv) n := by rfl

/-- Action of `σ₁` on `(a, b, c)` in the ABF representation:
`(a, b, c) ↦ (b, t a + (1 - t) b, c)`. -/
def abfSigmaZero (v : Fin 3 → R) : Fin 3 → R :=
  ![v 1, t * v 0 + (1 - t) * v 1, v 2]

theorem abfSigmaZero_def (v : Fin 3 → R) :
    abfSigmaZero t v = ![v 1, t * v 0 + (1 - t) * v 1, v 2] := by rfl

/-- Action of `σ₂⁻¹` on `(a, b, c)` in the ABF representation:
`(a, b, c) ↦ (a, (1 - t⁻¹) b + t⁻¹ c, b)`. -/
def abfSigmaOneInv (v : Fin 3 → R) : Fin 3 → R :=
  ![v 0, (1 - tInv) * v 1 + tInv * v 2, v 1]

theorem abfSigmaOneInv_def (v : Fin 3 → R) :
    abfSigmaOneInv tInv v = ![v 0, (1 - tInv) * v 1 + tInv * v 2, v 1] := by rfl

/-- One full twist step `σ₁ σ₂⁻¹` on `(a, b, c)` (acting left-to-right on braid letters:
first `σ₁`, then `σ₂⁻¹`). -/
def abfTwistStep (v : Fin 3 → R) : Fin 3 → R :=
  abfSigmaOneInv tInv (abfSigmaZero t v)

theorem abfTwistStep_def (v : Fin 3 → R) :
    abfTwistStep t tInv v = abfSigmaOneInv tInv (abfSigmaZero t v) := by rfl

/-- The linear invariant `t² (a' - a) + t (b' - b) + (c' - c)` is preserved by `abfTwistStep`
when `t * tInv = 1` (Section 3, line 643). -/
theorem abfTwistStep_invariant (ht : t * tInv = 1) (v : Fin 3 → R) :
    t ^ 2 * (abfTwistStep t tInv v 0 - v 0) +
      t * (abfTwistStep t tInv v 1 - v 1) +
      (abfTwistStep t tInv v 2 - v 2) = 0 := by
  simp only [abfTwistStep, abfSigmaZero, abfSigmaOneInv, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination -(t * v 0 + (1 - t) * v 1 - v 2) * ht

/-- Polynomials `P_n(a, c)` and `Q_n(a, c)` encoding the endpoints `a' = P_n + a` and `c' = Q_n + c`
of `(σ₁ σ₂⁻¹)^n` with `b = 0` (Section 3, lines 645–670). -/
def abfPQ : ℕ → R → R → R × R
  | 0, _, _ => (0, 0)
  | n + 1, a, c =>
      let pq := abfPQ n a c
      let pNext := -t * pq.1 - tInv * pq.2 - a
      let qNext := (1 - t) * pNext + t * pq.1 + a - c
      (pNext, qNext)

/-- First component `P_n(a, c)` of `(σ₁ σ₂⁻¹)^n` in the ABF action with `b = 0`. -/
def abfP (n : ℕ) (a c : R) : R := (abfPQ t tInv n a c).1

/-- Second component `Q_n(a, c)` of `(σ₁ σ₂⁻¹)^n` in the ABF action with `b = 0`. -/
def abfQ (n : ℕ) (a c : R) : R := (abfPQ t tInv n a c).2

@[simp] theorem abfP_zero (a c : R) : abfP t tInv 0 a c = 0 := by rfl
@[simp] theorem abfQ_zero (a c : R) : abfQ t tInv 0 a c = 0 := by rfl

/-- Lemma 3.4 (1): `P_{n+1} = -t P_n - t⁻¹ Q_n - a`. -/
theorem abfP_succ (n : ℕ) (a c : R) :
    abfP t tInv (n + 1) a c = -t * abfP t tInv n a c - tInv * abfQ t tInv n a c - a := by rfl

/-- Lemma 3.4 (2): `Q_{n+1} = (1 - t) P_{n+1} + t P_n + a - c`. -/
theorem abfQ_succ (n : ℕ) (a c : R) :
    abfQ t tInv (n + 1) a c =
      (1 - t) * abfP t tInv (n + 1) a c + t * abfP t tInv n a c + a - c := by rfl

/-- Connection with `abfTwistStep` starting at `(a, 0, c)`: after `n` steps of `σ₁ σ₂⁻¹`,
the output is `(abfP n a c + a, -t * abfP n a c - tInv * abfQ n a c, abfQ n a c + c)`. -/
theorem abfTwistStep_iterate_zero_mid (n : ℕ) (a c : R) :
    (abfTwistStep t tInv)^[n] ![a, 0, c] =
      ![abfP t tInv n a c + a, -t * abfP t tInv n a c - tInv * abfQ t tInv n a c,
        abfQ t tInv n a c + c] := by
  induction n with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, abfTwistStep, abfSigmaZero, abfSigmaOneInv,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [abfP_succ]
      ring
    · simp only [Fin.mk_one, Fin.isValue, abfTwistStep, abfSigmaZero, abfSigmaOneInv,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [abfQ_succ, abfP_succ]
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, abfTwistStep, abfSigmaZero, abfSigmaOneInv,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [abfQ_succ, abfP_succ]
      ring

/-- Coefficient polynomial `P_n^a = P_n(1, 0)` (Section 3, lines 649–661). -/
def abfPa (n : ℕ) : R := abfP t tInv n 1 0

/-- Coefficient polynomial `P_n^c = P_n(0, 1)` (Section 3, lines 649–661). -/
def abfPc (n : ℕ) : R := abfP t tInv n 0 1

/-- Coefficient polynomial `Q_n^a = Q_n(1, 0)` (Section 3, lines 649–661). -/
def abfQa (n : ℕ) : R := abfQ t tInv n 1 0

/-- Coefficient polynomial `Q_n^c = Q_n(0, 1)` (Section 3, lines 649–661). -/
def abfQc (n : ℕ) : R := abfQ t tInv n 0 1

theorem abfPa_def (n : ℕ) : abfPa t tInv n = abfP t tInv n 1 0 := by rfl
theorem abfPc_def (n : ℕ) : abfPc t tInv n = abfP t tInv n 0 1 := by rfl
theorem abfQa_def (n : ℕ) : abfQa t tInv n = abfQ t tInv n 1 0 := by rfl
theorem abfQc_def (n : ℕ) : abfQc t tInv n = abfQ t tInv n 0 1 := by rfl

@[simp] theorem abfPa_zero : abfPa t tInv 0 = 0 := by rfl
@[simp] theorem abfPc_zero : abfPc t tInv 0 = 0 := by rfl
@[simp] theorem abfQa_zero : abfQa t tInv 0 = 0 := by rfl
@[simp] theorem abfQc_zero : abfQc t tInv 0 = 0 := by rfl

@[simp] theorem abfPa_one : abfPa t tInv 1 = -1 := by simp [abfPa, abfP_succ]
@[simp] theorem abfPc_one : abfPc t tInv 1 = 0 := by simp [abfPc, abfP_succ]
@[simp] theorem abfQa_one : abfQa t tInv 1 = t := by
  change (1 - t) * abfPa t tInv 1 + t * abfPa t tInv 0 + 1 - 0 = t
  rw [abfPa_one, abfPa_zero]
  ring
@[simp] theorem abfQc_one : abfQc t tInv 1 = -1 := by
  change (1 - t) * abfPc t tInv 1 + t * abfPc t tInv 0 + 0 - 1 = -1
  rw [abfPc_one, abfPc_zero]
  ring

theorem abfPa_two (ht : t * tInv = 1) : abfPa t tInv 2 = t - 2 := by
  change -t * abfPa t tInv 1 - tInv * abfQa t tInv 1 - 1 = t - 2
  rw [abfPa_one, abfQa_one]
  linear_combination -1 * ht

theorem abfPc_two : abfPc t tInv 2 = tInv := by
  change -t * abfPc t tInv 1 - tInv * abfQc t tInv 1 - 0 = tInv
  rw [abfPc_one, abfQc_one]
  ring

/-- Linearity of `abfP` and `abfQ` in `(a, c)`. -/
theorem abfPQ_linear (n : ℕ) (a c : R) :
    abfP t tInv n a c = abfPa t tInv n * a + abfPc t tInv n * c ∧
      abfQ t tInv n a c = abfQa t tInv n * a + abfQc t tInv n * c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ihp, ihq⟩
    have hp : abfP t tInv (k + 1) a c = abfPa t tInv (k + 1) * a + abfPc t tInv (k + 1) * c := by
      rw [abfP_succ, ihp, ihq]
      change _ = (-t * abfPa t tInv k - tInv * abfQa t tInv k - 1) * a +
        (-t * abfPc t tInv k - tInv * abfQc t tInv k - 0) * c
      ring
    refine ⟨hp, ?_⟩
    rw [abfQ_succ, hp, ihp]
    change _ = ((1 - t) * abfPa t tInv (k + 1) + t * abfPa t tInv k + 1 - 0) * a +
      ((1 - t) * abfPc t tInv (k + 1) + t * abfPc t tInv k + 0 - 1) * c
    ring

/-- Lemma 3.5 (1): `Q_n^a = (1 - t) P_n^a + t P_{n-1}^a + 1` for `1 ≤ n`. -/
theorem abfQa_eq (n : ℕ) :
    abfQa t tInv (n + 1) = (1 - t) * abfPa t tInv (n + 1) + t * abfPa t tInv n + 1 := by
  simp [abfQa, abfPa, abfQ_succ]

/-- Lemma 3.5 (2): `Q_n^c = (1 - t) P_n^c + t P_{n-1}^c - 1` for `1 ≤ n`. -/
theorem abfQc_eq (n : ℕ) :
    abfQc t tInv (n + 1) = (1 - t) * abfPc t tInv (n + 1) + t * abfPc t tInv n - 1 := by
  simp [abfQc, abfPc, abfQ_succ]

/-- Lemma 3.6 (1): `P_{n+2}^a = z P_{n+1}^a - P_n^a - (1 + t⁻¹)`. -/
theorem abfPa_add_two (ht : t * tInv = 1) (n : ℕ) :
    abfPa t tInv (n + 2) =
      abfZ t tInv * abfPa t tInv (n + 1) - abfPa t tInv n - (1 + tInv) := by
  have hp2 : abfPa t tInv (n + 2) = -t * abfPa t tInv (n + 1) - tInv * abfQa t tInv (n + 1) - 1 :=
    rfl
  rw [hp2, abfQa_eq, abfZ]
  linear_combination (abfPa t tInv (n + 1) - abfPa t tInv n) * ht

/-- Lemma 3.6 (2): `P_{n+2}^c = z P_{n+1}^c - P_n^c + t⁻¹`. -/
theorem abfPc_add_two (ht : t * tInv = 1) (n : ℕ) :
    abfPc t tInv (n + 2) =
      abfZ t tInv * abfPc t tInv (n + 1) - abfPc t tInv n + tInv := by
  have hp2 : abfPc t tInv (n + 2) = -t * abfPc t tInv (n + 1) - tInv * abfQc t tInv (n + 1) - 0 :=
    rfl
  rw [hp2, abfQc_eq, abfZ]
  linear_combination (abfPc t tInv (n + 1) - abfPc t tInv n) * ht

/-- Corollary 3.9 (1): `P_n^a = -S_{n-1}(z) - (1 + t⁻¹) ∑_{j=0}^{n-2} S_j(z)`. -/
theorem abfPa_eq_chebS (ht : t * tInv = 1) (n : ℕ) :
    abfPa t tInv n =
      -abfS t tInv ((n : ℤ) - 1) - (1 + tInv) * ∑ j ∈ range (n - 1), abfS t tInv j := by
  have h := linear_recurrence_eq_chebS_sum (z := abfZ t tInv) (P := abfPa t tInv)
    (c := fun _ ↦ -(1 + tInv)) (fun k ↦ by
      rw [abfPa_add_two t tInv ht k]
      ring) n
  rw [abfPa_one, abfPa_zero, ← sum_mul] at h
  simp only [abfS, mul_neg, mul_one, mul_zero, sub_zero] at h ⊢
  linear_combination h

/-- Corollary 3.9 (2): `P_n^c = t⁻¹ ∑_{j=0}^{n-2} S_j(z)`. -/
theorem abfPc_eq_chebS (ht : t * tInv = 1) (n : ℕ) :
    abfPc t tInv n = tInv * ∑ j ∈ range (n - 1), abfS t tInv j := by
  have h := linear_recurrence_eq_chebS_sum (z := abfZ t tInv) (P := abfPc t tInv)
    (c := fun _ ↦ tInv) (abfPc_add_two t tInv ht) n
  rw [abfPc_one, abfPc_zero, ← sum_mul] at h
  simp only [abfS, mul_zero, sub_zero] at h ⊢
  linear_combination h

/-- Lemma 3.13 (1): `P_{2k}^a = -S_{k-1}((S_k + S_{k-1}) + t⁻¹(S_{k-1} + S_{k-2}))` (`1 ≤ k`). -/
theorem abfPa_two_mul (ht : t * tInv = 1) (k : ℕ) :
    abfPa t tInv (2 * k) =
      -abfS t tInv ((k : ℤ) - 1) *
        ((abfS t tInv k + abfS t tInv ((k : ℤ) - 1)) +
          tInv * (abfS t tInv ((k : ℤ) - 1) + abfS t tInv ((k : ℤ) - 2))) := by
  rw [abfPa_eq_chebS t tInv ht (2 * k)]
  have hsum : ∑ j ∈ range (2 * k - 1), abfS t tInv j =
      abfS t tInv ((k : ℤ) - 1) * (abfS t tInv ((k : ℤ) - 1) + abfS t tInv ((k : ℤ) - 2)) := by
    simp only [abfS]
    exact sum_range_chebS_even (abfZ t tInv) k
  have hodd : abfS t tInv (((2 * k : ℕ) : ℤ) - 1) =
      abfS t tInv ((k : ℤ) - 1) * (abfS t tInv k - abfS t tInv ((k : ℤ) - 2)) := by
    have h1 := chebS_two_mul_add_one (abfZ t tInv) ((k : ℤ) - 1)
    have hidx1 : 2 * ((k : ℤ) - 1) + 1 = ((2 * k : ℕ) : ℤ) - 1 := by push_cast; ring
    have hidx2 : ((k : ℤ) - 1) + 1 = (k : ℤ) := by ring
    have hidx3 : ((k : ℤ) - 1) - 1 = (k : ℤ) - 2 := by ring
    rw [hidx1, hidx2, hidx3] at h1
    exact h1
  rw [hsum, hodd]
  ring

/-- Lemma 3.13 (2): `P_{2k+1}^a = -(S_{k-1} + S_k)(S_k + t⁻¹ S_{k-1})`. -/
theorem abfPa_two_mul_add_one (ht : t * tInv = 1) (k : ℕ) :
    abfPa t tInv (2 * k + 1) =
      -(abfS t tInv ((k : ℤ) - 1) + abfS t tInv k) *
        (abfS t tInv k + tInv * abfS t tInv ((k : ℤ) - 1)) := by
  rw [abfPa_eq_chebS t tInv ht (2 * k + 1)]
  have hsum : ∑ j ∈ range ((2 * k + 1) - 1), abfS t tInv j =
      abfS t tInv ((k : ℤ) - 1) * (abfS t tInv ((k : ℤ) - 1) + abfS t tInv k) := by
    simp only [abfS]
    exact sum_range_chebS_odd (abfZ t tInv) k
  have heven : abfS t tInv (((2 * k + 1 : ℕ) : ℤ) - 1) =
      (abfS t tInv k - abfS t tInv ((k : ℤ) - 1)) *
        (abfS t tInv k + abfS t tInv ((k : ℤ) - 1)) := by
    have h1 := chebS_two_mul (abfZ t tInv) (k : ℤ)
    have hidx : 2 * (k : ℤ) = ((2 * k + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [hidx] at h1
    exact h1
  rw [hsum, heven]
  ring

/-- Lemma 3.13 (3): `P_{2k}^c = t⁻¹ S_{k-1}(S_{k-1} + S_{k-2})`. -/
theorem abfPc_two_mul (ht : t * tInv = 1) (k : ℕ) :
    abfPc t tInv (2 * k) =
      tInv * abfS t tInv ((k : ℤ) - 1) *
        (abfS t tInv ((k : ℤ) - 1) + abfS t tInv ((k : ℤ) - 2)) := by
  rw [abfPc_eq_chebS t tInv ht (2 * k)]
  simp only [abfS]
  rw [sum_range_chebS_even (abfZ t tInv) k]
  ring

/-- Lemma 3.13 (4): `P_{2k+1}^c = t⁻¹ S_{k-1}(S_{k-1} + S_k)`. -/
theorem abfPc_two_mul_add_one (ht : t * tInv = 1) (k : ℕ) :
    abfPc t tInv (2 * k + 1) =
      tInv * abfS t tInv ((k : ℤ) - 1) *
        (abfS t tInv ((k : ℤ) - 1) + abfS t tInv k) := by
  rw [abfPc_eq_chebS t tInv ht (2 * k + 1)]
  simp only [abfS]
  rw [sum_range_chebS_odd (abfZ t tInv) k]
  ring

/-- The sequence `g_n` of Proposition 3.14: `g_{2k} = S_{k-1}(z)` and
`g_{2k+1} = S_{k-1}(z) + S_k(z)`. -/
def abfG (n : ℤ) : R :=
  if n % 2 = 0 then abfS t tInv (n / 2 - 1)
  else abfS t tInv ((n - 1) / 2 - 1) + abfS t tInv ((n - 1) / 2)

theorem abfG_two_mul (k : ℤ) : abfG t tInv (2 * k) = abfS t tInv (k - 1) := by
  simp only [abfG, Int.mul_emod_right, ↓reduceIte]
  congr 1; omega

theorem abfG_two_mul_add_one (k : ℤ) :
    abfG t tInv (2 * k + 1) = abfS t tInv (k - 1) + abfS t tInv k := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [abfG, hmod, ↓reduceIte]
  have hd : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hd]

/-- The `2 × 2` ABF relation matrix `A_n` of `(σ₁ σ₂⁻¹)^n` (Section 3, line 654). -/
def abfMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![abfPa t tInv n, abfPc t tInv n; abfQa t tInv n, abfQc t tInv n]

theorem abfMatrix_def (n : ℕ) :
    abfMatrix t tInv n =
      !![abfPa t tInv n, abfPc t tInv n; abfQa t tInv n, abfQc t tInv n] := by rfl

/-- Proposition 3.14 (corrected diagonal signs): closed form of `A_n` in terms of `g_n`. -/
theorem abfMatrix_eq_chebG (ht : t * tInv = 1) {n : ℕ} :
    abfMatrix t tInv n =
      !![-abfG t tInv n * (abfG t tInv ((n : ℤ) + 1) + tInv * abfG t tInv ((n : ℤ) - 1)),
         tInv * abfG t tInv n * abfG t tInv ((n : ℤ) - 1);
         t * abfG t tInv n * abfG t tInv ((n : ℤ) + 1),
         -abfG t tInv n * (abfG t tInv ((n : ℤ) + 1) + t * abfG t tInv ((n : ℤ) - 1))] := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases k with _ | m
    · have hg0 : abfG t tInv 0 = 0 := by
        simpa [abfS_def, chebS_neg_one] using abfG_two_mul t tInv 0
      simp [abfMatrix, hg0]
    rw [← two_mul]
    have hg2k : abfG t tInv ((2 * (m + 1) : ℕ) : ℤ) = abfS t tInv (m : ℤ) := by
      have h := abfG_two_mul t tInv ((m : ℤ) + 1)
      rw [show ((2 * (m + 1) : ℕ) : ℤ) = 2 * ((m : ℤ) + 1) by push_cast; ring, h]
      congr 1; ring
    have hg2k_p1 : abfG t tInv (((2 * (m + 1) : ℕ) : ℤ) + 1) =
        abfS t tInv (m : ℤ) + abfS t tInv ((m : ℤ) + 1) := by
      have h := abfG_two_mul_add_one t tInv ((m : ℤ) + 1)
      rw [show (((2 * (m + 1) : ℕ) : ℤ) + 1) = 2 * ((m : ℤ) + 1) + 1 by push_cast; ring, h]
      congr 1; congr 1; ring
    have hg2k_m1 : abfG t tInv (((2 * (m + 1) : ℕ) : ℤ) - 1) =
        abfS t tInv ((m : ℤ) - 1) + abfS t tInv (m : ℤ) := by
      have h := abfG_two_mul_add_one t tInv (m : ℤ)
      rw [show (((2 * (m + 1) : ℕ) : ℤ) - 1) = 2 * (m : ℤ) + 1 by push_cast; ring, h]
    have hPa := abfPa_two_mul t tInv ht (m + 1)
    have hPc := abfPc_two_mul t tInv ht (m + 1)
    have hPa_prev := abfPa_two_mul_add_one t tInv ht m
    have hPc_prev := abfPc_two_mul_add_one t tInv ht m
    have hQa := abfQa_eq t tInv (2 * m + 1)
    have hQc := abfQc_eq t tInv (2 * m + 1)
    have hidx : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hidx] at hQa hQc
    have hSm1 : abfS t tInv ((m : ℤ) + 1) =
        abfZ t tInv * abfS t tInv (m : ℤ) - abfS t tInv ((m : ℤ) - 1) :=
      chebS_add_one (abfZ t tInv) (m : ℤ)
    have hsq : abfS t tInv ((m : ℤ) - 1) ^ 2 + abfS t tInv (m : ℤ) ^ 2 -
        abfZ t tInv * abfS t tInv ((m : ℤ) - 1) * abfS t tInv (m : ℤ) = 1 := by
      have h := chebS_sq_add_chebS_sq (abfZ t tInv) ((m : ℤ) - 1)
      rw [show (m : ℤ) - 1 + 1 = (m : ℤ) by ring] at h
      exact h
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [abfMatrix, Matrix.of_apply, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, hg2k, hg2k_p1, hg2k_m1, hPa]
      push_cast
      rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by ring, show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring]
      ring
    · simp only [abfMatrix, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hg2k, hg2k_m1, hPc]
      push_cast
      rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by ring, show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring]
      ring
    · simp only [abfMatrix, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, hg2k, hg2k_p1, hQa, hPa, hPa_prev]
      push_cast
      rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by ring, show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring,
        hSm1, abfZ]
      simp only [abfZ] at hsq
      linear_combination
        (abfS t tInv (m : ℤ) ^ 2 - abfS t tInv ((m : ℤ) - 1) ^ 2) * ht - hsq
    · simp only [abfMatrix, Matrix.of_apply, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hg2k, hg2k_p1, hg2k_m1, hQc, hPc, hPc_prev]
      push_cast
      rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by ring, show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring,
        hSm1, abfZ]
      simp only [abfZ] at hsq
      linear_combination
        (abfS t tInv ((m : ℤ) - 1) ^ 2 - abfS t tInv (m : ℤ) ^ 2) * ht + hsq
  · have hg_mid : abfG t tInv ((2 * k + 1 : ℕ) : ℤ) =
        abfS t tInv ((k : ℤ) - 1) + abfS t tInv (k : ℤ) := by
      have h := abfG_two_mul_add_one t tInv (k : ℤ)
      rw [show ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by push_cast; ring, h]
    have hg_p1 : abfG t tInv (((2 * k + 1 : ℕ) : ℤ) + 1) = abfS t tInv (k : ℤ) := by
      have h := abfG_two_mul t tInv ((k : ℤ) + 1)
      rw [show (((2 * k + 1 : ℕ) : ℤ) + 1) = 2 * ((k : ℤ) + 1) by push_cast; ring, h]
      congr 1; ring
    have hg_m1 : abfG t tInv (((2 * k + 1 : ℕ) : ℤ) - 1) = abfS t tInv ((k : ℤ) - 1) := by
      have h := abfG_two_mul t tInv (k : ℤ)
      rw [show (((2 * k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) by push_cast; ring, h]
    have hPa := abfPa_two_mul_add_one t tInv ht k
    have hPc := abfPc_two_mul_add_one t tInv ht k
    have hPa_prev := abfPa_two_mul t tInv ht k
    have hPc_prev := abfPc_two_mul t tInv ht k
    have hQa := abfQa_eq t tInv (2 * k)
    have hQc := abfQc_eq t tInv (2 * k)
    have hSk : abfS t tInv (k : ℤ) =
        abfZ t tInv * abfS t tInv ((k : ℤ) - 1) - abfS t tInv ((k : ℤ) - 2) := by
      have h := chebS_add_one (abfZ t tInv) ((k : ℤ) - 1)
      rw [show (k : ℤ) - 1 + 1 = (k : ℤ) by ring, show (k : ℤ) - 1 - 1 = (k : ℤ) - 2 by ring] at h
      exact h
    have hsq_k : abfS t tInv ((k : ℤ) - 2) ^ 2 + abfS t tInv ((k : ℤ) - 1) ^ 2 -
        abfZ t tInv * abfS t tInv ((k : ℤ) - 2) * abfS t tInv ((k : ℤ) - 1) = 1 := by
      have h := chebS_sq_add_chebS_sq (abfZ t tInv) ((k : ℤ) - 2)
      rw [show (k : ℤ) - 2 + 1 = (k : ℤ) - 1 by ring] at h
      exact h
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [abfMatrix, Matrix.of_apply, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, hg_mid, hg_p1, hg_m1, hPa]
    · simp only [abfMatrix, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hg_mid, hg_m1, hPc]
      ring
    · simp only [abfMatrix, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        hg_mid, hg_p1, hQa, hPa, hPa_prev, hSk, abfZ]
      simp only [abfZ] at hsq_k
      linear_combination
        (-2 * abfS t tInv ((k : ℤ) - 1) * abfS t tInv ((k : ℤ) - 2) +
          (1 - t - tInv) * abfS t tInv ((k : ℤ) - 1) ^ 2) * ht - hsq_k
    · simp only [abfMatrix, Matrix.of_apply, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hg_mid, hg_p1, hg_m1, hQc, hPc, hPc_prev, hSk, abfZ]
      simp only [abfZ] at hsq_k
      linear_combination
        (2 * abfS t tInv ((k : ℤ) - 1) * abfS t tInv ((k : ℤ) - 2) +
          (t + tInv - 1) * abfS t tInv ((k : ℤ) - 1) ^ 2) * ht + hsq_k

/-- The reduced ABF matrix `A'_n` obtained by factoring out `-g_n` from `A_n`
(Section 3.3, line 984, with corrected diagonal signs matching Proposition 3.16). -/
def abfReducedMatrix (n : ℤ) : Matrix (Fin 2) (Fin 2) R :=
  !![abfG t tInv (n + 1) + tInv * abfG t tInv (n - 1), -tInv * abfG t tInv (n - 1);
     -t * abfG t tInv (n + 1), abfG t tInv (n + 1) + t * abfG t tInv (n - 1)]

theorem abfReducedMatrix_def (n : ℤ) :
    abfReducedMatrix t tInv n =
      !![abfG t tInv (n + 1) + tInv * abfG t tInv (n - 1), -tInv * abfG t tInv (n - 1);
         -t * abfG t tInv (n + 1), abfG t tInv (n + 1) + t * abfG t tInv (n - 1)] := by rfl

theorem neg_abfG_smul_abfReducedMatrix (ht : t * tInv = 1) {n : ℕ} :
    (-abfG t tInv n) • abfReducedMatrix t tInv n = abfMatrix t tInv n := by
  rw [abfMatrix_eq_chebG t tInv ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [abfReducedMatrix] <;> ring

/-- Concrete counterexample on `ℤ[T;T⁻¹]` at `n = 2` (`g_0 = S_{-1} = 0`, `g_1 = S_{-1} + S_0 = 1`,
`g_2 = S_0 = 1`) showing that Proposition 3.14 and Subsection 3.3 require
`+t⁻¹ g_{n-1}` rather than `-t⁻¹ g_{n-1}` in the `(1, 1)` entry: at `n = 2`,
`(A_2)_{0,0} = -g_2 (g_3 + t⁻¹ g_1) = -(2 - t - t⁻¹ + t⁻¹) = t - 2 ≠ -g_2 (g_3 - t⁻¹ g_1)`. -/
theorem abfMatrix_two_entry_counterexample :
    abfMatrix (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) 2 0 0 ≠
      -abfG (T (1 : ℤ)) (T (-1)) 2 *
        (abfG (T (1 : ℤ)) (T (-1)) 3 - T (-1) * abfG (T (1 : ℤ)) (T (-1)) 1) := by
  have htt : (T (1 : ℤ) : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  rw [abfMatrix_eq_chebG (T 1) (T (-1)) htt]
  have hg1 : abfG (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) 1 = 1 := by
    simpa [abfS] using abfG_two_mul_add_one (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) 0
  have hg2 : abfG (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) 2 = 1 := by
    simpa [abfS] using abfG_two_mul (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) 1
  simp only [Nat.cast_ofNat, Matrix.of_apply, Matrix.cons_val_zero, hg1, hg2, neg_mul, one_mul,
    mul_one, ne_eq, neg_inj]
  intro h
  norm_num at h
  rw [hg1] at h
  have h2 : (2 : ℤ[T;T⁻¹]) * T (-1) = 0 := by linear_combination h
  have h0 : (2 : ℤ[T;T⁻¹]) = 0 := by
    calc
      (2 : ℤ[T;T⁻¹]) = (2 * T (-1)) * T 1 := by
        rw [mul_assoc, ← T_add]; simp
      _ = 0 := by rw [h2, zero_mul]
  exact absurd (congrArg (fun p ↦ p.coeff 0) h0) (by simp)

/-- Proposition 3.16 (1): `det(A'_{2k+1}) = 1`. -/
theorem det_abfReducedMatrix_odd (ht : t * tInv = 1) (k : ℤ) :
    (abfReducedMatrix t tInv (2 * k + 1)).det = 1 := by
  have hg_p1 : abfG t tInv (2 * k + 1 + 1) = abfS t tInv k := by
    have h := abfG_two_mul t tInv (k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h]
    congr 1; ring
  have hg_m1 : abfG t tInv (2 * k + 1 - 1) = abfS t tInv (k - 1) := by
    have h := abfG_two_mul t tInv k
    rw [show 2 * k + 1 - 1 = 2 * k by ring, h]
  have hsq : abfS t tInv (k - 1) ^ 2 + abfS t tInv k ^ 2 -
      abfZ t tInv * abfS t tInv (k - 1) * abfS t tInv k = 1 := by
    have h := chebS_sq_add_chebS_sq (abfZ t tInv) (k - 1)
    rw [show k - 1 + 1 = k by ring] at h
    exact h
  simp only [abfReducedMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hg_p1, hg_m1]
  have hid : (abfS t tInv k + tInv * abfS t tInv (k - 1)) *
      (abfS t tInv k + t * abfS t tInv (k - 1)) -
      ((-tInv * abfS t tInv (k - 1)) * (-t * abfS t tInv k)) =
      (abfS t tInv (k - 1) ^ 2 + abfS t tInv k ^ 2 -
        abfZ t tInv * abfS t tInv (k - 1) * abfS t tInv k) +
        (t * tInv - 1) * (abfS t tInv (k - 1) ^ 2 - abfS t tInv (k - 1) * abfS t tInv k) := by
    simp only [abfZ]; ring
  rw [hid, hsq, ht]
  ring

/-- Proposition 3.16 (2): `det(A'_{2k}) = 3 - t - t⁻¹`. -/
theorem det_abfReducedMatrix_even (ht : t * tInv = 1) (k : ℤ) :
    (abfReducedMatrix t tInv (2 * k)).det = 3 - t - tInv := by
  have hg_p1 : abfG t tInv (2 * k + 1) = abfS t tInv (k - 1) + abfS t tInv k :=
    abfG_two_mul_add_one t tInv k
  have hg_m1 : abfG t tInv (2 * k - 1) = abfS t tInv (k - 2) + abfS t tInv (k - 1) := by
    have h := abfG_two_mul_add_one t tInv (k - 1)
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by ring, h]
    congr 1; congr 1; ring
  have hsq2 : abfS t tInv (k - 2) ^ 2 + abfS t tInv (k - 1) ^ 2 -
      abfZ t tInv * abfS t tInv (k - 2) * abfS t tInv (k - 1) = 1 := by
    have h := chebS_sq_add_chebS_sq (abfZ t tInv) (k - 2)
    rw [show k - 2 + 1 = k - 1 by ring] at h
    exact h
  have hrec : abfS t tInv k = abfZ t tInv * abfS t tInv (k - 1) - abfS t tInv (k - 2) := by
    have h := chebS_add_one (abfZ t tInv) (k - 1)
    have hk1 : k - 1 + 1 = k := by ring
    have hk2 : k - 1 - 1 = k - 2 := by ring
    rw [hk1, hk2] at h
    exact h
  simp only [abfReducedMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hg_p1, hg_m1, hrec]
  have halg : ((abfS t tInv (k - 1) + (abfZ t tInv * abfS t tInv (k - 1) - abfS t tInv (k - 2))) +
        tInv * (abfS t tInv (k - 2) + abfS t tInv (k - 1))) *
      ((abfS t tInv (k - 1) + (abfZ t tInv * abfS t tInv (k - 1) - abfS t tInv (k - 2))) +
        t * (abfS t tInv (k - 2) + abfS t tInv (k - 1))) -
      ((-tInv * (abfS t tInv (k - 2) + abfS t tInv (k - 1))) *
        (-t * (abfS t tInv (k - 1) + (abfZ t tInv * abfS t tInv (k - 1) - abfS t tInv (k - 2))))) =
      (2 + abfZ t tInv) * (abfS t tInv (k - 2) ^ 2 + abfS t tInv (k - 1) ^ 2 -
        abfZ t tInv * abfS t tInv (k - 2) * abfS t tInv (k - 1)) +
      (t * tInv - 1) * ((abfS t tInv (k - 2) + abfS t tInv (k - 1)) ^ 2 -
        (abfS t tInv (k - 2) + abfS t tInv (k - 1)) *
          (abfS t tInv (k - 1) + (abfZ t tInv * abfS t tInv (k - 1) - abfS t tInv (k - 2)))) := by
    simp only [abfZ]; ring
  rw [halg, hsq2, ht]
  simp only [abfZ]; ring

end ABFBraidAction

end Papers.arxiv_2310_19979
