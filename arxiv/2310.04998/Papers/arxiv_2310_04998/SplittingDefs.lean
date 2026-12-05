module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Jose E. Castillo, "High
   Order Mimetic Symplectic Methods For Hamiltonian Systems", arXiv:2310.04998 (v1),
   https://arxiv.org/abs/2310.04998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Shear Linear Generators and Fourth-Order Splitting Word Jets

Defines the block-off-diagonal linear generators (`blockLinOp`, `blockVelOp`, `blockForceOp`),
the second- and fourth-order truncated exponential polynomials (`blockTaylor2`, `blockTaylor4`),
and the eight-word free-algebra jet `SplittingJet4` used in Section 3 of Srinivasan and Castillo,
*High Order Mimetic Symplectic Methods For Hamiltonian Systems* (`arXiv:2310.04998v1`), to certify
fourth-order accuracy of separable splitting integrators under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.04998».blockLinOp`, `Papers.«arxiv-2310.04998».blockVelOp`,
  `Papers.«arxiv-2310.04998».blockForceOp`
- `Papers.«arxiv-2310.04998».blockTaylor2`, `Papers.«arxiv-2310.04998».blockTaylor4`
- `Papers.«arxiv-2310.04998».SplittingJet4`, `Papers.«arxiv-2310.04998».splittingJet4`
- `Papers.«arxiv-2310.04998».algebraSplittingProd_sub_taylor4`,
  `Papers.«arxiv-2310.04998».splittingStep_eq_jet4`,
  `Papers.«arxiv-2310.04998».splittingStep_sub_blockTaylor4_of_jet4`

## Source correspondence

- `SymplecticMethods_Report.tex`, Section 3.2–3.3 (lines 263–299).
-/

@[expose] public section

namespace Papers.arxiv_2310_04998

/-! ### 1. Block-Shear Linear Generators and Truncated Exponentials -/

section BlockLinearGenerator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Block-off-diagonal continuous linear generator `(u, v) ↦ (L_v v, L_u u)` of `u_t = L_v v`,
`v_t = L_u u` on `E × E`. -/
def blockLinOp (L_v L_u : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) :=
  (L_v.comp (ContinuousLinearMap.snd ℝ E E)).prod (L_u.comp (ContinuousLinearMap.fst ℝ E E))

lemma blockLinOp_def (L_v L_u : E →L[ℝ] E) : blockLinOp L_v L_u =
    (L_v.comp (ContinuousLinearMap.snd ℝ E E)).prod
      (L_u.comp (ContinuousLinearMap.fst ℝ E E)) := rfl

@[simp, grind =] lemma blockLinOp_apply (L_v L_u : E →L[ℝ] E) (z : E × E) :
    blockLinOp L_v L_u z = (L_v z.2, L_u z.1) := rfl
@[simp, grind =] lemma blockLinOp_fst (L_v L_u : E →L[ℝ] E) (z : E × E) :
    (blockLinOp L_v L_u z).1 = L_v z.2 := rfl
@[simp, grind =] lemma blockLinOp_snd (L_v L_u : E →L[ℝ] E) (z : E × E) :
    (blockLinOp L_v L_u z).2 = L_u z.1 := rfl

/-- Velocity-only shear continuous linear generator `(u, v) ↦ (L_v v, 0)` on `E × E`. -/
def blockVelOp (L_v : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) := blockLinOp L_v 0
lemma blockVelOp_def (L_v : E →L[ℝ] E) : blockVelOp L_v = blockLinOp L_v 0 := rfl
@[simp, grind =] lemma blockVelOp_apply (L_v : E →L[ℝ] E) (z : E × E) :
    blockVelOp L_v z = (L_v z.2, 0) := rfl

/-- Force-only shear continuous linear generator `(u, v) ↦ (0, L_u u)` on `E × E`. -/
def blockForceOp (L_u : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) := blockLinOp 0 L_u
lemma blockForceOp_def (L_u : E →L[ℝ] E) : blockForceOp L_u = blockLinOp 0 L_u := rfl
@[simp, grind =] lemma blockForceOp_apply (L_u : E →L[ℝ] E) (z : E × E) :
    blockForceOp L_u z = (0, L_u z.1) := rfl

/-- Decomposition `blockLinOp L_v L_u = blockVelOp L_v + blockForceOp L_u`. -/
theorem blockLinOp_eq_add (L_v L_u : E →L[ℝ] E) :
    blockLinOp L_v L_u = blockVelOp L_v + blockForceOp L_u := by ext z <;> simp

/-- Square-zero nilpotency `(blockVelOp L_v) ^ 2 = 0`. -/
theorem blockVelOp_sq_zero (L_v : E →L[ℝ] E) : (blockVelOp L_v) ^ 2 = 0 := by ext z <;> simp [sq]

/-- Square-zero nilpotency `(blockForceOp L_u) ^ 2 = 0`. -/
theorem blockForceOp_sq_zero (L_u : E →L[ℝ] E) : (blockForceOp L_u) ^ 2 = 0 := by
  ext z <;> simp [sq]

/-- Second-order truncated exponential polynomial
`∑ m ∈ Finset.range 3, (dt ^ m / m!) • (blockLinOp L_v L_u) ^ m z` on `E × E`. -/
noncomputable def blockTaylor2 (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) : E × E :=
  ∑ m ∈ Finset.range 3, (dt ^ m / (m.factorial : ℝ)) • (((blockLinOp L_v L_u) ^ m) z)

lemma blockTaylor2_def (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) : blockTaylor2 L_v L_u dt z =
    ∑ m ∈ Finset.range 3, (dt ^ m / (m.factorial : ℝ)) • (((blockLinOp L_v L_u) ^ m) z) := rfl

/-- Fourth-order truncated exponential polynomial
`∑ m ∈ Finset.range 5, (dt ^ m / m!) • (blockLinOp L_v L_u) ^ m z` on `E × E`. -/
noncomputable def blockTaylor4 (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) : E × E :=
  ∑ m ∈ Finset.range 5, (dt ^ m / (m.factorial : ℝ)) • (((blockLinOp L_v L_u) ^ m) z)

lemma blockTaylor4_def (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) : blockTaylor4 L_v L_u dt z =
    ∑ m ∈ Finset.range 5, (dt ^ m / (m.factorial : ℝ)) • (((blockLinOp L_v L_u) ^ m) z) := rfl

/-- Explicit componentwise expansion of `blockTaylor2`. -/
theorem blockTaylor2_eq (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) :
    blockTaylor2 L_v L_u dt z = (z.1 + dt • L_v z.2 + (dt ^ 2 / 2) • L_v (L_u z.1),
        z.2 + dt • L_u z.1 + (dt ^ 2 / 2) • L_u (L_v z.2)) := by
  rw [blockTaylor2_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, one_smul, div_one]
  have h2 : ((blockLinOp L_v L_u) ^ 2) z = (L_v (L_u z.1), L_u (L_v z.2)) := by
    change blockLinOp L_v L_u (blockLinOp L_v L_u z) = _; simp
  rw [h2]; ext <;> simp [add_assoc]

/-- Explicit componentwise expansion of `blockTaylor4`. -/
theorem blockTaylor4_eq (L_v L_u : E →L[ℝ] E) (dt : ℝ) (z : E × E) :
    blockTaylor4 L_v L_u dt z =
      (z.1 + dt • L_v z.2 + (dt ^ 2 / 2) • L_v (L_u z.1) +
         (dt ^ 3 / 6) • L_v (L_u (L_v z.2)) + (dt ^ 4 / 24) • L_v (L_u (L_v (L_u z.1))),
       z.2 + dt • L_u z.1 + (dt ^ 2 / 2) • L_u (L_v z.2) +
         (dt ^ 3 / 6) • L_u (L_v (L_u z.1)) + (dt ^ 4 / 24) • L_u (L_v (L_u (L_v z.2)))) := by
  rw [blockTaylor4_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hf : (0 : ℕ).factorial = 1 ∧ (1 : ℕ).factorial = 1 ∧ (2 : ℕ).factorial = 2 ∧
      (3 : ℕ).factorial = 6 ∧ (4 : ℕ).factorial = 24 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
  have hp0 : ((blockLinOp L_v L_u) ^ 0) z = z := rfl
  have hp1 : ((blockLinOp L_v L_u) ^ 1) z = (L_v z.2, L_u z.1) := by simp
  have hp2 : ((blockLinOp L_v L_u) ^ 2) z = (L_v (L_u z.1), L_u (L_v z.2)) := by
    change blockLinOp L_v L_u (((blockLinOp L_v L_u) ^ 1) z) = _; rw [hp1]; simp
  have hp3 : ((blockLinOp L_v L_u) ^ 3) z = (L_v (L_u (L_v z.2)), L_u (L_v (L_u z.1))) := by
    change blockLinOp L_v L_u (((blockLinOp L_v L_u) ^ 2) z) = _; rw [hp2]; simp
  have hp4 : ((blockLinOp L_v L_u) ^ 4) z =
      (L_v (L_u (L_v (L_u z.1))), L_u (L_v (L_u (L_v z.2)))) := by
    change blockLinOp L_v L_u (((blockLinOp L_v L_u) ^ 3) z) = _; rw [hp3]; simp
  rw [hp0, hp1, hp2, hp3, hp4]; norm_num; ext <;> simp [add_assoc]
end BlockLinearGenerator

/-! ### 2. Eight-Word Degree-4 Free-Algebra Splitting Jet -/

section SplittingJet
/-- Eight-word degree-`≤ 4` free-algebra coefficient tuple `(wA, wB, wAB, wBA, wABA, wBAB, wABAB,
wBABA)` of an alternating shear splitting scheme (`Sum.inr c`: `u` from `v`; `Sum.inl d`: `v`
from `u`). -/
structure SplittingJet4 where
  /-- First-order velocity word `A`. -/
  wA : ℝ
  /-- First-order force word `B`. -/
  wB : ℝ
  /-- Second-order word `A B`. -/
  wAB : ℝ
  /-- Second-order word `B A`. -/
  wBA : ℝ
  /-- Third-order word `A B A`. -/
  wABA : ℝ
  /-- Third-order word `B A B`. -/
  wBAB : ℝ
  /-- Fourth-order word `A B A B`. -/
  wABAB : ℝ
  /-- Fourth-order word `B A B A`. -/
  wBABA : ℝ

/-- Step transition of `SplittingJet4` under a single stage `st : ℝ ⊕ ℝ`. -/
def SplittingJet4.step (j : SplittingJet4) : ℝ ⊕ ℝ → SplittingJet4
  | Sum.inl d => { j with wB := j.wB + d, wBA := j.wBA + d * j.wA,
                          wBAB := j.wBAB + d * j.wAB, wBABA := j.wBABA + d * j.wABA }
  | Sum.inr c => { j with wA := j.wA + c, wAB := j.wAB + c * j.wB,
                          wABA := j.wABA + c * j.wBA, wABAB := j.wABAB + c * j.wBAB }

lemma SplittingJet4.step_def (j : SplittingJet4) (st : ℝ ⊕ ℝ) : j.step st = match st with
    | Sum.inl d => { j with wB := j.wB + d, wBA := j.wBA + d * j.wA,
                            wBAB := j.wBAB + d * j.wAB, wBABA := j.wBABA + d * j.wABA }
    | Sum.inr c => { j with wA := j.wA + c, wAB := j.wAB + c * j.wB,
                            wABA := j.wABA + c * j.wBA, wABAB := j.wABAB + c * j.wBAB } := rfl
@[simp, grind =] lemma SplittingJet4.step_inl (j : SplittingJet4) (d : ℝ) :
    j.step (Sum.inl d) =
      { wA := j.wA, wB := j.wB + d, wAB := j.wAB, wBA := j.wBA + d * j.wA,
        wABA := j.wABA, wBAB := j.wBAB + d * j.wAB, wABAB := j.wABAB,
        wBABA := j.wBABA + d * j.wABA } := rfl
@[simp, grind =] lemma SplittingJet4.step_inr (j : SplittingJet4) (c : ℝ) :
    j.step (Sum.inr c) =
      { wA := j.wA + c, wB := j.wB, wAB := j.wAB + c * j.wB, wBA := j.wBA,
        wABA := j.wABA + c * j.wBA, wBAB := j.wBAB, wABAB := j.wABAB + c * j.wBAB,
        wBABA := j.wBABA } := rfl

/-- Accumulated degree-`≤ 4` word coefficients of a stage list `stages : List (ℝ ⊕ ℝ)`. -/
def splittingJet4 (stages : List (ℝ ⊕ ℝ)) : SplittingJet4 :=
  stages.foldl SplittingJet4.step ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
lemma splittingJet4_def (stages : List (ℝ ⊕ ℝ)) :
    splittingJet4 stages = stages.foldl SplittingJet4.step ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
@[simp, grind =] lemma splittingJet4_nil : splittingJet4 [] = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

section AlgebraJet4
variable {ℛ : Type*} [Ring ℛ] [Algebra ℝ ℛ]

/-- Elementary affine shear factor `1 + (c * dt) • A` or `1 + (d * dt) • B` in `ℛ`. -/
def algebraStageFactor (A B : ℛ) (dt : ℝ) : ℝ ⊕ ℝ → ℛ
  | Sum.inl d => 1 + (d * dt) • B
  | Sum.inr c => 1 + (c * dt) • A
lemma algebraStageFactor_def (A B : ℛ) (dt : ℝ) (st : ℝ ⊕ ℝ) :
    algebraStageFactor A B dt st = match st with
      | Sum.inl d => 1 + (d * dt) • B | Sum.inr c => 1 + (c * dt) • A := rfl
@[simp, grind =] lemma algebraStageFactor_inl (A B : ℛ) (dt d : ℝ) :
    algebraStageFactor A B dt (Sum.inl d) = 1 + (d * dt) • B := rfl
@[simp, grind =] lemma algebraStageFactor_inr (A B : ℛ) (dt c : ℝ) :
    algebraStageFactor A B dt (Sum.inr c) = 1 + (c * dt) • A := rfl

/-- Ordered left-product of affine shear factors along `stages : List (ℝ ⊕ ℝ)` in `ℛ`. -/
def algebraSplittingProd (A B : ℛ) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) : ℛ :=
  stages.foldl (fun acc st ↦ algebraStageFactor A B dt st * acc) 1
lemma algebraSplittingProd_def (A B : ℛ) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) :
    algebraSplittingProd A B stages dt =
      stages.foldl (fun acc st ↦ algebraStageFactor A B dt st * acc) 1 := rfl
@[simp, grind =] lemma algebraSplittingProd_nil (A B : ℛ) (dt : ℝ) :
    algebraSplittingProd A B [] dt = 1 := rfl

/-- Fourth-order truncated exponential `∑ m ∈ Finset.range 5, (dt ^ m / m!) • (A + B) ^ m` in
`ℛ`. -/
noncomputable def algebraTaylor4 (A B : ℛ) (dt : ℝ) : ℛ :=
  ∑ m ∈ Finset.range 5, (dt ^ m / (m.factorial : ℝ)) • (A + B) ^ m
lemma algebraTaylor4_def (A B : ℛ) (dt : ℝ) : algebraTaylor4 A B dt =
    ∑ m ∈ Finset.range 5, (dt ^ m / (m.factorial : ℝ)) • (A + B) ^ m := rfl

/-- Recursive degree-`≥ 5` algebra remainder pair `(remA, remB)` in `ℛ × ℛ`. -/
def algebraRem4Aux (A B : ℛ) (dt : ℝ) : List (ℝ ⊕ ℝ) → SplittingJet4 → ℛ × ℛ → ℛ × ℛ
  | [], _, rem => rem
  | Sum.inl d :: rest, j, rem => algebraRem4Aux A B dt rest (j.step (Sum.inl d))
      (rem.1, rem.2 + d • (B * (j.wABAB • (A * B * A * B) + dt • rem.1)))
  | Sum.inr c :: rest, j, rem => algebraRem4Aux A B dt rest (j.step (Sum.inr c))
      (rem.1 + c • (A * (j.wBABA • (B * A * B * A) + dt • rem.2)), rem.2)
lemma algebraRem4Aux_def (A B : ℛ) (dt : ℝ) (stages : List (ℝ ⊕ ℝ)) (j : SplittingJet4)
    (rem : ℛ × ℛ) : algebraRem4Aux A B dt stages j rem = match stages with
      | [] => rem
      | Sum.inl d :: rest => algebraRem4Aux A B dt rest (j.step (Sum.inl d))
          (rem.1, rem.2 + d • (B * (j.wABAB • (A * B * A * B) + dt • rem.1)))
      | Sum.inr c :: rest => algebraRem4Aux A B dt rest (j.step (Sum.inr c))
          (rem.1 + c • (A * (j.wBABA • (B * A * B * A) + dt • rem.2)), rem.2) := by
  cases stages with | nil => rfl | cons st _ => cases st <;> rfl
@[simp, grind =] lemma algebraRem4Aux_nil (A B : ℛ) (dt : ℝ) (j : SplittingJet4) (rem : ℛ × ℛ) :
    algebraRem4Aux A B dt [] j rem = rem := rfl

/-- Exact degree-`≥ 5` algebra remainder of `algebraSplittingProd` for `A^2 = 0`, `B^2 = 0`. -/
def algebraRem4 (A B : ℛ) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) : ℛ :=
  let r := algebraRem4Aux A B dt stages ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ (0, 0); r.1 + r.2
lemma algebraRem4_def (A B : ℛ) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) : algebraRem4 A B stages dt =
    (algebraRem4Aux A B dt stages ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ (0, 0)).1 +
      (algebraRem4Aux A B dt stages ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ (0, 0)).2 := rfl

omit [Algebra ℝ ℛ] in
private lemma mul_zero_of_sq_zero {X Y : ℛ} (hX : X ^ 2 = 0) : X * (X * Y) = 0 := by
  rw [← mul_assoc, ← sq, hX, zero_mul]

private theorem algebraSplittingProd_aux {A B : ℛ} (hA : A ^ 2 = 0) (hB : B ^ 2 = 0)
    (dt : ℝ) (stages : List (ℝ ⊕ ℝ)) (j : SplittingJet4) (rem : ℛ × ℛ)
    (hrem1 : ∃ u : ℛ, rem.1 = A * u) (hrem2 : ∃ v : ℛ, rem.2 = B * v) :
    stages.foldl (fun acc st ↦ algebraStageFactor A B dt st * acc)
      (1 + ((dt * j.wA) • A + (dt ^ 2 * j.wAB) • (A * B) + (dt ^ 3 * j.wABA) • (A * (B * A)) +
              (dt ^ 4 * j.wABAB) • (A * (B * (A * B))) + dt ^ 5 • rem.1) +
           ((dt * j.wB) • B + (dt ^ 2 * j.wBA) • (B * A) + (dt ^ 3 * j.wBAB) • (B * (A * B)) +
              (dt ^ 4 * j.wBABA) • (B * (A * (B * A))) + dt ^ 5 • rem.2)) =
    let jF := stages.foldl SplittingJet4.step j; let rF := algebraRem4Aux A B dt stages j rem
    1 + ((dt * jF.wA) • A + (dt ^ 2 * jF.wAB) • (A * B) + (dt ^ 3 * jF.wABA) • (A * (B * A)) +
           (dt ^ 4 * jF.wABAB) • (A * (B * (A * B))) + dt ^ 5 • rF.1) +
        ((dt * jF.wB) • B + (dt ^ 2 * jF.wBA) • (B * A) + (dt ^ 3 * jF.wBAB) • (B * (A * B)) +
           (dt ^ 4 * jF.wBABA) • (B * (A * (B * A))) + dt ^ 5 • rF.2) := by
  induction stages generalizing j rem with
  | nil => rfl
  | cons st rest ih =>
    rcases hrem1 with ⟨u0, hu0⟩; rcases hrem2 with ⟨v0, hv0⟩
    cases st with
    | inl d =>
      simp only [List.foldl_cons, algebraStageFactor_inl, algebraRem4Aux]
      rw [← ih (j.step (Sum.inl d))
        (rem.1, rem.2 + d • (B * (j.wABAB • (A * B * A * B) + dt • rem.1))) ⟨u0, hu0⟩
        ⟨v0 + d • (j.wABAB • (A * B * A * B) + dt • rem.1), by
          change rem.2 + d • (B * (j.wABAB • (A * B * A * B) + dt • rem.1)) = _
          rw [hv0, ← mul_smul_comm, ← mul_add]⟩]
      congr 1
      have hB2 : B * B = 0 := by simpa [sq] using hB
      have hB_Z : ∀ y : ℛ, B * (B * y) = 0 := fun _ ↦ mul_zero_of_sq_zero hB
      have hB_rem2 : B * rem.2 = 0 := by rw [hv0, mul_zero_of_sq_zero hB]
      simp only [SplittingJet4.step_inl, add_mul, one_mul, smul_mul_assoc, mul_add, mul_one,
        mul_smul_comm, mul_assoc, hB2, hB_Z, hB_rem2, smul_zero, add_zero, smul_add,
        smul_smul, add_smul]
      have e2 : dt * (j.wA * (d * dt)) = dt ^ 2 * (d * j.wA) := by ring
      have e3 : dt ^ 2 * (j.wAB * (d * dt)) = dt ^ 3 * (d * j.wAB) := by ring
      have e4 : dt ^ 3 * (j.wABA * (d * dt)) = dt ^ 4 * (d * j.wABA) := by ring
      have e5 : dt ^ 4 * (j.wABAB * (d * dt)) = dt ^ 5 * (d * j.wABAB) := by ring
      have e6 : dt * d = d * dt := by ring
      rw [e2, e3, e4, e5, e6]; abel
    | inr c =>
      simp only [List.foldl_cons, algebraStageFactor_inr, algebraRem4Aux]
      rw [← ih (j.step (Sum.inr c))
        (rem.1 + c • (A * (j.wBABA • (B * A * B * A) + dt • rem.2)), rem.2)
        ⟨u0 + c • (j.wBABA • (B * A * B * A) + dt • rem.2), by
          change rem.1 + c • (A * (j.wBABA • (B * A * B * A) + dt • rem.2)) = _
          rw [hu0, ← mul_smul_comm, ← mul_add]⟩ ⟨v0, hv0⟩]
      congr 1
      have hA2 : A * A = 0 := by simpa [sq] using hA
      have hA_Z : ∀ y : ℛ, A * (A * y) = 0 := fun _ ↦ mul_zero_of_sq_zero hA
      have hA_rem1 : A * rem.1 = 0 := by rw [hu0, mul_zero_of_sq_zero hA]
      simp only [SplittingJet4.step_inr, add_mul, one_mul, smul_mul_assoc, mul_add, mul_one,
        mul_smul_comm, mul_assoc, hA2, hA_Z, hA_rem1, smul_zero, add_zero, smul_add,
        smul_smul, add_smul]
      have e2 : dt * (j.wB * (c * dt)) = dt ^ 2 * (c * j.wB) := by ring
      have e3 : dt ^ 2 * (j.wBA * (c * dt)) = dt ^ 3 * (c * j.wBA) := by ring
      have e4 : dt ^ 3 * (j.wBAB * (c * dt)) = dt ^ 4 * (c * j.wBAB) := by ring
      have e5 : dt ^ 4 * (j.wBABA * (c * dt)) = dt ^ 5 * (c * j.wBABA) := by ring
      have e6 : dt * c = c * dt := by ring
      rw [e2, e3, e4, e5, e6]; abel

/-- Universal fourth-order jet expansion of `algebraSplittingProd A B stages dt` in any associative
`ℝ`-algebra `ℛ` generated by square-zero elements `A ^ 2 = 0`, `B ^ 2 = 0`. -/
theorem algebraSplittingProd_eq_jet4 {A B : ℛ} (hA : A ^ 2 = 0) (hB : B ^ 2 = 0)
    (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) : algebraSplittingProd A B stages dt =
      let j := splittingJet4 stages
      1 + ((dt * j.wA) • A + (dt ^ 2 * j.wAB) • (A * B) + (dt ^ 3 * j.wABA) • (A * B * A) +
             (dt ^ 4 * j.wABAB) • (A * B * A * B)) +
          ((dt * j.wB) • B + (dt ^ 2 * j.wBA) • (B * A) + (dt ^ 3 * j.wBAB) • (B * A * B) +
             (dt ^ 4 * j.wBABA) • (B * A * B * A)) + dt ^ 5 • algebraRem4 A B stages dt := by
  have h := algebraSplittingProd_aux hA hB dt stages ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ (0, 0)
    ⟨0, by simp⟩ ⟨0, by simp⟩
  simp only [mul_zero, zero_smul, add_zero, smul_zero] at h
  rw [algebraSplittingProd_def, h, ← splittingJet4_def, algebraRem4_def]
  simp only [smul_add, mul_assoc]; abel

private theorem algebraTaylor4_of_sq_zero {A B : ℛ} (hA : A ^ 2 = 0) (hB : B ^ 2 = 0) (dt : ℝ) :
    algebraTaylor4 A B dt = 1 + dt • A + dt • B + (dt ^ 2 * (1 / 2)) • (A * B) +
      (dt ^ 2 * (1 / 2)) • (B * A) + (dt ^ 3 * (1 / 6)) • (A * B * A) +
      (dt ^ 3 * (1 / 6)) • (B * A * B) + (dt ^ 4 * (1 / 24)) • (A * B * A * B) +
      (dt ^ 4 * (1 / 24)) • (B * A * B * A) := by
  rw [algebraTaylor4_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hf : (0 : ℕ).factorial = 1 ∧ (1 : ℕ).factorial = 1 ∧ (2 : ℕ).factorial = 2 ∧
      (3 : ℕ).factorial = 6 ∧ (4 : ℕ).factorial = 24 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
  have hA2 : A * A = 0 := by simpa [sq] using hA
  have hB2 : B * B = 0 := by simpa [sq] using hB
  have hp2 : (A + B) ^ 2 = A * B + B * A := by
    rw [sq, add_mul, mul_add, mul_add, hA2, hB2, zero_add, add_zero]
  have hp3 : (A + B) ^ 3 = A * B * A + B * A * B := by
    calc (A + B) ^ 3 = (A + B) ^ 2 * (A + B) := pow_succ (A + B) 2
      _ = A * B * A + A * (B * B) + B * (A * A) + B * A * B := by
            rw [hp2]; simp only [add_mul, mul_add, mul_assoc]; abel
      _ = A * B * A + B * A * B := by rw [hA2, hB2, mul_zero, mul_zero, add_zero, add_zero]
  have hp4 : (A + B) ^ 4 = A * B * A * B + B * A * B * A := by
    calc (A + B) ^ 4 = (A + B) ^ 3 * (A + B) := pow_succ (A + B) 3
      _ = A * B * (A * A) + A * B * A * B + B * A * B * A + B * A * (B * B) := by
            rw [hp3]; simp only [add_mul, mul_add, mul_assoc]; abel
      _ = A * B * A * B + B * A * B * A := by
            rw [hA2, hB2, mul_zero, mul_zero, zero_add, add_zero]
  rw [pow_zero, pow_one, hp2, hp3, hp4]
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, one_smul, smul_add,
    ← div_eq_mul_one_div]; abel

/-- Universal fourth-order accuracy in any associative `ℝ`-algebra `ℛ` generated by square-zero
elements `A, B`: whenever `splittingJet4 stages` matches the exponential weights through degree 4,
`algebraSplittingProd A B stages dt - algebraTaylor4 A B dt` equals
`dt ^ 5 • algebraRem4 A B stages dt`. -/
theorem algebraSplittingProd_sub_taylor4 {A B : ℛ} (hA : A ^ 2 = 0) (hB : B ^ 2 = 0)
    (stages : List (ℝ ⊕ ℝ))
    (hj : splittingJet4 stages = ⟨1, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 24, 1 / 24⟩)
    (dt : ℝ) : algebraSplittingProd A B stages dt - algebraTaylor4 A B dt =
      dt ^ 5 • algebraRem4 A B stages dt := by
  rw [algebraSplittingProd_eq_jet4 hA hB stages dt, hj, algebraTaylor4_of_sq_zero hA hB dt]
  simp only [mul_one, mul_assoc]; abel
end AlgebraJet4

section LinearJet4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact degree-`≥ 5` remainder vector `(remU, remV)` of `splittingStep L_u L_v stages dt z`,
realized via `algebraRem4 (blockVelOp L_v) (blockForceOp L_u)`. -/
def splittingRem4 (L_v L_u : E →L[ℝ] E) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) (z : E × E) : E × E :=
  algebraRem4 (blockVelOp L_v) (blockForceOp L_u) stages dt z
lemma splittingRem4_def (L_v L_u : E →L[ℝ] E) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) (z : E × E) :
    splittingRem4 L_v L_u stages dt z =
      algebraRem4 (blockVelOp L_v) (blockForceOp L_u) stages dt z := rfl
@[simp, grind =] lemma splittingRem4_apply (L_v L_u : E →L[ℝ] E) (stages : List (ℝ ⊕ ℝ))
    (dt : ℝ) (z : E × E) : splittingRem4 L_v L_u stages dt z =
      algebraRem4 (blockVelOp L_v) (blockForceOp L_u) stages dt z := rfl

private lemma algebraSplittingProd_block_apply (L_v L_u : E →L[ℝ] E)
    (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) (z : E × E) :
    algebraSplittingProd (blockVelOp L_v) (blockForceOp L_u) stages dt z =
      SeparableSplitting.splittingStep L_u L_v stages dt z := by
  have haux : ∀ (s : List (ℝ ⊕ ℝ)) (M : (E × E) →L[ℝ] (E × E)),
      (s.foldl (fun acc st ↦ algebraStageFactor (blockVelOp L_v) (blockForceOp L_u) dt st * acc)
        M) z = SeparableSplitting.splittingStep L_u L_v s dt (M z) := by
    intro s; induction s with
    | nil => intro M; rfl
    | cons st rest ih =>
      intro M; simp only [List.foldl_cons, SeparableSplitting.splittingStep_cons]; rw [ih]
      congr 1; cases st with
      | inl d => ext <;> simp [SeparableSplitting.driftStep_def]
      | inr c => ext <;> simp [SeparableSplitting.kickStep_def]
  exact haux stages 1

/-- Universal fourth-order jet expansion of `SeparableSplitting.splittingStep L_u L_v stages dt z`
for any continuous linear operators `L_v, L_u : E →L[ℝ] E`. -/
theorem splittingStep_eq_jet4 (L_v L_u : E →L[ℝ] E) (stages : List (ℝ ⊕ ℝ)) (dt : ℝ) (z : E × E) :
    SeparableSplitting.splittingStep L_u L_v stages dt z =
      let j := splittingJet4 stages
      (z.1 + (dt * j.wA) • L_v z.2 + (dt ^ 2 * j.wAB) • L_v (L_u z.1) +
         (dt ^ 3 * j.wABA) • L_v (L_u (L_v z.2)) +
         (dt ^ 4 * j.wABAB) • L_v (L_u (L_v (L_u z.1))),
       z.2 + (dt * j.wB) • L_u z.1 + (dt ^ 2 * j.wBA) • L_u (L_v z.2) +
         (dt ^ 3 * j.wBAB) • L_u (L_v (L_u z.1)) +
         (dt ^ 4 * j.wBABA) • L_u (L_v (L_u (L_v z.2)))) +
        dt ^ 5 • splittingRem4 L_v L_u stages dt z := by
  rw [← algebraSplittingProd_block_apply,
    algebraSplittingProd_eq_jet4 (blockVelOp_sq_zero L_v) (blockForceOp_sq_zero L_u)]
  change _ = _ + dt ^ 5 • algebraRem4 (blockVelOp L_v) (blockForceOp L_u) stages dt z
  ext <;> simp [ContinuousLinearMap.mul_def, add_assoc]

/-- Whenever `splittingJet4 stages` matches the exponential Taylor weights `(1, 1, 1/2, 1/2, 1/6,
1/6, 1/24, 1/24)`, `splittingStep L_u L_v stages dt z` agrees with `blockTaylor4 L_v L_u dt z` up
to `dt ^ 5 • splittingRem4 L_v L_u stages dt z`. -/
theorem splittingStep_sub_blockTaylor4_of_jet4 (L_v L_u : E →L[ℝ] E) (stages : List (ℝ ⊕ ℝ))
    (hj : splittingJet4 stages = ⟨1, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 24, 1 / 24⟩)
    (dt : ℝ) (z : E × E) :
    SeparableSplitting.splittingStep L_u L_v stages dt z - blockTaylor4 L_v L_u dt z =
      dt ^ 5 • splittingRem4 L_v L_u stages dt z := by
  rw [splittingStep_eq_jet4, hj, blockTaylor4_eq]
  simp only [mul_one, ← div_eq_mul_one_div]; abel
end LinearJet4
end SplittingJet

end Papers.arxiv_2310_04998
