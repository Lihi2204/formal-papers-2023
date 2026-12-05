module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.Defs

import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Algebraic Circuit Combinators over `algSignature R`

Reusable circuit-construction combinators (`constCirc`, `inputCirc`, `applyGate`, `addCirc`,
`mulCirc`, `ltCirc`, `negCirc`, `subCirc`, `signCirc`, `notCirc`, `bigSumCirc`, `bigProdCirc`)
together with their evaluation, size, depth, and fan-in bounds over `PaperLib.OrderedRingCircuit`,
shared across Sections 3–5 of `arXiv:2302.13764`.
-/

public section

namespace Papers.arxiv_2302_13764

open PaperLib PaperLib.OrderedRingCircuit Cslib Cslib.Circuits

universe u

section StructuralCombinators

variable {R : Type u}

/-- Constant circuit outputting `c : R` on `n` inputs. -/
def constCirc (n : ℕ) (c : R) : AlgebraicCircuit R n 1 :=
  Circuit.oneGate (AlgOp.const c) Fin.elim0

theorem size_constCirc (n : ℕ) (c : R) : (constCirc n c).size = 1 :=
  Circuit.size_oneGate _ _

theorem depth_constCirc (n : ℕ) (c : R) : (constCirc n c).depth = 1 :=
  Circuit.depth_oneGate _ _

theorem fanIn_constCirc (n : ℕ) (c : R) (r : ℕ) : (constCirc n c).FanInAtMost r := by
  rw [constCirc, Circuit.fanInAtMost_oneGate]
  exact Nat.zero_le r

/-- Input-projection circuit outputting wire `i : Fin n`. -/
def inputCirc (R : Type u) (n : ℕ) (i : Fin n) : AlgebraicCircuit R n 1 :=
  Circuit.wiring (algSignature R) (fun _ => i)

theorem size_inputCirc (R : Type u) (n : ℕ) (i : Fin n) : (inputCirc R n i).size = 0 :=
  Circuit.size_wiring _

theorem depth_inputCirc (R : Type u) (n : ℕ) (i : Fin n) : (inputCirc R n i).depth = 0 :=
  Circuit.depth_wiring _

theorem fanIn_inputCirc (R : Type u) (n : ℕ) (i : Fin n) (r : ℕ) :
    (inputCirc R n i).FanInAtMost r :=
  Circuit.fanInAtMost_wiring _ r

/-- Compose an `m`-ary gate `op` on top of `m` single-output circuits `cs`. -/
def applyGate {n : ℕ} (op : AlgOp R) (cs : Fin op.arity → AlgebraicCircuit R n 1) :
    AlgebraicCircuit R n 1 :=
  (Circuit.oneGate (σ := algSignature R) op id).comp (Circuit.pi cs)

theorem size_applyGate {n : ℕ} (op : AlgOp R) (cs : Fin op.arity → AlgebraicCircuit R n 1) :
    (applyGate op cs).size = (∑ a, (cs a).size) + 1 := by
  simp [applyGate, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]

theorem depth_applyGate_le {n D : ℕ} (op : AlgOp R)
    (cs : Fin op.arity → AlgebraicCircuit R n 1) (hD : ∀ a, (cs a).depth ≤ D) :
    (applyGate op cs).depth ≤ D + 1 := by
  calc (applyGate op cs).depth
      ≤ (Circuit.oneGate (σ := algSignature R) op id).depth + (Circuit.pi cs).depth :=
        Circuit.depth_comp_le _ _
    _ = 1 + (Circuit.pi cs).depth := by rw [Circuit.depth_oneGate]
    _ ≤ 1 + D := Nat.add_le_add_left (Circuit.depth_pi_le cs hD) 1
    _ = D + 1 := Nat.add_comm 1 D

theorem fanIn_applyGate {n r : ℕ} (op : AlgOp R) (cs : Fin op.arity → AlgebraicCircuit R n 1)
    (hcs : ∀ a, (cs a).FanInAtMost r) (hop : op.arity ≤ r) :
    (applyGate op cs).FanInAtMost r := by
  refine Circuit.FanInAtMost.comp ?_ (Circuit.fanInAtMost_pi hcs)
  rw [Circuit.fanInAtMost_oneGate]
  exact hop

/-- Binary addition circuit `C₁ + C₂`. -/
def addCirc {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  applyGate (AlgOp.add 1) ![C₁, C₂]

theorem size_addCirc {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) :
    (addCirc C₁ C₂).size = C₁.size + C₂.size + 1 := by
  rw [addCirc, size_applyGate]
  change (∑ a : Fin 2, (![C₁, C₂] a).size) + 1 = _
  simp [Fin.sum_univ_two]

theorem depth_addCirc_le {n D : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1)
    (h₁ : C₁.depth ≤ D) (h₂ : C₂.depth ≤ D) :
    (addCirc C₁ C₂).depth ≤ D + 1 :=
  depth_applyGate_le (AlgOp.add 1) ![C₁, C₂] (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)

theorem fanIn_addCirc {n r : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1)
    (h₁ : C₁.FanInAtMost r) (h₂ : C₂.FanInAtMost r) (hr : 2 ≤ r) :
    (addCirc C₁ C₂).FanInAtMost r :=
  fanIn_applyGate (AlgOp.add 1) ![C₁, C₂] (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩) hr

/-- Binary multiplication circuit `C₁ * C₂`. -/
def mulCirc {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  applyGate (AlgOp.mul 1) ![C₁, C₂]

theorem size_mulCirc {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) :
    (mulCirc C₁ C₂).size = C₁.size + C₂.size + 1 := by
  rw [mulCirc, size_applyGate]
  change (∑ a : Fin 2, (![C₁, C₂] a).size) + 1 = _
  simp [Fin.sum_univ_two]

theorem depth_mulCirc_le {n D : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1)
    (h₁ : C₁.depth ≤ D) (h₂ : C₂.depth ≤ D) :
    (mulCirc C₁ C₂).depth ≤ D + 1 :=
  depth_applyGate_le (AlgOp.mul 1) ![C₁, C₂] (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)

theorem fanIn_mulCirc {n r : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1)
    (h₁ : C₁.FanInAtMost r) (h₂ : C₂.FanInAtMost r) (hr : 2 ≤ r) :
    (mulCirc C₁ C₂).FanInAtMost r :=
  fanIn_applyGate (AlgOp.mul 1) ![C₁, C₂] (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩) hr

/-- Binary `<`-comparison circuit computing `if C₁ < C₂ then 1 else 0`. -/
def ltCirc {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  applyGate AlgOp.lt ![C₁, C₂]

theorem size_ltCirc {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) :
    (ltCirc C₁ C₂).size = C₁.size + C₂.size + 1 := by
  rw [ltCirc, size_applyGate]
  change (∑ a : Fin 2, (![C₁, C₂] a).size) + 1 = _
  simp [Fin.sum_univ_two]

theorem depth_ltCirc_le {n D : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1)
    (h₁ : C₁.depth ≤ D) (h₂ : C₂.depth ≤ D) :
    (ltCirc C₁ C₂).depth ≤ D + 1 :=
  depth_applyGate_le AlgOp.lt ![C₁, C₂] (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)

theorem fanIn_ltCirc {n r : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1)
    (h₁ : C₁.FanInAtMost r) (h₂ : C₂.FanInAtMost r) (hr : 2 ≤ r) :
    (ltCirc C₁ C₂).FanInAtMost r :=
  fanIn_applyGate AlgOp.lt ![C₁, C₂] (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩) hr

/-- Unbounded sum circuit over a finite index type `ι`. -/
noncomputable def bigSumCirc [Zero R] {n : ℕ} {ι : Type} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  match h : Fintype.card ι with
  | 0 => constCirc n 0
  | m + 1 =>
    let e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq h).symm
    applyGate (AlgOp.add m) (fun a => cs (e a))

theorem size_bigSumCirc_le [Zero R] {n S : ℕ} {ι : Type} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hS : ∀ i, (cs i).size ≤ S) :
    (bigSumCirc cs).size ≤ Fintype.card ι * S + 1 := by
  unfold bigSumCirc
  split
  next h => simp [size_constCirc, h]
  next m h =>
    rw [size_applyGate]
    have hsum : ∑ a : Fin (m + 1), (cs ((Fintype.equivFinOfCardEq h).symm a)).size ≤
        ∑ _ : Fin (m + 1), S := Finset.sum_le_sum fun a _ => hS _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact (Nat.add_le_add_right hsum 1).trans (by rw [h])

theorem depth_bigSumCirc_le [Zero R] {n D : ℕ} {ι : Type} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hD : ∀ i, (cs i).depth ≤ D) :
    (bigSumCirc cs).depth ≤ D + 1 := by
  unfold bigSumCirc
  split
  next => rw [depth_constCirc]; omega
  next m h => exact depth_applyGate_le (AlgOp.add m) _ (fun a => hD _)

theorem fanIn_bigSumCirc [Zero R] {n r : ℕ} {ι : Type} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hcs : ∀ i, (cs i).FanInAtMost r)
    (hcard : Fintype.card ι ≤ r) :
    (bigSumCirc cs).FanInAtMost r := by
  unfold bigSumCirc
  split
  next => exact fanIn_constCirc _ _ _
  next m h =>
    refine fanIn_applyGate (AlgOp.add m) _ (fun a => hcs _) ?_
    simpa [h] using hcard

/-- Unbounded product circuit over a finite index type `ι`. -/
noncomputable def bigProdCirc [One R] {n : ℕ} {ι : Type} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  match h : Fintype.card ι with
  | 0 => constCirc n 1
  | m + 1 =>
    let e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq h).symm
    applyGate (AlgOp.mul m) (fun a => cs (e a))

theorem size_bigProdCirc_le [One R] {n S : ℕ} {ι : Type} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hS : ∀ i, (cs i).size ≤ S) :
    (bigProdCirc cs).size ≤ Fintype.card ι * S + 1 := by
  unfold bigProdCirc
  split
  next h => simp [size_constCirc, h]
  next m h =>
    rw [size_applyGate]
    have hsum : ∑ a : Fin (m + 1), (cs ((Fintype.equivFinOfCardEq h).symm a)).size ≤
        ∑ _ : Fin (m + 1), S := Finset.sum_le_sum fun a _ => hS _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact (Nat.add_le_add_right hsum 1).trans (by rw [h])

theorem depth_bigProdCirc_le [One R] {n D : ℕ} {ι : Type} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hD : ∀ i, (cs i).depth ≤ D) :
    (bigProdCirc cs).depth ≤ D + 1 := by
  unfold bigProdCirc
  split
  next => rw [depth_constCirc]; omega
  next m h => exact depth_applyGate_le (AlgOp.mul m) _ (fun a => hD _)

theorem fanIn_bigProdCirc [One R] {n r : ℕ} {ι : Type} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hcs : ∀ i, (cs i).FanInAtMost r)
    (hcard : Fintype.card ι ≤ r) :
    (bigProdCirc cs).FanInAtMost r := by
  unfold bigProdCirc
  split
  next => exact fanIn_constCirc _ _ _
  next m h =>
    refine fanIn_applyGate (AlgOp.mul m) _ (fun a => hcs _) ?_
    simpa [h] using hcard

/-- Negation circuit `-C = (-1) * C`. -/
def negCirc [One R] [Neg R] {n : ℕ} (C : AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  mulCirc (constCirc n (-1)) C

/-- Subtraction circuit `C₁ - C₂ = C₁ + (-1) * C₂`. -/
def subCirc [One R] [Neg R] {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  addCirc C₁ (negCirc C₂)

/-- Sign circuit computing `signFromOrder R C = if 0 < C then 1 else 0`. -/
def signCirc [Zero R] {n : ℕ} (C : AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  ltCirc (constCirc n 0) C

theorem size_signCirc [Zero R] {n : ℕ} (C : AlgebraicCircuit R n 1) :
    (signCirc C).size = C.size + 2 := by
  simp only [signCirc, size_ltCirc, size_constCirc]
  omega

theorem depth_signCirc_le [Zero R] {n D : ℕ} (C : AlgebraicCircuit R n 1) (h : C.depth ≤ D) :
    (signCirc C).depth ≤ max 1 D + 1 :=
  depth_ltCirc_le _ _ (by rw [depth_constCirc]; exact le_max_left _ _)
    (h.trans (le_max_right _ _))

theorem fanIn_signCirc [Zero R] {n r : ℕ} (C : AlgebraicCircuit R n 1)
    (h : C.FanInAtMost r) (hr : 2 ≤ r) :
    (signCirc C).FanInAtMost r :=
  fanIn_ltCirc _ _ (fanIn_constCirc _ _ _) h hr

/-- Boolean negation circuit `1 - C` on `{0, 1}`-valued outputs. -/
def notCirc [One R] [Neg R] {n : ℕ} (C : AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  subCirc (constCirc n 1) C

theorem size_notCirc [One R] [Neg R] {n : ℕ} (C : AlgebraicCircuit R n 1) :
    (notCirc C).size = C.size + 4 := by
  simp only [notCirc, subCirc, negCirc, size_addCirc, size_mulCirc, size_constCirc]
  omega

theorem depth_notCirc_le [One R] [Neg R] {n D : ℕ} (C : AlgebraicCircuit R n 1) (h : C.depth ≤ D) :
    (notCirc C).depth ≤ D + 3 := by
  refine depth_addCirc_le _ _ (by rw [depth_constCirc]; omega) ?_
  exact depth_mulCirc_le _ _ (by rw [depth_constCirc]; omega) (by omega)

theorem fanIn_notCirc [One R] [Neg R] {n r : ℕ} (C : AlgebraicCircuit R n 1)
    (h : C.FanInAtMost r) (hr : 2 ≤ r) :
    (notCirc C).FanInAtMost r :=
  fanIn_addCirc _ _ (fanIn_constCirc _ _ _) (fanIn_mulCirc _ _ (fanIn_constCirc _ _ _) h hr) hr

end StructuralCombinators

section EvalCombinators

variable {R : Type u} [CommRing R] [LT R]

theorem eval_constCirc {n : ℕ} (c : R) (x : Fin n → R) (j : Fin 1) :
    (constCirc n c).eval (algInterpretation R) x j = c := by
  simp [constCirc, Circuit.eval_oneGate]

theorem eval_inputCirc {n : ℕ} (i : Fin n) (x : Fin n → R) (j : Fin 1) :
    (inputCirc R n i).eval (algInterpretation R) x j = x i := by
  simp [inputCirc, Circuit.eval_wiring]

theorem eval_applyGate {n : ℕ} (op : AlgOp R) (cs : Fin op.arity → AlgebraicCircuit R n 1)
    (x : Fin n → R) (j : Fin 1) :
    (applyGate op cs).eval (algInterpretation R) x j =
      algInterpretation R op (fun a => (cs a).eval (algInterpretation R) x 0) := by
  simp [applyGate, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi]

theorem eval_addCirc {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) (x : Fin n → R) (j : Fin 1) :
    (addCirc C₁ C₂).eval (algInterpretation R) x j =
      C₁.eval (algInterpretation R) x 0 + C₂.eval (algInterpretation R) x 0 := by
  simp [addCirc, eval_applyGate, Fin.sum_univ_two]

theorem eval_mulCirc {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) (x : Fin n → R) (j : Fin 1) :
    (mulCirc C₁ C₂).eval (algInterpretation R) x j =
      C₁.eval (algInterpretation R) x 0 * C₂.eval (algInterpretation R) x 0 := by
  simp [mulCirc, eval_applyGate, Fin.prod_univ_two]

theorem eval_ltCirc {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) (x : Fin n → R) (j : Fin 1) :
    (ltCirc C₁ C₂).eval (algInterpretation R) x j =
      @ite R (C₁.eval (algInterpretation R) x 0 < C₂.eval (algInterpretation R) x 0)
        (Classical.propDecidable _) 1 0 := by
  rw [ltCirc, eval_applyGate, algInterpretation_lt]
  rfl

theorem eval_negCirc {n : ℕ} (C : AlgebraicCircuit R n 1) (x : Fin n → R) (j : Fin 1) :
    (negCirc C).eval (algInterpretation R) x j = -C.eval (algInterpretation R) x 0 := by
  simp [negCirc, eval_mulCirc, eval_constCirc]

theorem eval_subCirc {n : ℕ} (C₁ C₂ : AlgebraicCircuit R n 1) (x : Fin n → R) (j : Fin 1) :
    (subCirc C₁ C₂).eval (algInterpretation R) x j =
      C₁.eval (algInterpretation R) x 0 - C₂.eval (algInterpretation R) x 0 := by
  simp [subCirc, eval_addCirc, eval_negCirc, sub_eq_add_neg]

theorem eval_signCirc {n : ℕ} (C : AlgebraicCircuit R n 1) (x : Fin n → R) (j : Fin 1) :
    (signCirc C).eval (algInterpretation R) x j =
      signFromOrder R (C.eval (algInterpretation R) x 0) := by
  rw [signCirc, eval_ltCirc, eval_constCirc, signFromOrder_eq_orderSign]
  by_cases h : 0 < C.eval (algInterpretation R) x 0
  · rw [orderSign_of_pos h]
    simp [h]
  · rw [orderSign_of_not_pos h]
    simp [h]

theorem eval_notCirc {n : ℕ} (C : AlgebraicCircuit R n 1) (x : Fin n → R) (j : Fin 1) :
    (notCirc C).eval (algInterpretation R) x j = 1 - C.eval (algInterpretation R) x 0 := by
  simp [notCirc, eval_subCirc, eval_constCirc]

theorem eval_bigSumCirc {n : ℕ} {ι : Type} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (x : Fin n → R) (j : Fin 1) :
    (bigSumCirc cs).eval (algInterpretation R) x j =
      ∑ i : ι, (cs i).eval (algInterpretation R) x 0 := by
  unfold bigSumCirc
  split
  next h =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp [eval_constCirc]
  next m h =>
    rw [eval_applyGate, algInterpretation_add]
    exact Equiv.sum_comp (Fintype.equivFinOfCardEq h).symm
      (fun i => (cs i).eval (algInterpretation R) x 0)

theorem eval_bigProdCirc {n : ℕ} {ι : Type} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (x : Fin n → R) (j : Fin 1) :
    (bigProdCirc cs).eval (algInterpretation R) x j =
      ∏ i : ι, (cs i).eval (algInterpretation R) x 0 := by
  unfold bigProdCirc
  split
  next h =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp [eval_constCirc]
  next m h =>
    rw [eval_applyGate, algInterpretation_mul]
    exact Equiv.prod_comp (Fintype.equivFinOfCardEq h).symm
      (fun i => (cs i).eval (algInterpretation R) x 0)

end EvalCombinators

end Papers.arxiv_2302_13764
