module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Bagherimehrab, Alan Aspuru-Guzik,
   "Efficient Quantum Algorithm for All Quantum Wavelet Transforms", arXiv:2309.09350,
   https://arxiv.org/abs/2309.09350, DOI: https://doi.org/10.1088/2058-9565/ad3d7f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09350.Amplification
public import Papers.arxiv_2309_09350.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Helpers and Givens Lattice Factorization (`arXiv:2309.09350`, §2.5 & Lemma 5)

This module establishes:

1. Reusable single-qubit placement primitives (`place1`, `diagGate`, `SimpleGate`) and exact
   basis-state evaluation lemmas for `rotationGate`, `rotationZGate`, `diagGate`, and `CNOT`.
2. **Givens lattice factorization** (Section 2.5, Ref. [EW18]) of any orthogonal wavelet filter
   `w : WaveletFilter K` (`M = 2K`): by induction on `K ≥ 1`, `linprepState w m` (`2K ≤ 2^m`) is
   prepared from `|0^m⟩` using `K` single-qubit Givens rotations on the LSB wire interleaved with
   `K - 1` cyclic increments `incBorrCodes` on `m` system qubits and `m` borrowed qubits (`0`
   ancillas), totaling `≤ 20 K m = O(M log₂ M)` elementary gates.

## Main definitions

* `SimpleGate`: predicate for 1-qubit gates, `CNOT`, and `Toffoli` (`⊆ ElementaryGates`).
* `place1`, `cnot1`, `diagGate`: single-qubit placement, 1-gate `CNOT`, and diagonal phase gate.
* `polarAngle`: canonical polar angle `(a, b) ↦ arg(a + i b)`.
* `IsQMF`: unit-norm and shift-orthogonality predicate satisfied by every `WaveletFilter K`.

## Main results

* `eval_place1_ket`, `eval_place1_rotationGate_ket`, `eval_place1_rotationZGate_ket`,
  `eval_place1_diagGate_ket`, `eval_cnot1_ket`: basis-state evaluation formulas.
* `sqrt_mul_cos_polarAngle`, `sqrt_mul_sin_polarAngle`: exact polar decomposition identities.
* `givens_linprep_exists`: Givens lattice circuit preparing any `IsQMF` vector in `≤ 20 K m` gates.
* `lemma_linprep`: Section 4.1 Lemma 5 (Part 1, `linprep`) in `O(M log₂ M)` elementary gates with
  `0` ancillas and `m` borrowed qubits.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-! ### `SimpleGate` predicate and single-qubit gate placement -/

/-- A placed gate is simple if it is a 1-qubit gate, `CNOT`, or `Toffoli`. Every simple gate lies
in `ElementaryGates`, and every circuit of simple gates can be controlled by one extra qubit using
a single borrowed qubit. -/
def SimpleGate {N : ℕ} (pg : PlacedGate N) : Prop :=
  pg.arity = 1 ∨
    (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ ∨
    (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨3, Gate.toffoli⟩

theorem simpleGate_iff {N : ℕ} (pg : PlacedGate N) :
    SimpleGate pg ↔
      pg.arity = 1 ∨
        (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ ∨
        (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨3, Gate.toffoli⟩ := by
  rfl

theorem SimpleGate.mem_elementary {N : ℕ} {pg : PlacedGate N} (h : SimpleGate pg) :
    (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) ∈ ElementaryGates := by
  rw [mem_elementaryGates_iff]
  rcases h with h1 | h2 | h3
  · left; dsimp; omega
  · left; have := congrArg Sigma.fst h2; dsimp at this ⊢; omega
  · right; exact h3

theorem isOver_elementary_of_simple {N : ℕ} {C : Circuit N} (h : ∀ pg ∈ C, SimpleGate pg) :
    Circuit.IsOver ElementaryGates C :=
  fun pg hpg => (h pg hpg).mem_elementary

theorem simple_of_isOver_cliffordToffoli {N : ℕ} {C : Circuit N}
    (h : Circuit.IsOver CliffordToffoliGates C) :
    ∀ pg ∈ C, SimpleGate pg := by
  intro pg hpg
  have hm := (mem_cliffordToffoliGates_iff _).mp (h pg hpg)
  rcases hm with hH | hX | hCX | hT
  · left; exact congrArg Sigma.fst hH
  · left; exact congrArg Sigma.fst hX
  · right; left; exact hCX
  · right; right; exact hT

theorem simple_of_isOver_classical {N : ℕ} {C : Circuit N}
    (h : Circuit.IsOver ClassicalGates C) :
    ∀ pg ∈ C, SimpleGate pg := by
  intro pg hpg
  have hm := (mem_classicalGates_iff _).mp (h pg hpg)
  rcases hm with hX | hCX | hT
  · left; exact congrArg Sigma.fst hX
  · right; left; exact hCX
  · right; right; exact hT

private theorem cnot_inv_eq : Gate.cnot⁻¹ = Gate.cnot := by
  have hmul : (Gate.cnot.1 : Matrix _ _ ℂ) * (Gate.cnot.1 : Matrix _ _ ℂ) = 1 := by
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcnot_apply (a b : Fin 2 → Bool) :
        (Gate.cnot.1 : Matrix _ _ ℂ) a b =
          if a = Function.update b 1 (b 1 ^^ b 0) then 1 else 0 :=
      Gate.ofPerm_apply _ a b
    simp_rw [hcnot_apply]
    rw [Finset.sum_eq_single (Function.update x 1 (x 1 ^^ x 0))]
    · simp
    · intro z _ hz; simp [hz]
    · simp
  exact inv_eq_of_mul_eq_one_left (Subtype.ext hmul)

private theorem toffoli_inv_eq : Gate.toffoli⁻¹ = Gate.toffoli := by
  have hmul : (Gate.toffoli.1 : Matrix _ _ ℂ) * (Gate.toffoli.1 : Matrix _ _ ℂ) = 1 := by
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have htof_apply (a b : Fin 3 → Bool) :
        (Gate.toffoli.1 : Matrix _ _ ℂ) a b =
          if a = Function.update b 2 (b 2 ^^ (b 0 && b 1)) then 1 else 0 :=
      Gate.ofPerm_apply _ a b
    simp_rw [htof_apply]
    rw [Finset.sum_eq_single (Function.update x 2 (x 2 ^^ (x 0 && x 1)))]
    · simp
    · intro z _ hz; simp [hz]
    · simp
  exact inv_eq_of_mul_eq_one_left (Subtype.ext hmul)

/-- Local transparent inverse of a circuit (reverses gates and takes gate inverses), preserving
`SimpleGate` and implementing `(Circuit.matrix C)⁻¹`. -/
noncomputable def simpleCircuitInv {N : ℕ} (C : Circuit N) : Circuit N :=
  C.reverse.map fun pg => ⟨pg.arity, pg.gate⁻¹, pg.wires⟩

theorem simpleCircuitInv_length {N : ℕ} (C : Circuit N) :
    (simpleCircuitInv C).length = C.length := by
  simp [simpleCircuitInv]

theorem simpleCircuitInv_matrix {N : ℕ} (C : Circuit N) :
    Circuit.matrix (simpleCircuitInv C) = (Circuit.matrix C)⁻¹ := by
  induction C with
  | nil => simp [simpleCircuitInv]
  | cons g C ih =>
    simp only [simpleCircuitInv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, _root_.mul_inv_rev]
    rw [← simpleCircuitInv, ih]
    have hpg : PlacedGate.matrix ⟨g.arity, g.gate⁻¹, g.wires⟩ = g.matrix⁻¹ :=
      map_inv (place g.wires) g.gate
    rw [hpg]

theorem simple_simpleCircuitInv {N : ℕ} {C : Circuit N} (h : ∀ pg ∈ C, SimpleGate pg) :
    ∀ pg ∈ simpleCircuitInv C, SimpleGate pg := by
  intro pg hpg
  simp only [simpleCircuitInv, List.mem_map, List.mem_reverse] at hpg
  obtain ⟨pg₀, hpg₀, rfl⟩ := hpg
  rcases h pg₀ hpg₀ with h1 | h2 | h3
  · left; exact h1
  · right; left
    rcases pg₀ with ⟨ar, u, w⟩
    simp only [Sigma.mk.inj_iff] at h2
    obtain ⟨rfl, hu⟩ := h2
    have hu' : u = Gate.cnot := eq_of_heq hu
    subst hu'
    simp [cnot_inv_eq]
  · right; right
    rcases pg₀ with ⟨ar, u, w⟩
    simp only [Sigma.mk.inj_iff] at h3
    obtain ⟨rfl, hu⟩ := h3
    have hu' : u = Gate.toffoli := eq_of_heq hu
    subst hu'
    simp [toffoli_inv_eq]

/-- Place an arbitrary 1-qubit gate `G` on wire `q < N`. -/
def place1 {N : ℕ} (q : ℕ) (hq : q < N) (G : Gate 1) : PlacedGate N :=
  ⟨1, G, ⟨![⟨q, hq⟩], fun i j _ => Subsingleton.elim i j⟩⟩

theorem simple_place1 {N : ℕ} (q : ℕ) (hq : q < N) (G : Gate 1) :
    SimpleGate (place1 q hq G) :=
  Or.inl rfl

/-- Single-qubit diagonal phase gate `diag(e^{i a}, e^{i b})`. -/
noncomputable def diagGate (a b : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (b : ℂ)) else Complex.exp (Complex.I * (a : ℂ))
      else 0, by
    have hnorm (r : ℝ) :
        Complex.exp (Complex.I * (r : ℂ)) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (r : ℂ) + (starRingEnd ℂ) (Complex.I * (r : ℂ)) = 0 := by
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum := Fintype.sum_equiv eqv1
      (fun z : Fin 1 → Bool =>
        (if y 0 = z 0 then
          if z 0 then Complex.exp (Complex.I * (b : ℂ)) else Complex.exp (Complex.I * (a : ℂ))
        else 0) *
        star (if x 0 = z 0 then
          if z 0 then Complex.exp (Complex.I * (b : ℂ)) else Complex.exp (Complex.I * (a : ℂ))
        else 0))
      (fun t : Bool =>
        (if y 0 = t then
          if t then Complex.exp (Complex.I * (b : ℂ)) else Complex.exp (Complex.I * (a : ℂ))
        else 0) *
        star (if x 0 = t then
          if t then Complex.exp (Complex.I * (b : ℂ)) else Complex.exp (Complex.I * (a : ℂ))
        else 0)) (fun _ => rfl)
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [hsum, Fintype.sum_bool, if_congr heq rfl rfl]
    cases y 0 <;> cases x 0
    · simp [hnorm a]
    · simp
    · simp
    · simp [hnorm b]⟩

theorem diagGate_apply (a b : ℝ) (y x : Fin 1 → Bool) :
    (diagGate a b : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (b : ℂ)) else Complex.exp (Complex.I * (a : ℂ))
      else 0 := by
  rfl

/-- Exact basis-state action of any 1-qubit gate `G` placed on wire `q`. -/
theorem eval_place1_ket {N q : ℕ} (hq : q < N) (G : Gate 1) (x : Fin N → Bool) :
    PlacedGate.eval (place1 q hq G) (ket x) =
      (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => x ⟨q, hq⟩) •
        ket (Function.update x ⟨q, hq⟩ false) +
      (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => x ⟨q, hq⟩) •
        ket (Function.update x ⟨q, hq⟩ true) := by
  let A : Fin 1 ↪ Fin N := ⟨![⟨q, hq⟩], fun i j _ => Subsingleton.elim i j⟩
  change PlacedGate.eval ⟨1, G, A⟩ (ket x) = _
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hagree_iff : (∀ j, ¬ (A 0 = j) → y j = x j) ↔
      y = Function.update x ⟨q, hq⟩ false ∨ y = Function.update x ⟨q, hq⟩ true := by
    constructor
    · intro h
      cases hy : y ⟨q, hq⟩
      · left
        funext j
        by_cases hj : j = ⟨q, hq⟩
        · subst hj; simp [hy]
        · rw [Function.update_of_ne hj]; exact h j (Ne.symm hj)
      · right
        funext j
        by_cases hj : j = ⟨q, hq⟩
        · subst hj; simp [hy]
        · rw [Function.update_of_ne hj]; exact h j (Ne.symm hj)
    · rintro (rfl | rfl) j hj <;> exact Function.update_of_ne (Ne.symm hj) _ x
  have hcond_eq : (∀ j : Fin N, (¬ ∃ i, A i = j) → y j = x j) ↔
      (∀ j, ¬ (A 0 = j) → y j = x j) := by
    constructor
    · intro h j hj
      exact h j fun ⟨i, hi⟩ => hj (by rw [Subsingleton.elim i 0] at hi; exact hi)
    · intro h j hj
      exact h j fun hi => hj ⟨0, hi⟩
  rw [if_congr hcond_eq rfl rfl]
  by_cases hag : ∀ j, ¬ (A 0 = j) → y j = x j
  · conv_lhs => rw [ite_eq_left_iff.mpr fun h => absurd hag h]
    have hA0 : A 0 = ⟨q, hq⟩ := rfl
    have hcomp_x : x ∘ A = fun _ : Fin 1 => x ⟨q, hq⟩ := by
      funext i; rw [Fin.eq_zero i]; rfl
    rcases hagree_iff.mp hag with rfl | rfl
    · have hne : Function.update x ⟨q, hq⟩ false ≠ Function.update x ⟨q, hq⟩ true := fun h => by
        have := congrFun h ⟨q, hq⟩; simp at this
      have hcomp_y : Function.update x ⟨q, hq⟩ false ∘ A = fun _ : Fin 1 => false := by
        funext i; rw [Fin.eq_zero i]; simp [Function.comp_apply, hA0]
      simp only [↓reduceIte, mul_one, hne, mul_zero, add_zero, hcomp_y, hcomp_x]
    · have hne : Function.update x ⟨q, hq⟩ true ≠ Function.update x ⟨q, hq⟩ false := fun h => by
        have := congrFun h ⟨q, hq⟩; simp at this
      have hcomp_y : Function.update x ⟨q, hq⟩ true ∘ A = fun _ : Fin 1 => true := by
        funext i; rw [Fin.eq_zero i]; simp [Function.comp_apply, hA0]
      simp only [hne, ↓reduceIte, mul_zero, mul_one, zero_add, hcomp_y, hcomp_x]
  · conv_lhs => rw [ite_eq_right_iff.mpr fun h => absurd h hag]
    have hnot := mt hagree_iff.mpr hag
    push Not at hnot
    simp [hnot.1, hnot.2]

theorem eval_place1_rotationGate_ket {N q : ℕ} (hq : q < N) (θ : ℝ) (x : Fin N → Bool) :
    PlacedGate.eval (place1 q hq (rotationGate θ)) (ket x) =
      (if x ⟨q, hq⟩ then (Real.sin θ : ℂ) else (Real.cos θ : ℂ)) •
        ket (Function.update x ⟨q, hq⟩ false) +
      (if x ⟨q, hq⟩ then (Real.cos θ : ℂ) else -(Real.sin θ : ℂ)) •
        ket (Function.update x ⟨q, hq⟩ true) := by
  rw [eval_place1_ket hq (rotationGate θ) x, rotationGate_apply, rotationGate_apply]
  cases x ⟨q, hq⟩ <;> simp

theorem eval_place1_rotationZGate_ket {N q : ℕ} (hq : q < N) (φ : ℝ) (x : Fin N → Bool) :
    PlacedGate.eval (place1 q hq (rotationZGate φ)) (ket x) =
      (if x ⟨q, hq⟩ then Complex.exp (Complex.I * ((φ : ℂ) / 2))
       else Complex.exp (-(Complex.I * ((φ : ℂ) / 2)))) • ket x := by
  rw [eval_place1_ket hq (rotationZGate φ) x, rotationZGate_apply, rotationZGate_apply]
  cases hxq : x ⟨q, hq⟩
  · have hupd : Function.update x ⟨q, hq⟩ false = x := by
      funext j; by_cases hj : j = ⟨q, hq⟩ <;> simp [hj, hxq]
    simp [hupd]
  · have hupd : Function.update x ⟨q, hq⟩ true = x := by
      funext j; by_cases hj : j = ⟨q, hq⟩ <;> simp [hj, hxq]
    simp [hupd]

theorem eval_place1_diagGate_ket {N q : ℕ} (hq : q < N) (a b : ℝ) (x : Fin N → Bool) :
    PlacedGate.eval (place1 q hq (diagGate a b)) (ket x) =
      (if x ⟨q, hq⟩ then Complex.exp (Complex.I * (b : ℂ))
       else Complex.exp (Complex.I * (a : ℂ))) • ket x := by
  rw [eval_place1_ket hq (diagGate a b) x, diagGate_apply, diagGate_apply]
  cases hxq : x ⟨q, hq⟩
  · have hupd : Function.update x ⟨q, hq⟩ false = x := by
      funext j; by_cases hj : j = ⟨q, hq⟩ <;> simp [hj, hxq]
    simp [hupd]
  · have hupd : Function.update x ⟨q, hq⟩ true = x := by
      funext j; by_cases hj : j = ⟨q, hq⟩ <;> simp [hj, hxq]
    simp [hupd]

/-- Single-gate `CNOT` circuit from control `c` to target `t` (built via `GateCode`). -/
noncomputable def cnot1 (N c t : ℕ) : Circuit N :=
  Circuit.ofCodes N [(false, t, [c])]

theorem cnot1_length {N c t : ℕ} (hc : c < N) (ht : t < N) (hct : c ≠ t) :
    (cnot1 N c t).length = 1 := by
  have hwf : ∀ g ∈ [(false, t, [c])], WellFormed N g := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨by simp, by simp [Ne.symm hct], fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> assumption⟩
  rw [cnot1, length_ofCodes_of_wf hwf]; rfl

theorem cnot1_simple {N c t : ℕ} (hc : c < N) (ht : t < N) (hct : c ≠ t) :
    ∀ pg ∈ cnot1 N c t, SimpleGate pg := by
  have hcls : IsClassical N [(false, t, [c])] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp [Ne.symm hct], fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> assumption⟩
  exact simple_of_isOver_classical (isOver_ofCodes_classical hcls)

theorem eval_cnot1_ket {N c t : ℕ} (hc : c < N) (ht : t < N) (hct : c ≠ t) (x : Fin N → Bool) :
    Circuit.eval (cnot1 N c t) (ket x) =
      ket (Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ x ⟨c, hc⟩)) := by
  have hcls : IsClassical N [(false, t, [c])] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp [Ne.symm hct], fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> assumption⟩
  rw [cnot1, Circuit.eval_ofCodes_ket hcls]
  congr 1
  simp only [classicalRun, List.foldl_cons, List.foldl_nil, classicalStep, target, controls, ht,
    ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt _ hc]

/-! ### Polar decomposition helper -/

/-- Canonical polar angle `arg(a + i b) ∈ (-π, π]` satisfying `√(a² + b²) cos θ = a` and
`√(a² + b²) sin θ = b`. -/
noncomputable def polarAngle (a b : ℝ) : ℝ :=
  Complex.arg ((a : ℂ) + Complex.I * (b : ℂ))

private theorem norm_add_I_mul (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, one_mul, sub_zero, add_zero, Complex.add_im, zero_add,
    Complex.mul_im, mul_zero]
  ring_nf

theorem sqrt_mul_cos_polarAngle (a b : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (polarAngle a b) = a := by
  set z : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  have hnorm : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := norm_add_I_mul a b
  rw [← hnorm, polarAngle]
  by_cases hz : z = 0
  · have ha : a = 0 := by
      have := congrArg Complex.re hz
      simpa [z] using this
    rw [hz, norm_zero, zero_mul, ha]
  · rw [Complex.cos_arg hz]
    have hre : z.re = a := by simp [z]
    rw [hre, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

theorem sqrt_mul_sin_polarAngle (a b : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (polarAngle a b) = b := by
  set z : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  have hnorm : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := norm_add_I_mul a b
  rw [← hnorm, polarAngle]
  by_cases hz : z = 0
  · have hb : b = 0 := by
      have := congrArg Complex.im hz
      simpa [z] using this
    rw [hz, norm_zero, zero_mul, hb]
  · rw [Complex.sin_arg]
    have him : z.im = b := by simp [z]
    rw [him, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-! ### Givens lattice factorization for orthogonal wavelet filters (§2.5, Ref. [EW18]) -/

/-- Unit-norm and even-shift orthogonality conditions of an orthogonal quadrature-mirror filter
of length `2K` (`K ≥ 1`). Every `WaveletFilter K` satisfies `IsQMF K w.coeffs`. -/
def IsQMF (K : ℕ) (v : Fin (2 * K) → ℝ) : Prop :=
  (∑ l : Fin (2 * K), v l ^ 2 = 1) ∧
  (∀ s : ℕ, 0 < s →
    ∑ l : Fin (2 * K),
      (if h : l.val + 2 * s < 2 * K then v l * v ⟨l.val + 2 * s, h⟩ else 0) = 0)

theorem WaveletFilter.isQMF {K : ℕ} (w : WaveletFilter K) : IsQMF K w.coeffs :=
  ⟨w.sum_sq_eq_one, w.shift_ortho⟩

private theorem sum_fin_two_mul {K : ℕ} (f : Fin (2 * K) → ℝ) :
    ∑ i : Fin (2 * K), f i =
      ∑ j : Fin K, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  let e : Fin K × Bool ≃ Fin (2 * K) :=
    { toFun := fun p => ⟨2 * p.1.val + if p.2 then 1 else 0, by cases p.2 <;> simp; omega⟩
      invFun := fun i => (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
      left_inv := fun ⟨j, b⟩ => by
        cases b
        · simp
        · simp only [↓reduceIte, Nat.mul_add_mod_self_left, Nat.mod_succ, decide_true,
            Prod.mk.injEq, and_true]
          ext; dsimp; omega
      right_inv := fun i => by
        apply Fin.ext; dsimp
        by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- One Givens reduction step on `v : Fin (2 * (K + 1)) → ℝ` (`K ≥ 1`): finds `φ : ℝ` and a
reduced `v' : Fin (2 * K) → ℝ` satisfying `IsQMF K v'` such that applying `R(-φ)` to every
even pair `(2j, 2j + 1)` of `(0, v'_0, ..., v'_{2K-1}, 0)` recovers `v`. -/
private theorem givens_reduce_step {K : ℕ} (hK : 1 ≤ K) {v : Fin (2 * (K + 1)) → ℝ}
    (hv : IsQMF (K + 1) v) :
    ∃ (φ : ℝ) (v' : Fin (2 * K) → ℝ),
      IsQMF K v' ∧
      let u : Fin (2 * (K + 1)) → ℝ := fun i =>
        if h1 : 1 ≤ i.val ∧ i.val ≤ 2 * K then v' ⟨i.val - 1, by omega⟩ else 0
      ∀ j : Fin (K + 1),
        u ⟨2 * j.val, by omega⟩ * Real.cos φ - u ⟨2 * j.val + 1, by omega⟩ * Real.sin φ =
          v ⟨2 * j.val, by omega⟩ ∧
        u ⟨2 * j.val, by omega⟩ * Real.sin φ + u ⟨2 * j.val + 1, by omega⟩ * Real.cos φ =
          v ⟨2 * j.val + 1, by omega⟩ := by
  let a := v ⟨2 * K, by omega⟩
  let b := v ⟨2 * K + 1, by omega⟩
  let φ : ℝ :=
    if a = 0 ∧ b = 0 then polarAngle (-(v ⟨1, by omega⟩)) (v ⟨0, by omega⟩)
    else polarAngle a b
  -- Define the rotated vector `u₀` of length `2(K + 1)` by applying `R(φ)` to every even pair.
  let u₀ : Fin (2 * (K + 1)) → ℝ := fun i =>
    if h : i.val % 2 = 0 then
      v i * Real.cos φ + v ⟨i.val + 1, by omega⟩ * Real.sin φ
    else
      -(v ⟨i.val - 1, by omega⟩) * Real.sin φ + v i * Real.cos φ
  have hu₀_even : ∀ j : Fin (K + 1),
      u₀ ⟨2 * j.val, by omega⟩ =
        v ⟨2 * j.val, by omega⟩ * Real.cos φ + v ⟨2 * j.val + 1, by omega⟩ * Real.sin φ :=
    fun j => by
    have hev : (2 * j.val) % 2 = 0 := by omega
    simp [u₀, hev]
  have hu₀_odd : ∀ j : Fin (K + 1),
      u₀ ⟨2 * j.val + 1, by omega⟩ =
        -(v ⟨2 * j.val, by omega⟩) * Real.sin φ + v ⟨2 * j.val + 1, by omega⟩ * Real.cos φ :=
    fun j => by
      have hodd : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
      have hsub : (⟨2 * j.val + 1 - 1, by omega⟩ : Fin (2 * (K + 1))) = ⟨2 * j.val, by omega⟩ :=
        Fin.ext (by simp)
      simp only [u₀, hodd, ↓reduceDIte, hsub]
  -- Orthogonality of `R(φ)` preserves inner products of pairs.
  have hpair_ip : ∀ j₁ j₂ : Fin (K + 1),
      u₀ ⟨2 * j₁.val, by omega⟩ * u₀ ⟨2 * j₂.val, by omega⟩ +
        u₀ ⟨2 * j₁.val + 1, by omega⟩ * u₀ ⟨2 * j₂.val + 1, by omega⟩ =
      v ⟨2 * j₁.val, by omega⟩ * v ⟨2 * j₂.val, by omega⟩ +
        v ⟨2 * j₁.val + 1, by omega⟩ * v ⟨2 * j₂.val + 1, by omega⟩ := fun j₁ j₂ => by
    rw [hu₀_even j₁, hu₀_even j₂, hu₀_odd j₁, hu₀_odd j₂]
    have hcs := Real.cos_sq_add_sin_sq φ
    linear_combination
      (v ⟨2 * j₁.val, by omega⟩ * v ⟨2 * j₂.val, by omega⟩ +
        v ⟨2 * j₁.val + 1, by omega⟩ * v ⟨2 * j₂.val + 1, by omega⟩) * hcs
  -- Orthogonality at shift `s = K` gives `v 0 * a + v 1 * b = 0`.
  have horthoK : v ⟨0, by omega⟩ * a + v ⟨1, by omega⟩ * b = 0 := by
    have hK0 := hv.2 K (by omega)
    rw [sum_fin_two_mul] at hK0
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (K + 1))] at hK0
    · have h0lt : 2 * 0 + 2 * K < 2 * (K + 1) := by omega
      have h1lt : 2 * 0 + 1 + 2 * K < 2 * (K + 1) := by omega
      simp only [h0lt, h1lt, ↓reduceDIte] at hK0
      have hconv : v ⟨2 * 0, by omega⟩ * v ⟨2 * 0 + 2 * K, h0lt⟩ +
          v ⟨2 * 0 + 1, by omega⟩ * v ⟨2 * 0 + 1 + 2 * K, h1lt⟩ =
          v ⟨0, by omega⟩ * a + v ⟨1, by omega⟩ * b := by
        dsimp only [a, b]
        congr 1
        · congr 1
          exact congrArg v (Fin.ext (by simp))
        · congr 1
          exact congrArg v (Fin.ext (by dsimp; omega))
      rw [← hconv]; exact hK0
    · intro j _ hj
      have hj1 : 1 ≤ j.val := by
        by_contra h; exact hj (Fin.ext (by dsimp; omega))
      have h1 : ¬ (2 * j.val + 2 * K < 2 * (K + 1)) := by omega
      have h2 : ¬ (2 * j.val + 1 + 2 * K < 2 * (K + 1)) := by omega
      simp [h1, h2]
    · simp
  -- Show both endpoints `u₀ 0 = 0` and `u₀ (2K + 1) = 0`.
  have hu₀_first : u₀ ⟨0, by omega⟩ = 0 := by
    have h0 := hu₀_even ⟨0, by omega⟩
    dsimp only at h0
    rw [h0]
    by_cases hab : a = 0 ∧ b = 0
    · have hφ : φ = polarAngle (-(v ⟨1, by omega⟩)) (v ⟨0, by omega⟩) := by simp [φ, hab]
      rw [hφ]
      set r := Real.sqrt ((-(v ⟨1, by omega⟩)) ^ 2 + (v ⟨0, by omega⟩) ^ 2)
      have hc : r * Real.cos (polarAngle (-(v ⟨1, by omega⟩)) (v ⟨0, by omega⟩)) =
          -(v ⟨1, by omega⟩) := sqrt_mul_cos_polarAngle _ _
      have hs : r * Real.sin (polarAngle (-(v ⟨1, by omega⟩)) (v ⟨0, by omega⟩)) =
          v ⟨0, by omega⟩ := sqrt_mul_sin_polarAngle _ _
      by_cases hr : r = 0
      · have hsq0 : (-(v ⟨1, by omega⟩)) ^ 2 + (v ⟨0, by omega⟩) ^ 2 = 0 := by
          have := congrArg (· ^ 2) hr
          rw [Real.sq_sqrt (by positivity)] at this; linarith
        have hv0 : v ⟨0, by omega⟩ = 0 := by nlinarith
        have hv1 : v ⟨1, by omega⟩ = 0 := by nlinarith
        have h0eq : (⟨2 * 0, by omega⟩ : Fin (2 * (K + 1))) = ⟨0, by omega⟩ := Fin.ext rfl
        have h1eq : (⟨2 * 0 + 1, by omega⟩ : Fin (2 * (K + 1))) = ⟨1, by omega⟩ := Fin.ext rfl
        rw [h0eq, h1eq, hv0, hv1]; ring
      · apply mul_left_cancel₀ hr
        linear_combination v ⟨0, by omega⟩ * hc + v ⟨1, by omega⟩ * hs
    · have hφ : φ = polarAngle a b := by simp [φ, hab]
      rw [hφ]
      set r := Real.sqrt (a ^ 2 + b ^ 2)
      have hr : r ≠ 0 := fun h => by
        have hsq0 : a ^ 2 + b ^ 2 = 0 := by
          have := congrArg (· ^ 2) h
          rw [Real.sq_sqrt (by positivity)] at this; linarith
        have ha0 : a = 0 := by nlinarith
        have hb0 : b = 0 := by nlinarith
        exact hab ⟨ha0, hb0⟩
      have hc : r * Real.cos (polarAngle a b) = a := sqrt_mul_cos_polarAngle a b
      have hs : r * Real.sin (polarAngle a b) = b := sqrt_mul_sin_polarAngle a b
      apply mul_left_cancel₀ hr
      linear_combination v ⟨0, by omega⟩ * hc + v ⟨1, by omega⟩ * hs + horthoK
  have hu₀_last : u₀ ⟨2 * K + 1, by omega⟩ = 0 := by
    have hlast := hu₀_odd ⟨K, by omega⟩
    dsimp only at hlast
    rw [hlast]
    by_cases hab : a = 0 ∧ b = 0
    · dsimp only [a, b] at hab; simp [hab.1, hab.2]
    · have hφ : φ = polarAngle a b := by simp [φ, hab]
      rw [hφ]
      set r := Real.sqrt (a ^ 2 + b ^ 2)
      have hr : r ≠ 0 := fun h => by
        have hsq0 : a ^ 2 + b ^ 2 = 0 := by
          have := congrArg (· ^ 2) h
          rw [Real.sq_sqrt (by positivity)] at this; linarith
        have ha0 : a = 0 := by nlinarith
        have hb0 : b = 0 := by nlinarith
        exact hab ⟨ha0, hb0⟩
      have hc : r * Real.cos (polarAngle a b) = a := sqrt_mul_cos_polarAngle a b
      have hs : r * Real.sin (polarAngle a b) = b := sqrt_mul_sin_polarAngle a b
      apply mul_left_cancel₀ hr
      dsimp only [a, b] at hc hs ⊢
      linear_combination -a * hs + b * hc
  let v' : Fin (2 * K) → ℝ := fun i => u₀ ⟨i.val + 1, by omega⟩
  have hu_eq : ∀ i : Fin (2 * (K + 1)),
      (if h1 : 1 ≤ i.val ∧ i.val ≤ 2 * K then v' ⟨i.val - 1, by omega⟩ else 0) = u₀ i := by
    intro i
    split_ifs with h1
    · dsimp only [v']; congr 1; exact Fin.ext (by dsimp; omega)
    · have hi : i.val = 0 ∨ i.val = 2 * K + 1 := by omega
      rcases hi with h0 | hlast
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hu₀_first]
      · rw [show i = ⟨2 * K + 1, by omega⟩ from Fin.ext hlast, hu₀_last]
  refine ⟨φ, v', ⟨?_, ?_⟩, ?_⟩
  · -- Unit norm of `v'`.
    have hsum_u : ∑ i : Fin (2 * (K + 1)), u₀ i ^ 2 = 1 := by
      rw [sum_fin_two_mul]
      have hstep : ∀ j : Fin (K + 1),
          u₀ ⟨2 * j.val, by omega⟩ ^ 2 + u₀ ⟨2 * j.val + 1, by omega⟩ ^ 2 =
            v ⟨2 * j.val, by omega⟩ ^ 2 + v ⟨2 * j.val + 1, by omega⟩ ^ 2 := fun j => by
        simpa [sq] using hpair_ip j j
      simp_rw [hstep]
      rw [← sum_fin_two_mul (fun i => v i ^ 2)]
      exact hv.1
    rw [← hsum_u]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin (2 * (K + 1)))))
      (p := fun i : Fin (2 * (K + 1)) => 1 ≤ i.val ∧ i.val ≤ 2 * K) (f := fun i => u₀ i ^ 2)
    have hrest : (∑ i ∈ Finset.univ.filter
        (fun i : Fin (2 * (K + 1)) => ¬ (1 ≤ i.val ∧ i.val ≤ 2 * K)),
        u₀ i ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h0l : i.val = 0 ∨ i.val = 2 * K + 1 := by omega
      rcases h0l with h0 | hlast
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hu₀_first]; norm_num
      · rw [show i = ⟨2 * K + 1, by omega⟩ from Fin.ext hlast, hu₀_last]; norm_num
    rw [hrest, add_zero] at hsplit
    rw [← hsplit]
    refine Finset.sum_nbij (fun i : Fin (2 * K) => (⟨i.val + 1, by omega⟩ : Fin (2 * (K + 1))))
      (fun i _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun i hi => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
          Fin.ext (by simp [Nat.sub_add_cancel hi.1])⟩)
      (fun _ _ => rfl)
  · -- Even-shift orthogonality of `v'`.
    intro s hs
    have hsum_u : ∑ l : Fin (2 * (K + 1)),
        (if h : l.val + 2 * s < 2 * (K + 1) then u₀ l * u₀ ⟨l.val + 2 * s, h⟩ else 0) = 0 := by
      rw [sum_fin_two_mul]
      have hstep : ∀ j : Fin (K + 1),
          (if h : 2 * j.val + 2 * s < 2 * (K + 1) then
              u₀ ⟨2 * j.val, by omega⟩ * u₀ ⟨2 * j.val + 2 * s, h⟩ else 0) +
          (if h : 2 * j.val + 1 + 2 * s < 2 * (K + 1) then
              u₀ ⟨2 * j.val + 1, by omega⟩ * u₀ ⟨2 * j.val + 1 + 2 * s, h⟩ else 0) =
          (if h : 2 * j.val + 2 * s < 2 * (K + 1) then
              v ⟨2 * j.val, by omega⟩ * v ⟨2 * j.val + 2 * s, h⟩ else 0) +
          (if h : 2 * j.val + 1 + 2 * s < 2 * (K + 1) then
              v ⟨2 * j.val + 1, by omega⟩ * v ⟨2 * j.val + 1 + 2 * s, h⟩ else 0) := fun j => by
        by_cases hlt : j.val + s < K + 1
        · have h1 : 2 * j.val + 2 * s < 2 * (K + 1) := by omega
          have h2 : 2 * j.val + 1 + 2 * s < 2 * (K + 1) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hjs := hpair_ip j ⟨j.val + s, hlt⟩
          have heq1 : (⟨2 * j.val + 2 * s, h1⟩ : Fin (2 * (K + 1))) =
              ⟨2 * (j.val + s), by omega⟩ := Fin.ext (by dsimp; omega)
          have heq2 : (⟨2 * j.val + 1 + 2 * s, h2⟩ : Fin (2 * (K + 1))) =
              ⟨2 * (j.val + s) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1, heq2]
          exact hjs
        · have h1 : ¬ (2 * j.val + 2 * s < 2 * (K + 1)) := by omega
          have h2 : ¬ (2 * j.val + 1 + 2 * s < 2 * (K + 1)) := by omega
          simp [h1, h2]
      simp_rw [hstep]
      rw [← sum_fin_two_mul
        (fun l : Fin (2 * (K + 1)) =>
          if h : l.val + 2 * s < 2 * (K + 1) then v l * v ⟨l.val + 2 * s, h⟩ else 0)]
      exact hv.2 s hs
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin (2 * (K + 1)))))
      (p := fun i : Fin (2 * (K + 1)) => 1 ≤ i.val ∧ i.val ≤ 2 * K)
      (f := fun l => if h : l.val + 2 * s < 2 * (K + 1) then u₀ l * u₀ ⟨l.val + 2 * s, h⟩ else 0)
    have hrest : (∑ l ∈ Finset.univ.filter
        (fun i : Fin (2 * (K + 1)) => ¬ (1 ≤ i.val ∧ i.val ≤ 2 * K)),
        if h : l.val + 2 * s < 2 * (K + 1) then u₀ l * u₀ ⟨l.val + 2 * s, h⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have h0l : l.val = 0 ∨ l.val = 2 * K + 1 := by omega
      rcases h0l with h0 | hlast
      · split_ifs with hlt
        · have hu0l : u₀ l = 0 := by rw [show l = ⟨0, by omega⟩ from Fin.ext h0, hu₀_first]
          rw [hu0l, zero_mul]
        · rfl
      · have hnot : ¬ (l.val + 2 * s < 2 * (K + 1)) := by omega
        simp [hnot]
    rw [hrest, add_zero] at hsplit
    have hbij : (∑ l : Fin (2 * K),
        if h : l.val + 2 * s < 2 * K then v' l * v' ⟨l.val + 2 * s, h⟩ else 0) =
        ∑ l ∈ Finset.univ.filter (fun i : Fin (2 * (K + 1)) => 1 ≤ i.val ∧ i.val ≤ 2 * K),
          if h : l.val + 2 * s < 2 * (K + 1) then u₀ l * u₀ ⟨l.val + 2 * s, h⟩ else 0 := by
      refine Finset.sum_nbij (fun i : Fin (2 * K) => (⟨i.val + 1, by omega⟩ : Fin (2 * (K + 1))))
        (fun i _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by simp [Nat.sub_add_cancel hi.1])⟩)
        (fun i _ => by
          dsimp only [v']
          by_cases hlt : i.val + 2 * s < 2 * K
          · have hlt' : i.val + 1 + 2 * s < 2 * (K + 1) := by omega
            simp only [hlt, hlt', ↓reduceDIte]
            congr 2
            exact Fin.ext (by dsimp; omega)
          · simp only [hlt, ↓reduceDIte]
            by_cases hlt' : i.val + 1 + 2 * s < 2 * (K + 1)
            · simp only [hlt', ↓reduceDIte]
              have hend : (⟨i.val + 1 + 2 * s, hlt'⟩ : Fin (2 * (K + 1))) =
                  ⟨2 * K + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hend, hu₀_last, mul_zero]
            · simp [hlt'])
    rw [hbij, hsplit, hsum_u]
  · -- Exact recovery of `v` by applying `R(-φ)` to every even pair.
    intro u j
    dsimp only [u]
    rw [hu_eq ⟨2 * j.val, by omega⟩, hu_eq ⟨2 * j.val + 1, by omega⟩, hu₀_even j, hu₀_odd j]
    have hcs := Real.cos_sq_add_sin_sq φ
    constructor
    · linear_combination v ⟨2 * j.val, by omega⟩ * hcs
    · linear_combination v ⟨2 * j.val + 1, by omega⟩ * hcs

private theorem finset_sum_ofLp {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Qubits N)
    (z : Fin N → Bool) :
    (∑ i ∈ s, f i).ofLp z = ∑ i ∈ s, (f i).ofLp z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, PiLp.add_apply, ih]

/-- Helper: applying `place1 0 _ (rotationGate (-φ))` to a linear combination of `|k⟩|g⟩`
applies the 2×2 rotation `R(-φ)` simultaneously to every even pair `(2j, 2j + 1)`. -/
private theorem eval_rotation0_on_real_state {m : ℕ} (hm : 1 ≤ m) (φ : ℝ)
    (u : Fin (2 ^ m) → ℝ) (g : Fin m → Bool) :
    let N := m + 0 + m
    PlacedGate.eval (place1 0 (by dsimp [N]; omega) (rotationGate (-φ)))
      (∑ x : Fin m → Bool, (u (bitsEquivFin m x) : ℂ) •
        ket (combineRegs x (fun _ : Fin 0 => false) g)) =
      ∑ y : Fin m → Bool,
        ((if hev : (bitsEquivFin m y).val % 2 = 0 then
            u (bitsEquivFin m y) * Real.cos φ -
              u ⟨(bitsEquivFin m y).val + 1, by
                have := (bitsEquivFin m y).isLt
                have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
                obtain ⟨q, hq⟩ := h2
                omega⟩ * Real.sin φ
          else
            u ⟨(bitsEquivFin m y).val - 1, by have := (bitsEquivFin m y).isLt; omega⟩ *
              Real.sin φ + u (bitsEquivFin m y) * Real.cos φ : ℝ) : ℂ) •
          ket (combineRegs y (fun _ : Fin 0 => false) g) := by
  intro N
  have h0_lt : 0 < N := by dsimp [N]; omega
  rw [map_sum]
  have hterm : ∀ x : Fin m → Bool,
      PlacedGate.eval (place1 0 h0_lt (rotationGate (-φ)))
        ((u (bitsEquivFin m x) : ℂ) • ket (combineRegs x (fun _ : Fin 0 => false) g)) =
      (u (bitsEquivFin m x) : ℂ) •
        ((if x ⟨0, hm⟩ then -(Real.sin φ : ℂ) else (Real.cos φ : ℂ)) •
          ket (combineRegs (Function.update x ⟨0, hm⟩ false) (fun _ : Fin 0 => false) g) +
        (if x ⟨0, hm⟩ then (Real.cos φ : ℂ) else (Real.sin φ : ℂ)) •
          ket (combineRegs (Function.update x ⟨0, hm⟩ true) (fun _ : Fin 0 => false) g)) := by
    intro x
    rw [map_smul, eval_place1_rotationGate_ket h0_lt (-φ)]
    have hbit0 : combineRegs x (fun _ : Fin 0 => false) g ⟨0, h0_lt⟩ = x ⟨0, hm⟩ :=
      combineRegs_sys x _ g ⟨0, hm⟩
    have hupd0 : ∀ b : Bool,
        Function.update (combineRegs x (fun _ : Fin 0 => false) g) ⟨0, h0_lt⟩ b =
          combineRegs (Function.update x ⟨0, hm⟩ b) (fun _ : Fin 0 => false) g := fun b =>
      combineRegs_update_sys x (fun _ : Fin 0 => false) g ⟨0, hm⟩ b
    rw [hbit0, hupd0 false, hupd0 true, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_neg, neg_neg]
  simp_rw [hterm]
  ext z
  rw [finset_sum_ofLp, finset_sum_ofLp]
  -- Evaluate both sums at arbitrary basis string `z : Fin N → Bool`.
  by_cases hz_eq : ∃ y : Fin m → Bool, z = combineRegs y (fun _ : Fin 0 => false) g
  · obtain ⟨y, rfl⟩ := hz_eq
    have hR : (∑ y' : Fin m → Bool,
        (((if hev : (bitsEquivFin m y').val % 2 = 0 then
            u (bitsEquivFin m y') * Real.cos φ -
              u ⟨(bitsEquivFin m y').val + 1, by
                have := (bitsEquivFin m y').isLt
                have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
                obtain ⟨q, hq⟩ := h2
                omega⟩ * Real.sin φ
          else
            u ⟨(bitsEquivFin m y').val - 1, by have := (bitsEquivFin m y').isLt; omega⟩ *
              Real.sin φ + u (bitsEquivFin m y') * Real.cos φ : ℝ) : ℂ) •
          ket (combineRegs y' (fun _ : Fin 0 => false) g)).ofLp
          (combineRegs y (fun _ : Fin 0 => false) g)) =
        ((if hev : (bitsEquivFin m y).val % 2 = 0 then
            u (bitsEquivFin m y) * Real.cos φ -
              u ⟨(bitsEquivFin m y).val + 1, by
                have := (bitsEquivFin m y).isLt
                have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
                obtain ⟨q, hq⟩ := h2
                omega⟩ * Real.sin φ
          else
            u ⟨(bitsEquivFin m y).val - 1, by have := (bitsEquivFin m y).isLt; omega⟩ *
              Real.sin φ + u (bitsEquivFin m y) * Real.cos φ : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single y]
      · rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
        simp
      · intro y' _ hy'
        rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
        have hne : combineRegs y (fun _ : Fin 0 => false) g ≠
            combineRegs y' (fun _ : Fin 0 => false) g :=
          fun h => hy' ((combineRegs_eq_iff.mp h).1).symm
        simp [hne]
      · simp
    -- On LHS, only `y₀ = update y 0 false` and `y₁ = update y 0 true` contribute!
    let y₀ := Function.update y ⟨0, hm⟩ false
    let y₁ := Function.update y ⟨0, hm⟩ true
    have hy01 : y₀ ≠ y₁ := fun h => by have := congrFun h ⟨0, hm⟩; simp [y₀, y₁] at this
    have hL : (∑ x : Fin m → Bool,
        ((u (bitsEquivFin m x) : ℂ) •
          ((if x ⟨0, hm⟩ then -(Real.sin φ : ℂ) else (Real.cos φ : ℂ)) •
            ket (combineRegs (Function.update x ⟨0, hm⟩ false) (fun _ : Fin 0 => false) g) +
          (if x ⟨0, hm⟩ then (Real.cos φ : ℂ) else (Real.sin φ : ℂ)) •
            ket (combineRegs (Function.update x ⟨0, hm⟩ true) (fun _ : Fin 0 => false) g))).ofLp
          (combineRegs y (fun _ : Fin 0 => false) g)) =
        (u (bitsEquivFin m y₀) : ℂ) *
            (if y ⟨0, hm⟩ then (Real.sin φ : ℂ) else (Real.cos φ : ℂ)) +
        (u (bitsEquivFin m y₁) : ℂ) *
            (if y ⟨0, hm⟩ then (Real.cos φ : ℂ) else -(Real.sin φ : ℂ)) := by
      have honly : ∀ x : Fin m → Bool, x ∉ ({y₀, y₁} : Finset (Fin m → Bool)) →
          ((u (bitsEquivFin m x) : ℂ) •
            ((if x ⟨0, hm⟩ then -(Real.sin φ : ℂ) else (Real.cos φ : ℂ)) •
              ket (combineRegs (Function.update x ⟨0, hm⟩ false) (fun _ : Fin 0 => false) g) +
            (if x ⟨0, hm⟩ then (Real.cos φ : ℂ) else (Real.sin φ : ℂ)) •
              ket (combineRegs (Function.update x ⟨0, hm⟩ true) (fun _ : Fin 0 => false) g))).ofLp
            (combineRegs y (fun _ : Fin 0 => false) g) = 0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hne_f : combineRegs y (fun _ : Fin 0 => false) g ≠
            combineRegs (Function.update x ⟨0, hm⟩ false) (fun _ : Fin 0 => false) g := fun h => by
          have hyx := (combineRegs_eq_iff.mp h).1
          cases hx0 : x ⟨0, hm⟩
          · apply hx.1; funext i
            by_cases hi : i = ⟨0, hm⟩
            · subst hi; simp [y₀, hx0]
            · have := congrFun hyx i; rw [Function.update_of_ne hi] at this; simp [y₀, hi, this]
          · apply hx.2; funext i
            by_cases hi : i = ⟨0, hm⟩
            · subst hi; simp [y₁, hx0]
            · have := congrFun hyx i; rw [Function.update_of_ne hi] at this; simp [y₁, hi, this]
        have hne_t : combineRegs y (fun _ : Fin 0 => false) g ≠
            combineRegs (Function.update x ⟨0, hm⟩ true) (fun _ : Fin 0 => false) g := fun h => by
          have hyx := (combineRegs_eq_iff.mp h).1
          cases hx0 : x ⟨0, hm⟩
          · apply hx.1; funext i
            by_cases hi : i = ⟨0, hm⟩
            · subst hi; simp [y₀, hx0]
            · have := congrFun hyx i; rw [Function.update_of_ne hi] at this; simp [y₀, hi, this]
          · apply hx.2; funext i
            by_cases hi : i = ⟨0, hm⟩
            · subst hi; simp [y₁, hx0]
            · have := congrFun hyx i; rw [Function.update_of_ne hi] at this; simp [y₁, hi, this]
        rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
        simp [hne_f, hne_t]
      rw [← Finset.sum_subset (Finset.subset_univ {y₀, y₁}) (fun x _ hx => honly x hx),
        Finset.sum_pair hy01]
      have hy0_0 : y₀ ⟨0, hm⟩ = false := Function.update_self _ _ _
      have hy1_0 : y₁ ⟨0, hm⟩ = true := Function.update_self _ _ _
      have hupd_y0 : ∀ b, Function.update y₀ ⟨0, hm⟩ b = Function.update y ⟨0, hm⟩ b :=
        fun b => Function.update_idem ..
      have hupd_y1 : ∀ b, Function.update y₁ ⟨0, hm⟩ b = Function.update y ⟨0, hm⟩ b :=
        fun b => Function.update_idem ..
      simp only [hy0_0, hy1_0, hupd_y0, hupd_y1, Bool.false_eq_true, ↓reduceIte,
        PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
      cases hy0 : y ⟨0, hm⟩
      · have hyeq : Function.update y ⟨0, hm⟩ false = y := by
          funext i; by_cases hi : i = ⟨0, hm⟩ <;> simp [hi, hy0]
        have hyne : combineRegs y (fun _ : Fin 0 => false) g ≠
            combineRegs (Function.update y ⟨0, hm⟩ true) (fun _ : Fin 0 => false) g := fun h => by
          have := congrFun (combineRegs_eq_iff.mp h).1 ⟨0, hm⟩; simp [hy0] at this
        simp [hyeq, hyne]
      · have hyeq : Function.update y ⟨0, hm⟩ true = y := by
          funext i; by_cases hi : i = ⟨0, hm⟩ <;> simp [hi, hy0]
        have hyne : combineRegs y (fun _ : Fin 0 => false) g ≠
            combineRegs (Function.update y ⟨0, hm⟩ false) (fun _ : Fin 0 => false) g := fun h => by
          have := congrFun (combineRegs_eq_iff.mp h).1 ⟨0, hm⟩; simp [hy0] at this
        simp [hyeq, hyne]
    rw [hL, hR]
    -- Compare `(bitsEquivFin m y₀, bitsEquivFin m y₁)` with `bitsEquivFin m y`.
    have hy_mod2 : (bitsEquivFin m y).val % 2 = if y ⟨0, hm⟩ then 1 else 0 := by
      rw [bitsEquivFin_apply_val]; exact bitsToNat_mod_two hm y
    have hy1_eq_y0_add : bitsToNat y₁ = bitsToNat y₀ + 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [bitsToNat_succ y₁, bitsToNat_succ y₀]
      have h0_y1 : y₁ 0 = true := Function.update_self _ _ _
      have h0_y0 : y₀ 0 = false := Function.update_self _ _ _
      have htail : (fun i : Fin k => y₁ i.succ) = (fun i : Fin k => y₀ i.succ) := by
        funext i
        simp [y₁, y₀]
      rw [h0_y1, h0_y0, htail]; simp; omega
    cases hy0 : y ⟨0, hm⟩
    · have hy_eq0 : y₀ = y := by funext i; by_cases hi : i = ⟨0, hm⟩ <;> simp [y₀, hi, hy0]
      have hmod0 : (bitsEquivFin m y).val % 2 = 0 := by rw [hy_mod2, hy0]; rfl
      have hy1_fin : bitsEquivFin m y₁ =
          ⟨(bitsEquivFin m y).val + 1, by
            have := (bitsEquivFin m y).isLt
            have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
            obtain ⟨q, hq⟩ := h2
            omega⟩ := by
        apply Fin.ext
        simp only [bitsEquivFin_apply_val]
        rw [hy1_eq_y0_add, hy_eq0]
      simp only [hmod0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hy_eq0, hy1_fin]
      push_cast; ring
    · have hy_eq1 : y₁ = y := by funext i; by_cases hi : i = ⟨0, hm⟩ <;> simp [y₁, hi, hy0]
      have hmod1 : ¬ ((bitsEquivFin m y).val % 2 = 0) := by rw [hy_mod2, hy0]; decide
      have hy0_fin : bitsEquivFin m y₀ =
          ⟨(bitsEquivFin m y).val - 1, by have := (bitsEquivFin m y).isLt; omega⟩ := by
        apply Fin.ext
        simp only [bitsEquivFin_apply_val]
        rw [hy_eq1] at hy1_eq_y0_add; omega
      simp only [hmod1, ↓reduceDIte, ↓reduceIte, hy_eq1, hy0_fin]
      push_cast; ring
  · -- When `z` is not of the form `combineRegs y _ g`, both sides vanish identically.
    have hL0 : (∑ x : Fin m → Bool,
        ((u (bitsEquivFin m x) : ℂ) •
          ((if x ⟨0, hm⟩ then -(Real.sin φ : ℂ) else (Real.cos φ : ℂ)) •
            ket (combineRegs (Function.update x ⟨0, hm⟩ false) (fun _ : Fin 0 => false) g) +
          (if x ⟨0, hm⟩ then (Real.cos φ : ℂ) else (Real.sin φ : ℂ)) •
            ket (combineRegs (Function.update x ⟨0, hm⟩ true)
              (fun _ : Fin 0 => false) g))).ofLp z) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have h1 : z ≠ combineRegs (Function.update x ⟨0, hm⟩ false) (fun _ : Fin 0 => false) g :=
        fun h => hz_eq ⟨_, h⟩
      have h2 : z ≠ combineRegs (Function.update x ⟨0, hm⟩ true) (fun _ : Fin 0 => false) g :=
        fun h => hz_eq ⟨_, h⟩
      rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
      simp [h1, h2]
    have hR0 : (∑ y : Fin m → Bool,
        (((if hev : (bitsEquivFin m y).val % 2 = 0 then
            u (bitsEquivFin m y) * Real.cos φ -
              u ⟨(bitsEquivFin m y).val + 1, by
                have := (bitsEquivFin m y).isLt
                have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
                obtain ⟨q, hq⟩ := h2
                omega⟩ * Real.sin φ
          else
            u ⟨(bitsEquivFin m y).val - 1, by have := (bitsEquivFin m y).isLt; omega⟩ *
              Real.sin φ + u (bitsEquivFin m y) * Real.cos φ : ℝ) : ℂ) •
          ket (combineRegs y (fun _ : Fin 0 => false) g)).ofLp z) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      have h1 : z ≠ combineRegs y (fun _ : Fin 0 => false) g := fun h => hz_eq ⟨_, h⟩
      rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
      simp [h1]
    rw [hL0, hR0]

/-- **Givens lattice state preparation** (§2.5, Ref. [EW18]): for any `K ≥ 1`, `m ≥ 1` with
`2 * K ≤ 2 ^ m`, and any real unit shift-orthogonal vector `v : Fin (2 * K) → ℝ`, there exists
a circuit `C` on `m + 0 + m` qubits (`0` ancillas, `m` borrowed qubits) of `≤ 20 * K * m`
`SimpleGate`s preparing `∑_{ℓ < 2K} v_ℓ |ℓ⟩`. -/
theorem givens_linprep_exists {K m : ℕ} (hK : 1 ≤ K) (hKm : 2 * K ≤ 2 ^ m)
    {v : Fin (2 * K) → ℝ} (hv : IsQMF K v) :
    ∃ C : Circuit (m + 0 + m),
      (∀ pg ∈ C, SimpleGate pg) ∧
      C.length ≤ 20 * K * m ∧
      PreparesWithAncillaBorrowed m 0 m
        (WithLp.toLp 2 fun x => if h : bitsToNat x < 2 * K then (v ⟨bitsToNat x, h⟩ : ℂ) else 0)
        C := by
  have hm : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0; simp at hKm; omega
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0
      -- Base case `K = 1`: single Givens rotation `rotationGate (-φ)` on wire `0`.
      let a := v ⟨0, by omega⟩
      let b := v ⟨1, by omega⟩
      let φ := polarAngle a b
      have hsum1 : a ^ 2 + b ^ 2 = 1 := by
        have h1 := hv.1
        rw [Fin.sum_univ_two] at h1
        exact h1
      have hr : Real.sqrt (a ^ 2 + b ^ 2) = 1 := by rw [hsum1, Real.sqrt_one]
      have hcos : Real.cos φ = a := by
        have := sqrt_mul_cos_polarAngle a b; rwa [hr, one_mul] at this
      have hsin : Real.sin φ = b := by
        have := sqrt_mul_sin_polarAngle a b; rwa [hr, one_mul] at this
      refine ⟨[place1 0 (by omega) (rotationGate (-φ))], ?_, ?_, ?_⟩
      · intro pg hpg
        simp only [List.mem_singleton] at hpg; subst hpg
        exact simple_place1 _ _ _
      · simp only [List.length_singleton]; omega
      · rw [preparesWithAncillaBorrowed_iff]
        intro g
        rw [Circuit.eval_cons, Circuit.eval_nil, eval_place1_rotationGate_ket (by omega) (-φ)]
        have hbit0 : combineRegs (fun _ : Fin m => false) (fun _ : Fin 0 => false) g
            ⟨0, by omega⟩ = false := combineRegs_sys _ _ g ⟨0, hm⟩
        rw [hbit0, Real.cos_neg, Real.sin_neg, hcos, hsin]
        simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg, neg_neg]
        have hupd_f :
            Function.update (combineRegs (fun _ : Fin m => false) (fun _ : Fin 0 => false) g)
              ⟨0, by omega⟩ false =
              combineRegs (fun _ : Fin m => false) (fun _ : Fin 0 => false) g := by
          funext p
          by_cases hp : p = ⟨0, by omega⟩
          · subst hp; simp [hbit0]
          · simp [Function.update_of_ne hp]
        let e1 : Fin m → Bool := Function.update (fun _ => false) ⟨0, hm⟩ true
        have hupd_t :
            Function.update (combineRegs (fun _ : Fin m => false) (fun _ : Fin 0 => false) g)
              ⟨0, by omega⟩ true = combineRegs e1 (fun _ : Fin 0 => false) g :=
          combineRegs_update_sys _ _ g ⟨0, hm⟩ true
        rw [hupd_f, hupd_t]
        have he0_val : bitsToNat (fun _ : Fin m => false) = 0 := (bitsToNat_eq_zero_iff _).mpr rfl
        have he1_val : bitsToNat e1 = 1 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          rw [bitsToNat_succ]
          have h0 : e1 0 = true := Function.update_self _ _ _
          have htail : (fun i : Fin k => e1 i.succ) = fun _ => false := by
            funext i
            simp [e1]
          rw [h0, htail, (bitsToNat_eq_zero_iff _).mpr rfl]; simp
        have hne01 : (fun _ : Fin m => false) ≠ e1 := fun h => by
          have := congrArg bitsToNat h; rw [he0_val, he1_val] at this; omega
        symm
        rw [← Finset.sum_subset (Finset.subset_univ {(fun _ : Fin m => false), e1})]
        · rw [Finset.sum_pair hne01]
          simp [he0_val, he1_val, a, b]
        · intro y _ hy
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          have hge2 : ¬ (bitsToNat y < 2 * 1) := by
            intro hlt
            have h01 : bitsToNat y = 0 ∨ bitsToNat y = 1 := by omega
            rcases h01 with h0 | h1
            · exact hy.1 ((bitsToNat_eq_zero_iff y).mp h0)
            · apply hy.2
              rw [← natToBits_bitsToNat y, ← natToBits_bitsToNat e1, h1, he1_val]
          simp [hge2]
    · -- Inductive step `K ≥ 1`: apply `givens_reduce_step`, IH, `incBorrCodes`, `rotationGate`.
      have hK1 : 1 ≤ K := by omega
      obtain ⟨φ, v', hv', hrec⟩ := givens_reduce_step hK1 hv
      obtain ⟨C', hC'_simp, hC'_len, hC'_prep⟩ := ih hK1 (by omega) hv'
      let N := m + 0 + m
      let sys := List.range m
      let borr := (List.range m).map (· + m)
      have hnd : (borr ++ sys).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_range.map (fun _ _ h => by omega), List.nodup_range, ?_⟩
        intro x hx y hy hxy
        simp only [sys, borr, List.mem_range, List.mem_map] at hx hy
        obtain ⟨k, _, rfl⟩ := hx; omega
      have hlt : ∀ q ∈ borr ++ sys, q < N := by
        intro q hq
        simp only [sys, borr, List.mem_append, List.mem_range, List.mem_map] at hq
        rcases hq with ⟨k, hk, rfl⟩ | h <;> dsimp [N] <;> omega
      have hlen_bs : borr.length = sys.length := by simp [borr, sys]
      have hcls_inc : IsClassical N (incBorrCodes sys borr) :=
        incBorrCodes_isClassical hlen_bs hnd hlt
      let Cinc : Circuit N := Circuit.ofCodes N (incBorrCodes sys borr)
      let Crot : Circuit N := [place1 0 (by dsimp [N]; omega) (rotationGate (-φ))]
      refine ⟨C' ++ Cinc ++ Crot, ?_, ?_, ?_⟩
      · intro pg hpg
        simp only [List.mem_append] at hpg
        rcases hpg with (h | h) | h
        · exact hC'_simp pg h
        · exact simple_of_isOver_classical (isOver_ofCodes_classical hcls_inc) pg h
        · simp only [Crot, List.mem_singleton] at h; subst h
          exact simple_place1 _ _ _
      · simp only [List.length_append, Crot, List.length_singleton]
        have hinc_len : Cinc.length ≤ 18 * m := by
          dsimp only [Cinc]
          rw [length_ofCodes_of_wf (fun g hg => (hcls_inc g hg).2)]
          simpa [sys] using incBorrCodes_length sys borr hlen_bs
        nlinarith
      · rw [preparesWithAncillaBorrowed_iff]
        intro g
        rw [Circuit.eval_append, Circuit.eval_append]
        rw [preparesWithAncillaBorrowed_iff] at hC'_prep
        rw [hC'_prep g]
        -- Action of `Cinc` shifts `|x⟩|g⟩` to `|x + 1 mod 2^m⟩|g⟩`.
        have hinc_ket : ∀ x : Fin m → Bool,
            Circuit.eval Cinc (ket (combineRegs x (fun _ : Fin 0 => false) g)) =
              ket (combineRegs (natToBits m ((bitsToNat x + 1) % 2 ^ m))
                (fun _ : Fin 0 => false) g) := by
          intro x
          dsimp only [Cinc]
          rw [Circuit.eval_ofCodes_ket hcls_inc]
          congr 1
          set st := combineRegs x (fun _ : Fin 0 => false) g
          obtain ⟨hsys_r, hout_r⟩ := classicalRun_incBorrCodes hlen_bs hnd hlt st
          have hsys0 : regVal sys st = bitsToNat x := by
            refine regVal_eq_of_testBit (by simp [sys, bitsToNat_lt]) fun i hi => ?_
            simp only [sys, List.length_range] at hi
            have hget : sys.getD i 0 = i := by simp [sys, List.getD_eq_getElem?_getD, hi]
            rw [hget, readBit_of_lt _ (by omega)]
            dsimp only [st]
            rw [combineRegs_sys x _ g ⟨i, hi⟩]
            exact (testBit_bitsToNat x ⟨i, hi⟩).symm
          funext p
          by_cases hp : p.val < m
          · have htb := regVal_testBit sys (classicalRun (incBorrCodes sys borr) st) p.val
              (by simp [sys, hp])
            have hget : sys.getD p.val 0 = p.val := by simp [sys, List.getD_eq_getElem?_getD, hp]
            rw [hget, readBit_of_lt _ p.isLt, hsys_r, hsys0, List.length_range] at htb
            rw [← htb, combineRegs_sys _ _ g ⟨p.val, hp⟩, natToBits_apply]
          · have hp_nsys : p.val ∉ sys := by simp [sys, hp]
            have hsame := hout_r p.val hp_nsys
            rw [readBit_of_lt _ p.isLt, readBit_of_lt _ p.isLt] at hsame
            rw [hsame]
            let idx : Fin m := ⟨p.val - (m + 0), by omega⟩
            have hpeq : p = ⟨m + 0 + idx.val, by dsimp [idx]; omega⟩ :=
              Fin.ext (by dsimp [idx]; omega)
            dsimp only [st]
            rw [hpeq, combineRegs_borr, combineRegs_borr]
        -- Rewrite the shifted state as `∑ x, u(bitsEquivFin m x) • ket (combineRegs x _ g)`.
        let u : Fin (2 ^ m) → ℝ := fun k =>
          if h1 : 1 ≤ k.val ∧ k.val ≤ 2 * K then v' ⟨k.val - 1, by omega⟩ else 0
        have hstep_inc : Circuit.eval Cinc
            (∑ x : Fin m → Bool,
              (if h : bitsToNat x < 2 * K then (v' ⟨bitsToNat x, h⟩ : ℂ) else 0) •
                ket (combineRegs x (fun _ : Fin 0 => false) g)) =
            ∑ x : Fin m → Bool,
              (u (bitsEquivFin m x) : ℂ) • ket (combineRegs x (fun _ : Fin 0 => false) g) := by
          rw [map_sum]
          simp_rw [map_smul, hinc_ket]
          -- Reindex via the cyclic `+1 mod 2^m` bijection on `Fin m → Bool`.
          let sh : (Fin m → Bool) ≃ (Fin m → Bool) :=
            { toFun := fun x => natToBits m ((bitsToNat x + 1) % 2 ^ m)
              invFun := fun y => natToBits m ((bitsToNat y + 2 ^ m - 1) % 2 ^ m)
              left_inv := fun x => by
                dsimp only
                have hx := bitsToNat_lt x
                have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                rw [bitsToNat_natToBits, Nat.mod_mod, Nat.add_sub_assoc h2m, Nat.mod_add_mod,
                  show bitsToNat x + 1 + (2 ^ m - 1) = bitsToNat x + 2 ^ m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hx, natToBits_bitsToNat]
              right_inv := fun y => by
                dsimp only
                have hy := bitsToNat_lt y
                have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                rw [bitsToNat_natToBits, Nat.mod_mod, Nat.mod_add_mod,
                  show bitsToNat y + 2 ^ m - 1 + 1 = bitsToNat y + 2 ^ m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hy, natToBits_bitsToNat] }
          change (∑ x : Fin m → Bool,
              (if h : bitsToNat x < 2 * K then (v' ⟨bitsToNat x, h⟩ : ℂ) else 0) •
                ket (combineRegs (sh x) (fun _ : Fin 0 => false) g)) = _
          rw [← Fintype.sum_equiv sh.symm
            (fun y =>
              (if h : bitsToNat (sh.symm y) < 2 * K then (v' ⟨bitsToNat (sh.symm y), h⟩ : ℂ)
               else 0) •
              ket (combineRegs y (fun _ : Fin 0 => false) g))
            (fun x => (if h : bitsToNat x < 2 * K then (v' ⟨bitsToNat x, h⟩ : ℂ) else 0) •
              ket (combineRegs (sh x) (fun _ : Fin 0 => false) g))
            (fun y => by simp [sh.apply_symm_apply y])]
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1
          have hy_lt := bitsToNat_lt y
          have hpre : bitsToNat (sh.symm y) = (bitsToNat y + 2 ^ m - 1) % 2 ^ m := by
            dsimp only [sh, Equiv.coe_fn_symm_mk]
            rw [bitsToNat_natToBits, Nat.mod_mod]
          dsimp only [u]
          simp only [bitsEquivFin_apply_val, hpre]
          by_cases h1 : 1 ≤ bitsToNat y ∧ bitsToNat y ≤ 2 * K
          · have hsub : (bitsToNat y + 2 ^ m - 1) % 2 ^ m = bitsToNat y - 1 := by
              rw [show bitsToNat y + 2 ^ m - 1 = (bitsToNat y - 1) + 2 ^ m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hlt' : bitsToNat y - 1 < 2 * K := by omega
            simp [h1, hsub, hlt']
          · have hnot : ¬ ((bitsToNat y + 2 ^ m - 1) % 2 ^ m < 2 * K) := by
              by_cases hy0 : bitsToNat y = 0
              · rw [hy0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              · rw [show bitsToNat y + 2 ^ m - 1 = (bitsToNat y - 1) + 2 ^ m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            simp [h1, hnot]
        rw [hstep_inc]
        dsimp only [Crot]
        rw [Circuit.eval_cons, Circuit.eval_nil, eval_rotation0_on_real_state hm φ u g]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        simp only [bitsEquivFin_apply_val]
        by_cases hlt_y : bitsToNat y < 2 * (K + 1)
        · simp only [hlt_y, ↓reduceDIte]
          let j : Fin (K + 1) := ⟨bitsToNat y / 2, by omega⟩
          obtain ⟨hrec_e, hrec_o⟩ := hrec j
          by_cases hev : bitsToNat y % 2 = 0
          · simp only [hev, ↓reduceDIte]
            have hy_eq : bitsToNat y = 2 * j.val := by dsimp [j]; omega
            have hfin_y : (⟨bitsToNat y, hlt_y⟩ : Fin (2 * (K + 1))) = ⟨2 * j.val, by omega⟩ :=
              Fin.ext hy_eq
            rw [hfin_y, ← hrec_e]
            congr 1
            have hu1 : u (bitsEquivFin m y) =
                if h1 : 1 ≤ 2 * j.val ∧ 2 * j.val ≤ 2 * K then
                  v' ⟨2 * j.val - 1, by omega⟩ else 0 := by
              dsimp only [u]; simp only [bitsEquivFin_apply_val, hy_eq]
            have hu2 : u ⟨bitsToNat y + 1, by
                have := bitsToNat_lt y
                have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
                obtain ⟨q, hq⟩ := h2
                omega⟩ =
                if h1 : 1 ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 ≤ 2 * K then
                  v' ⟨2 * j.val + 1 - 1, by omega⟩ else 0 := by
              dsimp only [u]; simp only [hy_eq]
            rw [hu1, hu2]
          · simp only [hev, ↓reduceDIte]
            have hy_eq : bitsToNat y = 2 * j.val + 1 := by dsimp [j]; omega
            have hfin_y : (⟨bitsToNat y, hlt_y⟩ : Fin (2 * (K + 1))) = ⟨2 * j.val + 1, by omega⟩ :=
              Fin.ext hy_eq
            rw [hfin_y, ← hrec_o]
            congr 1
            have hu1 : u ⟨bitsToNat y - 1, by have := bitsToNat_lt y; omega⟩ =
                if h1 : 1 ≤ 2 * j.val ∧ 2 * j.val ≤ 2 * K then
                  v' ⟨2 * j.val - 1, by omega⟩ else 0 := by
              dsimp only [u]; simp only [hy_eq, Nat.add_sub_cancel]
            have hu2 : u (bitsEquivFin m y) =
                if h1 : 1 ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 ≤ 2 * K then
                  v' ⟨2 * j.val + 1 - 1, by omega⟩ else 0 := by
              dsimp only [u]; simp only [bitsEquivFin_apply_val, hy_eq]
            rw [hu1, hu2]
        · simp only [hlt_y, ↓reduceDIte]
          -- Both entries of the pair are `≥ 2(K + 1) > 2K`, so `u` vanishes on both!
          have hu_zero : ∀ k : Fin (2 ^ m), 2 * K + 1 ≤ k.val → u k = 0 := fun k hk => by
            dsimp only [u]
            have hnot : ¬ (1 ≤ k.val ∧ k.val ≤ 2 * K) := by omega
            simp only [hnot, ↓reduceDIte]
          by_cases hev : bitsToNat y % 2 = 0
          · simp only [hev, ↓reduceDIte]
            rw [hu_zero (bitsEquivFin m y) (by rw [bitsEquivFin_apply_val]; omega),
              hu_zero _ (by dsimp; omega)]
            simp
          · simp only [hev, ↓reduceDIte]
            rw [hu_zero _ (by dsimp; omega),
              hu_zero (bitsEquivFin m y) (by rw [bitsEquivFin_apply_val]; omega)]
            simp

/-- **Section 4.1 Lemma 5 (Part 1, `linprep`, `arXiv:2309.09350`, §2.5 & L934–935)**:
for any orthogonal wavelet filter `w : WaveletFilter K` (`M = 2K ≤ 2^m`), the state
`linprepState w m = ∑_{ℓ=0}^{M-1} h_ℓ |ℓ⟩` is prepared from `|0^m⟩` using `0` ancilla qubits,
`m` borrowed qubits, and `≤ 20 * K * m = 10 * M * m` elementary (`SimpleGate`) gates. -/
theorem lemma_linprep {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    ∃ C : Circuit (m + 0 + m),
      (∀ pg ∈ C, SimpleGate pg) ∧
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ 20 * K * m ∧
      PreparesWithAncillaBorrowed m 0 m (linprepState w m) C := by
  obtain ⟨C, hsimp, hlen, hprep⟩ := givens_linprep_exists w.pos_index hM w.isQMF
  have hst : linprepState w m =
      WithLp.toLp 2 (fun x : Fin m → Bool =>
        if h : bitsToNat x < 2 * K then (w.coeffs ⟨bitsToNat x, h⟩ : ℂ) else 0) := by
    ext x
    exact linprepState_apply w m x
  rw [hst]
  exact ⟨C, hsimp, isOver_elementary_of_simple hsimp, hlen, hprep⟩

end Papers.arxiv_2309_09350
