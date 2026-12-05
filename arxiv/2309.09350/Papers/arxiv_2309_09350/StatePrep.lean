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

public import Papers.arxiv_2309_09350.Givens
public import Papers.arxiv_2309_09350.Reflect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniformly Controlled Rotations, Zero-Ancilla Reflection, and State Preparation
(`arXiv:2309.09350`, §§2.4–2.5 & Section 4.1 Lemma 5)

This module constructs Möttönen uniformly controlled `R_y` and `R_z` rotations (`ucrY`, `ucrZ`)
over `{1-qubit gates, CNOT}` (`⊆ SimpleGate ⊆ ElementaryGates`) and derives:

1. **Exact zero-ancilla reflection** (`reflectNoAncCircuit`): implements `R_m = 2|0^m⟩⟨0^m| - I_m`
   (`m ≥ 1`) with exact phase `+1`, `0` ancillas, `0` borrowed qubits, and `≤ 3 * 2^m` simple gates.
2. **Exact real state preparation** (`realStatePrepCircuit`): prepares any real unit vector
   `v : Fin (2^m) → ℝ` (`m ≥ 1`) from `|0^m⟩` with `0` ancillas, `0` borrowed qubits, and
   `≤ 3 * 2^m` simple gates.
3. **Section 4.1 Lemma 5 (`prep` and `unprep`)**: for `w : WaveletFilter K` (`M = 2K ≤ 2^m`),
   instantiates `prepCircuit` and `unprepCircuit` (`0` ancillas, `≤ 3 * 2^m` simple gates; for
   `m = ⌈log₂ M⌉`, `≤ 6 M ≤ 6 M^{3/2}` elementary gates, hence also satisfying Lemma 5's
   `O(M^{3/2})` bound with `1` ancilla and `0` borrowed qubits), together with `lemma_statePrep`
   combining `linprep` (`Givens.lemma_linprep`), `prep`, and `unprep`.

## Main definitions

* `ucrY`, `ucrZ`: uniformly controlled `R_y` and `R_z` rotation circuits on `k` controls.
* `diagPhaseCircuit`, `reflectNoAncCircuit`: diagonal phase and exact `0`-ancilla `R_m` circuits.
* `realStatePrepCircuit`, `prepCircuit`, `unprepCircuit`: Möttönen real state-preparation circuits.

## Main results

* `eval_ucrY_ket`, `eval_ucrZ_ket`, `eval_diagPhaseCircuit_ket`: exact basis-state evaluations.
* `reflectNoAncCircuit_implements`: exact `0`-ancilla `0`-borrowed `R_m` implementation.
* `prepCircuit_eval`, `unprepCircuit_eval`: exact `m`-qubit unitary preparation of `prepState`
  and `unprepState`.
* `lemma_prep`, `lemma_unprep`, `lemma_statePrep`: Section 4.1 Lemma 5 (`O(M log₂ M)` for
  `linprep` and `O(M) ⊆ O(M^{3/2})` for `prep` and `unprep`).
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Matrix Finset

/-! ### Uniformly controlled `R_y` and `R_z` rotations -/

private theorem eval_place1_rotationGate_comp {N t : ℕ} (ht : t < N) (θ₁ θ₂ : ℝ)
    (x : Fin N → Bool) :
    PlacedGate.eval (place1 t ht (rotationGate θ₂))
      (PlacedGate.eval (place1 t ht (rotationGate θ₁)) (ket x)) =
      PlacedGate.eval (place1 t ht (rotationGate (θ₁ + θ₂))) (ket x) := by
  rw [eval_place1_rotationGate_ket ht θ₁ x, map_add, map_smul, map_smul,
    eval_place1_rotationGate_ket ht θ₂, eval_place1_rotationGate_ket ht θ₂,
    eval_place1_rotationGate_ket ht (θ₁ + θ₂) x]
  simp only [Function.update_self, Function.update_idem, Bool.false_eq_true, ↓reduceIte,
    smul_add, smul_smul, Real.cos_add, Real.sin_add]
  cases x ⟨t, ht⟩
  · ext y
    simp only [Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  · ext y
    simp only [↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul]
    ring

private theorem eval_cnot_rotY_cnot {N k t : ℕ} (hk : k < N) (ht : t < N) (hkt : k ≠ t)
    (β : ℝ) (x : Fin N → Bool) :
    Circuit.eval (cnot1 N k t ++ [place1 t ht (rotationGate β)] ++ cnot1 N k t) (ket x) =
      PlacedGate.eval (place1 t ht (rotationGate (if x ⟨k, hk⟩ then -β else β))) (ket x) := by
  have hkt_fin : (⟨k, hk⟩ : Fin N) ≠ ⟨t, ht⟩ := fun h => hkt (congrArg Fin.val h)
  rw [Circuit.eval_append, Circuit.eval_append, eval_cnot1_ket hk ht hkt x,
    Circuit.eval_cons, Circuit.eval_nil, eval_place1_rotationGate_ket ht β,
    map_add, map_smul, map_smul, eval_cnot1_ket hk ht hkt, eval_cnot1_ket hk ht hkt,
    eval_place1_rotationGate_ket ht]
  simp only [Function.update_self, Function.update_idem, Function.update_of_ne hkt_fin]
  cases hxk : x ⟨k, hk⟩ <;> cases hxt : x ⟨t, ht⟩
  · simp
  · simp
  · simp only [↓reduceIte, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.false_eq_true,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_neg]
    rw [add_comm]
  · simp only [↓reduceIte, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.false_eq_true,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    rw [add_comm]

/-- Uniformly controlled `R_y` rotation on target wire `t` controlled by wires `0 .. k - 1`. -/
noncomputable def ucrY (N : ℕ) : (k t : ℕ) → (t < N) → ((Fin k → Bool) → ℝ) → Circuit N
  | 0, t, ht, α => [place1 t ht (rotationGate (α Fin.elim0))]
  | k + 1, t, ht, α =>
    let αp : (Fin k → Bool) → ℝ := fun z => (α (Fin.snoc z false) + α (Fin.snoc z true)) / 2
    let αm : (Fin k → Bool) → ℝ := fun z => (α (Fin.snoc z false) - α (Fin.snoc z true)) / 2
    ucrY N k t ht αp ++ cnot1 N k t ++ ucrY N k t ht αm ++ cnot1 N k t

private theorem ucrY_length_eq {N k t : ℕ} (hkt : k ≤ t) (ht : t < N) (α : (Fin k → Bool) → ℝ) :
    (ucrY N k t ht α).length = 3 * 2 ^ k - 2 := by
  induction k with
  | zero => simp [ucrY]
  | succ k ih =>
    simp only [ucrY, List.length_append]
    have h1 := ih (by omega) (fun z => (α (Fin.snoc z false) + α (Fin.snoc z true)) / 2)
    have h2 := ih (by omega) (fun z => (α (Fin.snoc z false) - α (Fin.snoc z true)) / 2)
    have hc : (cnot1 N k t).length = 1 := cnot1_length (by omega) ht (by omega)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem ucrY_length_le {N k t : ℕ} (hkt : k ≤ t) (ht : t < N) (α : (Fin k → Bool) → ℝ) :
    (ucrY N k t ht α).length ≤ 3 * 2 ^ k := by
  rw [ucrY_length_eq hkt ht α]
  omega

theorem ucrY_simple {N k t : ℕ} (hkt : k ≤ t) (ht : t < N) (α : (Fin k → Bool) → ℝ) :
    ∀ pg ∈ ucrY N k t ht α, SimpleGate pg := by
  induction k with
  | zero =>
    intro pg hpg; simp only [ucrY, List.mem_singleton] at hpg; subst hpg
    exact simple_place1 _ _ _
  | succ k ih =>
    intro pg hpg
    simp only [ucrY, List.mem_append] at hpg
    rcases hpg with ((h | h) | h) | h
    · exact ih (by omega) _ pg h
    · exact cnot1_simple (by omega) ht (by omega) pg h
    · exact ih (by omega) _ pg h
    · exact cnot1_simple (by omega) ht (by omega) pg h

private theorem snoc_prefix_eq {N k : ℕ} (hk : k + 1 ≤ N) (x : Fin N → Bool) :
    Fin.snoc (α := fun _ => Bool) (fun i : Fin k => x ⟨i.val, by omega⟩) (x ⟨k, by omega⟩) =
      fun i : Fin (k + 1) => x ⟨i.val, by omega⟩ := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last]
  · intro j; simp [Fin.snoc_castSucc]

theorem eval_ucrY_ket {N k t : ℕ} (hkt : k ≤ t) (ht : t < N) (α : (Fin k → Bool) → ℝ)
    (x : Fin N → Bool) :
    Circuit.eval (ucrY N k t ht α) (ket x) =
      PlacedGate.eval (place1 t ht (rotationGate (α fun i : Fin k => x ⟨i.val, by omega⟩)))
        (ket x) := by
  induction k generalizing x with
  | zero =>
    simp only [ucrY, Circuit.eval_cons, Circuit.eval_nil]
    have h0 : (fun i : Fin 0 => x ⟨i.val, by omega⟩) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [h0]
  | succ k ih =>
    let αp : (Fin k → Bool) → ℝ := fun z => (α (Fin.snoc z false) + α (Fin.snoc z true)) / 2
    let αm : (Fin k → Bool) → ℝ := fun z => (α (Fin.snoc z false) - α (Fin.snoc z true)) / 2
    have hdef : ucrY N (k + 1) t ht α =
        ucrY N k t ht αp ++ cnot1 N k t ++ ucrY N k t ht αm ++ cnot1 N k t := rfl
    rw [hdef, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
      ih (by omega) αp x]
    -- Expand the first rotation on wire `t`; both basis terms share the same prefix `0 .. k`.
    have hprefix : ∀ b : Bool,
        (fun i : Fin k => Function.update x ⟨t, ht⟩ b ⟨i.val, by omega⟩) =
          fun i : Fin k => x ⟨i.val, by omega⟩ := fun b => by
      funext i
      have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨t, ht⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      exact Function.update_of_ne hne b x
    have hk_lt : k < N := by omega
    have hkt_ne : k ≠ t := by omega
    have hkt_fin : (⟨k, hk_lt⟩ : Fin N) ≠ ⟨t, ht⟩ := fun h => hkt_ne (congrArg Fin.val h)
    have hstep_tail : ∀ b : Bool,
        Circuit.eval (cnot1 N k t)
          (Circuit.eval (ucrY N k t ht αm)
            (Circuit.eval (cnot1 N k t) (ket (Function.update x ⟨t, ht⟩ b)))) =
        PlacedGate.eval
          (place1 t ht (rotationGate
            (if x ⟨k, hk_lt⟩ then -(αm fun i : Fin k => x ⟨i.val, by omega⟩)
             else αm fun i : Fin k => x ⟨i.val, by omega⟩)))
          (ket (Function.update x ⟨t, ht⟩ b)) := by
      intro b
      rw [eval_cnot1_ket hk_lt ht hkt_ne, ih (by omega) αm]
      simp only [Function.update_idem, hprefix]
      have hback : Circuit.eval (cnot1 N k t)
          (PlacedGate.eval (place1 t ht (rotationGate (αm fun i : Fin k => x ⟨i.val, by omega⟩)))
            (ket (Function.update x ⟨t, ht⟩ (Function.update x ⟨t, ht⟩ b ⟨t, ht⟩ ^^
              Function.update x ⟨t, ht⟩ b ⟨k, hk_lt⟩)))) =
          Circuit.eval (cnot1 N k t ++
              [place1 t ht (rotationGate (αm fun i : Fin k => x ⟨i.val, by omega⟩))] ++
              cnot1 N k t) (ket (Function.update x ⟨t, ht⟩ b)) := by
        rw [Circuit.eval_append, Circuit.eval_append, eval_cnot1_ket hk_lt ht hkt_ne,
          Circuit.eval_cons, Circuit.eval_nil]
        simp only [Function.update_idem]
      rw [hback, eval_cnot_rotY_cnot hk_lt ht hkt_ne, Function.update_of_ne hkt_fin]
    have h1 := eval_place1_rotationGate_ket ht (αp fun i : Fin k => x ⟨i.val, by omega⟩) x
    rw [h1, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul, hstep_tail false, hstep_tail true,
      ← map_smul, ← map_smul, ← map_add, ← h1, eval_place1_rotationGate_comp]
    refine congrArg (fun θ => PlacedGate.eval (place1 t ht (rotationGate θ)) (ket x)) ?_
    have hsnoc := snoc_prefix_eq (by omega : k + 1 ≤ N) x
    rw [← hsnoc]
    dsimp only [αp, αm]
    cases x ⟨k, hk_lt⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [↓reduceIte]; ring

/-- Uniformly controlled `R_z` rotation on target wire `t` controlled by wires `0 .. k - 1`. -/
noncomputable def ucrZ (N : ℕ) : (k t : ℕ) → (t < N) → ((Fin k → Bool) → ℝ) → Circuit N
  | 0, t, ht, α => [place1 t ht (rotationZGate (α Fin.elim0))]
  | k + 1, t, ht, α =>
    let αp : (Fin k → Bool) → ℝ := fun z => (α (Fin.snoc z false) + α (Fin.snoc z true)) / 2
    let αm : (Fin k → Bool) → ℝ := fun z => (α (Fin.snoc z false) - α (Fin.snoc z true)) / 2
    ucrZ N k t ht αp ++ cnot1 N k t ++ ucrZ N k t ht αm ++ cnot1 N k t

private theorem ucrZ_length_eq {N k t : ℕ} (hkt : k ≤ t) (ht : t < N) (α : (Fin k → Bool) → ℝ) :
    (ucrZ N k t ht α).length = 3 * 2 ^ k - 2 := by
  induction k with
  | zero => simp [ucrZ]
  | succ k ih =>
    simp only [ucrZ, List.length_append]
    have h1 := ih (by omega) (fun z => (α (Fin.snoc z false) + α (Fin.snoc z true)) / 2)
    have h2 := ih (by omega) (fun z => (α (Fin.snoc z false) - α (Fin.snoc z true)) / 2)
    have hc : (cnot1 N k t).length = 1 := cnot1_length (by omega) ht (by omega)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem ucrZ_simple {N k t : ℕ} (hkt : k ≤ t) (ht : t < N) (α : (Fin k → Bool) → ℝ) :
    ∀ pg ∈ ucrZ N k t ht α, SimpleGate pg := by
  induction k with
  | zero =>
    intro pg hpg; simp only [ucrZ, List.mem_singleton] at hpg; subst hpg
    exact simple_place1 _ _ _
  | succ k ih =>
    intro pg hpg
    simp only [ucrZ, List.mem_append] at hpg
    rcases hpg with ((h | h) | h) | h
    · exact ih (by omega) _ pg h
    · exact cnot1_simple (by omega) ht (by omega) pg h
    · exact ih (by omega) _ pg h
    · exact cnot1_simple (by omega) ht (by omega) pg h

theorem eval_ucrZ_ket {N k t : ℕ} (hkt : k ≤ t) (ht : t < N) (α : (Fin k → Bool) → ℝ)
    (x : Fin N → Bool) :
    Circuit.eval (ucrZ N k t ht α) (ket x) =
      (if x ⟨t, ht⟩ then
          Complex.exp (Complex.I * ((α (fun i : Fin k => x ⟨i.val, by omega⟩) : ℂ) / 2))
       else
          Complex.exp (-(Complex.I * ((α (fun i : Fin k => x ⟨i.val, by omega⟩) : ℂ) / 2)))) •
        ket x := by
  induction k generalizing x with
  | zero =>
    simp only [ucrZ, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_place1_rotationZGate_ket ht]
    have h0 : (fun i : Fin 0 => x ⟨i.val, by omega⟩) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [h0]
  | succ k ih =>
    let αp : (Fin k → Bool) → ℝ := fun z => (α (Fin.snoc z false) + α (Fin.snoc z true)) / 2
    let αm : (Fin k → Bool) → ℝ := fun z => (α (Fin.snoc z false) - α (Fin.snoc z true)) / 2
    have hdef : ucrZ N (k + 1) t ht α =
        ucrZ N k t ht αp ++ cnot1 N k t ++ ucrZ N k t ht αm ++ cnot1 N k t := rfl
    have hk_lt : k < N := by omega
    have hkt_ne : k ≠ t := by omega
    have hkt_fin : (⟨k, hk_lt⟩ : Fin N) ≠ ⟨t, ht⟩ := fun h => hkt_ne (congrArg Fin.val h)
    rw [hdef, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
      ih (by omega) αp x, map_smul, eval_cnot1_ket hk_lt ht hkt_ne x,
      map_smul, ih (by omega) αm, map_smul, map_smul, eval_cnot1_ket hk_lt ht hkt_ne]
    simp only [Function.update_self, Function.update_of_ne hkt_fin, Function.update_idem,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have hupd : Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩) = x := by
      funext j; by_cases hj : j = ⟨t, ht⟩ <;> simp [hj]
    have hprefix : (fun i : Fin k => Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ x ⟨k, hk_lt⟩)
        ⟨i.val, by omega⟩) = fun i : Fin k => x ⟨i.val, by omega⟩ := by
      funext i
      have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨t, ht⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      exact Function.update_of_ne hne _ x
    rw [hupd, hprefix, smul_smul, ← snoc_prefix_eq (by omega : k + 1 ≤ N) x]
    congr 1
    dsimp only [αp, αm]
    cases x ⟨k, hk_lt⟩ <;> cases x ⟨t, ht⟩ <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ← Complex.exp_add] <;>
      congr 1 <;> push_cast <;> ring

/-! ### Exact zero-ancilla diagonal phase circuit and `R_m = 2|0^m⟩⟨0^m| - I_m` -/

/-- Exact diagonal unitary `|z⟩ ↦ e^{i φ(z)} |z⟩` on the first `m ≥ 1` qubits of an `N`-qubit
register, using `0` ancillas, `0` borrowed qubits, and `≤ 3 * 2^m` `SimpleGate`s. -/
noncomputable def diagPhaseCircuit (N : ℕ) :
    (m : ℕ) → (1 ≤ m) → (m ≤ N) → ((Fin m → Bool) → ℝ) → Circuit N
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, hmN, φ =>
    [place1 0 (by omega) (diagGate (φ fun _ => false) (φ fun _ => true))]
  | k + 2, _, hmN, φ =>
    let δ : (Fin (k + 1) → Bool) → ℝ := fun z => φ (Fin.snoc z true) - φ (Fin.snoc z false)
    let μ : (Fin (k + 1) → Bool) → ℝ := fun z => (φ (Fin.snoc z false) + φ (Fin.snoc z true)) / 2
    ucrZ N (k + 1) (k + 1) (by omega) δ ++ diagPhaseCircuit N (k + 1) (by omega) (by omega) μ

theorem diagPhaseCircuit_length_le {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (φ : (Fin m → Bool) → ℝ) :
    (diagPhaseCircuit N m hm hmN φ).length ≤ 3 * 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [diagPhaseCircuit]
    | succ k =>
      simp only [diagPhaseCircuit, List.length_append]
      have h1 := ucrZ_length_eq (N := N) (k := k + 1) (t := k + 1) le_rfl (by omega)
        (fun z => φ (Fin.snoc z true) - φ (Fin.snoc z false))
      have h2 := ih (by omega) (by omega)
        (fun z => (φ (Fin.snoc z false) + φ (Fin.snoc z true)) / 2)
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
      omega

theorem diagPhaseCircuit_simple {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (φ : (Fin m → Bool) → ℝ) :
    ∀ pg ∈ diagPhaseCircuit N m hm hmN φ, SimpleGate pg := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro pg hpg; simp only [diagPhaseCircuit, List.mem_singleton] at hpg; subst hpg
      exact simple_place1 _ _ _
    | succ k =>
      intro pg hpg
      simp only [diagPhaseCircuit, List.mem_append] at hpg
      rcases hpg with h | h
      · exact ucrZ_simple le_rfl (by omega) _ pg h
      · exact ih (by omega) (by omega) _ pg h

theorem eval_diagPhaseCircuit_ket {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (φ : (Fin m → Bool) → ℝ) (x : Fin N → Bool) :
    Circuit.eval (diagPhaseCircuit N m hm hmN φ) (ket x) =
      Complex.exp (Complex.I * (φ (fun i : Fin m => x ⟨i.val, by omega⟩) : ℂ)) • ket x := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [diagPhaseCircuit, Circuit.eval_cons, Circuit.eval_nil]
      rw [eval_place1_diagGate_ket (by omega)]
      cases hx0 : x ⟨0, by omega⟩
      · have hfun : (fun i : Fin 1 => x ⟨i.val, by omega⟩) = fun _ => false := by
          funext i; rw [Fin.eq_zero i]; exact hx0
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfun]
      · have hfun : (fun i : Fin 1 => x ⟨i.val, by omega⟩) = fun _ => true := by
          funext i; rw [Fin.eq_zero i]; exact hx0
        simp only [↓reduceIte]
        rw [hfun]
    | succ k =>
      let δ : (Fin (k + 1) → Bool) → ℝ := fun z => φ (Fin.snoc z true) - φ (Fin.snoc z false)
      let μ : (Fin (k + 1) → Bool) → ℝ := fun z => (φ (Fin.snoc z false) + φ (Fin.snoc z true)) / 2
      have hdef : diagPhaseCircuit N (k + 2) hm hmN φ =
          ucrZ N (k + 1) (k + 1) (by omega) δ ++
            diagPhaseCircuit N (k + 1) (by omega) (by omega) μ := rfl
      rw [hdef, Circuit.eval_append, eval_ucrZ_ket le_rfl (by omega) δ x,
        map_smul, ih (by omega) (by omega) μ, smul_smul,
        ← snoc_prefix_eq (by omega : k + 2 ≤ N) x]
      congr 1
      dsimp only [δ, μ]
      cases x ⟨k + 1, by omega⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add] <;>
        congr 1 <;> push_cast <;> ring

/-- Exact zero-ancilla, zero-borrowed-qubit implementation of `R_m = 2|0^m⟩⟨0^m| - I_m` (`m ≥ 1`)
with exact phase `+1` and `≤ 3 * 2^m` `SimpleGate`s. -/
noncomputable def reflectNoAncCircuit (m : ℕ) (hm : 1 ≤ m) : Circuit m :=
  diagPhaseCircuit m m hm le_rfl fun z => if (∀ i : Fin m, z i = false) then 0 else Real.pi

theorem reflectNoAncCircuit_length_le (m : ℕ) (hm : 1 ≤ m) :
    (reflectNoAncCircuit m hm).length ≤ 3 * 2 ^ m :=
  diagPhaseCircuit_length_le hm le_rfl _

theorem reflectNoAncCircuit_simple (m : ℕ) (hm : 1 ≤ m) :
    ∀ pg ∈ reflectNoAncCircuit m hm, SimpleGate pg :=
  diagPhaseCircuit_simple hm le_rfl _

theorem eval_reflectNoAncCircuit_ket {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool) :
    Circuit.eval (reflectNoAncCircuit m hm) (ket x) =
      (if bitsToNat x = 0 then (1 : ℂ) else -1) • ket x := by
  rw [reflectNoAncCircuit, eval_diagPhaseCircuit_ket hm le_rfl]
  have hid : (fun i : Fin m => x ⟨i.val, i.isLt⟩) = x := rfl
  rw [hid]
  have hiff : (∀ i : Fin m, x i = false) ↔ bitsToNat x = 0 := by
    rw [bitsToNat_eq_zero_iff, funext_iff]
  rw [if_congr hiff rfl rfl]
  by_cases h0 : bitsToNat x = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]

theorem reflectNoAncCircuit_implements (m : ℕ) (hm : 1 ≤ m) :
    ImplementsWithAncillaBorrowed m 0 0
      (gateOfUnitary (zeroReflectionMatrix m) (zeroReflectionMatrix_mem_unitaryGroup m))
      (reflectNoAncCircuit m hm) := by
  rw [implementsWithAncillaBorrowed_iff]
  intro x g
  have hcomb : ∀ z : Fin m → Bool, combineRegs z (fun _ : Fin 0 => false) g = z := fun z => by
    funext i; exact combineRegs_sys z _ g i
  rw [hcomb x, eval_reflectNoAncCircuit_ket hm x]
  symm
  rw [Finset.sum_eq_single x]
  · rw [gateOfUnitary_coe, ofFinMatrix_apply, zeroReflectionMatrix_apply, bitsEquivFin_apply_val,
      hcomb x]
    simp
  · intro y _ hy
    rw [gateOfUnitary_coe, ofFinMatrix_apply, zeroReflectionMatrix_apply]
    have hne : bitsEquivFin m y ≠ bitsEquivFin m x := fun h => hy ((bitsEquivFin m).injective h)
    simp [hne]
  · simp

/-! ### Möttönen real unit-vector state preparation (`prep` and `unprep`) -/

private theorem add_two_pow_lt {k a : ℕ} (ha : a < 2 ^ (k + 1)) :
    a + 2 ^ (k + 1) < 2 ^ (k + 2) := by
  have hp : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ', two_mul]
  omega

/-- Exact Möttönen circuit preparing any real unit vector `v : Fin (2^m) → ℝ` on the first `m ≥ 1`
qubits of an `N`-qubit register (`m ≤ N`), leaving wires `m .. N - 1` untouched, using `≤ 3 * 2^m`
`SimpleGate`s (`{rotationGate, CNOT}`). -/
noncomputable def realStatePrepCircuit (N : ℕ) :
    (m : ℕ) → (1 ≤ m) → (m ≤ N) → (Fin (2 ^ m) → ℝ) → Circuit N
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, hmN, v =>
    [place1 0 (by omega) (rotationGate (-polarAngle (v ⟨0, by norm_num⟩) (v ⟨1, by norm_num⟩)))]
  | k + 2, _, hmN, v =>
    let v₀ : Fin (2 ^ (k + 1)) → ℝ := fun j =>
      v ⟨j.val, lt_trans j.isLt (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩
    let v₁ : Fin (2 ^ (k + 1)) → ℝ := fun j =>
      v ⟨j.val + 2 ^ (k + 1), add_two_pow_lt j.isLt⟩
    let r : Fin (2 ^ (k + 1)) → ℝ := fun j => Real.sqrt (v₀ j ^ 2 + v₁ j ^ 2)
    let α : (Fin (k + 1) → Bool) → ℝ := fun z =>
      -polarAngle (v₀ (bitsEquivFin (k + 1) z)) (v₁ (bitsEquivFin (k + 1) z))
    realStatePrepCircuit N (k + 1) (by omega) (by omega) r ++ ucrY N (k + 1) (k + 1) (by omega) α

theorem realStatePrepCircuit_length_le {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (v : Fin (2 ^ m) → ℝ) :
    (realStatePrepCircuit N m hm hmN v).length ≤ 3 * 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [realStatePrepCircuit]
    | succ k =>
      simp only [realStatePrepCircuit, List.length_append]
      have h1 := ih (by omega) (by omega)
        (fun j : Fin (2 ^ (k + 1)) =>
          Real.sqrt (v ⟨j.val,
            lt_trans j.isLt (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩ ^ 2 +
            v ⟨j.val + 2 ^ (k + 1), add_two_pow_lt j.isLt⟩ ^ 2))
      have h2 := ucrY_length_eq (N := N) (k := k + 1) (t := k + 1) le_rfl (by omega)
        (fun z => -polarAngle
          (v ⟨(bitsEquivFin (k + 1) z).val,
            lt_trans (bitsEquivFin (k + 1) z).isLt (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩)
          (v ⟨(bitsEquivFin (k + 1) z).val + 2 ^ (k + 1),
            add_two_pow_lt (bitsEquivFin (k + 1) z).isLt⟩))
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
      omega

theorem realStatePrepCircuit_simple {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (v : Fin (2 ^ m) → ℝ) :
    ∀ pg ∈ realStatePrepCircuit N m hm hmN v, SimpleGate pg := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro pg hpg; simp only [realStatePrepCircuit, List.mem_singleton] at hpg; subst hpg
      exact simple_place1 _ _ _
    | succ k =>
      intro pg hpg
      simp only [realStatePrepCircuit, List.mem_append] at hpg
      rcases hpg with h | h
      · exact ih (by omega) (by omega) _ pg h
      · exact ucrY_simple le_rfl (by omega) _ pg h

private theorem sum_fin_two_pow_succ {k : ℕ} (f : Fin (2 ^ (k + 1)) → ℝ) :
    ∑ j : Fin (2 ^ (k + 1)), f j =
      ∑ j : Fin (2 ^ k),
        (f ⟨j.val, lt_trans j.isLt (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩ +
         f ⟨j.val + 2 ^ k, by have := j.isLt; rw [pow_succ', two_mul]; omega⟩) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
  let e : Fin (2 ^ k) × Bool ≃ Fin (2 ^ (k + 1)) :=
    { toFun := fun p => ⟨p.1.val + if p.2 then 2 ^ k else 0, by
        have := p.1.isLt; cases p.2 <;> simp <;> omega⟩
      invFun := fun j =>
        if h : j.val < 2 ^ k then (⟨j.val, h⟩, false)
        else (⟨j.val - 2 ^ k, by have := j.isLt; omega⟩, true)
      left_inv := fun ⟨j, b⟩ => by
        cases b
        · simp [j.isLt]
        · have hnot : ¬ (j.val + 2 ^ k < 2 ^ k) := by omega
          simp [hnot]
      right_inv := fun j => by
        by_cases h : j.val < 2 ^ k
        · simp [h]
        · apply Fin.ext; simp [h]; omega }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- Exact evaluation of `realStatePrepCircuit` on any basis state `t` whose first `m` qubits are
all `false`, preparing `∑_y v(y) |y⟩` on the first `m` qubits while leaving wires `m .. N - 1`
equal to `t`. -/
theorem eval_realStatePrepCircuit_ket {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (v : Fin (2 ^ m) → ℝ) (hnorm : ∑ j : Fin (2 ^ m), v j ^ 2 = 1)
    (t : Fin N → Bool) (ht0 : ∀ i (hi : i < m), t ⟨i, by omega⟩ = false) :
    Circuit.eval (realStatePrepCircuit N m hm hmN v) (ket t) =
      ∑ y : Fin m → Bool, (v (bitsEquivFin m y) : ℂ) •
        ket (fun p : Fin N => if hp : p.val < m then y ⟨p.val, hp⟩ else t p) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [realStatePrepCircuit, Circuit.eval_cons, Circuit.eval_nil]
      rw [eval_place1_rotationGate_ket (by omega), ht0 0 (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg, neg_neg]
      have hsq : v ⟨0, by norm_num⟩ ^ 2 + v ⟨1, by norm_num⟩ ^ 2 = 1 := by
        simpa [Fin.sum_univ_two] using hnorm
      have hr : Real.sqrt (v ⟨0, by norm_num⟩ ^ 2 + v ⟨1, by norm_num⟩ ^ 2) = 1 := by
        rw [hsq, Real.sqrt_one]
      have hc : Real.cos (polarAngle (v ⟨0, by norm_num⟩) (v ⟨1, by norm_num⟩)) =
          v ⟨0, by norm_num⟩ := by
        have := sqrt_mul_cos_polarAngle (v ⟨0, by norm_num⟩) (v ⟨1, by norm_num⟩)
        rwa [hr, one_mul] at this
      have hs : Real.sin (polarAngle (v ⟨0, by norm_num⟩) (v ⟨1, by norm_num⟩)) =
          v ⟨1, by norm_num⟩ := by
        have := sqrt_mul_sin_polarAngle (v ⟨0, by norm_num⟩) (v ⟨1, by norm_num⟩)
        rwa [hr, one_mul] at this
      rw [hc, hs]
      let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      symm
      rw [← Fintype.sum_equiv e1.symm
        (fun b : Bool => (v (bitsEquivFin 1 (fun _ => b)) : ℂ) •
          ket (fun p : Fin N => if hp : p.val < 1 then b else t p))
        (fun y : Fin 1 → Bool => (v (bitsEquivFin 1 y) : ℂ) •
          ket (fun p : Fin N => if hp : p.val < 1 then y ⟨p.val, hp⟩ else t p))
        (fun _ => rfl), Fintype.sum_bool, add_comm]
      have h0_fin : bitsEquivFin 1 (fun _ => false) = ⟨0, by norm_num⟩ := by
        apply Fin.ext; rw [bitsEquivFin_apply_val, bitsToNat_eq_zero_iff]
      have h1_fin : bitsEquivFin 1 (fun _ => true) = ⟨1, by norm_num⟩ := by
        apply Fin.ext
        rw [bitsEquivFin_apply_val, bitsToNat_succ_last (n := 0)]
        have h0 : bitsToNat (fun _ : Fin 0 => true) = 0 := by
          rw [bitsToNat_eq_zero_iff]; exact funext fun i => Fin.elim0 i
        simp [h0]
      have h0N : 0 < N := by omega
      have hpatch : ∀ b : Bool,
          (fun p : Fin N => if hp : p.val < 1 then b else t p) =
            Function.update t ⟨0, h0N⟩ b := fun b => by
        funext p
        by_cases hp : p.val < 1
        · have hp0 : p = ⟨0, h0N⟩ := Fin.ext (by dsimp; omega)
          rw [hp0]; simp
        · have hp0 : p ≠ ⟨0, h0N⟩ := fun h => hp (by rw [h]; simp)
          simp [hp, Function.update_of_ne hp0]
      rw [h0_fin, h1_fin, hpatch false, hpatch true]
    | succ k =>
      let v₀ : Fin (2 ^ (k + 1)) → ℝ := fun j =>
        v ⟨j.val, lt_trans j.isLt (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩
      let v₁ : Fin (2 ^ (k + 1)) → ℝ := fun j =>
        v ⟨j.val + 2 ^ (k + 1), add_two_pow_lt j.isLt⟩
      let r : Fin (2 ^ (k + 1)) → ℝ := fun j => Real.sqrt (v₀ j ^ 2 + v₁ j ^ 2)
      let α : (Fin (k + 1) → Bool) → ℝ := fun z =>
        -polarAngle (v₀ (bitsEquivFin (k + 1) z)) (v₁ (bitsEquivFin (k + 1) z))
      have hr_norm : ∑ j : Fin (2 ^ (k + 1)), r j ^ 2 = 1 := by
        have hsq : ∀ j : Fin (2 ^ (k + 1)), r j ^ 2 = v₀ j ^ 2 + v₁ j ^ 2 := fun j =>
          Real.sq_sqrt (by positivity)
        simp_rw [hsq]
        dsimp only [v₀, v₁]
        rw [← sum_fin_two_pow_succ (fun j => v j ^ 2)]
        exact hnorm
      have hdef : realStatePrepCircuit N (k + 2) hm hmN v =
          realStatePrepCircuit N (k + 1) (by omega) (by omega) r ++
            ucrY N (k + 1) (k + 1) (by omega) α := rfl
      rw [hdef, Circuit.eval_append,
        ih (by omega) (by omega) r hr_norm (fun i hi => ht0 i (by omega)), map_sum]
      have hterm : ∀ z : Fin (k + 1) → Bool,
          Circuit.eval (ucrY N (k + 1) (k + 1) (by omega) α)
            ((r (bitsEquivFin (k + 1) z) : ℂ) •
              ket (fun p : Fin N => if hp : p.val < k + 1 then z ⟨p.val, hp⟩ else t p)) =
          (v₀ (bitsEquivFin (k + 1) z) : ℂ) •
              ket (fun p : Fin N => if hp : p.val < k + 2 then
                (Fin.snoc (α := fun _ => Bool) z false) ⟨p.val, hp⟩ else t p) +
          (v₁ (bitsEquivFin (k + 1) z) : ℂ) •
              ket (fun p : Fin N => if hp : p.val < k + 2 then
                (Fin.snoc (α := fun _ => Bool) z true) ⟨p.val, hp⟩ else t p) := by
        intro z
        set s : Fin N → Bool := fun p => if hp : p.val < k + 1 then z ⟨p.val, hp⟩ else t p
        have hk1N : k + 1 < N := by omega
        rw [map_smul, eval_ucrY_ket le_rfl hk1N α s, eval_place1_rotationGate_ket hk1N]
        have hpref : (fun i : Fin (k + 1) => s ⟨i.val, by omega⟩) = z := by
          funext i; simp only [s, i.isLt, ↓reduceDIte]
        have hsk : s ⟨k + 1, hk1N⟩ = false := by
          have hnot : ¬ (k + 1 < k + 1) := by omega
          simp only [s, hnot, ↓reduceDIte]
          exact ht0 (k + 1) (by omega)
        rw [hpref, hsk]
        simp only [Bool.false_eq_true, ↓reduceIte, α, Real.cos_neg, Real.sin_neg,
          Complex.ofReal_neg, neg_neg, smul_add, smul_smul]
        have hc : (r (bitsEquivFin (k + 1) z) : ℂ) *
            (Real.cos (polarAngle (v₀ (bitsEquivFin (k + 1) z))
              (v₁ (bitsEquivFin (k + 1) z))) : ℂ) = (v₀ (bitsEquivFin (k + 1) z) : ℂ) := by
          exact_mod_cast sqrt_mul_cos_polarAngle
            (v₀ (bitsEquivFin (k + 1) z)) (v₁ (bitsEquivFin (k + 1) z))
        have hs : (r (bitsEquivFin (k + 1) z) : ℂ) *
            (Real.sin (polarAngle (v₀ (bitsEquivFin (k + 1) z))
              (v₁ (bitsEquivFin (k + 1) z))) : ℂ) = (v₁ (bitsEquivFin (k + 1) z) : ℂ) := by
          exact_mod_cast sqrt_mul_sin_polarAngle
            (v₀ (bitsEquivFin (k + 1) z)) (v₁ (bitsEquivFin (k + 1) z))
        have hupd_snoc : ∀ b : Bool,
            Function.update s ⟨k + 1, hk1N⟩ b =
              fun p : Fin N => if hp : p.val < k + 2 then
                (Fin.snoc (α := fun _ => Bool) z b) ⟨p.val, hp⟩ else t p := fun b => by
          funext p
          by_cases hpk : p.val = k + 1
          · have hp_eq : p = ⟨k + 1, hk1N⟩ := Fin.ext hpk
            rw [hp_eq]
            have hlt2 : k + 1 < k + 2 := by omega
            have hlast : (⟨k + 1, hlt2⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
            simp only [Function.update_self, hlt2, ↓reduceDIte, hlast, Fin.snoc_last]
          · have hp_ne : p ≠ ⟨k + 1, hk1N⟩ := fun h => hpk (congrArg Fin.val h)
            rw [Function.update_of_ne hp_ne]
            by_cases hp1 : p.val < k + 1
            · have hp2 : p.val < k + 2 := by omega
              have hcast : (⟨p.val, hp2⟩ : Fin (k + 2)) = (⟨p.val, hp1⟩ : Fin (k + 1)).castSucc :=
                rfl
              simp only [s, hp1, hp2, ↓reduceDIte, hcast, Fin.snoc_castSucc]
            · have hp2 : ¬ (p.val < k + 2) := by omega
              simp only [s, hp1, hp2, ↓reduceDIte]
        rw [hc, hs, hupd_snoc false, hupd_snoc true]
      simp_rw [hterm]
      -- Reindex the RHS sum over `(Fin (k + 1) → Bool) × Bool ≃ (Fin (k + 2) → Bool)`.
      let eqv : (Fin (k + 1) → Bool) × Bool ≃ (Fin (k + 2) → Bool) :=
        { toFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
          invFun := fun y => (fun i : Fin (k + 1) => y i.castSucc, y (Fin.last (k + 1)))
          left_inv := fun ⟨z, b⟩ => by
            ext i
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun y => by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      symm
      rw [← Fintype.sum_equiv eqv
        (fun p => (v (bitsEquivFin (k + 2) (eqv p)) : ℂ) •
          ket (fun q : Fin N => if hq : q.val < k + 2 then (eqv p) ⟨q.val, hq⟩ else t q))
        (fun y => (v (bitsEquivFin (k + 2) y) : ℂ) •
          ket (fun q : Fin N => if hq : q.val < k + 2 then y ⟨q.val, hq⟩ else t q))
        (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_bool, add_comm]
      have h0_eq : bitsEquivFin (k + 2) (Fin.snoc (α := fun _ => Bool) z false) =
          ⟨(bitsEquivFin (k + 1) z).val,
            lt_trans (bitsEquivFin (k + 1) z).isLt
              (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩ := by
        apply Fin.ext
        rw [bitsEquivFin_apply_val, bitsEquivFin_apply_val, bitsToNat_succ_last]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      have h1_eq : bitsEquivFin (k + 2) (Fin.snoc (α := fun _ => Bool) z true) =
          ⟨(bitsEquivFin (k + 1) z).val + 2 ^ (k + 1),
            add_two_pow_lt (bitsEquivFin (k + 1) z).isLt⟩ := by
        apply Fin.ext
        dsimp only
        rw [bitsEquivFin_apply_val, bitsEquivFin_apply_val, bitsToNat_succ_last]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      dsimp only [eqv, Equiv.coe_fn_mk, v₀, v₁]
      rw [h0_eq, h1_eq]

/-! ### `prep` and `unprep` circuits and Section 4.1 Lemma 5 -/

/-- Real amplitude vector for `prepState w m`. -/
noncomputable def prepVec {K : ℕ} (w : WaveletFilter K) (m : ℕ) : Fin (2 ^ m) → ℝ :=
  fun j => if h : j.val < 2 * K then Real.sqrt (|w.coeffs ⟨j.val, h⟩| / w.l1Norm) else 0

private theorem finset_sum_ofLp {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Qubits N) (z : Fin N → Bool) :
    (∑ i ∈ s, f i).ofLp z = ∑ i ∈ s, (f i).ofLp z := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Real amplitude vector for `unprepState w m`. -/
noncomputable def unprepVec {K : ℕ} (w : WaveletFilter K) (m : ℕ) : Fin (2 ^ m) → ℝ :=
  fun j =>
    if h : j.val < 2 * K then
      (if 0 ≤ w.coeffs ⟨j.val, h⟩ then 1 else -1) *
        Real.sqrt (|w.coeffs ⟨j.val, h⟩| / w.l1Norm)
    else 0

private theorem sum_sq_prepVec {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    ∑ j : Fin (2 ^ m), prepVec w m j ^ 2 = 1 := by
  have h1 := norm_prepState w hM
  have hsq : ‖prepState w m‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  rw [← hsq, ← Fintype.sum_equiv (bitsEquivFin m).symm
    (fun j : Fin (2 ^ m) => prepVec w m j ^ 2)
    (fun x : Fin m → Bool => ‖(prepState w m).ofLp x‖ ^ 2)]
  intro j
  rw [prepState_apply]
  have hval : bitsToNat ((bitsEquivFin m).symm j) = j.val := by
    have := congrArg Fin.val ((bitsEquivFin m).apply_symm_apply j)
    rwa [bitsEquivFin_apply_val] at this
  dsimp only [prepVec]
  simp only [hval]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · simp

private theorem sum_sq_unprepVec {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    ∑ j : Fin (2 ^ m), unprepVec w m j ^ 2 = 1 := by
  have h1 := norm_unprepState w hM
  have hsq : ‖unprepState w m‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  rw [← hsq, ← Fintype.sum_equiv (bitsEquivFin m).symm
    (fun j : Fin (2 ^ m) => unprepVec w m j ^ 2)
    (fun x : Fin m → Bool => ‖(unprepState w m).ofLp x‖ ^ 2)]
  intro j
  rw [unprepState_apply]
  have hval : bitsToNat ((bitsEquivFin m).symm j) = j.val := by
    have := congrArg Fin.val ((bitsEquivFin m).apply_symm_apply j)
    rwa [bitsEquivFin_apply_val] at this
  dsimp only [unprepVec]
  simp only [hval]
  split_ifs with h hnonneg
  · rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · rw [neg_one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  · simp

private theorem one_le_m_of_filter {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    1 ≤ m := by
  have hK := w.pos_index
  by_contra h
  have hm0 : m = 0 := by omega
  subst hm0; simp at hM; omega

/-- Exact `m`-qubit unitary circuit (`0` ancillas, `0` borrowed) preparing `prepState w m`
in `≤ 3 * 2^m` `SimpleGate`s. -/
noncomputable def prepCircuit {K : ℕ} (w : WaveletFilter K) (m : ℕ) (hM : 2 * K ≤ 2 ^ m) :
    Circuit m :=
  realStatePrepCircuit m m (one_le_m_of_filter w hM) le_rfl (prepVec w m)

/-- Exact `m`-qubit unitary circuit (`0` ancillas, `0` borrowed) preparing `unprepState w m`
in `≤ 3 * 2^m` `SimpleGate`s. -/
noncomputable def unprepCircuit {K : ℕ} (w : WaveletFilter K) (m : ℕ) (hM : 2 * K ≤ 2 ^ m) :
    Circuit m :=
  realStatePrepCircuit m m (one_le_m_of_filter w hM) le_rfl (unprepVec w m)

theorem prepCircuit_length_le {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    (prepCircuit w m hM).length ≤ 3 * 2 ^ m :=
  realStatePrepCircuit_length_le (one_le_m_of_filter w hM) le_rfl (prepVec w m)

theorem unprepCircuit_length_le {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    (unprepCircuit w m hM).length ≤ 3 * 2 ^ m :=
  realStatePrepCircuit_length_le (one_le_m_of_filter w hM) le_rfl (unprepVec w m)

theorem prepCircuit_simple {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    ∀ pg ∈ prepCircuit w m hM, SimpleGate pg :=
  realStatePrepCircuit_simple (one_le_m_of_filter w hM) le_rfl (prepVec w m)

theorem unprepCircuit_simple {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    ∀ pg ∈ unprepCircuit w m hM, SimpleGate pg :=
  realStatePrepCircuit_simple (one_le_m_of_filter w hM) le_rfl (unprepVec w m)

theorem prepCircuit_eval {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    Circuit.eval (prepCircuit w m hM) (ket fun _ => false) = prepState w m := by
  rw [prepCircuit, eval_realStatePrepCircuit_ket _ _ _ (sum_sq_prepVec w hM) _ (fun _ _ => rfl)]
  ext x
  rw [prepState_apply]
  have hsum : (∑ y : Fin m → Bool, (prepVec w m (bitsEquivFin m y) : ℂ) •
      ket (fun p : Fin m => if hp : p.val < m then y ⟨p.val, hp⟩ else false)).ofLp x =
      ∑ y : Fin m → Bool, ((prepVec w m (bitsEquivFin m y) : ℂ) • ket y).ofLp x := by
    have hfun : ∀ y : Fin m → Bool,
        (fun p : Fin m => if hp : p.val < m then y ⟨p.val, hp⟩ else false) = y := fun y => by
      funext p; simp [p.isLt]
    simp_rw [hfun]
    exact finset_sum_ofLp Finset.univ _ x
  rw [hsum, Finset.sum_eq_single x]
  · rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
    simp only [↓reduceIte, mul_one, prepVec, bitsEquivFin_apply_val]
    split_ifs <;> simp
  · intro y _ hy
    rw [PiLp.smul_apply, smul_eq_mul, ket_apply]; simp [Ne.symm hy]
  · simp

theorem unprepCircuit_eval {K : ℕ} (w : WaveletFilter K) {m : ℕ} (hM : 2 * K ≤ 2 ^ m) :
    Circuit.eval (unprepCircuit w m hM) (ket fun _ => false) = unprepState w m := by
  rw [unprepCircuit, eval_realStatePrepCircuit_ket _ _ _ (sum_sq_unprepVec w hM) _ (fun _ _ => rfl)]
  ext x
  rw [unprepState_apply]
  have hsum : (∑ y : Fin m → Bool, (unprepVec w m (bitsEquivFin m y) : ℂ) •
      ket (fun p : Fin m => if hp : p.val < m then y ⟨p.val, hp⟩ else false)).ofLp x =
      ∑ y : Fin m → Bool, ((unprepVec w m (bitsEquivFin m y) : ℂ) • ket y).ofLp x := by
    have hfun : ∀ y : Fin m → Bool,
        (fun p : Fin m => if hp : p.val < m then y ⟨p.val, hp⟩ else false) = y := fun y => by
      funext p; simp [p.isLt]
    simp_rw [hfun]
    exact finset_sum_ofLp Finset.univ _ x
  rw [hsum, Finset.sum_eq_single x]
  · rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
    simp only [↓reduceIte, mul_one, unprepVec, bitsEquivFin_apply_val]
    split_ifs <;> simp
  · intro y _ hy
    rw [PiLp.smul_apply, smul_eq_mul, ket_apply]; simp [Ne.symm hy]
  · simp

/-- **Section 4.1 Lemma 5 (Part 2a, `prep`)**: prepares `prepState w m` for `m = ⌈log₂(2K)⌉`
using `1` ancilla qubit, `0` borrowed qubits, and `≤ 6 * (2 * K)` elementary gates
(strictly sharper than `O(M^{3/2})`). -/
theorem lemma_prep {K : ℕ} (w : WaveletFilter K) :
    let m := clogTwo (2 * K)
    ∃ C : Circuit (m + 1 + 0),
      (∀ pg ∈ C, SimpleGate pg) ∧
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ 6 * (2 * K) ∧
      (C.length : ℝ) ≤ 6 * ((2 * K : ℝ) ^ ((3 : ℝ) / 2)) ∧
      PreparesWithAncillaBorrowed m 1 0 (prepState w m) C := by
  intro m
  have hK := w.pos_index
  have hM : 2 * K ≤ 2 ^ m := le_pow_clogTwo (2 * K)
  have hm1 : 1 ≤ m := one_le_m_of_filter w hM
  have hpow_lt : 2 ^ m < 2 * (2 * K) := pow_clogTwo_lt_two_mul (by omega)
  let C : Circuit (m + 1 + 0) :=
    realStatePrepCircuit (m + 1 + 0) m hm1 (by omega) (prepVec w m)
  have hsimp : ∀ pg ∈ C, SimpleGate pg := realStatePrepCircuit_simple hm1 (by omega) _
  have hlen : C.length ≤ 6 * (2 * K) := by
    have h1 := realStatePrepCircuit_length_le (N := m + 1 + 0) hm1 (by omega) (prepVec w m)
    dsimp only [C]
    omega
  have hlen_real : (C.length : ℝ) ≤ 6 * ((2 * K : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hMge1 : (1 : ℝ) ≤ (2 * K : ℝ) := by exact_mod_cast (show 1 ≤ 2 * K by omega)
    have hpow_ge : (2 * K : ℝ) ≤ (2 * K : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (2 * K : ℝ) = (2 * K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (2 * K : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hMge1 (by norm_num)
    have hlen' : (C.length : ℝ) ≤ 6 * (2 * K : ℝ) := by exact_mod_cast hlen
    linarith
  refine ⟨C, hsimp, isOver_elementary_of_simple hsimp, hlen, hlen_real, ?_⟩
  rw [preparesWithAncillaBorrowed_iff]
  intro g
  rw [eval_realStatePrepCircuit_ket hm1 (by omega) (prepVec w m) (sum_sq_prepVec w hM) _
    (fun i hi => combineRegs_sys (fun _ : Fin m => false) _ g ⟨i, hi⟩)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcoeff : (prepVec w m (bitsEquivFin m y) : ℂ) = (prepState w m).ofLp y := by
    rw [prepState_apply]
    simp only [prepVec, bitsEquivFin_apply_val]
    split_ifs <;> simp
  have hvec : (fun p : Fin (m + 1 + 0) =>
      if hp : p.val < m then y ⟨p.val, hp⟩
      else combineRegs (fun _ : Fin m => false) (fun _ : Fin 1 => false) g p) =
      combineRegs y (fun _ : Fin 1 => false) g := by
    funext p
    by_cases hp : p.val < m
    · simp only [hp, ↓reduceDIte]
      exact (combineRegs_sys y _ g ⟨p.val, hp⟩).symm
    · simp only [hp, ↓reduceDIte]
      let idx : Fin 1 := ⟨p.val - m, by omega⟩
      have hpeq : p = ⟨m + idx.val, by dsimp [idx]; omega⟩ := Fin.ext (by dsimp [idx]; omega)
      rw [hpeq, combineRegs_anc, combineRegs_anc]
  rw [hcoeff, hvec]

/-- **Section 4.1 Lemma 5 (Part 2b, `unprep`)**: prepares `unprepState w m` for `m = ⌈log₂(2K)⌉`
using `1` ancilla qubit, `0` borrowed qubits, and `≤ 6 * (2 * K)` elementary gates
(strictly sharper than `O(M^{3/2})`). -/
theorem lemma_unprep {K : ℕ} (w : WaveletFilter K) :
    let m := clogTwo (2 * K)
    ∃ C : Circuit (m + 1 + 0),
      (∀ pg ∈ C, SimpleGate pg) ∧
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ 6 * (2 * K) ∧
      (C.length : ℝ) ≤ 6 * ((2 * K : ℝ) ^ ((3 : ℝ) / 2)) ∧
      PreparesWithAncillaBorrowed m 1 0 (unprepState w m) C := by
  intro m
  have hK := w.pos_index
  have hM : 2 * K ≤ 2 ^ m := le_pow_clogTwo (2 * K)
  have hm1 : 1 ≤ m := one_le_m_of_filter w hM
  have hpow_lt : 2 ^ m < 2 * (2 * K) := pow_clogTwo_lt_two_mul (by omega)
  let C : Circuit (m + 1 + 0) :=
    realStatePrepCircuit (m + 1 + 0) m hm1 (by omega) (unprepVec w m)
  have hsimp : ∀ pg ∈ C, SimpleGate pg := realStatePrepCircuit_simple hm1 (by omega) _
  have hlen : C.length ≤ 6 * (2 * K) := by
    have h1 := realStatePrepCircuit_length_le (N := m + 1 + 0) hm1 (by omega) (unprepVec w m)
    dsimp only [C]
    omega
  have hlen_real : (C.length : ℝ) ≤ 6 * ((2 * K : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hMge1 : (1 : ℝ) ≤ (2 * K : ℝ) := by exact_mod_cast (show 1 ≤ 2 * K by omega)
    have hpow_ge : (2 * K : ℝ) ≤ (2 * K : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (2 * K : ℝ) = (2 * K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (2 * K : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hMge1 (by norm_num)
    have hlen' : (C.length : ℝ) ≤ 6 * (2 * K : ℝ) := by exact_mod_cast hlen
    linarith
  refine ⟨C, hsimp, isOver_elementary_of_simple hsimp, hlen, hlen_real, ?_⟩
  rw [preparesWithAncillaBorrowed_iff]
  intro g
  rw [eval_realStatePrepCircuit_ket hm1 (by omega) (unprepVec w m) (sum_sq_unprepVec w hM) _
    (fun i hi => combineRegs_sys (fun _ : Fin m => false) _ g ⟨i, hi⟩)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcoeff : (unprepVec w m (bitsEquivFin m y) : ℂ) = (unprepState w m).ofLp y := by
    rw [unprepState_apply]
    simp only [unprepVec, bitsEquivFin_apply_val]
    split_ifs <;> simp
  have hvec : (fun p : Fin (m + 1 + 0) =>
      if hp : p.val < m then y ⟨p.val, hp⟩
      else combineRegs (fun _ : Fin m => false) (fun _ : Fin 1 => false) g p) =
      combineRegs y (fun _ : Fin 1 => false) g := by
    funext p
    by_cases hp : p.val < m
    · simp only [hp, ↓reduceDIte]
      exact (combineRegs_sys y _ g ⟨p.val, hp⟩).symm
    · simp only [hp, ↓reduceDIte]
      let idx : Fin 1 := ⟨p.val - m, by omega⟩
      have hpeq : p = ⟨m + idx.val, by dsimp [idx]; omega⟩ := Fin.ext (by dsimp [idx]; omega)
      rw [hpeq, combineRegs_anc, combineRegs_anc]
  rw [hcoeff, hvec]

/-- **Section 4.1 Lemma 5 of `arXiv:2309.09350` (combined)**: for any orthogonal wavelet filter
`w : WaveletFilter K` (`M = 2K`, `m = ⌈log₂ M⌉`):
1. `linprep` prepares `linprepState w m` using `≤ 10 * M * m` elementary gates, `0` ancillas, and
   `m` borrowed qubits;
2. `prep` and `unprep` prepare `prepState w m` and `unprepState w m` using `≤ 6 * M ≤ 6 * M^{3/2}`
   elementary gates, `1` ancilla qubit, and `0` borrowed qubits. -/
theorem lemma_statePrep {K : ℕ} (w : WaveletFilter K) :
    let M := 2 * K
    let m := clogTwo M
    (∃ C : Circuit (m + 0 + m),
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ 10 * M * m ∧
      PreparesWithAncillaBorrowed m 0 m (linprepState w m) C) ∧
    (∃ C : Circuit (m + 1 + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤ 6 * ((M : ℝ) ^ ((3 : ℝ) / 2)) ∧
      PreparesWithAncillaBorrowed m 1 0 (prepState w m) C) ∧
    (∃ C : Circuit (m + 1 + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤ 6 * ((M : ℝ) ^ ((3 : ℝ) / 2)) ∧
      PreparesWithAncillaBorrowed m 1 0 (unprepState w m) C) := by
  intro M m
  obtain ⟨C₁, _, hE₁, hL₁, hP₁⟩ := lemma_linprep w (le_pow_clogTwo M)
  obtain ⟨C₂, _, hE₂, _, hL₂, hP₂⟩ := lemma_prep w
  obtain ⟨C₃, _, hE₃, _, hL₃, hP₃⟩ := lemma_unprep w
  have hL₁' : C₁.length ≤ 10 * M * m := by
    calc C₁.length ≤ 20 * K * m := hL₁
      _ = 10 * M * m := by dsimp only [M]; ring
  have hL₂' : (C₂.length : ℝ) ≤ 6 * ((M : ℝ) ^ ((3 : ℝ) / 2)) := by
    simpa [M, Nat.cast_mul, Nat.cast_ofNat] using hL₂
  have hL₃' : (C₃.length : ℝ) ≤ 6 * ((M : ℝ) ^ ((3 : ℝ) / 2)) := by
    simpa [M, Nat.cast_mul, Nat.cast_ofNat] using hL₃
  exact ⟨⟨C₁, hE₁, hL₁', hP₁⟩, ⟨C₂, hE₂, hL₂', hP₂⟩, ⟨C₃, hE₃, hL₃', hP₃⟩⟩

end Papers.arxiv_2309_09350
