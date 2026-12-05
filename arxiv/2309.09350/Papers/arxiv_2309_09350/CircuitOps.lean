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

public import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2309_09350.Select
public import Papers.arxiv_2309_09350.ShiftAdd
public import Papers.arxiv_2309_09350.StatePrep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Circuit Wire Embeddings, Controlled Simple Circuits, and Arbitrary-Size `ctrl-USHIFT`

This module provides the compositional circuit combinators used to assemble Theorems 1–3 and
Lemma 6 of `arXiv:2309.09350`:

1. **Wire embeddings (`circuitMapWires`)**: functorial remapping of any `k`-qubit circuit onto an
   embedded wire subset `f : Fin k ↪ Fin N`, proved via `Cslib.Quantum.place` functoriality, along
   with sequential composition (`implements_append`) and adjoint evaluation
   (`circuitEval_simpleCircuitInv`).
2. **Single-qubit-controlled simple circuits (`ctrlSimpleCircuit`)**: lifts any `N`-qubit circuit
   of `SimpleGate`s (`1`-qubit gates, `CNOT`, `Toffoli`) to an `(N + 2)`-qubit circuit controlled
   by wire `N` using `1` dirty borrowed qubit `N + 1`, with at most `4 * C.length` gates in
   `ElementaryGates` (reusing `Cslib.Quantum.Gate.controlled` and `MultiToffoli.mctDirtyCodes`).
3. **Unrestricted `ctrl-USHIFT` (`ctrlUshiftAnyCodes`)**: implements
   `ctrlOneBlock n' (ushiftMatrix K n')` for all `n' : ℕ`, `1 ≤ K`, `2K ≤ 2^m`, `2K ≤ 2^(n'+1)`
   (covering also the edge cases `n' = 0` and `m ≥ n'`) using `m + 1` ancillas and `≤ 114 (n'+1)`
   `ClassicalGates`.

## Main definitions

* `placedGateMapWires`, `circuitMapWires`, `prefixEmb`, `sliceEmb`: circuit wire embeddings.
* `ctrlSimpleGate`, `ctrlSimpleCircuit`: controlled-circuit transformation with `1` borrowed qubit.
* `ctrlUshiftAnyCodes`: general `ctrl-USHIFT` circuit covering all valid filter orders `2K ≤ 2^n`.

## Main results

* `circuitMapWires_matrix`, `eval_circuitMapWires_ket`: exact semantics of wire-mapped circuits.
* `implements_append`, `circuitEval_simpleCircuitInv`: composition and inversion lemmas.
* `ctrlSimpleCircuit_length_le`, `ctrlSimpleCircuit_isOver`, `eval_ctrlSimpleCircuit_ket`:
  cost and exact controlled semantics of `ctrlSimpleCircuit`.
* `ctrlUshiftAnyCodes_implements`: exact `O(n)` `ctrl-USHIFT` implementation for all `2K ≤ 2^n`.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-! ### Wire embeddings and circuit composition -/

/-- Embed `Fin k` onto the first `k` wires of `Fin (k + r)`. -/
def prefixEmb (k r : ℕ) : Fin k ↪ Fin (k + r) where
  toFun i := ⟨i.val, by omega⟩
  inj' a b h := Fin.ext (by simpa using congrArg Fin.val h)

theorem prefixEmb_apply (k r : ℕ) (i : Fin k) :
    prefixEmb k r i = ⟨i.val, by omega⟩ := by
  rfl

/-- Embed `Fin k` onto contiguous wires `off .. off + k - 1` of `Fin N` (`off + k ≤ N`). -/
def sliceEmb (off k N : ℕ) (h : off + k ≤ N) : Fin k ↪ Fin N where
  toFun i := ⟨off + i.val, by omega⟩
  inj' a b heq := Fin.ext (by
    have := congrArg Fin.val heq
    dsimp at this; omega)

theorem sliceEmb_apply (off k N : ℕ) (h : off + k ≤ N) (i : Fin k) :
    sliceEmb off k N h i = ⟨off + i.val, by omega⟩ := by
  rfl

/-- Remap the wires of a placed gate along an injection `f : Fin k ↪ Fin N`. -/
def placedGateMapWires {k N : ℕ} (f : Fin k ↪ Fin N) (pg : PlacedGate k) : PlacedGate N :=
  ⟨pg.arity, pg.gate, pg.wires.trans f⟩

/-- Remap all wires of a circuit along an injection `f : Fin k ↪ Fin N`. -/
def circuitMapWires {k N : ℕ} (f : Fin k ↪ Fin N) (C : Circuit k) : Circuit N :=
  C.map (placedGateMapWires f)

theorem circuitMapWires_length {k N : ℕ} (f : Fin k ↪ Fin N) (C : Circuit k) :
    (circuitMapWires f C).length = C.length :=
  List.length_map _

theorem circuitMapWires_nil {k N : ℕ} (f : Fin k ↪ Fin N) :
    circuitMapWires f ([] : Circuit k) = [] := by
  simp [circuitMapWires]

theorem circuitMapWires_cons {k N : ℕ} (f : Fin k ↪ Fin N) (pg : PlacedGate k) (C : Circuit k) :
    circuitMapWires f (pg :: C) = placedGateMapWires f pg :: circuitMapWires f C := by
  simp [circuitMapWires]

theorem circuitMapWires_append {k N : ℕ} (f : Fin k ↪ Fin N) (C D : Circuit k) :
    circuitMapWires f (C ++ D) = circuitMapWires f C ++ circuitMapWires f D :=
  List.map_append

theorem circuitMapWires_simple {k N : ℕ} (f : Fin k ↪ Fin N) {C : Circuit k}
    (hC : ∀ pg ∈ C, SimpleGate pg) :
    ∀ pg ∈ circuitMapWires f C, SimpleGate pg := by
  intro pg hpg
  simp only [circuitMapWires, List.mem_map] at hpg
  obtain ⟨pg₀, hpg₀, rfl⟩ := hpg
  have h0 := (simpleGate_iff pg₀).mp (hC pg₀ hpg₀)
  exact (simpleGate_iff (placedGateMapWires f pg₀)).mpr h0

theorem circuitMapWires_isOver {k N : ℕ} {S : Set (Σ j, Gate j)} (f : Fin k ↪ Fin N)
    {C : Circuit k} (hC : Circuit.IsOver S C) :
    Circuit.IsOver S (circuitMapWires f C) := by
  intro pg hpg
  simp only [circuitMapWires, List.mem_map] at hpg
  obtain ⟨pg₀, hpg₀, rfl⟩ := hpg
  exact hC pg₀ hpg₀

theorem place_trans {a b c : ℕ} (f : Fin a ↪ Fin b) (g : Fin b ↪ Fin c) (U : Gate a) :
    place (f.trans g) U = place g (place f U) := by
  apply Subtype.ext
  ext y x
  rw [place_apply, place_apply]
  by_cases h1 : ∀ j : Fin c, (¬ ∃ i : Fin a, (f.trans g) i = j) → y j = x j
  · have h2 : ∀ j : Fin c, (¬ ∃ i : Fin b, g i = j) → y j = x j := fun j hj =>
      h1 j fun ⟨i, hi⟩ => hj ⟨f i, hi⟩
    have h3 : ∀ j : Fin b, (¬ ∃ i : Fin a, f i = j) → (y ∘ g) j = (x ∘ g) j := fun j hj =>
      h1 (g j) fun ⟨i, hi⟩ => hj ⟨i, g.injective hi⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
      place_apply, ite_eq_left_of_eq_true _ _ (eq_true h3)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : ∀ j : Fin c, (¬ ∃ i : Fin b, g i = j) → y j = x j
    · have hnot : ¬ (∀ j : Fin b, (¬ ∃ i : Fin a, f i = j) → (y ∘ g) j = (x ∘ g) j) := by
        intro h3
        apply h1
        intro j hj
        by_cases hex : ∃ i : Fin b, g i = j
        · obtain ⟨i, rfl⟩ := hex
          exact h3 i fun ⟨a₀, ha₀⟩ => hj ⟨a₀, by simp [ha₀]⟩
        · exact h2 j hex
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2), place_apply,
        ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]

theorem circuitMapWires_matrix {k N : ℕ} (f : Fin k ↪ Fin N) (C : Circuit k) :
    Circuit.matrix (circuitMapWires f C) = place f (Circuit.matrix C) := by
  induction C with
  | nil => simp [circuitMapWires]
  | cons pg rest ih =>
    rw [circuitMapWires_cons, Circuit.matrix_cons, Circuit.matrix_cons, map_mul, ih]
    congr 1
    exact place_trans pg.wires f pg.gate

private theorem eval_eq_sum_matrix {N : ℕ} (C : Circuit N) (x : Fin N → Bool) :
    Circuit.eval C (ket x) =
      ∑ y : Fin N → Bool, (Circuit.matrix C : Matrix _ _ ℂ) y x • ket y := by
  ext z
  rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hsum : (∑ y : Fin N → Bool,
      ((Circuit.matrix C : Matrix _ _ ℂ) y x • ket y)).ofLp z =
      ∑ y : Fin N → Bool, ((Circuit.matrix C : Matrix _ _ ℂ) y x • ket y).ofLp z := by
    have haux : ∀ (s : Finset (Fin N → Bool)) (f : (Fin N → Bool) → Qubits N),
        (∑ y ∈ s, f y).ofLp z = ∑ y ∈ s, (f y).ofLp z := by
      intro s f
      classical
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    exact haux Finset.univ _
  rw [hsum, Finset.sum_eq_single x, Finset.sum_eq_single z]
  · simp [ket_apply]
  · intro y _ hy; simp [ket_apply, Ne.symm hy]
  · simp
  · intro y _ hy; simp [ket_apply, hy]
  · simp

theorem eval_circuitMapWires_ket {k N : ℕ} (f : Fin k ↪ Fin N) (C : Circuit k)
    (x : Fin N → Bool) :
    Circuit.eval (circuitMapWires f C) (ket x) =
      ∑ y : Fin k → Bool,
        (Circuit.matrix C : Matrix _ _ ℂ) y (x ∘ f) •
          ket ((splitEquiv f).symm (y, (splitEquiv f x).2)) := by
  rw [eval_eq_sum_matrix, circuitMapWires_matrix]
  have hpred : ∀ z : Fin N → Bool,
      (∀ j : Fin N, (¬ ∃ i : Fin k, f i = j) → z j = x j) ↔
        (splitEquiv f z).2 = (splitEquiv f x).2 := fun z => by
    constructor
    · intro h; funext ⟨j, hj⟩; exact h j hj
    · intro h j hj; exact congrFun h ⟨j, hj⟩
  rw [← Fintype.sum_equiv (splitEquiv f).symm
    (fun p : (Fin k → Bool) × ({j // ¬ ∃ i, f i = j} → Bool) =>
      (place f (Circuit.matrix C) : Matrix _ _ ℂ) ((splitEquiv f).symm p) x •
        ket ((splitEquiv f).symm p))
    (fun z => (place f (Circuit.matrix C) : Matrix _ _ ℂ) z x • ket z)
    (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (splitEquiv f x).2]
  · rw [place_apply]
    have hagree : ∀ j : Fin N, (¬ ∃ i : Fin k, f i = j) →
        (splitEquiv f).symm (y, (splitEquiv f x).2) j = x j := fun j hj => by
      rw [splitEquiv_symm_apply_of_not f y _ j hj, splitEquiv_apply_snd]
    have hcomp : (splitEquiv f).symm (y, (splitEquiv f x).2) ∘ f = y := by
      funext i; exact splitEquiv_symm_apply_wire f y _ i
    rw [ite_eq_left_of_eq_true _ _ (eq_true hagree), hcomp]
  · intro r _ hr
    rw [place_apply]
    have hnot : ¬ (∀ j : Fin N, (¬ ∃ i : Fin k, f i = j) →
        (splitEquiv f).symm (y, r) j = x j) := by
      intro h
      apply hr
      have := (hpred ((splitEquiv f).symm (y, r))).mp h
      simpa using this
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_smul]
  · simp

theorem circuitEval_simpleCircuitInv {N : ℕ} (C : Circuit N) (ψ : Qubits N) :
    Circuit.eval (simpleCircuitInv C) ψ = (Circuit.eval C).symm ψ := by
  apply (Circuit.eval C).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change unitaryEquiv (Circuit.matrix C) (unitaryEquiv (Circuit.matrix (simpleCircuitInv C)) ψ) = ψ
  rw [← unitaryEquiv_mul, simpleCircuitInv_matrix, mul_inv_cancel, unitaryEquiv_one]

theorem circuitMapWires_simpleCircuitInv {k N : ℕ} (f : Fin k ↪ Fin N) (C : Circuit k) :
    Circuit.matrix (circuitMapWires f (simpleCircuitInv C)) =
      (Circuit.matrix (circuitMapWires f C))⁻¹ := by
  rw [circuitMapWires_matrix, circuitMapWires_matrix, simpleCircuitInv_matrix, map_inv]

/-- Sequential composition of `ImplementsWithAncillaBorrowed`: `C₁ ++ C₂` implements `U₂ * U₁`. -/
theorem implements_append {n a b : ℕ} {U₁ U₂ : Gate n} {C₁ C₂ : Circuit (n + a + b)}
    (h₁ : ImplementsWithAncillaBorrowed n a b U₁ C₁)
    (h₂ : ImplementsWithAncillaBorrowed n a b U₂ C₂) :
    ImplementsWithAncillaBorrowed n a b (U₂ * U₁) (C₁ ++ C₂) := by
  rw [implementsWithAncillaBorrowed_iff] at h₁ h₂ ⊢
  intro x g
  rw [Circuit.eval_append, h₁ x g, map_sum]
  have hterm : ∀ z : Fin n → Bool,
      Circuit.eval C₂ ((U₁ : Matrix _ _ ℂ) z x • ket (combineRegs z (fun _ => false) g)) =
        ∑ y : Fin n → Bool,
          ((U₂ : Matrix _ _ ℂ) y z * (U₁ : Matrix _ _ ℂ) z x) •
            ket (combineRegs y (fun _ => false) g) := fun z => by
    rw [map_smul, h₂ z g, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul]
  congr 1

/-! ### Controlling any `SimpleGate` circuit using `1` dirty borrowed qubit -/

private theorem eval_controlled_gate1_ket {N c q : ℕ} (hc : c < N) (hq : q < N) (hcq : c ≠ q)
    (G : Gate 1) (x : Fin N → Bool) :
    let emb : Fin 2 ↪ Fin N :=
      { toFun := ![⟨c, hc⟩, ⟨q, hq⟩]
        inj' := fun a b h => by
          fin_cases a <;> fin_cases b
          · rfl
          · exfalso; exact hcq (by simpa using congrArg Fin.val h)
          · exfalso; exact hcq.symm (by simpa using congrArg Fin.val h)
          · rfl }
    let pg1 : PlacedGate N := ⟨1, G, ⟨![⟨q, hq⟩], fun i j _ => Subsingleton.elim i j⟩⟩
    PlacedGate.eval ⟨2, Gate.controlled G, emb⟩ (ket x) =
      if x ⟨c, hc⟩ then PlacedGate.eval pg1 (ket x) else ket x := by
  intro emb pg1
  have hcq_fin : (⟨c, hc⟩ : Fin N) ≠ ⟨q, hq⟩ := fun h => hcq (congrArg Fin.val h)
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hcomp_c : ∀ z : Fin N → Bool, (z ∘ emb) 0 = z ⟨c, hc⟩ := fun _ => rfl
  have hcomp_q : ∀ z : Fin N → Bool, (z ∘ emb) 1 = z ⟨q, hq⟩ := fun _ => rfl
  cases hxc : x ⟨c, hc⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, ket_apply]
    by_cases hrest : ∀ j : Fin N, (¬ ∃ i : Fin 2, emb i = j) → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrest), Gate.controlled_apply, hcomp_c, hcomp_c,
        hcomp_q, hcomp_q, hxc]
      by_cases hyx : y = x
      · subst hyx; simp [hxc]
      · simp only [hyx, ↓reduceIte, Bool.false_eq_true]
        by_cases hyc : y ⟨c, hc⟩ = false
        · simp only [hyc, ↓reduceIte]
          have hyq : y ⟨q, hq⟩ ≠ x ⟨q, hq⟩ := by
            intro hqeq
            apply hyx; funext j
            by_cases hjc : j = ⟨c, hc⟩
            · rw [hjc, hyc, hxc]
            · by_cases hjq : j = ⟨q, hq⟩
              · rw [hjq, hqeq]
              · exact hrest j fun ⟨i, hi⟩ => by
                  fin_cases i
                  · exact hjc hi.symm
                  · exact hjq hi.symm
          simp [hyq]
        · simp [hyc]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hrest)]
      have hne : y ≠ x := fun h => hrest fun j _ => by rw [h]
      simp [hne]
  · simp only [↓reduceIte, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    have hq_emb : ∀ z : Fin N → Bool, (z ∘ pg1.wires) = fun _ => z ⟨q, hq⟩ :=
      fun _ => funext fun i => by rw [Fin.eq_zero i]; rfl
    by_cases hrest : ∀ j : Fin N, (¬ ∃ i : Fin 2, emb i = j) → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrest), Gate.controlled_apply, hcomp_c, hcomp_c,
        hcomp_q, hcomp_q, hxc]
      by_cases hyc : y ⟨c, hc⟩ = true
      · have hrest1 : ∀ j : Fin N, (¬ ∃ i : Fin 1, pg1.wires i = j) → y j = x j := by
          intro j hj
          by_cases hjc : j = ⟨c, hc⟩
          · rw [hjc, hyc, hxc]
          · exact hrest j fun ⟨i, hi⟩ => by
              fin_cases i
              · exact hjc hi.symm
              · exact hj ⟨0, hi⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hrest1), hq_emb, hq_emb]
        simp [hyc, pg1]
      · have hnot1 : ¬ (∀ j : Fin N, (¬ ∃ i : Fin 1, pg1.wires i = j) → y j = x j) := by
          intro h
          have := h ⟨c, hc⟩ fun ⟨i, hi⟩ => hcq_fin (by
            rw [Fin.eq_zero i] at hi; exact hi.symm)
          rw [hxc] at this; exact hyc this
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1)]
        simp [hyc]
    · have hnot1 : ¬ (∀ j : Fin N, (¬ ∃ i : Fin 1, pg1.wires i = j) → y j = x j) := by
        intro h
        apply hrest
        intro j hj
        exact h j fun ⟨i, hi⟩ => hj ⟨1, by rw [Fin.eq_zero i] at hi; exact hi⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hrest),
        ite_eq_right_of_eq_false _ _ (eq_false hnot1)]

private theorem eval_cnot_placed_ket {N : ℕ} (pg : PlacedGate N)
    (h : (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩) (x : Fin N → Bool) :
    let har : pg.arity = 2 := congrArg Sigma.fst h
    let a : Fin N := pg.wires ⟨0, by omega⟩
    let t : Fin N := pg.wires ⟨1, by omega⟩
    pg.eval (ket x) = ket (Function.update x t (x t ^^ x a)) := by
  rcases pg with ⟨ar, g, w⟩
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨rfl, hg⟩ := h
  have hg' : g = Gate.cnot := eq_of_heq hg
  subst hg'
  dsimp only
  change PlacedGate.eval ⟨2, Gate.cnot, w⟩ (ket x) =
    ket (Function.update x (w 1) (x (w 1) ^^ x (w 0)))
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  have hcnot : ∀ u v : Fin 2 → Bool,
      (Gate.cnot : Matrix _ _ ℂ) u v =
        if u = Function.update v 1 (v 1 ^^ v 0) then 1 else 0 :=
    fun u v => Gate.ofPerm_apply _ u v
  rw [hcnot]
  have hne : w 0 ≠ w 1 := fun h => by
    have := w.injective h; simp at this
  by_cases hy : y = Function.update x (w 1) (x (w 1) ^^ x (w 0))
  · subst hy
    have hrest : ∀ j : Fin N, (¬ ∃ i : Fin 2, w i = j) →
        Function.update x (w 1) (x (w 1) ^^ x (w 0)) j = x j := fun j hj =>
      Function.update_of_ne (fun h => hj ⟨1, h.symm⟩) _ x
    have hcomp : (Function.update x (w 1) (x (w 1) ^^ x (w 0))) ∘ w =
        Function.update (x ∘ w) 1 ((x ∘ w) 1 ^^ (x ∘ w) 0) := by
      funext i; fin_cases i
      · simp [hne]
      · simp
    rw [ite_eq_left_of_eq_true _ _ (eq_true hrest), ite_eq_left_of_eq_true _ _ (eq_true hcomp),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)]
    split_ifs with hrest hcomp
    · exfalso; apply hy; funext j
      by_cases hj1 : j = w 1
      · subst hj1; have := congrFun hcomp 1; simpa using this
      · rw [Function.update_of_ne hj1]
        by_cases hj0 : j = w 0
        · subst hj0; have := congrFun hcomp 0; simpa using this
        · exact hrest j fun ⟨i, hi⟩ => by
            fin_cases i
            · exact hj0 hi.symm
            · exact hj1 hi.symm
    · rfl
    · rfl

private theorem eval_toffoli_placed_ket {N : ℕ} (pg : PlacedGate N)
    (h : (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨3, Gate.toffoli⟩) (x : Fin N → Bool) :
    let har : pg.arity = 3 := congrArg Sigma.fst h
    let a : Fin N := pg.wires ⟨0, by omega⟩
    let b : Fin N := pg.wires ⟨1, by omega⟩
    let t : Fin N := pg.wires ⟨2, by omega⟩
    pg.eval (ket x) = ket (Function.update x t (x t ^^ (x a && x b))) := by
  rcases pg with ⟨ar, g, w⟩
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨rfl, hg⟩ := h
  have hg' : g = Gate.toffoli := eq_of_heq hg
  subst hg'
  dsimp only
  change PlacedGate.eval ⟨3, Gate.toffoli, w⟩ (ket x) =
    ket (Function.update x (w 2) (x (w 2) ^^ (x (w 0) && x (w 1))))
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  have htof : ∀ u v : Fin 3 → Bool,
      (Gate.toffoli : Matrix _ _ ℂ) u v =
        if u = Function.update v 2 (v 2 ^^ (v 0 && v 1)) then 1 else 0 :=
    fun u v => Gate.ofPerm_apply _ u v
  rw [htof]
  have h02 : w 0 ≠ w 2 := fun h => by have := w.injective h; simp at this
  have h12 : w 1 ≠ w 2 := fun h => by have := w.injective h; simp at this
  by_cases hy : y = Function.update x (w 2) (x (w 2) ^^ (x (w 0) && x (w 1)))
  · subst hy
    have hrest : ∀ j : Fin N, (¬ ∃ i : Fin 3, w i = j) →
        Function.update x (w 2) (x (w 2) ^^ (x (w 0) && x (w 1))) j = x j := fun j hj =>
      Function.update_of_ne (fun h => hj ⟨2, h.symm⟩) _ x
    have hcomp : (Function.update x (w 2) (x (w 2) ^^ (x (w 0) && x (w 1)))) ∘ w =
        Function.update (x ∘ w) 2 ((x ∘ w) 2 ^^ ((x ∘ w) 0 && (x ∘ w) 1)) := by
      funext i; fin_cases i
      · simp [h02]
      · simp [h12]
      · simp
    rw [ite_eq_left_of_eq_true _ _ (eq_true hrest), ite_eq_left_of_eq_true _ _ (eq_true hcomp),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)]
    split_ifs with hrest hcomp
    · exfalso; apply hy; funext j
      by_cases hj2 : j = w 2
      · subst hj2; have := congrFun hcomp 2; simpa using this
      · rw [Function.update_of_ne hj2]
        by_cases hj0 : j = w 0
        · subst hj0; have := congrFun hcomp 0; simpa using this
        · by_cases hj1 : j = w 1
          · subst hj1; have := congrFun hcomp 1; simpa using this
          · exact hrest j fun ⟨i, hi⟩ => by
              fin_cases i
              · exact hj0 hi.symm
              · exact hj1 hi.symm
              · exact hj2 hi.symm
    · rfl
    · rfl

/-- Lift a single `SimpleGate` on `N` qubits to an `(N + 2)`-qubit circuit controlled by wire `N`,
using wire `N + 1` as a single dirty borrowed qubit (`≤ 4` gates in `ElementaryGates`). -/
noncomputable def ctrlSimpleGate {N : ℕ} (pg : PlacedGate N) (h : SimpleGate pg) :
    Circuit (N + 2) := by
  classical
  exact if h1 : pg.arity = 1 then
    let G1 : Gate 1 := h1 ▸ pg.gate
    let q : Fin N := pg.wires ⟨0, by omega⟩
    let emb : Fin 2 ↪ Fin (N + 2) :=
      { toFun := ![⟨N, by omega⟩, ⟨q.val, by omega⟩]
        inj' := fun a b hab => by
          fin_cases a <;> fin_cases b
          · rfl
          · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
          · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
          · rfl }
    [⟨2, Gate.controlled G1, emb⟩]
  else if h2 : (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ then
    let har : pg.arity = 2 := congrArg Sigma.fst h2
    let a : ℕ := (pg.wires ⟨0, by omega⟩).val
    let t : ℕ := (pg.wires ⟨1, by omega⟩).val
    Circuit.ofCodes (N + 2) [(false, t, [N, a])]
  else
    let h3 : (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨3, Gate.toffoli⟩ :=
      (((simpleGate_iff pg).mp h).resolve_left h1).resolve_left h2
    let har : pg.arity = 3 := congrArg Sigma.fst h3
    let a : ℕ := (pg.wires ⟨0, by omega⟩).val
    let b : ℕ := (pg.wires ⟨1, by omega⟩).val
    let t : ℕ := (pg.wires ⟨2, by omega⟩).val
    Circuit.ofCodes (N + 2) (mctDirtyCodes [N, a, b] [N + 1] t)

private theorem length_ofCodes_le_list {N : ℕ} (gs : List GateCode) :
    (Circuit.ofCodes N gs).length ≤ gs.length := by
  simp only [Circuit.ofCodes]
  exact List.length_filterMap_le _ _

private theorem ctrlSimpleGate_length_le {N : ℕ} (pg : PlacedGate N) (h : SimpleGate pg) :
    (ctrlSimpleGate pg h).length ≤ 4 := by
  unfold ctrlSimpleGate
  by_cases h1 : pg.arity = 1
  · simp [h1]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩
    · simp only [h2, ↓reduceDIte]
      have hlen := length_ofCodes_le_list (N := N + 2) [(false, (pg.wires ⟨1, by
          have := congrArg Sigma.fst h2; dsimp at this; omega⟩).val,
        [N, (pg.wires ⟨0, by have := congrArg Sigma.fst h2; dsimp at this; omega⟩).val])]
      simp only [List.length_singleton] at hlen
      exact le_trans hlen (by omega)
    · simp only [h2, ↓reduceDIte]
      have h3 : (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨3, Gate.toffoli⟩ :=
        (((simpleGate_iff pg).mp h).resolve_left h1).resolve_left h2
      have har : pg.arity = 3 := congrArg Sigma.fst h3
      have hlen1 := length_ofCodes_le_list (N := N + 2)
        (mctDirtyCodes [N, (pg.wires ⟨0, by omega⟩).val, (pg.wires ⟨1, by omega⟩).val] [N + 1]
          (pg.wires ⟨2, by omega⟩).val)
      have hlen2 := mctDirtyCodes_length
        (ctrls := [N, (pg.wires ⟨0, by omega⟩).val, (pg.wires ⟨1, by omega⟩).val])
        (borr := [N + 1]) (tgt := (pg.wires ⟨2, by omega⟩).val) (by simp) (by simp)
      simp at hlen2
      exact le_trans hlen1 (by omega)

private theorem ctrlSimpleGate_isOver {N : ℕ} (pg : PlacedGate N) (h : SimpleGate pg) :
    Circuit.IsOver ElementaryGates (ctrlSimpleGate pg h) := by
  unfold ctrlSimpleGate
  by_cases h1 : pg.arity = 1
  · simp only [h1, ↓reduceDIte]
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    rw [mem_elementaryGates_iff]; left; simp
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩
    · simp only [h2, ↓reduceDIte]
      have har : pg.arity = 2 := congrArg Sigma.fst h2
      let a : Fin N := pg.wires ⟨0, by omega⟩
      let t : Fin N := pg.wires ⟨1, by omega⟩
      have hat_val : a.val ≠ t.val := fun heq => by
        have := pg.wires.injective (Fin.ext heq); simp at this
      have hcls : IsClassical (N + 2) [(false, t.val, [N, a.val])] := by
        intro code hcode
        simp only [List.mem_singleton] at hcode; subst hcode
        refine ⟨rfl, by simp, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨by omega, hat_val.symm⟩, by omega⟩
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> omega
      exact isOver_elementary_of_simple (simple_of_isOver_classical (isOver_ofCodes_classical hcls))
    · simp only [h2, ↓reduceDIte]
      have h3 : (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨3, Gate.toffoli⟩ :=
        (((simpleGate_iff pg).mp h).resolve_left h1).resolve_left h2
      have har : pg.arity = 3 := congrArg Sigma.fst h3
      exact isOver_elementary_of_simple (simple_of_isOver_classical
        (fun g hg => toffoliOnly_subset_classical
          (isOver_ofCodes_toffoliOnly (N := N + 2)
            (fun code hcode => mctDirtyCodes_all_toffoli code hcode) g hg)))

private theorem eval_ctrlSimpleGate_ket {N : ℕ} (pg : PlacedGate N) (h : SimpleGate pg)
    (x : Fin (N + 2) → Bool) :
    Circuit.eval (ctrlSimpleGate pg h) (ket x) =
      if x ⟨N, by omega⟩ then (placedGateMapWires (prefixEmb N 2) pg).eval (ket x) else ket x := by
  unfold ctrlSimpleGate
  by_cases h1 : pg.arity = 1
  · simp only [h1, ↓reduceDIte, Circuit.eval_cons, Circuit.eval_nil]
    let G1 : Gate 1 := h1 ▸ pg.gate
    let q : Fin N := pg.wires ⟨0, by omega⟩
    rw [eval_controlled_gate1_ket (by omega : N < N + 2) (by omega : q.val < N + 2) (by omega) G1 x]
    split_ifs with hxc
    · rcases pg with ⟨ar, g, w⟩
      dsimp only at h1 G1 q
      subst h1
      dsimp only [G1, q, placedGateMapWires]
      refine congrArg (fun p : PlacedGate (N + 2) => p.eval (ket x)) ?_
      refine congrArg (PlacedGate.mk 1 g) ?_
      ext i
      rw [Fin.eq_zero i]
      rfl
    · rfl
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩
    · simp only [h2, ↓reduceDIte]
      have har : pg.arity = 2 := congrArg Sigma.fst h2
      let a : Fin N := pg.wires ⟨0, by omega⟩
      let t : Fin N := pg.wires ⟨1, by omega⟩
      have hat_val : a.val ≠ t.val := fun heq => by
        have := pg.wires.injective (Fin.ext heq); simp at this
      have haN : a.val < N := a.isLt
      have htN : t.val < N := t.isLt
      have hcls : IsClassical (N + 2) [(false, t.val, [N, a.val])] := by
        intro code hcode
        simp only [List.mem_singleton] at hcode; subst hcode
        refine ⟨rfl, by simp, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨by omega, hat_val.symm⟩, by omega⟩
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> omega
      rw [Circuit.eval_ofCodes_ket hcls x]
      simp only [classicalRun_cons, classicalRun_nil, classicalStep, target_mk, controls_mk,
        show t.val < N + 2 by omega, ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true,
        readBit_of_lt _ (by omega : N < N + 2), readBit_of_lt _ (by omega : a.val < N + 2)]
      have hmap := eval_cnot_placed_ket (placedGateMapWires (prefixEmb N 2) pg) h2 x
      rw [hmap]
      cases hxN : x ⟨N, by omega⟩
      · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
        have hupd : Function.update x ⟨t.val, by omega⟩ (x ⟨t.val, by omega⟩) = x := by
          funext j; by_cases hj : j = ⟨t.val, by omega⟩ <;> simp [hj]
        rw [hupd]
      · simp only [Bool.true_and, ↓reduceIte]
        rfl
    · simp only [h2, ↓reduceDIte]
      have h3 : (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) = ⟨3, Gate.toffoli⟩ :=
        (((simpleGate_iff pg).mp h).resolve_left h1).resolve_left h2
      have har : pg.arity = 3 := congrArg Sigma.fst h3
      let a : Fin N := pg.wires ⟨0, by omega⟩
      let b : Fin N := pg.wires ⟨1, by omega⟩
      let t : Fin N := pg.wires ⟨2, by omega⟩
      have haN : a.val < N := a.isLt
      have hbN : b.val < N := b.isLt
      have htN : t.val < N := t.isLt
      have hab : a.val ≠ b.val := fun heq => by
        have := pg.wires.injective (Fin.ext heq); simp at this
      have hat : a.val ≠ t.val := fun heq => by
        have := pg.wires.injective (Fin.ext heq); simp at this
      have hbt : b.val ≠ t.val := fun heq => by
        have := pg.wires.injective (Fin.ext heq); simp at this
      have hnd : (t.val :: ([N, a.val, b.val] ++ [N + 1])).Nodup := by
        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨by omega, hat.symm, hbt.symm, by omega⟩, ⟨by omega, by omega, by omega⟩,
          ⟨hab, by omega⟩, by omega⟩
      have hlt : ∀ q ∈ t.val :: ([N, a.val, b.val] ++ [N + 1]), q < N + 2 := by
        intro q hq
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> omega
      have hcls : IsClassical (N + 2) (mctDirtyCodes [N, a.val, b.val] [N + 1] t.val) :=
        mctDirtyCodes_isClassical hnd hlt
      rw [Circuit.eval_ofCodes_ket hcls x,
        classicalRun_mctDirtyCodes (by simp) (by simp) hnd hlt x]
      simp only [List.all_cons, List.all_nil, Bool.and_true,
        readBit_of_lt _ (by omega : N < N + 2), readBit_of_lt _ (by omega : a.val < N + 2),
        readBit_of_lt _ (by omega : b.val < N + 2)]
      have hmap := eval_toffoli_placed_ket (placedGateMapWires (prefixEmb N 2) pg) h3 x
      rw [hmap]
      cases hxN : x ⟨N, by omega⟩
      · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
        have hupd : Function.update x ⟨t.val, by omega⟩ (x ⟨t.val, by omega⟩) = x := by
          funext j; by_cases hj : j = ⟨t.val, by omega⟩ <;> simp [hj]
        rw [hupd]
      · simp only [Bool.true_and, ↓reduceIte]
        rfl

/-- Lift any `N`-qubit circuit `C` of `SimpleGate`s to an `(N + 2)`-qubit circuit controlled by
wire `N` using wire `N + 1` as a single dirty borrowed qubit (`≤ 4 * C.length`
`ElementaryGates`). -/
noncomputable def ctrlSimpleCircuit {N : ℕ} :
    (C : Circuit N) → (∀ pg ∈ C, SimpleGate pg) → Circuit (N + 2)
  | [], _ => []
  | pg :: rest, h =>
    ctrlSimpleGate pg (h pg (List.mem_cons_self ..)) ++
      ctrlSimpleCircuit rest (fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem ctrlSimpleCircuit_length_le {N : ℕ} (C : Circuit N) (h : ∀ pg ∈ C, SimpleGate pg) :
    (ctrlSimpleCircuit C h).length ≤ 4 * C.length := by
  induction C with
  | nil => simp [ctrlSimpleCircuit]
  | cons pg rest ih =>
    simp only [ctrlSimpleCircuit, List.length_append, List.length_cons]
    have h1 := ctrlSimpleGate_length_le pg (h pg (List.mem_cons_self ..))
    have h2 := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    omega

theorem ctrlSimpleCircuit_isOver {N : ℕ} (C : Circuit N) (h : ∀ pg ∈ C, SimpleGate pg) :
    Circuit.IsOver ElementaryGates (ctrlSimpleCircuit C h) := by
  induction C with
  | nil => intro g hg; cases hg
  | cons pg rest ih =>
    intro g hg
    simp only [ctrlSimpleCircuit, List.mem_append] at hg
    rcases hg with h1 | h2
    · exact ctrlSimpleGate_isOver pg _ g h1
    · exact ih _ g h2

theorem eval_ctrlSimpleCircuit_ket {N : ℕ} (C : Circuit N) (h : ∀ pg ∈ C, SimpleGate pg)
    (x : Fin (N + 2) → Bool) :
    Circuit.eval (ctrlSimpleCircuit C h) (ket x) =
      if x ⟨N, by omega⟩ then Circuit.eval (circuitMapWires (prefixEmb N 2) C) (ket x)
      else ket x := by
  induction C generalizing x with
  | nil => simp [ctrlSimpleCircuit, circuitMapWires]
  | cons pg rest ih =>
    simp only [ctrlSimpleCircuit, Circuit.eval_append, eval_ctrlSimpleGate_ket]
    cases hxN : x ⟨N, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih _ x, hxN]; simp
    · simp only [↓reduceIte, circuitMapWires_cons, Circuit.eval_cons]
      have hpg_exp : (placedGateMapWires (prefixEmb N 2) pg).eval (ket x) =
          ∑ y : Fin (N + 2) → Bool,
            ((placedGateMapWires (prefixEmb N 2) pg).matrix : Matrix _ _ ℂ) y x • ket y := by
        simpa [Circuit.eval_cons, Circuit.eval_nil, Circuit.matrix_cons, Circuit.matrix_nil] using
          eval_eq_sum_matrix [placedGateMapWires (prefixEmb N 2) pg] x
      rw [hpg_exp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, map_smul, ih _ y]
      by_cases hyN : y ⟨N, by omega⟩ = true
      · simp [hyN]
      · have hne : y ⟨N, by omega⟩ ≠ x ⟨N, by omega⟩ := by rw [hxN]; exact hyN
        have hnw : ∀ i, (placedGateMapWires (prefixEmb N 2) pg).wires i ≠ ⟨N, by omega⟩ := by
          intro i heq
          have hval : (pg.wires i).val = N := congrArg Fin.val heq
          have hlt := (pg.wires i).isLt
          omega
        have hzero := PlacedGate.matrix_eq_zero_of_ne (placedGateMapWires (prefixEmb N 2) pg)
          hnw hne
        simp [hzero]

/-! ### Arbitrary-size `controlled-USHIFT` (`2 * K ≤ 2 ^ (n' + 1)`, `2 * K ≤ 2 ^ m`) -/

private def filterBitsList (c : ℕ) (qs : List ℕ) : List ℕ :=
  (qs.zipIdx.filter fun p => c.testBit p.2).map Prod.fst

private theorem map_fst_zipIdx_aux (l : List ℕ) (k : ℕ) :
    (l.zipIdx k).map Prod.fst = l := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih =>
    simp only [List.zipIdx_cons, List.map_cons, ih]

private theorem filterBitsList_sublist (c : ℕ) (qs : List ℕ) :
    List.Sublist (filterBitsList c qs) qs := by
  have h1 : List.Sublist (qs.zipIdx.filter fun p => c.testBit p.2) qs.zipIdx :=
    List.filter_sublist
  have h2 := h1.map Prod.fst
  rwa [map_fst_zipIdx_aux] at h2

private theorem mem_filterBitsList_iff (c : ℕ) (qs : List ℕ) (q : ℕ) :
    q ∈ filterBitsList c qs ↔ ∃ i < qs.length, qs.getD i 0 = q ∧ c.testBit i = true := by
  simp only [filterBitsList, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨w, i⟩, ⟨hget, htb⟩, rfl⟩
    have hi : i < qs.length := by
      by_contra h
      simp [List.getElem?_eq_none (not_lt.mp h)] at hget
    refine ⟨i, hi, ?_, htb⟩
    rw [List.getD_eq_getElem?_getD, hget]; rfl
  · rintro ⟨i, hi, hget, htb⟩
    refine ⟨(q, i), ⟨?_, htb⟩, rfl⟩
    rw [List.getElem?_eq_getElem hi]
    congr 1
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hget

/-- General `ctrl-USHIFT` circuit on `(n' + 1) + (m + 1) + 0` qubits covering all `n' : ℕ`,
`1 ≤ K`, `2K ≤ 2^m`, `2K ≤ 2^(n'+1)` (including the edge cases `n' = 0` and `m ≥ n'`). -/
def ctrlUshiftAnyCodes (K m n' : ℕ) : List GateCode :=
  if n' = 0 then []
  else
    let k := min m n'
    let sys := List.range n'
    let ctrl := n'
    let anc := (List.range k).map ((n' + 1) + ·)
    let b_ext := (n' + 1) + m
    let load := ctrlNotLayerCodes ctrl (filterBitsList (K - 1) anc)
    load ++ subMToNCodes anc sys b_ext ++ load

theorem ctrlUshiftAnyCodes_implements {K m n' : ℕ} (hK : 1 ≤ K)
    (hKm : 2 * K ≤ 2 ^ m) (hKn : 2 * K ≤ 2 ^ (n' + 1)) :
    let N := (n' + 1) + (m + 1) + 0
    let C := Circuit.ofCodes N (ctrlUshiftAnyCodes K m n')
    Circuit.IsOver ClassicalGates C ∧
    (∀ pg ∈ C, SimpleGate pg) ∧
    C.length ≤ 114 * (n' + 1) ∧
    ImplementsWithAncillaBorrowed (n' + 1) (m + 1) 0
      (gateOfUnitary (ctrlOneBlock n' (ushiftMatrix K n'))
        (ctrlOneBlock_mem_unitaryGroup (ushiftMatrix_mem_unitaryGroup K n'))) C := by
  intro N C
  by_cases hn0 : n' = 0
  · subst hn0
    have hC : C = [] := by simp [C, ctrlUshiftAnyCodes]
    have hcls : Circuit.IsOver ClassicalGates C := by rw [hC]; intro g hg; cases hg
    refine ⟨hcls, simple_of_isOver_classical hcls, by rw [hC]; simp, ?_⟩
    rw [implementsWithAncillaBorrowed_iff]
    intro x g
    rw [hC, Circuit.eval_nil]
    symm
    rw [Finset.sum_eq_single x]
    · rw [gateOfUnitary_coe, ofFinMatrix_apply, ctrlOneBlock_apply]
      have hx_lt : (bitsEquivFin 1 x).val < 2 := (bitsEquivFin 1 x).isLt
      by_cases hx0 : (bitsEquivFin 1 x).val < 1
      · simp [hx0]
      · simp only [pow_zero, hx0, ↓reduceDIte, ushiftMatrix_eq, upshiftPowMatrix_apply]
        have hval : (bitsEquivFin 1 x).val - 1 = 0 := by omega
        simp [hval, Nat.mod_one]
    · intro y _ hy
      rw [gateOfUnitary_coe, ofFinMatrix_apply, ctrlOneBlock_apply]
      have hne : bitsEquivFin 1 y ≠ bitsEquivFin 1 x := fun h => hy ((bitsEquivFin 1).injective h)
      have hx_lt : (bitsEquivFin 1 x).val < 2 := (bitsEquivFin 1 x).isLt
      have hy_lt : (bitsEquivFin 1 y).val < 2 := (bitsEquivFin 1 y).isLt
      have hne_val : (bitsEquivFin 1 y).val ≠ (bitsEquivFin 1 x).val :=
        fun h => hne (Fin.ext h)
      simp only [pow_zero]
      by_cases h1 : (bitsEquivFin 1 y).val < 1 <;> by_cases h2 : (bitsEquivFin 1 x).val < 1
      · exfalso; omega
      · simp [h1, hne]
      · simp [h1, h2]
      · exfalso; omega
    · simp
  · have hn_pos : 1 ≤ n' := by omega
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this; simp at hKm; omega
    set k := min m n'
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hkm : k ≤ m := Nat.min_le_left m n'
    have hkn : k ≤ n' := Nat.min_le_right m n'
    have hKm1_lt : K - 1 < 2 ^ k := by
      have h1 : K - 1 < 2 ^ m := by omega
      have h2 : K - 1 < 2 ^ n' := by
        have hp : 2 ^ (n' + 1) = 2 * 2 ^ n' := pow_succ' 2 n'
        omega
      dsimp only [k]
      rcases le_total m n' with hle | hle
      · rwa [Nat.min_eq_left hle]
      · rwa [Nat.min_eq_right hle]
    set sys := List.range n'
    set ctrl := n'
    set anc := (List.range k).map ((n' + 1) + ·)
    set fb := filterBitsList (K - 1) anc
    set b_ext := (n' + 1) + m
    set load := ctrlNotLayerCodes ctrl fb
    have hcodes : ctrlUshiftAnyCodes K m n' = load ++ subMToNCodes anc sys b_ext ++ load := by
      simp [ctrlUshiftAnyCodes, hn0, k, sys, ctrl, anc, fb, b_ext, load]
    have hsys_len : sys.length = n' := List.length_range
    have hanc_len : anc.length = k := by simp [anc]
    have hnd_anc : anc.Nodup :=
      List.Nodup.map (fun _ _ h => by omega) List.nodup_range
    have hsub_fb : List.Sublist fb anc := filterBitsList_sublist (K - 1) anc
    have hnd_fb : fb.Nodup := hnd_anc.sublist hsub_fb
    have hc_nanc : ctrl ∉ anc := by
      simp only [anc, List.mem_map, List.mem_range]; rintro ⟨i, _, hi⟩; omega
    have hc_nfb : ctrl ∉ fb := fun h => hc_nanc (hsub_fb.subset h)
    have hlt_anc : ∀ q ∈ anc, q < N := by
      intro q hq; simp only [anc, List.mem_map, List.mem_range] at hq
      obtain ⟨i, hi, rfl⟩ := hq; dsimp [N]; omega
    have hlt_fb : ∀ q ∈ fb, q < N := fun q hq => hlt_anc q (hsub_fb.subset hq)
    have hnd_sub : (b_ext :: (anc ++ sys)).Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, hnd_anc, List.nodup_range, ?_⟩
      · simp only [List.mem_append, anc, sys, List.mem_map, List.mem_range, not_or]
        exact ⟨by rintro ⟨i, hi, heq⟩; dsimp [b_ext] at heq; omega,
          by intro h; dsimp [b_ext] at h; omega⟩
      · intro a ha b hb hab
        simp only [anc, sys, List.mem_map, List.mem_range] at ha hb
        obtain ⟨i, _, rfl⟩ := ha; omega
    have hlt_sub : ∀ q ∈ b_ext :: (anc ++ sys), q < N := by
      intro q hq
      simp only [List.mem_cons, List.mem_append, anc, sys, List.mem_map, List.mem_range] at hq
      rcases hq with rfl | ⟨i, hi, rfl⟩ | h <;> dsimp [N, b_ext] <;> omega
    have hcls_load : IsClassical N load :=
      ctrlNotLayerCodes_isClassical (by dsimp [N, ctrl]; omega) hc_nfb hlt_fb
    have hcls_sub : IsClassical N (subMToNCodes anc sys b_ext) :=
      subMToNCodes_isClassical (by omega) (by omega) hnd_sub hlt_sub
    have hcls : IsClassical N (ctrlUshiftAnyCodes K m n') := by
      rw [hcodes]; simp only [IsClassical.append]; exact ⟨⟨hcls_load, hcls_sub⟩, hcls_load⟩
    have hover : Circuit.IsOver ClassicalGates C := isOver_ofCodes_classical hcls
    have hlen : C.length ≤ 114 * (n' + 1) := by
      have h1 : C.length ≤ (ctrlUshiftAnyCodes K m n').length := length_ofCodes_le_list _
      have h2 : load.length ≤ k := by
        calc load.length = fb.length := ctrlNotLayerCodes_length ctrl fb
          _ ≤ anc.length := hsub_fb.length_le
          _ = k := hanc_len
      have h3 : (subMToNCodes anc sys b_ext).length ≤ 112 * n' := by
        simpa [hsys_len] using subMToNCodes_length (a := anc) (reg := sys) (b_ext := b_ext)
          (by omega) (by omega)
      rw [hcodes, List.length_append, List.length_append] at h1
      omega
    refine ⟨hover, simple_of_isOver_classical hover, hlen, ?_⟩
    rw [implementsWithAncillaBorrowed_iff]
    intro x g
    rw [Circuit.eval_ofCodes_ket hcls, hcodes, classicalRun_append, classicalRun_append]
    set st := combineRegs x (fun _ : Fin (m + 1) => false) g
    have hctrl_bit : readBit st ctrl = x ⟨n', by omega⟩ := by
      rw [readBit_of_lt _ (by dsimp [N, ctrl]; omega)]
      exact combineRegs_sys x _ g ⟨n', by omega⟩
    have h1_bit : ∀ p : Fin N,
        classicalRun load st p =
          if p.val ∈ fb then st p ^^ x ⟨n', by omega⟩ else st p := fun p => by
      have := classicalRun_ctrlNotLayerCodes hc_nfb hnd_fb hlt_fb st p
      rwa [hctrl_bit] at this
    set st₁ := classicalRun load st
    have hst₁_anc : regVal anc st₁ = if x ⟨n', by omega⟩ then K - 1 else 0 := by
      have hlt_rhs : (if x ⟨n', by omega⟩ then K - 1 else 0) < 2 ^ anc.length := by
        rw [hanc_len]; split_ifs
        · exact hKm1_lt
        · exact Nat.two_pow_pos k
      refine regVal_eq_of_testBit hlt_rhs fun i hi => ?_
      rw [hanc_len] at hi
      have hget : anc.getD i 0 = (n' + 1) + i := by
        simp [anc, List.getD_eq_getElem?_getD, hi]
      have hq_lt : (n' + 1) + i < N := by dsimp [N]; omega
      rw [hget, readBit_of_lt _ hq_lt, h1_bit ⟨(n' + 1) + i, hq_lt⟩]
      have hst_i : st ⟨(n' + 1) + i, hq_lt⟩ = false := combineRegs_anc x _ g ⟨i, by omega⟩
      have hmem : (n' + 1) + i ∈ fb ↔ (K - 1).testBit i = true := by
        rw [mem_filterBitsList_iff (K - 1) anc]
        constructor
        · rintro ⟨j, hj, hjget, htb⟩
          rw [hanc_len] at hj
          have hjval : anc.getD j 0 = (n' + 1) + j := by
            simp [anc, List.getD_eq_getElem?_getD, hj]
          have : j = i := by omega
          rwa [← this]
        · intro htb
          exact ⟨i, by omega, hget, htb⟩
      rw [hst_i]
      cases x ⟨n', by omega⟩
      · simp
      · simp only [Bool.false_xor, ↓reduceIte]
        by_cases htb : (K - 1).testBit i = true
        · simp [hmem.mpr htb, htb]
        · have hnf : (n' + 1) + i ∉ fb := fun h => htb (hmem.mp h)
          simp [hnf, htb]
    have hst₁_sys : regVal sys st₁ = regVal sys st := by
      refine regVal_congr fun q hq => ?_
      simp only [sys, List.mem_range] at hq
      rw [readBit_of_lt _ (by dsimp [N]; omega), readBit_of_lt _ (by dsimp [N]; omega), h1_bit]
      have hnot : q ∉ fb := fun hmem => by
        have hw_anc := hsub_fb.subset hmem
        simp only [anc, List.mem_map, List.mem_range] at hw_anc
        obtain ⟨i, _, rfl⟩ := hw_anc; omega
      simp [hnot]
    set st₂ := classicalRun (subMToNCodes anc sys b_ext) st₁
    obtain ⟨h2_sys, h2_out⟩ := classicalRun_subMToNCodes (by omega) (by omega) hnd_sub hlt_sub st₁
    change regVal sys st₂ =
      (regVal sys st₁ + 2 ^ sys.length - regVal anc st₁) % 2 ^ sys.length at h2_sys
    change ∀ q, q ∉ sys → readBit st₂ q = readBit st₁ q at h2_out
    have hst₂_ctrl : readBit st₂ ctrl = x ⟨n', by omega⟩ := by
      have hc_nsys : ctrl ∉ sys := by simp [sys, ctrl]
      rw [h2_out ctrl hc_nsys, readBit_of_lt _ (by dsimp [N, ctrl]; omega), h1_bit]
      simp [hc_nfb, st, ctrl, combineRegs_sys x _ g ⟨n', by omega⟩]
    have h3_bit : ∀ p : Fin N,
        classicalRun load st₂ p =
          if p.val ∈ fb then st₂ p ^^ x ⟨n', by omega⟩ else st₂ p := fun p => by
      have := classicalRun_ctrlNotLayerCodes hc_nfb hnd_fb hlt_fb st₂ p
      rwa [hst₂_ctrl] at this
    set targetLo := if x ⟨n', by omega⟩ then (regVal sys st + 2 ^ n' - (K - 1)) % 2 ^ n'
      else regVal sys st
    have hreg_lt : regVal sys st < 2 ^ n' := by simpa [hsys_len] using regVal_lt sys st
    have htargetLo_lt : targetLo < 2 ^ n' := by
      dsimp only [targetLo]; split_ifs
      · exact Nat.mod_lt _ (Nat.two_pow_pos n')
      · exact hreg_lt
    have hst₂_sys : regVal sys st₂ = targetLo := by
      rw [h2_sys, hsys_len, hst₁_sys, hst₁_anc]
      dsimp only [targetLo]
      cases x ⟨n', by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right,
          Nat.mod_eq_of_lt hreg_lt]
      · simp
    let y : Fin (n' + 1) → Bool := natToBits (n' + 1)
      (targetLo + if x ⟨n', by omega⟩ then 2 ^ n' else 0)
    have hy_lt : targetLo + (if x ⟨n', by omega⟩ then 2 ^ n' else 0) < 2 ^ (n' + 1) := by
      have hp : 2 ^ (n' + 1) = 2 ^ n' + 2 ^ n' := by rw [pow_succ', two_mul]
      cases x ⟨n', by omega⟩ <;> simp <;> omega
    have hy_val : bitsToNat y = targetLo + if x ⟨n', by omega⟩ then 2 ^ n' else 0 :=
      bitsToNat_natToBits_of_lt hy_lt
    have hx_split : bitsToNat x = regVal sys st + if x ⟨n', by omega⟩ then 2 ^ n' else 0 := by
      rw [bitsToNat_succ_last (n := n')]
      have hlo : bitsToNat (fun i : Fin n' => x i.castSucc) = regVal sys st := by
        symm
        refine regVal_eq_of_testBit (by rw [hsys_len]; exact bitsToNat_lt _) fun i hi => ?_
        rw [hsys_len] at hi
        have hget : sys.getD i 0 = i := by simp [sys, List.getD_eq_getElem?_getD, hi]
        rw [hget, readBit_of_lt _ (by dsimp [N]; omega), testBit_bitsToNat _ ⟨i, hi⟩]
        exact combineRegs_sys x _ g ⟨i, by omega⟩
      rw [hlo]
      have hlast : x (Fin.last n') = x ⟨n', by omega⟩ := rfl
      rw [hlast]
    have hrun_eq : classicalRun load st₂ = combineRegs y (fun _ : Fin (m + 1) => false) g := by
      funext p
      by_cases hp : p.val < n'
      · have hp_not : p.val ∉ fb := fun hmem => by
          have hw_anc := hsub_fb.subset hmem
          simp only [anc, List.mem_map, List.mem_range] at hw_anc
          obtain ⟨i, _, hi⟩ := hw_anc; omega
        rw [h3_bit p]
        simp only [hp_not, ↓reduceIte]
        have hst2_p : st₂ p = targetLo.testBit p.val := by
          have htb := regVal_testBit sys st₂ p.val (by simp [sys, hp])
          have hget : sys.getD p.val 0 = p.val := by simp [sys, List.getD_eq_getElem?_getD, hp]
          rw [hget, readBit_of_lt _ p.isLt, hst₂_sys] at htb
          exact htb.symm
        rw [hst2_p, combineRegs_sys y _ g ⟨p.val, by omega⟩]
        dsimp only [y]
        rw [natToBits_apply]
        cases x ⟨n', by omega⟩
        · simp
        · simp only [↓reduceIte]
          have hdiv :
              (targetLo + 2 ^ n') / 2 ^ p.val = targetLo / 2 ^ p.val + 2 ^ (n' - p.val) := by
            have hpow : 2 ^ n' = 2 ^ p.val * 2 ^ (n' - p.val) := by
              rw [← pow_add, show p.val + (n' - p.val) = n' by omega]
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos p.val)]
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            hdiv, Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
          obtain ⟨q, hq⟩ := dvd_pow_self 2 (show n' - p.val ≠ 0 by omega)
          rw [hq, Nat.add_mul_mod_self_left]
      · have hp_nsys : p.val ∉ sys := by simp [sys, hp]
        have hst2_eq : st₂ p = st₁ p := by
          have := h2_out p.val hp_nsys
          rwa [readBit_of_lt _ p.isLt, readBit_of_lt _ p.isLt] at this
        rw [h3_bit p, hst2_eq, h1_bit p]
        have hid : (if p.val ∈ fb then ((if p.val ∈ fb then st p ^^ x ⟨n', by omega⟩
            else st p) ^^ x ⟨n', by omega⟩) else (if p.val ∈ fb then st p ^^ x ⟨n', by omega⟩
            else st p)) = st p := by
          split_ifs
          · rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · rfl
        rw [hid]
        by_cases hpn : p.val = n'
        · have hp_eq : p = ⟨n', by dsimp [N]; omega⟩ := Fin.ext hpn
          dsimp only [st]
          rw [hp_eq, combineRegs_sys x _ g ⟨n', by omega⟩, combineRegs_sys y _ g ⟨n', by omega⟩]
          have hy_n : y ⟨n', by omega⟩ = x ⟨n', by omega⟩ := by
            rw [← testBit_bitsToNat y ⟨n', by omega⟩, hy_val, Nat.testBit,
              Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
            cases x ⟨n', by omega⟩
            · simp [Nat.div_eq_of_lt htargetLo_lt]
            · simp only [↓reduceIte]
              rw [Nat.add_div_right _ (Nat.two_pow_pos n'), Nat.div_eq_of_lt htargetLo_lt]; rfl
          exact hy_n.symm
        · let idx : Fin (m + 1) := ⟨p.val - (n' + 1), by dsimp [N] at p ⊢; omega⟩
          have hp_eq : p = ⟨(n' + 1) + idx.val, by dsimp [N, idx]; omega⟩ :=
            Fin.ext (by dsimp [idx]; omega)
          dsimp only [st]
          rw [hp_eq, combineRegs_anc, combineRegs_anc]
    rw [hrun_eq]
    symm
    have hK_lt_2n : K - 1 < 2 ^ n' :=
      lt_of_lt_of_le hKm1_lt (Nat.pow_le_pow_right (by norm_num) hkn)
    rw [Finset.sum_eq_single y]
    · cases hxn : x ⟨n', by omega⟩
      · have hy_eq : bitsToNat y = regVal sys st := by simp [hy_val, targetLo, hxn]
        have hx_eq : bitsToNat x = regVal sys st := by simp [hx_split, hxn]
        simp only [gateOfUnitary_coe, ofFinMatrix_apply, ctrlOneBlock_apply,
          bitsEquivFin_apply_val, hy_eq, hreg_lt, ↓reduceDIte]
        have hfin : bitsEquivFin (n' + 1) y = bitsEquivFin (n' + 1) x := by
          apply Fin.ext
          rw [bitsEquivFin_apply_val, bitsEquivFin_apply_val, hy_eq, hx_eq]
        simp [hfin]
      · have hy_eq : bitsToNat y = targetLo + 2 ^ n' := by simp [hy_val, hxn]
        have hx_eq : bitsToNat x = regVal sys st + 2 ^ n' := by simp [hx_split, hxn]
        have hny : ¬ (targetLo + 2 ^ n' < 2 ^ n') := by omega
        have hnx : ¬ (regVal sys st + 2 ^ n' < 2 ^ n') := by omega
        simp only [gateOfUnitary_coe, ofFinMatrix_apply, ctrlOneBlock_apply,
          bitsEquivFin_apply_val, hy_eq, hx_eq, hny, hnx, ↓reduceDIte, ushiftMatrix_eq,
          upshiftPowMatrix_apply, Nat.add_sub_cancel]
        have hlo_eq : targetLo = (regVal sys st + 2 ^ n' - (K - 1)) % 2 ^ n' := by
          simp [targetLo, hxn]
        have hcheck : regVal sys st = (targetLo + (K - 1)) % 2 ^ n' := by
          rw [hlo_eq, Nat.mod_add_mod,
            show regVal sys st + 2 ^ n' - (K - 1) + (K - 1) = regVal sys st + 2 ^ n' by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hreg_lt]
        simp [hcheck]
    · intro z _ hz
      have hzero : ctrlOneBlock n' (ushiftMatrix K n') (bitsEquivFin (n' + 1) z)
          (bitsEquivFin (n' + 1) x) = 0 := by
        cases hxn : x ⟨n', by omega⟩
        · have hx_eq : bitsToNat x = regVal sys st := by simp [hx_split, hxn]
          simp only [ctrlOneBlock_apply, bitsEquivFin_apply_val, hx_eq, hreg_lt, ↓reduceDIte]
          split_ifs with hz_lt heq
          · exfalso; apply hz
            have hy_eq : bitsToNat y = regVal sys st := by simp [hy_val, targetLo, hxn]
            have hzx : bitsToNat z = bitsToNat x := by
              have := congrArg Fin.val heq; simpa [bitsEquivFin_apply_val] using this
            rw [← natToBits_bitsToNat z, ← natToBits_bitsToNat y, hzx, hx_eq, hy_eq]
          · rfl
          · rfl
        · have hx_eq : bitsToNat x = regVal sys st + 2 ^ n' := by simp [hx_split, hxn]
          have hnx : ¬ (regVal sys st + 2 ^ n' < 2 ^ n') := by omega
          simp only [ctrlOneBlock_apply, bitsEquivFin_apply_val, hx_eq, hnx, ↓reduceDIte]
          split_ifs with hz_lt heq
          · exfalso
            have hzx : bitsToNat z = bitsToNat x := by
              have := congrArg Fin.val heq; simpa [bitsEquivFin_apply_val] using this
            omega
          · rfl
          · rw [ushiftMatrix_eq, upshiftPowMatrix_apply]
            simp only [Nat.add_sub_cancel]
            have hne : regVal sys st ≠ (bitsToNat z - 2 ^ n' + (K - 1)) % 2 ^ n' := by
              intro heq'; apply hz
              have hz_ge : 2 ^ n' ≤ bitsToNat z := Nat.le_of_not_lt hz_lt
              have hz_lt2 : bitsToNat z < 2 ^ n' + 2 ^ n' := by
                have := bitsToNat_lt z; rwa [pow_succ', two_mul] at this
              have hsub_eq :
                  bitsToNat z - 2 ^ n' = (regVal sys st + 2 ^ n' - (K - 1)) % 2 ^ n' := by
                have h1 : (bitsToNat z - 2 ^ n' + (K - 1) + (2 ^ n' - (K - 1))) % 2 ^ n' =
                    (regVal sys st + (2 ^ n' - (K - 1))) % 2 ^ n' := by
                  rw [Nat.add_mod (bitsToNat z - 2 ^ n' + (K - 1)), ← heq', Nat.add_mod_mod]
                rw [show bitsToNat z - 2 ^ n' + (K - 1) + (2 ^ n' - (K - 1)) =
                    (bitsToNat z - 2 ^ n') + 2 ^ n' by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : bitsToNat z - 2 ^ n' < 2 ^ n'),
                  show regVal sys st + (2 ^ n' - (K - 1)) =
                    regVal sys st + 2 ^ n' - (K - 1) by omega] at h1
                exact h1
              have hy_eq : bitsToNat y = (regVal sys st + 2 ^ n' - (K - 1)) % 2 ^ n' + 2 ^ n' := by
                simp [hy_val, targetLo, hxn]
              rw [← natToBits_bitsToNat z, ← natToBits_bitsToNat y]
              congr 1; omega
            simp [hne]
      rw [gateOfUnitary_coe, ofFinMatrix_apply, hzero, zero_smul]
    · simp

end Papers.arxiv_2309_09350
