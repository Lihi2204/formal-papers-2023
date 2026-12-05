module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora Ramacciotti, Andreea-Iulia
   Lefterovici, Antonio F. Rotundo, "A simple quantum algorithm to efficiently prepare sparse
   states", arXiv:2310.19309, https://arxiv.org/abs/2310.19309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Input
public import Mathlib.GroupTheory.Perm.List
public import Papers.arxiv_2310_19309.MultiControlled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Implementing Permutation Matrices via Cycle Circuits (Appendix B)

Formalization of Appendix B (`sec:permutations`, `alg:cycle`, `eq:cost_perm`, `main.tex:564-628`)
of Ramacciotti, Lefterovici, and Rotundo (`arXiv:2310.19309`).

## Main definitions

* `cycleWires`, `cycleDataEmb`, `cycleFlagWire`, `cycleWorkEmb`: wire layout for implementing
  cycles on `n` data qubits using `1` flag ancilla and `n - 1` clean work ancillas.
* `xorDeltaCircuit`: controlled bitwise-XOR circuit implementing
  `ctrl_a-(⨂_{l=0}^{n-1} X^{Δ_l})` with `|u ⊕ v| = hammingDist u v` CNOT gates.
* `cycleCircuitLiteral`: literal `M`-iteration loop of Algorithm 7 (`alg:cycle`,
  `main.tex:585-604`), omitting the final `(M + 1)`-th ancilla uncomputation step.
* `cycleCircuit`: repaired `(M + 1)`-step cycle circuit matching the `M + 1` ancilla-flip count
  of `main.tex:609` and `eq:cost_perm` (`main.tex:620-625`).
* `cycleCostEq8`: exact weighted cost formula of `eq:cost_perm` (`main.tex:621-622`).
* `permCircuit`, `permOfCycles`: composition of cycle circuits for a cycle decomposition
  `σ = c_0 c_1 ⋯ c_{n_c - 1}`.

## Main results

* `cycleCircuitLiteral_leaves_ancilla_one`, `cycleCircuitLiteral_fig8_counterexample`: formal
  witnesses (including the Fig. 8 example `n = 3, c = (0, 1, 2)`) that the literal `M`-step
  loop leaves `|x_{M-1}, 0⟩ ↦ |x_0, 1⟩` with an un-uncomputed ancilla.
* `cycleCircuit_eval_ket`, `cycleCircuit_eval_embedState`: exact unitary correctness of the
  repaired `(M + 1)`-step `cycleCircuit` implementing `c.formPerm` with all ancillas restored
  to `|0⟩`.
* `cycleCircuit_toffoliCount`, `cycleCircuit_cnotCount`, `cycleCircuit_oneQubitCount`,
  `cycleCircuit_weightedCost_le_eq8`, `cycleCostEq8_le_linear`, `cycleCircuit_length_le`: exact
  gate counts and `O(M n)` scaling matching `eq:cost_perm` (`main.tex:620-627`).
* `permCircuit_eval_ket`, `permCircuit_length_le`: correctness and `O((∑ M_k) n)` gate complexity
  for cycle-decomposed permutations.
-/

public section

namespace Papers.arxiv_2310_19309

open Cslib.Quantum Finset

/-! ### Wire layout for `n`-qubit cycle circuits -/

/-- Total qubits used by the `n`-qubit cycle circuit: `n` data qubits, `1` flag ancilla, and
`n - 1` clean work ancillas for multi-controlled NOT gates. -/
abbrev cycleWires (n : ℕ) : ℕ := n + 1 + (n - 1)

/-- Embedding of the `n` data qubits into wires `0, …, n - 1` of `cycleWires n`. -/
def cycleDataEmb (n : ℕ) : Fin n ↪ Fin (cycleWires n) :=
  ⟨fun i => ⟨i.val, by dsimp only [cycleWires]; omega⟩,
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem cycleDataEmb_apply_val (n : ℕ) (i : Fin n) : (cycleDataEmb n i).val = i.val := by rfl

/-- Wire index `n` of the flag ancilla `|a⟩` in `cycleWires n`. -/
def cycleFlagWire (n : ℕ) : Fin (cycleWires n) :=
  ⟨n, by dsimp only [cycleWires]; omega⟩

/-- Embedding of the `n - 1` work ancillas into wires `n + 1, …, n + (n - 1)` of `cycleWires n`. -/
def cycleWorkEmb (n : ℕ) : Fin (n - 1) ↪ Fin (cycleWires n) :=
  ⟨fun j => ⟨n + 1 + j.val, by dsimp only [cycleWires]; omega⟩,
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem cycleDataEmb_ne_flag (n : ℕ) (i : Fin n) : cycleDataEmb n i ≠ cycleFlagWire n := by
  intro h
  have := congrArg Fin.val h
  change i.val = n at this
  omega

theorem cycleWorkEmb_ne_flag (n : ℕ) (j : Fin (n - 1)) : cycleWorkEmb n j ≠ cycleFlagWire n := by
  intro h
  have := congrArg Fin.val h
  change n + 1 + j.val = n at this
  omega

theorem cycleDataEmb_ne_work (n : ℕ) (i : Fin n) (j : Fin (n - 1)) :
    cycleDataEmb n i ≠ cycleWorkEmb n j := by
  intro h
  have := congrArg Fin.val h
  change i.val = n + 1 + j.val at this
  omega

/-- Basis bit string with `y` on the `n` data qubits, `a` on the flag ancilla, and `false` on
all `n - 1` work ancillas. -/
def cycleBasis (n : ℕ) (y : Fin n → Bool) (a : Bool) : Fin (cycleWires n) → Bool :=
  fun q =>
    if h : q.val < n then y ⟨q.val, h⟩
    else if q.val = n then a
    else false

theorem cycleBasis_apply (n : ℕ) (y : Fin n → Bool) (a : Bool) (q : Fin (cycleWires n)) :
    cycleBasis n y a q =
      if h : q.val < n then y ⟨q.val, h⟩
      else if q.val = n then a
      else false := by rfl

@[simp]
theorem cycleBasis_data (n : ℕ) (y : Fin n → Bool) (a : Bool) (i : Fin n) :
    cycleBasis n y a (cycleDataEmb n i) = y i := by
  rw [cycleBasis, dite_eq_left (show (cycleDataEmb n i).val < n from i.isLt)]
  rfl

@[simp]
theorem cycleBasis_flag (n : ℕ) (y : Fin n → Bool) (a : Bool) :
    cycleBasis n y a (cycleFlagWire n) = a := by
  simp [cycleBasis, cycleFlagWire]

@[simp]
theorem cycleBasis_work (n : ℕ) (y : Fin n → Bool) (a : Bool) (j : Fin (n - 1)) :
    cycleBasis n y a (cycleWorkEmb n j) = false := by
  have h1 : ¬((cycleWorkEmb n j).val < n) := by change ¬(n + 1 + j.val < n); omega
  have h2 : ¬((cycleWorkEmb n j).val = n) := by change ¬(n + 1 + j.val = n); omega
  rw [cycleBasis, dite_eq_right h1, ite_eq_right h2]

theorem cycleBasis_false_eq_glue (n : ℕ) (y : Fin n → Bool) :
    cycleBasis n y false = glue (cycleDataEmb n) y (fun _ => false) := by
  funext q
  by_cases hq : q.val < n
  · have heq : q = cycleDataEmb n ⟨q.val, hq⟩ := Fin.ext rfl
    conv_lhs => rw [heq, cycleBasis_data]
    conv_rhs => rw [heq, glue_apply_emb]
  · rw [cycleBasis, dite_eq_right hq, glue_of_not]
    · split_ifs <;> rfl
    · intro i hi
      have := congrArg Fin.val hi
      change i.val = q.val at this
      omega

theorem update_cycleBasis_flag (n : ℕ) (y : Fin n → Bool) (a b : Bool) :
    Function.update (cycleBasis n y a) (cycleFlagWire n) b = cycleBasis n y b := by
  funext q
  by_cases hq : q = cycleFlagWire n
  · subst hq; simp
  · rw [Function.update_of_ne hq, cycleBasis, cycleBasis]
    have hne : q.val ≠ n := fun h => hq (Fin.ext h)
    split_ifs <;> rfl

/-! ### Controlled bitwise-XOR circuit `ctrl_a-(⨂ X^{Δ_l})` -/

/-- Conditioned on `cycleFlagWire n = true`, applies `X` to every data qubit `l` where `u l ≠ v l`
(`main.tex:575`, `main.tex:597`). Uses exactly `hammingDist u v` CNOT gates. -/
noncomputable def xorDeltaCircuit (n : ℕ) (u v : Fin n → Bool) : Circuit (cycleWires n) :=
  ((List.finRange n).filter fun l => u l != v l).map fun l =>
    placeCnot (cycleFlagWire n) (cycleDataEmb n l) (cycleDataEmb_ne_flag n l).symm

theorem xorDeltaCircuit_isOver (n : ℕ) (u v : Fin n → Bool) :
    (xorDeltaCircuit n u v).IsOver ElementaryGateSet := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨l, _, rfl⟩
  exact placeCnot_mem_elementary ..

@[simp]
theorem xorDeltaCircuit_toffoliCount (n : ℕ) (u v : Fin n → Bool) :
    toffoliCount (xorDeltaCircuit n u v) = 0 := by
  rw [xorDeltaCircuit]
  exact toffoliCount_map_eq_zero _ _ (fun _ _ => by simp)

@[simp]
theorem xorDeltaCircuit_oneQubitCount (n : ℕ) (u v : Fin n → Bool) :
    oneQubitCount (xorDeltaCircuit n u v) = 0 := by
  rw [xorDeltaCircuit]
  exact oneQubitCount_map_eq_zero _ _ (fun _ _ => by simp)

theorem xorDeltaCircuit_cnotCount (n : ℕ) (u v : Fin n → Bool) :
    cnotCount (xorDeltaCircuit n u v) = hammingDist u v := by
  rw [xorDeltaCircuit, cnotCount_map_eq_length _ _ (fun _ _ => placeCnot_arity ..)]
  have hnd : ((List.finRange n).filter fun l => u l != v l).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd, hammingDist]
  congr 1
  ext l
  simp

private lemma eval_list_cnot_from_flag {n : ℕ} (ls : List (Fin n)) (hnd : ls.Nodup)
    (y : Fin n → Bool) (a : Bool) :
    Circuit.eval (ls.map fun l => placeCnot (cycleFlagWire n) (cycleDataEmb n l)
        (cycleDataEmb_ne_flag n l).symm) (ket (cycleBasis n y a)) =
      ket (cycleBasis n (fun l => if l ∈ ls then y l ^^ a else y l) a) := by
  induction ls generalizing y with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨hl, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, Circuit.eval_cons, eval_placeCnot_ket, cycleBasis_data, cycleBasis_flag]
    have hupd : Function.update (cycleBasis n y a) (cycleDataEmb n l) (y l ^^ a) =
        cycleBasis n (Function.update y l (y l ^^ a)) a := by
      funext q
      by_cases hq : q = cycleDataEmb n l
      · subst hq; simp
      · rw [Function.update_of_ne hq, cycleBasis, cycleBasis]
        split_ifs with hlt
        · have hne : (⟨q.val, hlt⟩ : Fin n) ≠ l := fun h => by
            have hval : q.val = l.val := congrArg Fin.val h
            exact hq (Fin.ext hval)
          rw [Function.update_of_ne hne]
        · rfl
        · rfl
    rw [hupd, ih hnd']
    congr 2
    funext i
    by_cases hil : i = l
    · subst hil; simp [hl]
    · simp [hil]

theorem xorDeltaCircuit_eval_cycleBasis (n : ℕ) (u v y : Fin n → Bool) (a : Bool) :
    (xorDeltaCircuit n u v).eval (ket (cycleBasis n y a)) =
      ket (cycleBasis n (if a then fun l => y l ^^ (u l ^^ v l) else y) a) := by
  have hnd : ((List.finRange n).filter fun l => u l != v l).Nodup :=
    (List.nodup_finRange n).filter _
  rw [xorDeltaCircuit, eval_list_cnot_from_flag _ hnd]
  congr 2
  funext l
  cases a
  · simp
  · have hmem : l ∈ (List.finRange n).filter (fun l => u l != v l) ↔ u l ≠ v l := by
      simp
    by_cases huv : u l = v l
    · simp [hmem, huv]
    · rw [ite_eq_left (hmem.mpr huv), Bool.xor_true]
      cases hu : u l <;> cases hv : v l <;> simp_all

/-! ### Cycle circuit: literal Algorithm 7 vs repaired `(M + 1)`-step circuit -/

/-- One iteration `k` of Algorithm 7 (`alg:cycle`, `main.tex:592-599`):
flip flag ancilla conditioned on `y = u`, then XOR data with `u ⊕ v` conditioned on `a = 1`. -/
noncomputable def cycleStepCircuit (n : ℕ) (u v : Fin n → Bool) : Circuit (cycleWires n) :=
  multiCtrlNotCircuit n (cycleDataEmb n) (cycleFlagWire n) (cycleWorkEmb n)
      (cycleDataEmb_ne_flag n) (cycleWorkEmb_ne_flag n) (cycleDataEmb_ne_work n) u ++
    xorDeltaCircuit n u v

theorem cycleStepCircuit_isOver (n : ℕ) (u v : Fin n → Bool) :
    (cycleStepCircuit n u v).IsOver ElementaryGateSet :=
  isOver_elementary_append (multiCtrlNotCircuit_isOver n _ _ _ _ _ _ _)
    (xorDeltaCircuit_isOver n u v)

/-- Classical basis transition of `cycleStepCircuit n u v` on `(y, a)`. -/
def cycleStepFun {n : ℕ} (u v y : Fin n → Bool) (a : Bool) : (Fin n → Bool) × Bool :=
  let a' := a ^^ decide (y = u)
  let y' := if a' then fun l => y l ^^ (u l ^^ v l) else y
  (y', a')

theorem cycleStepCircuit_eval_cycleBasis (n : ℕ) (u v y : Fin n → Bool) (a : Bool) :
    (cycleStepCircuit n u v).eval (ket (cycleBasis n y a)) =
      ket (cycleBasis n (cycleStepFun u v y a).1 (cycleStepFun u v y a).2) := by
  rw [cycleStepCircuit, Circuit.eval_append,
    multiCtrlNotCircuit_eval_ket _ _ _ _ _ _ _ _ _ (cycleBasis_work n y a),
    cycleBasis_flag]
  have hdec : decide (∀ i : Fin n, cycleBasis n y a (cycleDataEmb n i) = u i) = decide (y = u) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun h => funext fun i => by simpa using h i, fun h i => by simpa using congrFun h i⟩
  rw [hdec, update_cycleBasis_flag, xorDeltaCircuit_eval_cycleBasis]
  rfl

private lemma cycleStepFun_match_false {n : ℕ} (u v : Fin n → Bool) :
    cycleStepFun u v u false = (v, true) := by
  simp only [cycleStepFun, decide_true, Bool.false_xor, ↓reduceIte, Prod.mk.injEq, and_true]
  funext l
  cases u l <;> cases v l <;> rfl

private lemma cycleStepFun_match_true {n : ℕ} (u v : Fin n → Bool) :
    cycleStepFun u v u true = (u, false) := by
  simp [cycleStepFun]

private lemma cycleStepFun_ne_false {n : ℕ} {u v y : Fin n → Bool} (h : y ≠ u) :
    cycleStepFun u v y false = (y, false) := by
  simp [cycleStepFun, h]

/-- First `j` iterations (`k = 0, …, j - 1`) of the Algorithm 7 loop for a cycle `c`. -/
noncomputable def cycleLoopPrefix {n : ℕ} (c : List (Fin n → Bool)) (hc : 0 < c.length) :
    ∀ j : ℕ, j ≤ c.length → Circuit (cycleWires n)
  | 0, _ => []
  | j + 1, hj =>
    cycleLoopPrefix c hc j (by omega) ++
      cycleStepCircuit n (c[j]'(by omega)) (c[(j + 1) % c.length]'(Nat.mod_lt _ hc))

/-- Literal `M`-iteration loop of Algorithm 7 (`alg:cycle`, `main.tex:585-604`), without the
final `(M + 1)`-th ancilla uncomputation step. -/
noncomputable def cycleCircuitLiteral {n : ℕ} (c : List (Fin n → Bool)) : Circuit (cycleWires n) :=
  if hc : 0 < c.length then cycleLoopPrefix c hc c.length le_rfl else []

/-- Repaired `(M + 1)`-step cycle circuit (`alg:cycle` + final ancilla uncomputation on `x_M ≡ x_0`
matching `main.tex:609` and `eq:cost_perm`, `main.tex:621`). -/
noncomputable def cycleCircuit {n : ℕ} (c : List (Fin n → Bool)) : Circuit (cycleWires n) :=
  match c with
  | [] => []
  | x₀ :: rest =>
    cycleLoopPrefix (x₀ :: rest) (by simp) (x₀ :: rest).length le_rfl ++
      multiCtrlNotCircuit n (cycleDataEmb n) (cycleFlagWire n) (cycleWorkEmb n)
        (cycleDataEmb_ne_flag n) (cycleWorkEmb_ne_flag n) (cycleDataEmb_ne_work n) x₀

private lemma cycleLoopPrefix_isOver {n : ℕ} (c : List (Fin n → Bool)) (hc : 0 < c.length) :
    ∀ (j : ℕ) (hj : j ≤ c.length), (cycleLoopPrefix c hc j hj).IsOver ElementaryGateSet
  | 0, _ => fun _ h => (List.not_mem_nil h).elim
  | j + 1, hj =>
    isOver_elementary_append (cycleLoopPrefix_isOver c hc j (by omega))
      (cycleStepCircuit_isOver n _ _)

theorem cycleCircuit_isOver {n : ℕ} (c : List (Fin n → Bool)) :
    (cycleCircuit c).IsOver ElementaryGateSet := by
  cases c with
  | nil => intro _ h; exact (List.not_mem_nil h).elim
  | cons x₀ rest =>
    exact isOver_elementary_append (cycleLoopPrefix_isOver (x₀ :: rest) (by simp) _ le_rfl)
      (multiCtrlNotCircuit_isOver n _ _ _ _ _ _ _)

private lemma cycleLoopPrefix_eval_notMem {n : ℕ} (c : List (Fin n → Bool)) (hc : 0 < c.length)
    {y : Fin n → Bool} (hy : y ∉ c) :
    ∀ (j : ℕ) (hj : j ≤ c.length),
      (cycleLoopPrefix c hc j hj).eval (ket (cycleBasis n y false)) =
        ket (cycleBasis n y false)
  | 0, _ => by simp [cycleLoopPrefix]
  | j + 1, hj => by
    rw [cycleLoopPrefix, Circuit.eval_append, cycleLoopPrefix_eval_notMem c hc hy j (by omega),
      cycleStepCircuit_eval_cycleBasis]
    have hne : y ≠ c[j]'(by omega) := fun h => hy (h ▸ List.getElem_mem (by omega))
    rw [cycleStepFun_ne_false hne]

private lemma cycleLoopPrefix_eval_getElem {n : ℕ} (c : List (Fin n → Bool)) (hnd : c.Nodup)
    (hc : 0 < c.length) {m : ℕ} (hm : m < c.length) :
    ∀ (j : ℕ) (hj : j ≤ c.length),
      (cycleLoopPrefix c hc j hj).eval (ket (cycleBasis n (c[m]'hm) false)) =
        if j ≤ m then ket (cycleBasis n (c[m]'hm) false)
        else if j = m + 1 then ket (cycleBasis n (c[(m + 1) % c.length]'(Nat.mod_lt _ hc)) true)
        else ket (cycleBasis n (c[(m + 1) % c.length]'(Nat.mod_lt _ hc)) false)
  | 0, _ => by simp [cycleLoopPrefix]
  | j + 1, hj => by
    rw [cycleLoopPrefix, Circuit.eval_append,
      cycleLoopPrefix_eval_getElem c hnd hc hm j (by omega)]
    by_cases hjm : j < m
    · have h1 : j ≤ m := Nat.le_of_lt hjm
      have h2 : j + 1 ≤ m := hjm
      rw [ite_eq_left h1, ite_eq_left h2, cycleStepCircuit_eval_cycleBasis]
      have hne : c[m]'hm ≠ c[j]'(by omega) := fun h =>
        Nat.ne_of_gt hjm ((List.Nodup.getElem_inj_iff hnd).mp h)
      rw [cycleStepFun_ne_false hne]
    · by_cases hjeq : j = m
      · subst hjeq
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left rfl,
          cycleStepCircuit_eval_cycleBasis, cycleStepFun_match_false]
      · by_cases hj1 : j = m + 1
        · subst hj1
          have hmod : (m + 1) % c.length = m + 1 := Nat.mod_eq_of_lt (by omega)
          rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
            ite_eq_right (by omega), cycleStepCircuit_eval_cycleBasis]
          simp only [hmod]
          rw [cycleStepFun_match_true]
        · have hgt : m + 1 < j := by omega
          have hmod : (m + 1) % c.length = m + 1 := Nat.mod_eq_of_lt (by omega)
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), cycleStepCircuit_eval_cycleBasis]
          have hne : c[(m + 1) % c.length]'(Nat.mod_lt _ hc) ≠ c[j]'(by omega) := by
            simp only [hmod]
            intro h
            have := (List.Nodup.getElem_inj_iff hnd).mp h
            omega
          rw [cycleStepFun_ne_false hne]

/-- Formalization note witness (`alg:cycle`, `main.tex:585-604`): for any nodup cycle
`c = [x_0, …, x_{M-1}]` of length `M ≥ 1`, the literal `M`-step loop leaves the last element
mapped to `|x_0⟩` with the flag ancilla still in `|1⟩` (`true`), not `|0⟩`. -/
theorem cycleCircuitLiteral_leaves_ancilla_one {n : ℕ} (c : List (Fin n → Bool))
    (hnd : c.Nodup) (hc : 0 < c.length) :
    (cycleCircuitLiteral c).eval (ket (cycleBasis n (c[c.length - 1]'(by omega)) false)) =
      ket (cycleBasis n (c[0]'hc) true) := by
  rw [cycleCircuitLiteral, dite_eq_left hc,
    cycleLoopPrefix_eval_getElem c hnd hc (by omega) c.length le_rfl]
  have hnotle : ¬(c.length ≤ c.length - 1) := by omega
  have heq : c.length = c.length - 1 + 1 := by omega
  have hmod : (c.length - 1 + 1) % c.length = 0 := by rw [← heq, Nat.mod_self]
  rw [ite_eq_right hnotle, ite_eq_left heq]
  simp only [hmod]

/-- Concrete Fig. 8 counterexample (`main.tex:576-604`): on `n = 3`, `c = (0, 1, 2)`, the literal
3-step Algorithm 7 loop maps `|2, 0_flag, 0_work⟩` to `|0, 1_flag, 0_work⟩`, failing to uncompute
the flag ancilla. -/
theorem cycleCircuitLiteral_fig8_counterexample :
    let c : List (Fin 3 → Bool) := [natToBits 3 0, natToBits 3 1, natToBits 3 2]
    (cycleCircuitLiteral c).eval (ket (cycleBasis 3 (natToBits 3 2) false)) =
      ket (cycleBasis 3 (natToBits 3 0) true) ∧
      ket (cycleBasis 3 (natToBits 3 0) true) ≠ ket (cycleBasis 3 (natToBits 3 0) false) := by
  dsimp only
  set c : List (Fin 3 → Bool) := [natToBits 3 0, natToBits 3 1, natToBits 3 2]
  have hnd : c.Nodup := by
    simp only [c, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h; have := congrArg bitsToNat h; simp at this
    · intro h; have := congrArg bitsToNat h; simp at this
    · intro h; have := congrArg bitsToNat h; simp at this
  refine ⟨cycleCircuitLiteral_leaves_ancilla_one c hnd (by simp [c]), ?_⟩
  intro h
  have hval := congrArg (fun ψ : Qubits (cycleWires 3) =>
    ψ.ofLp (cycleBasis 3 (natToBits 3 0) true)) h
  simp only [ket_apply, ↓reduceIte] at hval
  have hne : cycleBasis 3 (natToBits 3 0) true ≠ cycleBasis 3 (natToBits 3 0) false := by
    intro heq
    have := congrFun heq (cycleFlagWire 3)
    simp at this
  rw [ite_eq_right hne] at hval
  exact one_ne_zero hval

/-- Exact correctness of the repaired `(M + 1)`-step `cycleCircuit`: for every nodup cycle `c`
and every computational basis state `y`, `cycleCircuit c` maps `|y⟩ |0_flag⟩ |0^{n-1}_work⟩`
to `|c.formPerm y⟩ |0_flag⟩ |0^{n-1}_work⟩`, cleanly restoring all ancillas to `|0⟩`. -/
theorem cycleCircuit_eval_ket {n : ℕ} (c : List (Fin n → Bool)) (hnd : c.Nodup)
    (y : Fin n → Bool) :
    (cycleCircuit c).eval (ket (cycleBasis n y false)) =
      ket (cycleBasis n (c.formPerm y) false) := by
  cases c with
  | nil => simp [cycleCircuit]
  | cons x₀ rest =>
    set l := x₀ :: rest
    have hl : 0 < l.length := by simp [l]
    rw [cycleCircuit, Circuit.eval_append]
    by_cases hy : y ∈ l
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
      rw [cycleLoopPrefix_eval_getElem l hnd hl hm l.length le_rfl]
      rw [ite_eq_right (by omega)]
      by_cases hlast : l.length = m + 1
      · rw [ite_eq_left hlast]
        have hmod : (m + 1) % l.length = 0 := by rw [← hlast, Nat.mod_self]
        simp only [hmod]
        have hx0 : l[0]'hl = x₀ := rfl
        rw [multiCtrlNotCircuit_eval_ket _ _ _ _ _ _ _ _ _ (cycleBasis_work n _ true),
          cycleBasis_flag, hx0]
        have hall : (∀ i : Fin n, cycleBasis n x₀ true (cycleDataEmb n i) = x₀ i) := by
          intro i; simp
        rw [decide_eq_true hall, Bool.xor_true, Bool.not_true, update_cycleBasis_flag]
        rw [List.formPerm_apply_getElem l hnd m hm]
        simp only [hmod, hx0]
      · rw [ite_eq_right hlast]
        have hmod : (m + 1) % l.length = m + 1 := Nat.mod_eq_of_lt (by omega)
        rw [multiCtrlNotCircuit_eval_ket _ _ _ _ _ _ _ _ _ (cycleBasis_work n _ false),
          cycleBasis_flag]
        have hne : ¬(∀ i : Fin n,
            cycleBasis n (l[(m + 1) % l.length]'(Nat.mod_lt _ hl)) false (cycleDataEmb n i) =
              x₀ i) := by
          intro hall
          have heq : l[m + 1]'(by omega) = l[0]'hl := by
            funext i
            have hi := hall i
            simp only [cycleBasis_data, hmod] at hi
            exact hi
          have := (List.Nodup.getElem_inj_iff hnd).mp heq
          omega
        rw [decide_eq_false hne, Bool.xor_false, update_cycleBasis_flag,
          List.formPerm_apply_getElem l hnd m hm]
    · rw [cycleLoopPrefix_eval_notMem l hl hy l.length le_rfl,
        multiCtrlNotCircuit_eval_ket _ _ _ _ _ _ _ _ _ (cycleBasis_work n y false),
        cycleBasis_flag]
      have hne : ¬(∀ i : Fin n, cycleBasis n y false (cycleDataEmb n i) = x₀ i) := by
        intro hall
        have hyx0 : y = x₀ := funext fun i => by simpa using hall i
        exact hy (hyx0 ▸ List.mem_cons_self)
      rw [decide_eq_false hne, Bool.xor_false, update_cycleBasis_flag,
        List.formPerm_apply_of_notMem hy]

private lemma ket_perm_eq_unitaryEquiv_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (y : Fin n → Bool) :
    ket (σ y) = (unitaryEquiv (Gate.ofPerm σ)) (ket y) := by
  ext z
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp [Gate.ofPerm_apply, ket_apply]

/-- Linear extension of `cycleCircuit_eval_ket` to arbitrary `n`-qubit quantum states `ψ`
embedded with zeroed ancillas. -/
theorem cycleCircuit_eval_embedState {n : ℕ} (c : List (Fin n → Bool)) (hnd : c.Nodup)
    (ψ : Qubits n) :
    (cycleCircuit c).eval (embedState (cycleDataEmb n) (fun _ => false) ψ) =
      embedState (cycleDataEmb n) (fun _ => false) (unitaryEquiv (Gate.ofPerm c.formPerm) ψ) := by
  rw [embedState_eq_sum, map_sum]
  conv_rhs => rw [← sum_smul_ket ψ]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, map_smul, map_smul, ← cycleBasis_false_eq_glue, cycleCircuit_eval_ket c hnd y,
    cycleBasis_false_eq_glue, ← embedState_ket, ket_perm_eq_unitaryEquiv_ofPerm]

/-! ### Exact gate counts and `eq:cost_perm` (`main.tex:620-627`) -/

private lemma cycleLoopPrefix_toffoliCount {n : ℕ} (c : List (Fin n → Bool)) (hc : 0 < c.length) :
    ∀ (j : ℕ) (hj : j ≤ c.length),
      toffoliCount (cycleLoopPrefix c hc j hj) =
        j * (if n ≤ 1 then 0 else 2 * (n - 1))
  | 0, _ => by simp [cycleLoopPrefix]
  | j + 1, hj => by
    rw [cycleLoopPrefix, toffoliCount_append, cycleLoopPrefix_toffoliCount c hc j (by omega),
      cycleStepCircuit, toffoliCount_append, multiCtrlNotCircuit_toffoliCount,
      xorDeltaCircuit_toffoliCount, add_zero]
    ring

private lemma cycleLoopPrefix_cnotCount {n : ℕ} (c : List (Fin n → Bool)) (hc : 0 < c.length) :
    ∀ (j : ℕ) (hj : j ≤ c.length),
      cnotCount (cycleLoopPrefix c hc j hj) =
        j * (if n = 0 then 0 else 1) +
          ∑ k ∈ Finset.range j,
            if hk : k < c.length then
              hammingDist (c[k]'hk) (c[(k + 1) % c.length]'(Nat.mod_lt _ hc))
            else 0
  | 0, _ => by simp [cycleLoopPrefix]
  | j + 1, hj => by
    rw [cycleLoopPrefix, cnotCount_append, cycleLoopPrefix_cnotCount c hc j (by omega),
      cycleStepCircuit, cnotCount_append, multiCtrlNotCircuit_cnotCount,
      xorDeltaCircuit_cnotCount, Finset.sum_range_succ, dite_eq_left (by omega)]
    ring

private lemma cycleLoopPrefix_oneQubitCount {n : ℕ} (c : List (Fin n → Bool)) (hc : 0 < c.length) :
    ∀ (j : ℕ) (hj : j ≤ c.length),
      oneQubitCount (cycleLoopPrefix c hc j hj) =
        ∑ k ∈ Finset.range j,
          if hk : k < c.length then
            if n = 0 then 1 else 2 * (n - hammingWeight (c[k]'hk))
          else 0
  | 0, _ => by simp [cycleLoopPrefix]
  | j + 1, hj => by
    rw [cycleLoopPrefix, oneQubitCount_append, cycleLoopPrefix_oneQubitCount c hc j (by omega),
      cycleStepCircuit, oneQubitCount_append, multiCtrlNotCircuit_oneQubitCount,
      xorDeltaCircuit_oneQubitCount, add_zero, Finset.sum_range_succ, dite_eq_left (by omega)]

/-- Exact Toffoli count of `cycleCircuit c` (`M ≥ 1`): `2(M + 1)(n - 1)` for `n ≥ 2` and `0` for
`n ≤ 1`, matching the Toffoli term of `eq:cost_perm` (`main.tex:621`) identically. -/
theorem cycleCircuit_toffoliCount {n : ℕ} (c : List (Fin n → Bool)) (hc : 0 < c.length) :
    toffoliCount (cycleCircuit c) =
      if n ≤ 1 then 0 else 2 * (c.length + 1) * (n - 1) := by
  cases c with
  | nil => simp at hc
  | cons x₀ rest =>
    rw [cycleCircuit, toffoliCount_append, cycleLoopPrefix_toffoliCount,
      multiCtrlNotCircuit_toffoliCount]
    split_ifs <;> ring

/-- Exact CNOT count of `cycleCircuit c` (`M ≥ 1`, `n ≥ 1`):
`(M + 1) + ∑_{k=0}^{M-1} |x_k ⊕ x_{k+1}|`. -/
theorem cycleCircuit_cnotCount {n : ℕ} (hn : 0 < n) (c : List (Fin n → Bool))
    (hc : 0 < c.length) :
    cnotCount (cycleCircuit c) =
      (c.length + 1) +
        ∑ k : Fin c.length,
          hammingDist (c[k.val]'k.isLt) (c[(k.val + 1) % c.length]'(Nat.mod_lt _ hc)) := by
  cases c with
  | nil => simp at hc
  | cons x₀ rest =>
    rw [cycleCircuit, cnotCount_append, cycleLoopPrefix_cnotCount, multiCtrlNotCircuit_cnotCount]
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte, mul_one]
    have hsum : (∑ k ∈ Finset.range (x₀ :: rest).length,
          if hk : k < (x₀ :: rest).length then
            hammingDist ((x₀ :: rest)[k]'hk)
              ((x₀ :: rest)[(k + 1) % (x₀ :: rest).length]'(Nat.mod_lt _ hc))
          else 0) =
        ∑ k : Fin (x₀ :: rest).length,
          hammingDist ((x₀ :: rest)[k.val]'k.isLt)
            ((x₀ :: rest)[(k.val + 1) % (x₀ :: rest).length]'(Nat.mod_lt _ hc)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k =>
        if hk : k < (x₀ :: rest).length then
          hammingDist ((x₀ :: rest)[k]'hk)
            ((x₀ :: rest)[(k + 1) % (x₀ :: rest).length]'(Nat.mod_lt _ hc))
        else 0)]
      refine Finset.sum_congr rfl fun k _ => dite_eq_left k.isLt
    rw [hsum]
    ring

/-- Exact 1-qubit gate count of `cycleCircuit c` (`M ≥ 1`, `n ≥ 1`):
`2 ∑_{k=0}^{M} (n - |x_k|)` (with `x_M ≡ x_0`). -/
theorem cycleCircuit_oneQubitCount {n : ℕ} (hn : 0 < n) (c : List (Fin n → Bool))
    (hc : 0 < c.length) :
    oneQubitCount (cycleCircuit c) =
      2 * ∑ k : Fin (c.length + 1),
        (n - hammingWeight (c[k.val % c.length]'(Nat.mod_lt _ hc))) := by
  cases c with
  | nil => simp at hc
  | cons x₀ rest =>
    set l := x₀ :: rest
    rw [cycleCircuit, oneQubitCount_append, cycleLoopPrefix_oneQubitCount,
      multiCtrlNotCircuit_oneQubitCount]
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    have hlast : l[(Fin.last l.length).val % l.length]'(Nat.mod_lt _ hc) = x₀ := by
      simp [l]
    rw [hlast]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      if hk : k < l.length then 2 * (n - hammingWeight (l[k]'hk)) else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dite_eq_left k.isLt]
    congr 2
    have hmod : k.val % l.length = k.val := Nat.mod_eq_of_lt k.isLt
    simp only [Fin.val_castSucc, l, hmod]

/-- Weighted cost expression `eq:cost_perm` (`main.tex:621-622`) for a nonempty cycle `c` of
`n`-bit strings. -/
def cycleCostEq8 {n : ℕ} (cT cCNOT c1 : ℕ) (c : List (Fin n → Bool)) (hc : 0 < c.length) : ℕ :=
  2 * (c.length + 1) * ((n - 1) * cT + 2 * c1 + cCNOT) +
    2 * (∑ k : Fin (c.length + 1),
          (n - hammingWeight (c[k.val % c.length]'(Nat.mod_lt _ hc)))) * c1 +
    4 * (∑ k : Fin c.length,
          hammingDist (c[k.val]'k.isLt) (c[(k.val + 1) % c.length]'(Nat.mod_lt _ hc))) * c1 +
    2 * (∑ k : Fin c.length,
          hammingDist (c[k.val]'k.isLt) (c[(k.val + 1) % c.length]'(Nat.mod_lt _ hc))) * cCNOT

/-- The actual circuit cost of `cycleCircuit c` is bounded above by `eq:cost_perm`
(`main.tex:621-622`) for all weights `cT, cCNOT, c1`. -/
theorem cycleCircuit_weightedCost_le_eq8 {n : ℕ} (hn : 0 < n) (cT cCNOT c1 : ℕ)
    (c : List (Fin n → Bool)) (hc : 0 < c.length) :
    weightedCost cT cCNOT c1 (cycleCircuit c) ≤ cycleCostEq8 cT cCNOT c1 c hc := by
  rw [weightedCost_eq, cycleCircuit_toffoliCount c hc, cycleCircuit_cnotCount hn c hc,
    cycleCircuit_oneQubitCount hn c hc, cycleCostEq8]
  have hT : (if n ≤ 1 then 0 else 2 * (c.length + 1) * (n - 1)) =
      2 * (c.length + 1) * (n - 1) := by
    split_ifs with h
    · have : n - 1 = 0 := by omega
      simp [this]
    · rfl
  rw [hT]
  set S_h := ∑ k : Fin (c.length + 1),
    (n - hammingWeight (c[k.val % c.length]'(Nat.mod_lt _ hc)))
  set S_d := ∑ k : Fin c.length,
    hammingDist (c[k.val]'k.isLt) (c[(k.val + 1) % c.length]'(Nat.mod_lt _ hc))
  have hle : 2 * (c.length + 1) * (n - 1) * cT + ((c.length + 1) + S_d) * cCNOT +
      (2 * S_h) * c1 ≤
      2 * (c.length + 1) * ((n - 1) * cT + 2 * c1 + cCNOT) +
        2 * S_h * c1 + 4 * S_d * c1 + 2 * S_d * cCNOT := by
    have h1 : (c.length + 1) * cCNOT ≤ 2 * (c.length + 1) * cCNOT := by nlinarith
    have h2 : S_d * cCNOT ≤ 2 * S_d * cCNOT := by nlinarith
    nlinarith
  exact hle

/-- `O(M n)` upper bound on `eq:cost_perm` (`main.tex:623`): for `n ≥ 1` and `M = c.length ≥ 1`,
`cycleCostEq8 cT cCNOT c1 c ≤ (4 * cT + 6 * cCNOT + 16 * c1) * (M * n)`. -/
theorem cycleCostEq8_le_linear {n : ℕ} (hn : 0 < n) (cT cCNOT c1 : ℕ)
    (c : List (Fin n → Bool)) (hc : 0 < c.length) :
    cycleCostEq8 cT cCNOT c1 c hc ≤ (4 * cT + 6 * cCNOT + 16 * c1) * (c.length * n) := by
  rw [cycleCostEq8]
  set M := c.length
  have hM1 : M + 1 ≤ 2 * M := by omega
  have hSh : ∑ k : Fin (M + 1),
      (n - hammingWeight (c[k.val % M]'(Nat.mod_lt _ hc))) ≤ (M + 1) * n := by
    calc ∑ k : Fin (M + 1), (n - hammingWeight (c[k.val % M]'(Nat.mod_lt _ hc)))
        ≤ ∑ _k : Fin (M + 1), n := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = (M + 1) * n := by simp
  have hSd : ∑ k : Fin M,
      hammingDist (c[k.val]'k.isLt) (c[(k.val + 1) % M]'(Nat.mod_lt _ hc)) ≤ M * n := by
    calc ∑ k : Fin M, hammingDist (c[k.val]'k.isLt) (c[(k.val + 1) % M]'(Nat.mod_lt _ hc))
        ≤ ∑ _k : Fin M, n := Finset.sum_le_sum fun k _ => by
          simpa using hammingDist_le_card_fintype (x := c[k.val]'k.isLt)
            (y := c[(k.val + 1) % M]'(Nat.mod_lt _ hc))
      _ = M * n := by simp
  have hT : 2 * (M + 1) * (n - 1) ≤ 4 * (M * n) := by
    have : n - 1 ≤ n := Nat.sub_le n 1
    nlinarith
  have hMn : M ≤ M * n := Nat.le_mul_of_pos_right M hn
  have hM1n : (M + 1) * n ≤ 2 * (M * n) := by nlinarith
  have h2M1 : 2 * (M + 1) ≤ 4 * (M * n) := by nlinarith
  nlinarith

/-- Total elementary gate count of `cycleCircuit c` is bounded by `9 * c.length * n`
(`O(M n)`, `main.tex:623`). -/
theorem cycleCircuit_length_le {n : ℕ} (hn : 0 < n) (c : List (Fin n → Bool))
    (hc : 0 < c.length) :
    (cycleCircuit c).length ≤ 9 * c.length * n := by
  rw [length_eq_counts_of_isOver_elementary (cycleCircuit_isOver c),
    cycleCircuit_toffoliCount c hc, cycleCircuit_cnotCount hn c hc,
    cycleCircuit_oneQubitCount hn c hc]
  have hT : (if n ≤ 1 then 0 else 2 * (c.length + 1) * (n - 1)) + (c.length + 1) ≤
      (c.length + 1) * (2 * n) := by
    have hn1 : (n - 1) + 1 = n := by omega
    split_ifs <;> nlinarith
  have hSh : ∑ k : Fin (c.length + 1),
      (n - hammingWeight (c[k.val % c.length]'(Nat.mod_lt _ hc))) ≤ (c.length + 1) * n := by
    calc ∑ k : Fin (c.length + 1), (n - hammingWeight (c[k.val % c.length]'(Nat.mod_lt _ hc)))
        ≤ ∑ _k : Fin (c.length + 1), n := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = (c.length + 1) * n := by simp
  have hSd : ∑ k : Fin c.length,
      hammingDist (c[k.val]'k.isLt) (c[(k.val + 1) % c.length]'(Nat.mod_lt _ hc)) ≤
      c.length * n := by
    calc ∑ k : Fin c.length,
            hammingDist (c[k.val]'k.isLt) (c[(k.val + 1) % c.length]'(Nat.mod_lt _ hc))
        ≤ ∑ _k : Fin c.length, n := Finset.sum_le_sum fun k _ => by
          simpa using hammingDist_le_card_fintype (x := c[k.val]'k.isLt)
            (y := c[(k.val + 1) % c.length]'(Nat.mod_lt _ hc))
      _ = c.length * n := by simp
  have hM1 : c.length + 1 ≤ 2 * c.length := by omega
  nlinarith

/-! ### Cycle-decomposed permutation circuits -/

/-- Permutation obtained by applying a list of cycles `cs` in order (first cycle acts first). -/
def permOfCycles {α : Type*} [DecidableEq α] : List (List α) → Equiv.Perm α
  | [] => 1
  | c :: cs => permOfCycles cs * c.formPerm

@[simp] theorem permOfCycles_nil {α : Type*} [DecidableEq α] :
    permOfCycles ([] : List (List α)) = 1 := by rfl

@[simp] theorem permOfCycles_cons {α : Type*} [DecidableEq α] (c : List α) (cs : List (List α)) :
    permOfCycles (c :: cs) = permOfCycles cs * c.formPerm := by rfl

/-- Quantum circuit implementing a cycle-decomposed permutation `cs` by concatenating
`cycleCircuit` for each cycle (`main.tex:380-383`, `main.tex:567`). -/
noncomputable def permCircuit {n : ℕ} (cs : List (List (Fin n → Bool))) : Circuit (cycleWires n) :=
  cs.flatMap cycleCircuit

private lemma permCircuit_cons {n : ℕ} (c : List (Fin n → Bool))
    (cs : List (List (Fin n → Bool))) :
    permCircuit (c :: cs) = cycleCircuit c ++ permCircuit cs := rfl

theorem permCircuit_isOver {n : ℕ} (cs : List (List (Fin n → Bool))) :
    (permCircuit cs).IsOver ElementaryGateSet := by
  induction cs with
  | nil => intro _ h; exact (List.not_mem_nil h).elim
  | cons c cs ih =>
    rw [permCircuit_cons]
    exact isOver_elementary_append (cycleCircuit_isOver c) ih

theorem permCircuit_eval_ket {n : ℕ} (cs : List (List (Fin n → Bool)))
    (hnd : ∀ c ∈ cs, c.Nodup) (y : Fin n → Bool) :
    (permCircuit cs).eval (ket (cycleBasis n y false)) =
      ket (cycleBasis n (permOfCycles cs y) false) := by
  induction cs generalizing y with
  | nil => simp [permCircuit]
  | cons c cs ih =>
    rw [permCircuit_cons, Circuit.eval_append,
      cycleCircuit_eval_ket c (hnd c List.mem_cons_self) y,
      ih (fun c' hc' => hnd c' (List.mem_cons_of_mem _ hc'))]
    rfl

theorem permCircuit_eval_embedState {n : ℕ} (cs : List (List (Fin n → Bool)))
    (hnd : ∀ c ∈ cs, c.Nodup) (ψ : Qubits n) :
    (permCircuit cs).eval (embedState (cycleDataEmb n) (fun _ => false) ψ) =
      embedState (cycleDataEmb n) (fun _ => false)
        (unitaryEquiv (Gate.ofPerm (permOfCycles cs)) ψ) := by
  rw [embedState_eq_sum, map_sum]
  conv_rhs => rw [← sum_smul_ket ψ]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, map_smul, map_smul, ← cycleBasis_false_eq_glue, permCircuit_eval_ket cs hnd y,
    cycleBasis_false_eq_glue, ← embedState_ket, ket_perm_eq_unitaryEquiv_ofPerm]

/-- Gate-count upper bound for `permCircuit`: `≤ 9 * (∑ M_k) * n` elementary gates
(`main.tex:389`, `eq:cost_perm`). -/
theorem permCircuit_length_le {n : ℕ} (hn : 0 < n) (cs : List (List (Fin n → Bool))) :
    (permCircuit cs).length ≤ 9 * (cs.map List.length).sum * n := by
  induction cs with
  | nil => simp [permCircuit]
  | cons c cs ih =>
    rw [permCircuit_cons, List.length_append, List.map_cons, List.sum_cons]
    by_cases hc : 0 < c.length
    · have h1 := cycleCircuit_length_le hn c hc
      nlinarith
    · have hnil : c = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [cycleCircuit, List.length_nil, zero_add] at ih ⊢
      exact ih

end Papers.arxiv_2310_19309
