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

public import Papers.arxiv_2310_19309.Gates
import Mathlib.Tactic.FinCases

/-!
# Multi-Controlled Rotation and NOT Circuit Decompositions

Exact ancilla-assisted multi-controlled gate decompositions over `ElementaryGateSet`
(`{1-qubit, CNOT, Toffoli}`) matching `main.tex:299-301` and `main.tex:607-609` of
Ramacciotti, Lefterovici, and Rotundo (`arXiv:2310.19309`).

## Main definitions

* `xWrapCircuit`, `xWrapFun`: `X`-gate wrapping for 0-controlled qubits (`k - |p|` gates).
* `andLadderCircuit`, `andLadderFun`: `(k - 1)`-Toffoli AND-ladder into clean ancillas.
* `multiCtrlPhaseRyCircuit`: `k`-controlled `P(φ) · R_y(θ)` using `k - 1` clean ancillas,
  `2(k - 1)` Toffoli gates, `2` CNOTs, and `4 + 2(k - |p|)` single-qubit gates.
* `multiCtrlNotCircuit`: `k`-controlled `X` (`C^k X`) using `k - 1` clean work ancillas,
  `2(k - 1)` Toffoli gates, `1` CNOT, and `2(k - |p|)` single-qubit gates.

## Main results

* `multiCtrlPhaseRyCircuit_eval_ket`, `multiCtrlPhaseRyCircuit_toffoliCount`,
  `multiCtrlPhaseRyCircuit_cnotCount`, `multiCtrlPhaseRyCircuit_oneQubitCount`
* `multiCtrlNotCircuit_eval_ket`, `multiCtrlNotCircuit_toffoliCount`,
  `multiCtrlNotCircuit_cnotCount`, `multiCtrlNotCircuit_oneQubitCount`
-/

public section

namespace Papers.arxiv_2310_19309

open Cslib.Quantum Matrix Finset

/-! ### Multi-controlled circuits (`k`-controlled `P(φ) R_y(θ)` and `C^k X`) -/

/-- `X`-wrapping circuit flipping every control wire `ctrl i` whose target pattern bit `p i`
is `false`. Contains `k - hammingWeight p` single-qubit `NOT` gates. -/
noncomputable def xWrapCircuit {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool) : Circuit N :=
  ((List.finRange k).filter fun i => !p i).map fun i => placeNot (ctrl i)

/-- Classical bit-string effect of `xWrapCircuit`: flips `x (ctrl i)` iff `p i = false`. -/
noncomputable def xWrapFun {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool)
    (x : Fin N → Bool) : Fin N → Bool :=
  fun j => if h : ∃ i, ctrl i = j then x j ^^ !p h.choose else x j

theorem xWrapCircuit_isOver {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool) :
    (xWrapCircuit ctrl p).IsOver ElementaryGateSet := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  exact placeNot_mem_elementary _

theorem xWrapCircuit_involutive {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool) :
    ∀ g ∈ xWrapCircuit ctrl p, g.gate * g.gate = 1 := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  exact placeNot_gate_mul_self _

theorem xWrapCircuit_oneQubitCount {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool) :
    oneQubitCount (xWrapCircuit ctrl p) = k - hammingWeight p := by
  rw [xWrapCircuit, oneQubitCount_map_eq_length _ _ (fun _ _ => placeNot_arity _),
    ← card_false_eq_sub_hammingWeight]
  have hnodup : ((List.finRange k).filter fun i => !p i).Nodup :=
    (List.nodup_finRange k).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

@[simp] theorem xWrapCircuit_cnotCount {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool) :
    cnotCount (xWrapCircuit ctrl p) = 0 := by
  rw [xWrapCircuit]
  exact cnotCount_map_eq_zero _ _ (fun _ _ => by simp)

@[simp] theorem xWrapCircuit_toffoliCount {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool) :
    toffoliCount (xWrapCircuit ctrl p) = 0 := by
  rw [xWrapCircuit]
  exact toffoliCount_map_eq_zero _ _ (fun _ _ => by simp)

private lemma eval_list_placeNot_ket {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup)
    (x : Fin N → Bool) :
    Circuit.eval (ws.map placeNot) (ket x) =
      ket (fun j => if j ∈ ws then !x j else x j) := by
  induction ws generalizing x with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hw, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, Circuit.eval_cons, eval_placeNot_ket, ih hnd']
    congr 1
    funext j
    by_cases hj : j = w
    · subst hj; simp [hw]
    · simp [hj]

theorem xWrapCircuit_eval_ket {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool)
    (x : Fin N → Bool) :
    (xWrapCircuit ctrl p).eval (ket x) = ket (xWrapFun ctrl p x) := by
  have hmap : xWrapCircuit ctrl p = (((List.finRange k).filter fun i => !p i).map ctrl).map
      placeNot := by
    simp [xWrapCircuit, List.map_map, Function.comp_def]
  have hnd : (((List.finRange k).filter fun i => !p i).map ctrl).Nodup :=
    ((List.nodup_finRange k).filter _).map ctrl.injective
  rw [hmap, eval_list_placeNot_ket _ hnd]
  congr 1
  funext j
  by_cases hj : ∃ i, ctrl i = j
  · obtain ⟨i, rfl⟩ := hj
    have hmem : ctrl i ∈ ((List.finRange k).filter fun i => !p i).map ctrl ↔ !p i = true := by
      simp [ctrl.injective.eq_iff]
    rw [xWrapFun, dite_eq_left ⟨i, rfl⟩]
    have hch : (⟨i, rfl⟩ : ∃ i', ctrl i' = ctrl i).choose = i :=
      ctrl.injective (⟨i, rfl⟩ : ∃ i', ctrl i' = ctrl i).choose_spec
    rw [hch]
    cases hpi : p i <;> simp [hmem, hpi]
  · have hnot : j ∉ ((List.finRange k).filter fun i => !p i).map ctrl := by
      intro hm
      rcases List.mem_map.mp hm with ⟨i, _, hi⟩
      exact hj ⟨i, hi⟩
    rw [ite_eq_right hnot, xWrapFun, dite_eq_right hj]

theorem xWrapFun_ctrl {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool)
    (x : Fin N → Bool) (i : Fin k) :
    xWrapFun ctrl p x (ctrl i) = (x (ctrl i) == p i) := by
  rw [xWrapFun, dite_eq_left ⟨i, rfl⟩]
  have hch : (⟨i, rfl⟩ : ∃ i', ctrl i' = ctrl i).choose = i :=
    ctrl.injective (⟨i, rfl⟩ : ∃ i', ctrl i' = ctrl i).choose_spec
  rw [hch]
  cases x (ctrl i) <;> cases p i <;> rfl

theorem xWrapFun_of_not_ctrl {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool)
    (x : Fin N → Bool) {j : Fin N} (hj : ∀ i, ctrl i ≠ j) :
    xWrapFun ctrl p x j = x j := by
  rw [xWrapFun, dite_eq_right (by simpa using hj)]

/-- Toffoli AND-ladder computing the conjunction of `m + 2` control wires into `m + 1` ancillas
initialized to `false`. Contains exactly `m + 1` Toffoli gates. -/
noncomputable def andLadderCircuit {N : ℕ} :
    ∀ (m : ℕ) (ctrl : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N),
      (∀ i j, ctrl i ≠ anc j) → Circuit N
  | 0, ctrl, anc, hdisj =>
    [placeToffoli (ctrl 0) (ctrl 1) (anc 0)
      (fun h => by have h' := congrArg Fin.val (ctrl.injective h); simp at h')
      (hdisj 0 0) (hdisj 1 0)]
  | m + 1, ctrl, anc, hdisj =>
    andLadderCircuit m
        (Fin.castSuccEmb.trans ctrl)
        (Fin.castSuccEmb.trans anc)
        (show ∀ i j, (Fin.castSuccEmb.trans ctrl) i ≠ (Fin.castSuccEmb.trans anc) j from
          fun i j => hdisj i.castSucc j.castSucc) ++
      [placeToffoli (ctrl (Fin.last (m + 2))) (anc (Fin.last m).castSucc) (anc (Fin.last (m + 1)))
        (hdisj _ _)
        (hdisj _ _)
        (fun h => by
          have h' := congrArg Fin.val (anc.injective h)
          simp at h')]

theorem andLadderCircuit_isOver {N : ℕ} :
    ∀ (m : ℕ) (ctrl : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
      (hdisj : ∀ i j, ctrl i ≠ anc j),
      (andLadderCircuit m ctrl anc hdisj).IsOver ElementaryGateSet
  | 0, _, _, _ => by
    intro g hg
    simp only [andLadderCircuit, List.mem_singleton] at hg
    subst hg
    exact placeToffoli_mem_elementary ..
  | m + 1, ctrl, anc, hdisj =>
    isOver_elementary_append (andLadderCircuit_isOver m _ _ _) (by
      intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact placeToffoli_mem_elementary ..)

theorem andLadderCircuit_involutive {N : ℕ} :
    ∀ (m : ℕ) (ctrl : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
      (hdisj : ∀ i j, ctrl i ≠ anc j),
      ∀ g ∈ andLadderCircuit m ctrl anc hdisj, g.gate * g.gate = 1
  | 0, _, _, _ => by
    intro g hg
    simp only [andLadderCircuit, List.mem_singleton] at hg
    subst hg
    exact placeToffoli_gate_mul_self ..
  | m + 1, ctrl, anc, hdisj => by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact andLadderCircuit_involutive m _ _ _ g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      exact placeToffoli_gate_mul_self ..

theorem andLadderCircuit_toffoliCount {N : ℕ} :
    ∀ (m : ℕ) (ctrl : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
      (hdisj : ∀ i j, ctrl i ≠ anc j),
      toffoliCount (andLadderCircuit m ctrl anc hdisj) = m + 1
  | 0, _, _, _ => by simp [andLadderCircuit]
  | m + 1, _, _, _ => by
    rw [andLadderCircuit, toffoliCount_append, andLadderCircuit_toffoliCount m]
    simp

theorem andLadderCircuit_cnotCount {N : ℕ} :
    ∀ (m : ℕ) (ctrl : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
      (hdisj : ∀ i j, ctrl i ≠ anc j),
      cnotCount (andLadderCircuit m ctrl anc hdisj) = 0
  | 0, _, _, _ => by simp [andLadderCircuit]
  | m + 1, _, _, _ => by
    rw [andLadderCircuit, cnotCount_append, andLadderCircuit_cnotCount m]
    simp

theorem andLadderCircuit_oneQubitCount {N : ℕ} :
    ∀ (m : ℕ) (ctrl : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
      (hdisj : ∀ i j, ctrl i ≠ anc j),
      oneQubitCount (andLadderCircuit m ctrl anc hdisj) = 0
  | 0, _, _, _ => by simp [andLadderCircuit]
  | m + 1, _, _, _ => by
    rw [andLadderCircuit, oneQubitCount_append, andLadderCircuit_oneQubitCount m]
    simp

/-- Classical action of `andLadderCircuit`: keeps all non-ancilla qubits fixed and stores the
prefix conjunction `⋀_{i ≤ j + 1} x (ctrl i)` in `anc j` (when ancillas start at `false`). -/
noncomputable def andLadderFun {N m : ℕ} (ctrl : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
    (x : Fin N → Bool) : Fin N → Bool :=
  fun q =>
    if h : ∃ j : Fin (m + 1), anc j = q then
      x q ^^ decide (∀ i : Fin (m + 2), i.val ≤ h.choose.val + 1 → x (ctrl i) = true)
    else x q

theorem andLadderCircuit_eval_ket {N : ℕ} :
    ∀ (m : ℕ) (ctrl : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
      (hdisj : ∀ i j, ctrl i ≠ anc j) (x : Fin N → Bool), (∀ j, x (anc j) = false) →
      (andLadderCircuit m ctrl anc hdisj).eval (ket x) = ket (andLadderFun ctrl anc x)
  | 0, ctrl, anc, hdisj, x, hanc => by
    rw [andLadderCircuit, Circuit.eval_cons, Circuit.eval_nil, eval_placeToffoli_ket]
    congr 1
    funext q
    by_cases hq : q = anc 0
    · subst hq
      rw [Function.update_self, andLadderFun, dite_eq_left ⟨0, rfl⟩]
      have hch : (⟨0, rfl⟩ : ∃ j : Fin 1, anc j = anc 0).choose = 0 :=
        Fin.eq_zero _
      rw [hch]
      have hall : (∀ i : Fin 2, i.val ≤ 1 → x (ctrl i) = true) ↔
          (x (ctrl 0) = true ∧ x (ctrl 1) = true) := by
        constructor
        · intro h; exact ⟨h 0 (by decide), h 1 (by decide)⟩
        · rintro ⟨h0, h1⟩ i _; fin_cases i <;> assumption
      rw [Bool.eq_iff_iff]
      simp [hall, hanc 0]
    · rw [Function.update_of_ne hq, andLadderFun, dite_eq_right]
      rintro ⟨j, rfl⟩
      exact hq (by rw [Fin.eq_zero j])
  | m + 1, ctrl, anc, hdisj, x, hanc => by
    rw [andLadderCircuit, Circuit.eval_append,
      andLadderCircuit_eval_ket m _ _ _ x (fun j => hanc j.castSucc),
      Circuit.eval_cons, Circuit.eval_nil, eval_placeToffoli_ket]
    congr 1
    funext q
    let ctrl' : Fin (m + 2) ↪ Fin N := Fin.castSuccEmb.trans ctrl
    let anc' : Fin (m + 1) ↪ Fin N := Fin.castSuccEmb.trans anc
    have hprev_ctrl : andLadderFun ctrl' anc' x (ctrl (Fin.last (m + 2))) =
        x (ctrl (Fin.last (m + 2))) := by
      rw [andLadderFun, dite_eq_right]
      rintro ⟨j, hj⟩
      exact hdisj (Fin.last (m + 2)) j.castSucc hj.symm
    have hprev_last : andLadderFun ctrl' anc' x (anc (Fin.last (m + 1))) = false := by
      rw [andLadderFun, dite_eq_right]
      · exact hanc (Fin.last (m + 1))
      · rintro ⟨j, hj⟩
        exact Fin.castSucc_ne_last j (anc.injective hj)
    have hprev_anc : andLadderFun ctrl' anc' x (anc (Fin.last m).castSucc) =
        decide (∀ i : Fin (m + 2), x (ctrl i.castSucc) = true) := by
      have hex : ∃ j : Fin (m + 1), anc' j = anc (Fin.last m).castSucc := ⟨Fin.last m, rfl⟩
      rw [andLadderFun, dite_eq_left hex]
      have hch : hex.choose = Fin.last m := anc'.injective hex.choose_spec
      rw [hch, hanc (Fin.last m).castSucc, Bool.false_xor, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact ⟨fun h i => h i (by have := i.isLt; simp; omega), fun h i _ => h i⟩
    by_cases hq : q = anc (Fin.last (m + 1))
    · subst hq
      have hex : ∃ j : Fin (m + 2), anc j = anc (Fin.last (m + 1)) := ⟨Fin.last (m + 1), rfl⟩
      rw [Function.update_self, hprev_last, hprev_ctrl, hprev_anc, Bool.false_xor,
        andLadderFun, dite_eq_left hex]
      have hch : hex.choose = Fin.last (m + 1) := anc.injective hex.choose_spec
      rw [hch, hanc (Fin.last (m + 1)), Bool.false_xor]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.val_last]
      constructor
      · rintro ⟨hlast, hinit⟩ i _
        rcases Fin.lastCases (motive := fun i => x (ctrl i) = true) hlast hinit i with h
        exact h
      · intro hall
        exact ⟨hall (Fin.last (m + 2)) (by simp),
          fun i => hall i.castSucc (by have := i.isLt; omega)⟩
    · rw [Function.update_of_ne hq]
      by_cases hj : ∃ j : Fin (m + 1), anc' j = q
      · obtain ⟨j, rfl⟩ := hj
        have hex1 : ∃ j' : Fin (m + 1), anc' j' = anc' j := ⟨j, rfl⟩
        have hex2 : ∃ j' : Fin (m + 2), anc j' = anc' j := ⟨j.castSucc, rfl⟩
        rw [andLadderFun, dite_eq_left hex1, andLadderFun, dite_eq_left hex2]
        have hch1 : hex1.choose = j := anc'.injective hex1.choose_spec
        have hch2 : hex2.choose = j.castSucc := anc.injective hex2.choose_spec
        rw [hch1, hch2]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        refine ⟨fun h i hi => ?_, fun h i hi => h i.castSucc (by simpa using hi)⟩
        have hilt : i.val < m + 2 := by
          have hjlt := j.isLt
          simp only [Fin.val_castSucc] at hi
          omega
        exact h ⟨i.val, hilt⟩ (by simpa using hi)
      · rw [andLadderFun, dite_eq_right hj, andLadderFun, dite_eq_right]
        rintro ⟨j, rfl⟩
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · exact hj ⟨j', rfl⟩
        · exact hq rfl

theorem andLadderFun_last_anc {N m : ℕ} (ctrl : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
    (x : Fin N → Bool) (hanc : x (anc (Fin.last m)) = false) :
    andLadderFun ctrl anc x (anc (Fin.last m)) = decide (∀ i : Fin (m + 2), x (ctrl i) = true) := by
  have hex : ∃ j : Fin (m + 1), anc j = anc (Fin.last m) := ⟨Fin.last m, rfl⟩
  rw [andLadderFun, dite_eq_left hex]
  have hch : hex.choose = Fin.last m := anc.injective hex.choose_spec
  rw [hch, hanc, Bool.false_xor, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h i => h i (by have := i.isLt; simp; omega), fun h i _ => h i⟩

theorem andLadderFun_of_not_anc {N m : ℕ} (ctrl : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
    (x : Fin N → Bool) {q : Fin N} (hq : ∀ j, anc j ≠ q) :
    andLadderFun ctrl anc x q = x q := by
  rw [andLadderFun, dite_eq_right (by simpa using hq)]

/-- Conjugating a single-qubit-targeted circuit `M` on wire `t` by an involutive classical
circuit `L` that fixes wire `t` cleanly uncomputes all auxiliary qubits touched by `L`. -/
private lemma eval_conj_target_update {N : ℕ} (L M : Circuit N) (t : Fin N)
    (hLinv : ∀ g ∈ L, g.gate * g.gate = 1)
    (x y : Fin N → Bool) (c₀ c₁ : ℂ)
    (hLx : L.eval (ket x) = ket y)
    (hL_upd : ∀ b : Bool, L.eval (ket (Function.update x t b)) = ket (Function.update y t b))
    (hM : M.eval (ket y) =
      c₀ • ket (Function.update y t false) + c₁ • ket (Function.update y t true)) :
    (L ++ M ++ L.reverse).eval (ket x) =
      c₀ • ket (Function.update x t false) + c₁ • ket (Function.update x t true) := by
  rw [Circuit.eval_append, Circuit.eval_append, hLx, hM, map_add, map_smul, map_smul,
    ← hL_upd false, ← hL_upd true,
    eval_reverse_eval_of_involutive L hLinv, eval_reverse_eval_of_involutive L hLinv]

private lemma eval_conj_target_ket {N : ℕ} (L M : Circuit N) (t : Fin N)
    (hLinv : ∀ g ∈ L, g.gate * g.gate = 1)
    (x y : Fin N → Bool) (b : Bool)
    (hLx : L.eval (ket x) = ket y)
    (hL_upd : L.eval (ket (Function.update x t b)) = ket (Function.update y t b))
    (hM : M.eval (ket y) = ket (Function.update y t b)) :
    (L ++ M ++ L.reverse).eval (ket x) = ket (Function.update x t b) := by
  rw [Circuit.eval_append, Circuit.eval_append, hLx, hM, ← hL_upd,
    eval_reverse_eval_of_involutive L hLinv]

private lemma xWrapFun_update_of_not_ctrl {N k : ℕ} (ctrl : Fin k ↪ Fin N) (p : Fin k → Bool)
    (x : Fin N → Bool) {t : Fin N} (ht : ∀ i, ctrl i ≠ t) (b : Bool) :
    xWrapFun ctrl p (Function.update x t b) = Function.update (xWrapFun ctrl p x) t b := by
  funext q
  by_cases hqt : q = t
  · subst hqt
    rw [Function.update_self, xWrapFun_of_not_ctrl ctrl p _ ht, Function.update_self]
  · rw [Function.update_of_ne hqt]
    by_cases hq : ∃ i, ctrl i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [xWrapFun_ctrl, xWrapFun_ctrl, Function.update_of_ne (ht i)]
    · rw [xWrapFun_of_not_ctrl ctrl p _ (forall_not_of_not_exists hq),
        xWrapFun_of_not_ctrl ctrl p _ (forall_not_of_not_exists hq), Function.update_of_ne hqt]

private lemma andLadderFun_update_of_disj {N m : ℕ} (ctrl : Fin (m + 2) ↪ Fin N)
    (anc : Fin (m + 1) ↪ Fin N) (x : Fin N → Bool) {t : Fin N}
    (hct : ∀ i, ctrl i ≠ t) (hat : ∀ j, anc j ≠ t) (b : Bool) :
    andLadderFun ctrl anc (Function.update x t b) =
      Function.update (andLadderFun ctrl anc x) t b := by
  funext q
  by_cases hqt : q = t
  · subst hqt
    rw [Function.update_self, andLadderFun_of_not_anc ctrl anc _ hat, Function.update_self]
  · rw [Function.update_of_ne hqt]
    by_cases hq : ∃ j, anc j = q
    · obtain ⟨j, rfl⟩ := hq
      rw [andLadderFun, dite_eq_left ⟨j, rfl⟩, andLadderFun, dite_eq_left ⟨j, rfl⟩]
      simp only [Function.update_of_ne (hat j), Function.update_of_ne (hct _)]
    · rw [andLadderFun_of_not_anc ctrl anc _ (forall_not_of_not_exists hq),
        andLadderFun_of_not_anc ctrl anc _ (forall_not_of_not_exists hq), Function.update_of_ne hqt]

/-- `k`-controlled `P(φ) · R_y(θ)` circuit on controls `ctrl : Fin k ↪ Fin N` matching pattern
`p : Fin k → Bool`, target `target : Fin N`, and `k - 1` clean ancillas
`anc : Fin (k - 1) ↪ Fin N` (`main.tex:299-301`). -/
noncomputable def multiCtrlPhaseRyCircuit {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N),
      (∀ i, ctrl i ≠ target) → (∀ j, anc j ≠ target) → (∀ i j, ctrl i ≠ anc j) →
      (Fin k → Bool) → ℝ → ℝ → Circuit N
  | 0, _, target, _, _, _, _, _, θ, φ =>
    [place1 (gatePhaseRy θ φ) target]
  | 1, ctrl, target, _, hct, _, _, p, θ, φ =>
    let L := xWrapCircuit ctrl p
    L ++ ctrlPhaseRyCircuit (ctrl 0) target (hct 0) θ φ ++ L.reverse
  | m + 2, ctrl, target, anc, _, hat, hca, p, θ, φ =>
    let L := xWrapCircuit ctrl p ++ andLadderCircuit m ctrl anc hca
    L ++ ctrlPhaseRyCircuit (anc (Fin.last m)) target (hat (Fin.last m)) θ φ ++ L.reverse

theorem multiCtrlPhaseRyCircuit_isOver {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N)
      (hct : ∀ i, ctrl i ≠ target) (hat : ∀ j, anc j ≠ target) (hca : ∀ i j, ctrl i ≠ anc j)
      (p : Fin k → Bool) (θ φ : ℝ),
      (multiCtrlPhaseRyCircuit k ctrl target anc hct hat hca p θ φ).IsOver ElementaryGateSet
  | 0, _, _, _, _, _, _, _, _, _ => by
    intro g hg
    simp only [multiCtrlPhaseRyCircuit, List.mem_singleton] at hg
    subst hg
    exact place1_mem_elementary ..
  | 1, ctrl, target, _, hct, _, _, p, θ, φ =>
    isOver_elementary_append
      (isOver_elementary_append (xWrapCircuit_isOver ctrl p)
        (ctrlPhaseRyCircuit_isOver (ctrl 0) target (hct 0) θ φ))
      (isOver_elementary_reverse (xWrapCircuit_isOver ctrl p))
  | m + 2, ctrl, target, anc, _, hat, hca, p, θ, φ =>
    let hL := isOver_elementary_append (xWrapCircuit_isOver ctrl p)
      (andLadderCircuit_isOver m ctrl anc hca)
    isOver_elementary_append
      (isOver_elementary_append hL
        (ctrlPhaseRyCircuit_isOver (anc (Fin.last m)) target (hat (Fin.last m)) θ φ))
      (isOver_elementary_reverse hL)

theorem multiCtrlPhaseRyCircuit_toffoliCount {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N)
      (hct : ∀ i, ctrl i ≠ target) (hat : ∀ j, anc j ≠ target) (hca : ∀ i j, ctrl i ≠ anc j)
      (p : Fin k → Bool) (θ φ : ℝ),
      toffoliCount (multiCtrlPhaseRyCircuit k ctrl target anc hct hat hca p θ φ) =
        if k ≤ 1 then 0 else 2 * (k - 1)
  | 0, _, _, _, _, _, _, _, _, _ => by simp [multiCtrlPhaseRyCircuit]
  | 1, _, _, _, _, _, _, _, _, _ => by
    simp [multiCtrlPhaseRyCircuit]
  | m + 2, ctrl, target, anc, hct, hat, hca, p, θ, φ => by
    simp only [multiCtrlPhaseRyCircuit, toffoliCount_append, toffoliCount_reverse,
      xWrapCircuit_toffoliCount, andLadderCircuit_toffoliCount, ctrlPhaseRyCircuit_toffoliCount]
    have hnot : ¬(m + 2 ≤ 1) := by omega
    simp only [hnot, ↓reduceIte]
    omega

theorem multiCtrlPhaseRyCircuit_cnotCount {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N)
      (hct : ∀ i, ctrl i ≠ target) (hat : ∀ j, anc j ≠ target) (hca : ∀ i j, ctrl i ≠ anc j)
      (p : Fin k → Bool) (θ φ : ℝ),
      cnotCount (multiCtrlPhaseRyCircuit k ctrl target anc hct hat hca p θ φ) =
        if k = 0 then 0 else 2
  | 0, _, _, _, _, _, _, _, _, _ => by simp [multiCtrlPhaseRyCircuit]
  | 1, _, _, _, _, _, _, _, _, _ => by simp [multiCtrlPhaseRyCircuit]
  | m + 2, ctrl, target, anc, hct, hat, hca, p, θ, φ => by
    simp [multiCtrlPhaseRyCircuit, andLadderCircuit_cnotCount]

theorem multiCtrlPhaseRyCircuit_oneQubitCount {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N)
      (hct : ∀ i, ctrl i ≠ target) (hat : ∀ j, anc j ≠ target) (hca : ∀ i j, ctrl i ≠ anc j)
      (p : Fin k → Bool) (θ φ : ℝ),
      oneQubitCount (multiCtrlPhaseRyCircuit k ctrl target anc hct hat hca p θ φ) =
        if k = 0 then 1 else 4 + 2 * (k - hammingWeight p)
  | 0, _, _, _, _, _, _, _, _, _ => by simp [multiCtrlPhaseRyCircuit]
  | 1, ctrl, target, _, hct, _, _, p, θ, φ => by
    simp only [multiCtrlPhaseRyCircuit, oneQubitCount_append, oneQubitCount_reverse,
      xWrapCircuit_oneQubitCount, ctrlPhaseRyCircuit_oneQubitCount, one_ne_zero, ↓reduceIte]
    omega
  | m + 2, ctrl, target, anc, hct, hat, hca, p, θ, φ => by
    simp only [multiCtrlPhaseRyCircuit, oneQubitCount_append, oneQubitCount_reverse,
      xWrapCircuit_oneQubitCount, andLadderCircuit_oneQubitCount,
      ctrlPhaseRyCircuit_oneQubitCount, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte]
    omega

/-- Exact unitary action of `multiCtrlPhaseRyCircuit`: when all `k - 1` ancillas start in `|0⟩`,
it applies `P(φ) · R_y(θ)` to `target` iff `∀ i, x (ctrl i) = p i`, leaving `|x⟩` unchanged
otherwise and cleanly restoring all ancillas to `|0⟩`. -/
theorem multiCtrlPhaseRyCircuit_eval_ket {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N)
      (hct : ∀ i, ctrl i ≠ target) (hat : ∀ j, anc j ≠ target) (hca : ∀ i j, ctrl i ≠ anc j)
      (p : Fin k → Bool) (θ φ : ℝ) (x : Fin N → Bool), (∀ j, x (anc j) = false) →
      (multiCtrlPhaseRyCircuit k ctrl target anc hct hat hca p θ φ).eval (ket x) =
        if ∀ i, x (ctrl i) = p i then
          (place1 (gatePhaseRy θ φ) target).eval (ket x)
        else ket x
  | 0, ctrl, target, _, _, _, _, p, θ, φ, x, _ => by
    simp [multiCtrlPhaseRyCircuit]
  | 1, ctrl, target, _, hct, _, _, p, θ, φ, x, _ => by
    dsimp only [multiCtrlPhaseRyCircuit]
    set L := xWrapCircuit ctrl p
    set y := xWrapFun ctrl p x
    have hLinv : ∀ g ∈ L, g.gate * g.gate = 1 := xWrapCircuit_involutive ctrl p
    have hLx : L.eval (ket x) = ket y := xWrapCircuit_eval_ket ctrl p x
    have hL_upd : ∀ b, L.eval (ket (Function.update x target b)) =
        ket (Function.update y target b) := fun b => by
      rw [xWrapCircuit_eval_ket, xWrapFun_update_of_not_ctrl ctrl p x hct b]
    have hyc : y (ctrl 0) = decide (∀ i : Fin 1, x (ctrl i) = p i) := by
      rw [show y (ctrl 0) = (x (ctrl 0) == p 0) from xWrapFun_ctrl ctrl p x 0]
      rw [Bool.eq_iff_iff]
      simp [Fin.forall_fin_one]
    have hyt : y target = x target := xWrapFun_of_not_ctrl ctrl p x hct
    by_cases hm : ∀ i : Fin 1, x (ctrl i) = p i
    · rw [ite_eq_left hm, eval_place1_ket]
      refine eval_conj_target_update L _ target hLinv x y _ _ hLx hL_upd ?_
      rw [ctrlPhaseRyCircuit_eval_ket, hyc, decide_eq_true hm, ite_eq_left rfl,
        eval_place1_ket, hyt]
    · rw [ite_eq_right hm]
      have hM : (ctrlPhaseRyCircuit (ctrl 0) target (hct 0) θ φ).eval (ket y) = ket y := by
        rw [ctrlPhaseRyCircuit_eval_ket, hyc, decide_eq_false hm]
        simp
      rw [Circuit.eval_append, Circuit.eval_append, hLx, hM, ← hLx,
        eval_reverse_eval_of_involutive L hLinv]
  | m + 2, ctrl, target, anc, hct, hat, hca, p, θ, φ, x, hanc => by
    dsimp only [multiCtrlPhaseRyCircuit]
    set L := xWrapCircuit ctrl p ++ andLadderCircuit m ctrl anc hca
    set x' := xWrapFun ctrl p x
    set y := andLadderFun ctrl anc x'
    have hLinv : ∀ g ∈ L, g.gate * g.gate = 1 := by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact xWrapCircuit_involutive ctrl p g hg
      · exact andLadderCircuit_involutive m ctrl anc hca g hg
    have hx'anc : ∀ j, x' (anc j) = false := fun j => by
      dsimp only [x']
      rw [xWrapFun_of_not_ctrl ctrl p x (fun i => hca i j), hanc j]
    have hLx : L.eval (ket x) = ket y := by
      rw [Circuit.eval_append, xWrapCircuit_eval_ket,
        andLadderCircuit_eval_ket m ctrl anc hca x' hx'anc]
    have hL_upd : ∀ b, L.eval (ket (Function.update x target b)) =
        ket (Function.update y target b) := fun b => by
      rw [Circuit.eval_append, xWrapCircuit_eval_ket,
        xWrapFun_update_of_not_ctrl ctrl p x hct b]
      have hanc' : ∀ j, Function.update x' target b (anc j) = false := fun j => by
        rw [Function.update_of_ne (hat j), hx'anc j]
      rw [andLadderCircuit_eval_ket m ctrl anc hca _ hanc',
        andLadderFun_update_of_disj ctrl anc x' hct hat b]
    have hya : y (anc (Fin.last m)) = decide (∀ i : Fin (m + 2), x (ctrl i) = p i) := by
      dsimp only [y]
      rw [andLadderFun_last_anc ctrl anc x' (hx'anc (Fin.last m)), Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      refine ⟨fun h i => ?_, fun h i => ?_⟩
      · have hi := h i
        rw [show x' (ctrl i) = (x (ctrl i) == p i) from xWrapFun_ctrl ctrl p x i] at hi
        exact beq_iff_eq.mp hi
      · rw [show x' (ctrl i) = (x (ctrl i) == p i) from xWrapFun_ctrl ctrl p x i, h i,
          beq_self_eq_true]
    have hyt : y target = x target := by
      dsimp only [y, x']
      rw [andLadderFun_of_not_anc ctrl anc _ hat, xWrapFun_of_not_ctrl ctrl p x hct]
    by_cases hm : ∀ i : Fin (m + 2), x (ctrl i) = p i
    · rw [ite_eq_left hm, eval_place1_ket]
      refine eval_conj_target_update L _ target hLinv x y _ _ hLx hL_upd ?_
      rw [ctrlPhaseRyCircuit_eval_ket, hya, decide_eq_true hm, ite_eq_left rfl,
        eval_place1_ket, hyt]
    · rw [ite_eq_right hm]
      have hM : (ctrlPhaseRyCircuit (anc (Fin.last m)) target (hat (Fin.last m)) θ φ).eval (ket y)
          = ket y := by
        rw [ctrlPhaseRyCircuit_eval_ket, hya, decide_eq_false hm]
        simp
      rw [Circuit.eval_append, Circuit.eval_append, hLx, hM, ← hLx,
        eval_reverse_eval_of_involutive L hLinv]

/-- `k`-controlled `NOT` (`C^k X`) circuit on controls `ctrl : Fin k ↪ Fin N` matching pattern
`p : Fin k → Bool`, target `target : Fin N`, and `k - 1` clean work ancillas
`anc : Fin (k - 1) ↪ Fin N` (`main.tex:607-609`). -/
noncomputable def multiCtrlNotCircuit {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N),
      (∀ i, ctrl i ≠ target) → (∀ j, anc j ≠ target) → (∀ i j, ctrl i ≠ anc j) →
      (Fin k → Bool) → Circuit N
  | 0, _, target, _, _, _, _, _ =>
    [placeNot target]
  | 1, ctrl, target, _, hct, _, _, p =>
    let L := xWrapCircuit ctrl p
    L ++ [placeCnot (ctrl 0) target (hct 0)] ++ L.reverse
  | m + 2, ctrl, target, anc, _, hat, hca, p =>
    let L := xWrapCircuit ctrl p ++ andLadderCircuit m ctrl anc hca
    L ++ [placeCnot (anc (Fin.last m)) target (hat (Fin.last m))] ++ L.reverse

theorem multiCtrlNotCircuit_isOver {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N)
      (hct : ∀ i, ctrl i ≠ target) (hat : ∀ j, anc j ≠ target) (hca : ∀ i j, ctrl i ≠ anc j)
      (p : Fin k → Bool),
      (multiCtrlNotCircuit k ctrl target anc hct hat hca p).IsOver ElementaryGateSet
  | 0, _, _, _, _, _, _, _ => by
    intro g hg
    simp only [multiCtrlNotCircuit, List.mem_singleton] at hg
    subst hg
    exact placeNot_mem_elementary _
  | 1, ctrl, target, _, hct, _, _, p =>
    isOver_elementary_append
      (isOver_elementary_append (xWrapCircuit_isOver ctrl p) (by
        intro g hg; simp only [List.mem_singleton] at hg; subst hg
        exact placeCnot_mem_elementary ..))
      (isOver_elementary_reverse (xWrapCircuit_isOver ctrl p))
  | m + 2, ctrl, target, anc, _, hat, hca, p =>
    let hL := isOver_elementary_append (xWrapCircuit_isOver ctrl p)
      (andLadderCircuit_isOver m ctrl anc hca)
    isOver_elementary_append
      (isOver_elementary_append hL (by
        intro g hg; simp only [List.mem_singleton] at hg; subst hg
        exact placeCnot_mem_elementary ..))
      (isOver_elementary_reverse hL)

theorem multiCtrlNotCircuit_toffoliCount {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N)
      (hct : ∀ i, ctrl i ≠ target) (hat : ∀ j, anc j ≠ target) (hca : ∀ i j, ctrl i ≠ anc j)
      (p : Fin k → Bool),
      toffoliCount (multiCtrlNotCircuit k ctrl target anc hct hat hca p) =
        if k ≤ 1 then 0 else 2 * (k - 1)
  | 0, _, _, _, _, _, _, _ => by simp [multiCtrlNotCircuit]
  | 1, _, _, _, _, _, _, _ => by simp [multiCtrlNotCircuit]
  | m + 2, ctrl, target, anc, hct, hat, hca, p => by
    simp only [multiCtrlNotCircuit, toffoliCount_append, toffoliCount_reverse,
      xWrapCircuit_toffoliCount, andLadderCircuit_toffoliCount,
      toffoliCount_singleton_placeCnot]
    have hnot : ¬(m + 2 ≤ 1) := by omega
    simp only [hnot, ↓reduceIte]
    omega

theorem multiCtrlNotCircuit_cnotCount {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N)
      (hct : ∀ i, ctrl i ≠ target) (hat : ∀ j, anc j ≠ target) (hca : ∀ i j, ctrl i ≠ anc j)
      (p : Fin k → Bool),
      cnotCount (multiCtrlNotCircuit k ctrl target anc hct hat hca p) =
        if k = 0 then 0 else 1
  | 0, _, _, _, _, _, _, _ => by simp [multiCtrlNotCircuit]
  | 1, _, _, _, _, _, _, _ => by simp [multiCtrlNotCircuit]
  | m + 2, ctrl, target, anc, hct, hat, hca, p => by
    simp [multiCtrlNotCircuit, andLadderCircuit_cnotCount]

theorem multiCtrlNotCircuit_oneQubitCount {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N)
      (hct : ∀ i, ctrl i ≠ target) (hat : ∀ j, anc j ≠ target) (hca : ∀ i j, ctrl i ≠ anc j)
      (p : Fin k → Bool),
      oneQubitCount (multiCtrlNotCircuit k ctrl target anc hct hat hca p) =
        if k = 0 then 1 else 2 * (k - hammingWeight p)
  | 0, _, _, _, _, _, _, _ => by simp [multiCtrlNotCircuit]
  | 1, ctrl, target, _, hct, _, _, p => by
    simp only [multiCtrlNotCircuit, oneQubitCount_append, oneQubitCount_reverse,
      xWrapCircuit_oneQubitCount, oneQubitCount_singleton_placeCnot, one_ne_zero, ↓reduceIte]
    omega
  | m + 2, ctrl, target, anc, hct, hat, hca, p => by
    simp only [multiCtrlNotCircuit, oneQubitCount_append, oneQubitCount_reverse,
      xWrapCircuit_oneQubitCount, andLadderCircuit_oneQubitCount,
      oneQubitCount_singleton_placeCnot, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte]
    omega

/-- Exact action of `multiCtrlNotCircuit`: when all `k - 1` work ancillas start in `|0⟩`,
flips `target` iff `∀ i, x (ctrl i) = p i`, cleanly restoring all work ancillas to `|0⟩`. -/
theorem multiCtrlNotCircuit_eval_ket {N : ℕ} :
    ∀ (k : ℕ) (ctrl : Fin k ↪ Fin N) (target : Fin N) (anc : Fin (k - 1) ↪ Fin N)
      (hct : ∀ i, ctrl i ≠ target) (hat : ∀ j, anc j ≠ target) (hca : ∀ i j, ctrl i ≠ anc j)
      (p : Fin k → Bool) (x : Fin N → Bool), (∀ j, x (anc j) = false) →
      (multiCtrlNotCircuit k ctrl target anc hct hat hca p).eval (ket x) =
        ket (Function.update x target (x target ^^ decide (∀ i, x (ctrl i) = p i)))
  | 0, ctrl, target, _, _, _, _, p, x, _ => by
    simp [multiCtrlNotCircuit, eval_placeNot_ket]
  | 1, ctrl, target, _, hct, _, _, p, x, _ => by
    dsimp only [multiCtrlNotCircuit]
    set L := xWrapCircuit ctrl p
    set y := xWrapFun ctrl p x
    have hLinv : ∀ g ∈ L, g.gate * g.gate = 1 := xWrapCircuit_involutive ctrl p
    have hLx : L.eval (ket x) = ket y := xWrapCircuit_eval_ket ctrl p x
    have hyt : y target = x target := xWrapFun_of_not_ctrl ctrl p x hct
    have hyc : y (ctrl 0) = decide (∀ i : Fin 1, x (ctrl i) = p i) := by
      rw [show y (ctrl 0) = (x (ctrl 0) == p 0) from xWrapFun_ctrl ctrl p x 0, Bool.eq_iff_iff]
      simp [Fin.forall_fin_one]
    refine eval_conj_target_ket L _ target hLinv x y _ hLx ?_ ?_
    · rw [xWrapCircuit_eval_ket, xWrapFun_update_of_not_ctrl ctrl p x hct]
    · rw [Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket, hyt, hyc]
  | m + 2, ctrl, target, anc, hct, hat, hca, p, x, hanc => by
    dsimp only [multiCtrlNotCircuit]
    set L := xWrapCircuit ctrl p ++ andLadderCircuit m ctrl anc hca
    set x' := xWrapFun ctrl p x
    set y := andLadderFun ctrl anc x'
    have hLinv : ∀ g ∈ L, g.gate * g.gate = 1 := by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact xWrapCircuit_involutive ctrl p g hg
      · exact andLadderCircuit_involutive m ctrl anc hca g hg
    have hx'anc : ∀ j, x' (anc j) = false := fun j => by
      dsimp only [x']
      rw [xWrapFun_of_not_ctrl ctrl p x (fun i => hca i j), hanc j]
    have hLx : L.eval (ket x) = ket y := by
      rw [Circuit.eval_append, xWrapCircuit_eval_ket,
        andLadderCircuit_eval_ket m ctrl anc hca x' hx'anc]
    have hyt : y target = x target := by
      dsimp only [y, x']
      rw [andLadderFun_of_not_anc ctrl anc _ hat, xWrapFun_of_not_ctrl ctrl p x hct]
    have hya : y (anc (Fin.last m)) = decide (∀ i : Fin (m + 2), x (ctrl i) = p i) := by
      dsimp only [y]
      rw [andLadderFun_last_anc ctrl anc x' (hx'anc (Fin.last m)), Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      refine ⟨fun h i => ?_, fun h i => ?_⟩
      · have hi := h i
        rw [show x' (ctrl i) = (x (ctrl i) == p i) from xWrapFun_ctrl ctrl p x i] at hi
        exact beq_iff_eq.mp hi
      · rw [show x' (ctrl i) = (x (ctrl i) == p i) from xWrapFun_ctrl ctrl p x i, h i,
          beq_self_eq_true]
    refine eval_conj_target_ket L _ target hLinv x y _ hLx ?_ ?_
    · rw [Circuit.eval_append, xWrapCircuit_eval_ket,
        xWrapFun_update_of_not_ctrl ctrl p x hct]
      have hanc' : ∀ j, Function.update x' target
          (x target ^^ decide (∀ i, x (ctrl i) = p i)) (anc j) = false := fun j => by
        rw [Function.update_of_ne (hat j), hx'anc j]
      rw [andLadderCircuit_eval_ket m ctrl anc hca _ hanc',
        andLadderFun_update_of_disj ctrl anc x' hct hat]
    · rw [Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket, hyt, hya]

end Papers.arxiv_2310_19309
