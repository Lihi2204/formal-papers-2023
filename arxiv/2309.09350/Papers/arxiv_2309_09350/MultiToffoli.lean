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

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import Papers.arxiv_2309_09350.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-Controlled Toffoli Gates (`arXiv:2309.09350`, Section 4.1 Lemma 1)

This module formalizes Lemma 1 (Parts I and II) of Bagherimehrab and Aspuru-Guzik,
*Efficient Quantum Algorithm for All Quantum Wavelet Transforms* (`arXiv:2309.09350`),
together with general bridge lemmas connecting `Cslib.Quantum.GateCode` / `Circuit.ofCodes`
to our gate-set and gate-count predicates:

* **Lemma 1(I)** (`lemma_multiToffoli_part1`): exact implementation of the `(m + 1)`-qubit
  multi-controlled Toffoli gate `Λ_1^m(X)` (`m ≥ 3`) using `0` ancillas, `m - 2` borrowed
  qubits, and **exact `4m - 8` Toffoli gates** (via a palindromic dirty-ancilla V-cycle
  construction `vCycleCodes`).
* **Lemma 1(II)** (`lemma_multiToffoli_part2`): exact implementation of `Λ_1^m(X)` (`m ≥ 3`)
  using `0` ancillas, `1` borrowed qubit, and at most `8m` Toffoli gates (splitting the controls
  in half and borrowing each half for the other).

## Main definitions

* `vCycleCodes`: palindromic `(2|cs| - 3)`-Toffoli dirty-ancilla V-cycle gadget.
* `mctDirtyCodes`: `4m - 8` Toffoli circuit using `m - 2` borrowed qubits.
* `mctDirtyAny`: uniform `≥ 2`-control wrapper (`1` Toffoli at `m = 2`, `mctDirtyCodes` at `m ≥ 3`).
* `mctOneBorrCodes`: `≤ 8m` Toffoli circuit using `1` borrowed qubit.
* `notLayerCodes`: layer of NOT gates flipping a list of wires.

## Main results

* `classicalRun_mctDirtyCodes`, `classicalRun_mctOneBorrCodes`: exact basis-state semantics.
* `lemma_multiToffoli_part1`, `lemma_multiToffoli_part2`: Lemma 1 (Parts I and II).
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-! ### Bridges between `GateCode` / `Circuit.ofCodes` and circuit predicates -/

theorem length_ofCodes_of_wf {N : ℕ} {gs : List GateCode}
    (hwf : ∀ g ∈ gs, WellFormed N g) :
    (Circuit.ofCodes N gs).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg : WellFormed N g := hwf g (List.mem_cons_self ..)
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr hg)
    simp only [Circuit.ofCodes, List.filterMap_cons, hpg, List.length_cons]
    exact congrArg Nat.succ (ih fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg'))

theorem isOver_ofCodes_toffoliOnly {N : ℕ} {gs : List GateCode}
    (htof : ∀ g ∈ gs, g.1 = false ∧ g.2.2.length = 2) :
    Circuit.IsOver ToffoliOnly (Circuit.ofCodes N gs) := by
  intro pg hpg
  simp only [Circuit.ofCodes, List.mem_filterMap] at hpg
  obtain ⟨g, hg, hsome⟩ := hpg
  obtain ⟨h1, hlen⟩ := htof g hg
  rcases g with ⟨b, t, cs⟩
  subst h1
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;> simp at hlen
  simp only [toPlacedGate?] at hsome
  split_ifs at hsome
  simp only [Option.some.injEq] at hsome
  subst hsome
  exact (mem_toffoliOnly_iff _).mpr rfl

theorem isOver_ofCodes_classical {N : ℕ} {gs : List GateCode}
    (hcls : IsClassical N gs) :
    Circuit.IsOver ClassicalGates (Circuit.ofCodes N gs) := by
  intro pg hpg
  simp only [Circuit.ofCodes, List.mem_filterMap] at hpg
  obtain ⟨g, hg, hsome⟩ := hpg
  obtain ⟨h1, hwf⟩ := hcls g hg
  rcases g with ⟨b, t, cs⟩
  subst h1
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩
  · simp only [toPlacedGate?] at hsome; split_ifs at hsome
    simp only [Option.some.injEq] at hsome; subst hsome
    exact (mem_classicalGates_iff _).mpr (Or.inl rfl)
  · simp only [toPlacedGate?] at hsome; split_ifs at hsome
    simp only [Option.some.injEq] at hsome; subst hsome
    exact (mem_classicalGates_iff _).mpr (Or.inr (Or.inl rfl))
  · simp only [toPlacedGate?] at hsome; split_ifs at hsome
    simp only [Option.some.injEq] at hsome; subst hsome
    exact (mem_classicalGates_iff _).mpr (Or.inr (Or.inr rfl))
  · simp [WellFormed] at hwf

theorem isOver_ofCodes_cliffordToffoli {N : ℕ} (gs : List GateCode) :
    Circuit.IsOver CliffordToffoliGates (Circuit.ofCodes N gs) := by
  intro pg hpg
  simp only [Circuit.ofCodes, List.mem_filterMap] at hpg
  obtain ⟨g, _, hsome⟩ := hpg
  rcases g with ⟨b, t, cs⟩
  cases b
  · rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩
    · simp only [toPlacedGate?] at hsome; split_ifs at hsome
      simp only [Option.some.injEq] at hsome; subst hsome
      exact (mem_cliffordToffoliGates_iff _).mpr (Or.inr (Or.inl rfl))
    · simp only [toPlacedGate?] at hsome; split_ifs at hsome
      simp only [Option.some.injEq] at hsome; subst hsome
      exact (mem_cliffordToffoliGates_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · simp only [toPlacedGate?] at hsome; split_ifs at hsome
      simp only [Option.some.injEq] at hsome; subst hsome
      exact (mem_cliffordToffoliGates_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))
    · simp [toPlacedGate?] at hsome
  · rcases cs with _ | _
    · simp only [toPlacedGate?] at hsome; split_ifs at hsome
      simp only [Option.some.injEq] at hsome; subst hsome
      exact (mem_cliffordToffoliGates_iff _).mpr (Or.inl rfl)
    · simp [toPlacedGate?] at hsome

private theorem hadamard_ne_not : Gate.hadamard ≠ Gate.not := by
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) (fun _ => false)) (fun _ => false)
  have hH : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ => false) (fun _ => false) = ((Real.sqrt 2)⁻¹ : ℝ) := by
    rw [Gate.hadamard_apply]; simp
  have hX : (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ => false) (fun _ => false) = 0 := by
    change ((Gate.ofPerm _ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ => false) (fun _ => false) = 0
    rw [Gate.ofPerm_apply]
    refine ite_eq_right fun heq => ?_
    have h0 := congrFun heq 0
    simp [Function.Involutive.toPerm] at h0
  rw [hH, hX] at h00
  have hpos : (Real.sqrt 2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact hpos (Complex.ofReal_eq_zero.mp h00)

private theorem wf_cnot_cond {N t c₁ : ℕ} (hg : WellFormed N (false, t, [c₁])) :
    c₁ < N ∧ t < N ∧ c₁ ≠ t := by
  rcases hg with ⟨_, hnd, hlt⟩
  have h1 : t ≠ c₁ := by
    have := (List.nodup_cons.mp hnd).1
    intro h; exact this (by simp [h])
  exact ⟨hlt c₁ (by simp), hlt t (by simp), Ne.symm h1⟩

private theorem wf_toffoli_cond {N t c₁ c₂ : ℕ} (hg : WellFormed N (false, t, [c₁, c₂])) :
    c₁ < N ∧ c₂ < N ∧ t < N ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t := by
  rcases hg with ⟨_, hnd, hlt⟩
  have h1 := (List.nodup_cons.mp hnd).1
  have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  exact ⟨hlt c₁ (by simp), hlt c₂ (by simp), hlt t (by simp),
    fun h => h2 (by simp [h]), fun h => h1 (by simp [h]), fun h => h1 (by simp [h])⟩

private theorem toPlacedGate?_cnot_eq {N t c₁ : ℕ} (hg : WellFormed N (false, t, [c₁])) :
    ∃ w, toPlacedGate? N (false, t, [c₁]) = some ⟨2, Gate.cnot, w⟩ := by
  have hcond := wf_cnot_cond hg
  exact ⟨_, by simp only [toPlacedGate?]; rw [dite_eq_left hcond]⟩

private theorem toPlacedGate?_toffoli_eq {N t c₁ c₂ : ℕ} (hg : WellFormed N (false, t, [c₁, c₂])) :
    ∃ w, toPlacedGate? N (false, t, [c₁, c₂]) = some ⟨3, Gate.toffoli, w⟩ := by
  have hcond := wf_toffoli_cond hg
  exact ⟨_, by simp only [toPlacedGate?]; rw [dite_eq_left hcond]⟩

theorem countGate_ofCodes_hadamard {N : ℕ} {gs : List GateCode}
    (hwf : ∀ g ∈ gs, WellFormed N g) :
    countGate Gate.hadamard (Circuit.ofCodes N gs) = gs.countP (fun g => g.1) := by
  induction gs with
  | nil => simp [Circuit.ofCodes, countGate_nil]
  | cons g gs ih =>
    have hg : WellFormed N g := hwf g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, WellFormed N g' := fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg')
    rcases g with ⟨b, t, cs⟩
    cases b
    · rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩
      · have ht : t < N := hg.2.2 t (List.mem_cons_self ..)
        have hne : (⟨1, Gate.not⟩ : Σ j, Gate j) ≠ ⟨1, Gate.hadamard⟩ := fun h =>
          hadamard_ne_not (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
        simp only [Circuit.ofCodes, List.filterMap_cons, toPlacedGate?, ht, ↓reduceDIte,
          countGate_cons, hne, ↓reduceIte, add_zero, List.countP_cons, Bool.false_eq_true]
        exact ih hgs
      · obtain ⟨w, hpg⟩ := toPlacedGate?_cnot_eq hg
        have hne : (⟨2, Gate.cnot⟩ : Σ j, Gate j) ≠ ⟨1, Gate.hadamard⟩ := fun h =>
          absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
        simp only [Circuit.ofCodes, List.filterMap_cons, hpg, countGate_cons, hne, ↓reduceIte,
          add_zero, List.countP_cons, Bool.false_eq_true]
        exact ih hgs
      · obtain ⟨w, hpg⟩ := toPlacedGate?_toffoli_eq hg
        have hne : (⟨3, Gate.toffoli⟩ : Σ j, Gate j) ≠ ⟨1, Gate.hadamard⟩ := fun h =>
          absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
        simp only [Circuit.ofCodes, List.filterMap_cons, hpg, countGate_cons, hne, ↓reduceIte,
          add_zero, List.countP_cons, Bool.false_eq_true]
        exact ih hgs
      · simp [WellFormed] at hg
    · rcases hg with ⟨ht, rfl⟩
      simp only [Circuit.ofCodes, List.filterMap_cons, toPlacedGate?, ht, ↓reduceDIte,
        countGate_cons, ↓reduceIte, List.countP_cons]
      exact congrArg (· + 1) (ih hgs)

theorem countGate_ofCodes_not {N : ℕ} {gs : List GateCode}
    (hwf : ∀ g ∈ gs, WellFormed N g) :
    countGate Gate.not (Circuit.ofCodes N gs) =
      gs.countP (fun g => !g.1 && g.2.2.isEmpty) := by
  induction gs with
  | nil => simp [Circuit.ofCodes, countGate_nil]
  | cons g gs ih =>
    have hg : WellFormed N g := hwf g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, WellFormed N g' := fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg')
    rcases g with ⟨b, t, cs⟩
    cases b
    · rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩
      · have ht : t < N := hg.2.2 t (List.mem_cons_self ..)
        simp only [Circuit.ofCodes, List.filterMap_cons, toPlacedGate?, ht, ↓reduceDIte,
          countGate_cons, ↓reduceIte, List.countP_cons, Bool.not_false, List.isEmpty_nil,
          Bool.and_self]
        exact congrArg (· + 1) (ih hgs)
      · obtain ⟨w, hpg⟩ := toPlacedGate?_cnot_eq hg
        have hne : (⟨2, Gate.cnot⟩ : Σ j, Gate j) ≠ ⟨1, Gate.not⟩ := fun h =>
          absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
        simp only [Circuit.ofCodes, List.filterMap_cons, hpg, countGate_cons, hne, ↓reduceIte,
          add_zero, List.countP_cons, Bool.not_false, List.isEmpty_cons, Bool.and_false,
          Bool.false_eq_true]
        exact ih hgs
      · obtain ⟨w, hpg⟩ := toPlacedGate?_toffoli_eq hg
        have hne : (⟨3, Gate.toffoli⟩ : Σ j, Gate j) ≠ ⟨1, Gate.not⟩ := fun h =>
          absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
        simp only [Circuit.ofCodes, List.filterMap_cons, hpg, countGate_cons, hne, ↓reduceIte,
          add_zero, List.countP_cons, Bool.not_false, List.isEmpty_cons, Bool.and_false,
          Bool.false_eq_true]
        exact ih hgs
      · simp [WellFormed] at hg
    · rcases hg with ⟨ht, rfl⟩
      have hne : (⟨1, Gate.hadamard⟩ : Σ j, Gate j) ≠ ⟨1, Gate.not⟩ := fun h =>
        hadamard_ne_not (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      simp only [Circuit.ofCodes, List.filterMap_cons, toPlacedGate?, ht, ↓reduceDIte,
        countGate_cons, hne, ↓reduceIte, add_zero, List.countP_cons, Bool.not_true,
        Bool.false_and, Bool.false_eq_true]
      exact ih hgs

theorem countGate_ofCodes_toffoli {N : ℕ} {gs : List GateCode}
    (hwf : ∀ g ∈ gs, WellFormed N g) :
    countGate Gate.toffoli (Circuit.ofCodes N gs) =
      gs.countP (fun g => !g.1 && decide (g.2.2.length = 2)) := by
  induction gs with
  | nil => simp [Circuit.ofCodes, countGate_nil]
  | cons g gs ih =>
    have hg : WellFormed N g := hwf g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, WellFormed N g' := fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg')
    rcases g with ⟨b, t, cs⟩
    cases b
    · rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩
      · have ht : t < N := hg.2.2 t (List.mem_cons_self ..)
        have hne : (⟨1, Gate.not⟩ : Σ j, Gate j) ≠ ⟨3, Gate.toffoli⟩ := fun h =>
          absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
        simp only [Circuit.ofCodes, List.filterMap_cons, toPlacedGate?, ht, ↓reduceDIte,
          countGate_cons, hne, ↓reduceIte, add_zero, List.countP_cons, Bool.not_false,
          List.length_nil, show (0 : ℕ) ≠ 2 by decide, decide_false, Bool.and_false,
          Bool.false_eq_true]
        exact ih hgs
      · obtain ⟨w, hpg⟩ := toPlacedGate?_cnot_eq hg
        have hne : (⟨2, Gate.cnot⟩ : Σ j, Gate j) ≠ ⟨3, Gate.toffoli⟩ := fun h =>
          absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
        simp only [Circuit.ofCodes, List.filterMap_cons, hpg, countGate_cons, hne, ↓reduceIte,
          add_zero, List.countP_cons, Bool.not_false, List.length_cons, List.length_nil,
          show (1 : ℕ) ≠ 2 by decide, decide_false, Bool.and_false, Bool.false_eq_true]
        exact ih hgs
      · obtain ⟨w, hpg⟩ := toPlacedGate?_toffoli_eq hg
        simp only [Circuit.ofCodes, List.filterMap_cons, hpg, countGate_cons, ↓reduceIte,
          List.countP_cons, Bool.not_false, List.length_cons, List.length_nil, decide_true,
          Bool.and_self]
        exact congrArg (· + 1) (ih hgs)
      · simp [WellFormed] at hg
    · rcases hg with ⟨ht, rfl⟩
      have hne : (⟨1, Gate.hadamard⟩ : Σ j, Gate j) ≠ ⟨3, Gate.toffoli⟩ := fun h =>
        absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
      simp only [Circuit.ofCodes, List.filterMap_cons, toPlacedGate?, ht, ↓reduceDIte,
        countGate_cons, hne, ↓reduceIte, add_zero, List.countP_cons, Bool.not_true,
        Bool.false_and, Bool.false_eq_true]
      exact ih hgs

theorem classicalRun_reverse_eq_unrun {N : ℕ} (gs : List GateCode) (x : Fin N → Bool) :
    classicalRun gs.reverse x = classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, classicalRun_append, ih, classicalRun_cons, classicalRun_nil,
      classicalUnrun_cons]

theorem classicalRun_self_of_reverse_eq {N : ℕ} {gs : List GateCode}
    (hcls : IsClassical N gs) (hpal : gs.reverse = gs) (x : Fin N → Bool) :
    classicalRun gs (classicalRun gs x) = x := by
  calc classicalRun gs (classicalRun gs x)
      = classicalRun gs.reverse (classicalRun gs x) := by rw [hpal]
    _ = classicalUnrun gs (classicalRun gs x) := classicalRun_reverse_eq_unrun gs _
    _ = x := classicalUnrun_classicalRun hcls x

theorem implementsWithAncillaBorrowed_of_classical {n a b : ℕ} {gs : List GateCode}
    (hcls : IsClassical (n + a + b) gs) (σ : Equiv.Perm (Fin n → Bool))
    (hrun : ∀ (x : Fin n → Bool) (g : Fin b → Bool),
      classicalRun gs (combineRegs x (fun _ : Fin a => false) g) =
        combineRegs (σ x) (fun _ : Fin a => false) g) :
    ImplementsWithAncillaBorrowed n a b (Gate.ofPerm σ) (Circuit.ofCodes (n + a + b) gs) := by
  rw [implementsWithAncillaBorrowed_iff]
  intro x g
  rw [Circuit.eval_ofCodes_ket hcls, hrun x g]
  symm
  rw [Finset.sum_eq_single (σ x)]
  · simp [Gate.ofPerm_apply]
  · intro y _ hy
    rw [Gate.ofPerm_apply]; simp [hy]
  · simp

/-- List of NOT gates flipping every wire in `qs`. -/
def notLayerCodes (qs : List ℕ) : List GateCode :=
  qs.map fun q => (false, q, [])

theorem notLayerCodes_length (qs : List ℕ) : (notLayerCodes qs).length = qs.length := by
  simp [notLayerCodes]

theorem notLayerCodes_mem_iff {qs : List ℕ} {g : GateCode} :
    g ∈ notLayerCodes qs ↔ ∃ q ∈ qs, g = (false, q, []) := by
  simp [notLayerCodes, eq_comm]

theorem notLayerCodes_countP_hadamard (qs : List ℕ) :
    (notLayerCodes qs).countP (fun g => g.1) = 0 := by
  rw [List.countP_eq_zero]
  intro g hg
  rw [notLayerCodes_mem_iff] at hg
  obtain ⟨_, _, rfl⟩ := hg
  simp

theorem notLayerCodes_countP_not (qs : List ℕ) :
    (notLayerCodes qs).countP (fun g => !g.1 && g.2.2.isEmpty) = qs.length := by
  simp [notLayerCodes]

theorem notLayerCodes_countP_toffoli (qs : List ℕ) :
    (notLayerCodes qs).countP (fun g => !g.1 && decide (g.2.2.length = 2)) = 0 := by
  rw [List.countP_eq_zero]
  intro g hg
  rw [notLayerCodes_mem_iff] at hg
  obtain ⟨_, _, rfl⟩ := hg
  simp

theorem notLayerCodes_isClassical {N : ℕ} {qs : List ℕ} (hlt : ∀ q ∈ qs, q < N) :
    IsClassical N (notLayerCodes qs) := by
  intro g hg
  simp only [notLayerCodes, List.mem_map] at hg
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨rfl, by simp, by simp, fun r hr => ?_⟩
  simp only [List.mem_singleton] at hr
  rw [hr]
  exact hlt q hq

theorem classicalRun_notLayerCodes {N : ℕ} {qs : List ℕ} (hnd : qs.Nodup)
    (hlt : ∀ q ∈ qs, q < N) (x : Fin N → Bool) (p : Fin N) :
    classicalRun (notLayerCodes qs) x p = if p.val ∈ qs then !x p else x p := by
  induction qs generalizing x with
  | nil => simp [notLayerCodes]
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    have hq_lt : q < N := hlt q (List.mem_cons_self ..)
    have hqs_lt : ∀ r ∈ qs, r < N := fun r hr => hlt r (List.mem_cons_of_mem _ hr)
    rw [show notLayerCodes (q :: qs) = (false, q, []) :: notLayerCodes qs from rfl,
      classicalRun_cons, ih hnd.2 hqs_lt]
    have hstep : classicalStep (false, q, []) x p = if p.val = q then !x p else x p := by
      simp only [classicalStep, target_mk, controls_mk, hq_lt, ↓reduceDIte, List.all_nil,
        Bool.xor_true, Function.update_apply]
      by_cases h : p.val = q
      · have hp : p = ⟨q, hq_lt⟩ := Fin.ext h
        simp [hp]
      · have hp : p ≠ ⟨q, hq_lt⟩ := fun heq => h (congrArg Fin.val heq)
        simp [hp, h]
    rw [hstep]
    by_cases hpq : p.val = q
    · simp [hpq, hnd.1]
    · simp [hpq]

/-! ### Lemma 1 (Part I): Exact `4m - 8` Toffolis with `m - 2` borrowed qubits -/

/-- Palindromic dirty-ancilla V-cycle: given controls `cs` (`|cs| ≥ 2`) and borrowed wires `bs`
(`|bs| = |cs| - 1`), `vCycleCodes cs bs` uses `2|cs| - 3` Toffoli gates, is palindromic, and
flips `bs.head` by `cs.all (readBit x)` while never modifying `cs`. -/
def vCycleCodes : List ℕ → List ℕ → List GateCode
  | [c₀, c₁], [b₀] => [(false, b₀, [c₀, c₁])]
  | c :: c₁ :: c₂ :: cs, b :: b' :: bs =>
    (false, b, [c, b']) :: (vCycleCodes (c₁ :: c₂ :: cs) (b' :: bs) ++ [(false, b, [c, b'])])
  | _, _ => []

theorem vCycleCodes_length :
    ∀ (cs bs : List ℕ), 2 ≤ cs.length → bs.length + 1 = cs.length →
      (vCycleCodes cs bs).length = 2 * cs.length - 3
  | [c₀, c₁], [b₀], _, _ => rfl
  | c :: c₁ :: c₂ :: cs, b :: b' :: bs, _, hlen => by
    simp only [vCycleCodes, List.length_cons, List.length_append, List.length_nil] at hlen ⊢
    have ih := vCycleCodes_length (c₁ :: c₂ :: cs) (b' :: bs) (by simp)
      (by simp only [List.length_cons]; omega)
    simp only [List.length_cons] at ih
    omega
  | [], _, h2, _ => by simp at h2
  | [_], _, h2, _ => by simp at h2
  | _ :: _ :: _, [], _, hlen => by simp at hlen
  | _ :: _ :: _ :: _, [_], _, hlen => by simp at hlen
  | [_, _], _ :: _ :: _, _, hlen => by simp at hlen

theorem vCycleCodes_reverse :
    ∀ (cs bs : List ℕ), (vCycleCodes cs bs).reverse = vCycleCodes cs bs
  | [c₀, c₁], [b₀] => rfl
  | c :: c₁ :: c₂ :: cs, b :: b' :: bs => by
    simp only [vCycleCodes, List.reverse_cons, List.reverse_append, List.reverse_nil,
      List.nil_append, List.cons_append]
    rw [vCycleCodes_reverse (c₁ :: c₂ :: cs) (b' :: bs)]
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, [] => by simp [vCycleCodes]
  | _ :: _ :: _ :: _, [_] => rfl
  | [_, _], _ :: _ :: _ => rfl

theorem vCycleCodes_all_toffoli :
    ∀ (cs bs : List ℕ) (g : GateCode), g ∈ vCycleCodes cs bs → g.1 = false ∧ g.2.2.length = 2
  | [c₀, c₁], [b₀], g, hg => by
    simp only [vCycleCodes, List.mem_singleton] at hg; subst hg; exact ⟨rfl, rfl⟩
  | c :: c₁ :: c₂ :: cs, b :: b' :: bs, g, hg => by
    simp only [vCycleCodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | hg | rfl
    · exact ⟨rfl, rfl⟩
    · exact vCycleCodes_all_toffoli (c₁ :: c₂ :: cs) (b' :: bs) g hg
    · exact ⟨rfl, rfl⟩
  | [], _, _, hg => by simp [vCycleCodes] at hg
  | [_], _, _, hg => by simp [vCycleCodes] at hg
  | _ :: _ :: _, [], _, hg => by simp [vCycleCodes] at hg
  | _ :: _ :: _ :: _, [_], _, hg => by simp [vCycleCodes] at hg
  | [_, _], _ :: _ :: _, _, hg => by simp [vCycleCodes] at hg

theorem vCycleCodes_target_mem :
    ∀ (cs bs : List ℕ) (g : GateCode), g ∈ vCycleCodes cs bs → target g ∈ bs
  | [c₀, c₁], [b₀], g, hg => by
    simp only [vCycleCodes, List.mem_singleton] at hg; subst hg; simp
  | c :: c₁ :: c₂ :: cs, b :: b' :: bs, g, hg => by
    simp only [vCycleCodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | hg | rfl
    · simp
    · exact List.mem_cons_of_mem _ (vCycleCodes_target_mem (c₁ :: c₂ :: cs) (b' :: bs) g hg)
    · simp
  | [], _, _, hg => by simp [vCycleCodes] at hg
  | [_], _, _, hg => by simp [vCycleCodes] at hg
  | _ :: _ :: _, [], _, hg => by simp [vCycleCodes] at hg
  | _ :: _ :: _ :: _, [_], _, hg => by simp [vCycleCodes] at hg
  | [_, _], _ :: _ :: _, _, hg => by simp [vCycleCodes] at hg

theorem vCycleCodes_controls_mem :
    ∀ (cs bs : List ℕ) (g : GateCode), g ∈ vCycleCodes cs bs →
      ∀ q ∈ controls g, q ∈ cs ++ bs
  | [c₀, c₁], [b₀], g, hg, q, hq => by
    simp only [vCycleCodes, List.mem_singleton] at hg; subst hg
    simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp
  | c :: c₁ :: c₂ :: cs, b :: b' :: bs, g, hg, q, hq => by
    simp only [vCycleCodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | hg | rfl
    · simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp
    · have hm := vCycleCodes_controls_mem (c₁ :: c₂ :: cs) (b' :: bs) g hg q hq
      simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto
    · simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp
  | [], _, _, hg, _, _ => by simp [vCycleCodes] at hg
  | [_], _, _, hg, _, _ => by simp [vCycleCodes] at hg
  | _ :: _ :: _, [], _, hg, _, _ => by simp [vCycleCodes] at hg
  | _ :: _ :: _ :: _, [_], _, hg, _, _ => by simp [vCycleCodes] at hg
  | [_, _], _ :: _ :: _, _, hg, _, _ => by simp [vCycleCodes] at hg

private theorem nodup_triple_of_perm {a b c : ℕ} (h : [a, b, c].Nodup) :
    [c, a, b].Nodup := by
  have hperm : List.Perm [c, a, b] [a, b, c] := by
    trans [a, c, b]
    · exact List.Perm.swap a c [b]
    · exact List.Perm.cons a (List.Perm.swap b c [])
  exact hperm.nodup_iff.mpr h

private theorem nodup_triple_acb {a b c : ℕ} (h : [a, b, c].Nodup) :
    [b, a, c].Nodup :=
  (List.Perm.swap a b [c]).nodup_iff.mpr h

theorem vCycleCodes_isClassical {N : ℕ} :
    ∀ (cs bs : List ℕ), (cs ++ bs).Nodup → (∀ q ∈ cs ++ bs, q < N) →
      IsClassical N (vCycleCodes cs bs)
  | [c₀, c₁], [b₀], hnd, hlt => by
    intro g hg
    simp only [vCycleCodes, List.mem_singleton] at hg
    subst hg
    refine ⟨rfl, by simp, nodup_triple_of_perm hnd, fun q hq => hlt q ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  | c :: c₁ :: c₂ :: cs, b :: b' :: bs, hnd, hlt => by
    have hnd_sub : ((c₁ :: c₂ :: cs) ++ (b' :: bs)).Nodup :=
      hnd.sublist (List.Sublist.append (List.sublist_cons_self _ _) (List.sublist_cons_self _ _))
    have hlt_sub : ∀ q ∈ (c₁ :: c₂ :: cs) ++ (b' :: bs), q < N := fun q hq =>
      hlt q (by simp only [List.mem_append, List.mem_cons] at hq ⊢; tauto)
    have hrec := vCycleCodes_isClassical (N := N) (c₁ :: c₂ :: cs) (b' :: bs) hnd_sub hlt_sub
    have hsub3 : List.Sublist [c, b, b'] ((c :: c₁ :: c₂ :: cs) ++ (b :: b' :: bs)) :=
      List.Sublist.append (List.Sublist.cons_cons c (List.nil_sublist _))
        (List.Sublist.cons_cons b (List.Sublist.cons_cons b' (List.nil_sublist _)))
    have hg_top : (false, b, [c, b']).1 = false ∧ WellFormed N (false, b, [c, b']) := by
      refine ⟨rfl, by simp, nodup_triple_acb (hnd.sublist hsub3), fun q hq => hlt q ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp
    simp only [vCycleCodes]
    rw [IsClassical.cons, IsClassical.append, IsClassical.cons]
    exact ⟨hg_top, hrec, hg_top, fun _ h => by simp at h⟩
  | [], _, _, _ => fun _ h => by simp [vCycleCodes] at h
  | [_], _, _, _ => fun _ h => by simp [vCycleCodes] at h
  | _ :: _ :: _, [], _, _ => fun _ h => by simp [vCycleCodes] at h
  | _ :: _ :: _ :: _, [_], _, _ => fun _ h => by simp [vCycleCodes] at h
  | [_, _], _ :: _ :: _, _, _ => fun _ h => by simp [vCycleCodes] at h

theorem readBit_vCycleCodes_head {N : ℕ} :
    ∀ (cs : List ℕ) (b : ℕ) (bs : List ℕ),
      2 ≤ cs.length → bs.length + 2 = cs.length →
      (cs ++ b :: bs).Nodup → (∀ q ∈ cs ++ b :: bs, q < N) →
      ∀ x : Fin N → Bool,
        readBit (classicalRun (vCycleCodes cs (b :: bs)) x) b =
          (readBit x b ^^ cs.all (readBit x))
  | [c₀, c₁], b₀, [], _, _, _, hlt, x => by
    have hb0 : b₀ < N := hlt b₀ (by simp)
    simp only [vCycleCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      target_mk, controls_mk, hb0, and_true, decide_true, Bool.true_and, List.all_cons,
      List.all_nil, Bool.and_true]
  | c :: c₁ :: c₂ :: cs, b, b' :: bs, _, hlen, hnd, hlt, x => by
    have hnd_sub : ((c₁ :: c₂ :: cs) ++ b' :: bs).Nodup :=
      hnd.sublist (List.Sublist.append (List.sublist_cons_self _ _) (List.sublist_cons_self _ _))
    have hlt_sub : ∀ q ∈ (c₁ :: c₂ :: cs) ++ b' :: bs, q < N := fun q hq =>
      hlt q (by simp only [List.mem_append, List.mem_cons] at hq ⊢; tauto)
    have hb_lt : b < N := hlt b (by simp)
    have hbc_ne : b ≠ c := by
      have h := hnd.sublist (List.Sublist.append (List.Sublist.cons_cons c (List.nil_sublist _))
        (List.Sublist.cons_cons b (List.nil_sublist _)))
      exact fun heq => (List.nodup_cons.mp h).1 (by simp [heq])
    have hbb'_ne : b ≠ b' := by
      have h := hnd.sublist (List.Sublist.append (List.nil_sublist _)
        (List.Sublist.cons_cons b (List.Sublist.cons_cons b' (List.nil_sublist _))))
      exact fun heq => (List.nodup_cons.mp h).1 (by simp [heq])
    have hb_not_sub : b ∉ b' :: bs :=
      (List.nodup_cons.mp (hnd.sublist (List.Sublist.append (List.nil_sublist _)
        (List.Sublist.refl _)))).1
    have hc_not_sub : c ∉ b' :: bs :=
      (List.nodup_cons.mp (hnd.sublist (List.Sublist.append
        (List.Sublist.cons_cons c (List.nil_sublist _)) (List.sublist_cons_self _ _)))).1
    have hb_not_cs : b ∉ c₁ :: c₂ :: cs := by
      have h := (List.nodup_append.mp (hnd.sublist (List.Sublist.append
        (List.sublist_cons_self _ _) (List.Sublist.cons_cons b (List.nil_sublist _))))).2.2
      exact fun hm => h b hm b (List.mem_singleton_self _) rfl
    set x₁ := classicalStep (false, b, [c, b']) x
    set x₂ := classicalRun (vCycleCodes (c₁ :: c₂ :: cs) (b' :: bs)) x₁
    have hx₁_b : readBit x₁ b = (readBit x b ^^ (readBit x c && readBit x b')) := by
      simp [x₁, readBit_classicalStep, hb_lt]
    have hx₁_c : readBit x₁ c = readBit x c := by
      simp [x₁, readBit_classicalStep, Ne.symm hbc_ne]
    have hx₁_b' : readBit x₁ b' = readBit x b' := by
      simp [x₁, readBit_classicalStep, Ne.symm hbb'_ne]
    have hx₁_cs : (c₁ :: c₂ :: cs).all (readBit x₁) = (c₁ :: c₂ :: cs).all (readBit x) :=
      all_readBit_classicalStep x (c₁ :: c₂ :: cs) (by simpa using hb_not_cs)
    have hx₂_b : readBit x₂ b = readBit x₁ b :=
      readBit_classicalRun_of_forall_ne
        (fun g hg heq => hb_not_sub (by rw [← heq]; exact vCycleCodes_target_mem _ _ g hg)) x₁
    have hx₂_c : readBit x₂ c = readBit x₁ c :=
      readBit_classicalRun_of_forall_ne
        (fun g hg heq => hc_not_sub (by rw [← heq]; exact vCycleCodes_target_mem _ _ g hg)) x₁
    have hx₂_b' : readBit x₂ b' = (readBit x₁ b' ^^ (c₁ :: c₂ :: cs).all (readBit x₁)) :=
      readBit_vCycleCodes_head (c₁ :: c₂ :: cs) b' bs (by simp)
        (by simp only [List.length_cons] at hlen ⊢; omega) hnd_sub hlt_sub x₁
    simp only [vCycleCodes, classicalRun_cons, classicalRun_append, classicalRun_nil]
    change readBit (classicalStep (false, b, [c, b']) x₂) b = _
    rw [readBit_classicalStep]
    simp only [target_mk, controls_mk, hb_lt, and_true, decide_true, Bool.true_and]
    rw [show ([c, b'] : List ℕ).all (readBit x₂) = (readBit x₂ c && readBit x₂ b') by simp]
    rw [hx₂_b, hx₂_c, hx₂_b', hx₁_b, hx₁_c, hx₁_b', hx₁_cs]
    conv_rhs => rw [List.all_cons]
    cases readBit x b <;> cases readBit x c <;> cases readBit x b' <;>
      cases (c₁ :: c₂ :: cs).all (readBit x) <;> rfl
  | [], _, _, h2, _, _, _, _ => by simp at h2
  | [_], _, _, h2, _, _, _, _ => by simp at h2
  | _ :: _ :: _ :: _, _, [], _, hlen, _, _, _ => by simp at hlen
  | [_, _], _, _ :: _, _, hlen, _, _, _ => by simp at hlen

/-- **Lemma 1(I) circuit**: exact `4m - 8` Toffoli gates implementing `Λ_1^m(X)` on controls
`ctrls` (`|ctrls| = m ≥ 3`), borrowed qubits `borr` (`|borr| = m - 2`), and target `tgt`. -/
def mctDirtyCodes : List ℕ → List ℕ → ℕ → List GateCode
  | c :: cs, b :: bs, tgt =>
    let v := vCycleCodes cs (b :: bs)
    (false, tgt, [c, b]) :: (v ++ ((false, tgt, [c, b]) :: v))
  | _, _, _ => []

theorem mctDirtyCodes_length {ctrls borr : List ℕ} {tgt : ℕ}
    (h3 : 3 ≤ ctrls.length) (hb : borr.length + 2 = ctrls.length) :
    (mctDirtyCodes ctrls borr tgt).length = 4 * ctrls.length - 8 := by
  rcases ctrls with _ | ⟨c, cs⟩
  · simp at h3
  rcases borr with _ | ⟨b, bs⟩
  · simp at h3 hb; omega
  simp only [mctDirtyCodes, List.length_cons, List.length_append]
  have hv := vCycleCodes_length cs (b :: bs) (by simp at h3; omega) (by simp at hb ⊢; omega)
  simp only [List.length_cons] at h3 hb hv
  omega

theorem mctDirtyCodes_all_toffoli {ctrls borr : List ℕ} {tgt : ℕ}
    (g : GateCode) (hg : g ∈ mctDirtyCodes ctrls borr tgt) :
    g.1 = false ∧ g.2.2.length = 2 := by
  rcases ctrls with _ | ⟨c, cs⟩
  · simp [mctDirtyCodes] at hg
  rcases borr with _ | ⟨b, bs⟩
  · simp [mctDirtyCodes] at hg
  simp only [mctDirtyCodes, List.mem_cons, List.mem_append] at hg
  rcases hg with rfl | hv | rfl | hv
  · exact ⟨rfl, rfl⟩
  · exact vCycleCodes_all_toffoli cs (b :: bs) g hv
  · exact ⟨rfl, rfl⟩
  · exact vCycleCodes_all_toffoli cs (b :: bs) g hv

theorem mctDirtyCodes_isClassical {N : ℕ} {ctrls borr : List ℕ} {tgt : ℕ}
    (hnd : (tgt :: (ctrls ++ borr)).Nodup) (hlt : ∀ q ∈ tgt :: (ctrls ++ borr), q < N) :
    IsClassical N (mctDirtyCodes ctrls borr tgt) := by
  rcases ctrls with _ | ⟨c, cs⟩
  · intro _ h; simp [mctDirtyCodes] at h
  rcases borr with _ | ⟨b, bs⟩
  · intro _ h; simp [mctDirtyCodes] at h
  have hnd_sub : (cs ++ (b :: bs)).Nodup :=
    hnd.sublist (List.Sublist.cons tgt
      (List.Sublist.append (List.sublist_cons_self _ _) (List.Sublist.refl _)))
  have hlt_sub : ∀ q ∈ cs ++ (b :: bs), q < N := fun q hq =>
    hlt q (List.mem_cons_of_mem _ (by simp only [List.mem_append, List.mem_cons] at hq ⊢; tauto))
  have hv := vCycleCodes_isClassical (N := N) cs (b :: bs) hnd_sub hlt_sub
  have hnd_top : [tgt, c, b].Nodup :=
    hnd.sublist (List.Sublist.cons_cons tgt
      (List.Sublist.append (List.Sublist.cons_cons c (List.nil_sublist _))
        (List.Sublist.cons_cons b (List.nil_sublist _))))
  have hg_top : (false, tgt, [c, b]).1 = false ∧ WellFormed N (false, tgt, [c, b]) := by
    refine ⟨rfl, by simp, hnd_top, fun q hq => hlt q ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  simp only [mctDirtyCodes]
  rw [IsClassical.cons, IsClassical.append, IsClassical.cons]
  exact ⟨hg_top, hv, hg_top, hv⟩

private theorem all_eq_all_of_forall {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Helper: classical code lists that neither read nor write wire `tgt` commute with updating
`tgt`. -/
theorem classicalRun_update_comm {N tgt : ℕ} (ht : tgt < N) {gs : List GateCode}
    (hnt : ∀ u ∈ gs, target u ≠ tgt) (hnc : ∀ u ∈ gs, tgt ∉ controls u)
    (y : Fin N → Bool) (val : Bool) :
    classicalRun gs (Function.update y ⟨tgt, ht⟩ val) =
      Function.update (classicalRun gs y) ⟨tgt, ht⟩ val := by
  induction gs generalizing y with
  | nil => rfl
  | cons u us ih =>
    have hu_t : target u ≠ tgt := hnt u (List.mem_cons_self ..)
    have hu_c : tgt ∉ controls u := hnc u (List.mem_cons_self ..)
    have hstep : classicalStep u (Function.update y ⟨tgt, ht⟩ val) =
        Function.update (classicalStep u y) ⟨tgt, ht⟩ val := by
      apply funext_readBit
      intro q
      by_cases hq : q = tgt
      · subst hq
        rw [readBit_classicalStep, readBit_of_lt _ ht, Function.update_self,
          readBit_of_lt _ ht, Function.update_self]
        simp [Ne.symm hu_t]
      · have hctrl : (controls u).all (readBit (Function.update y ⟨tgt, ht⟩ val)) =
            (controls u).all (readBit y) := by
          refine all_eq_all_of_forall fun k hk => ?_
          have hkt : k ≠ tgt := fun h => hu_c (h ▸ hk)
          by_cases hkl : k < N
          · rw [readBit_of_lt _ hkl, readBit_of_lt _ hkl,
              Function.update_of_ne (fun h => hkt (congrArg Fin.val h))]
          · rw [readBit_of_le _ (not_lt.mp hkl), readBit_of_le _ (not_lt.mp hkl)]
        have hq1 : readBit (Function.update y ⟨tgt, ht⟩ val) q = readBit y q := by
          by_cases hql : q < N
          · rw [readBit_of_lt _ hql, readBit_of_lt _ hql,
              Function.update_of_ne (fun h => hq (congrArg Fin.val h))]
          · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
        have hq2 : readBit (Function.update (classicalStep u y) ⟨tgt, ht⟩ val) q =
            readBit (classicalStep u y) q := by
          by_cases hql : q < N
          · rw [readBit_of_lt _ hql, readBit_of_lt _ hql,
              Function.update_of_ne (fun h => hq (congrArg Fin.val h))]
          · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
        rw [readBit_classicalStep, hctrl, hq1, hq2, readBit_classicalStep]
    rw [classicalRun_cons, hstep, ih (fun u' hu' => hnt u' (List.mem_cons_of_mem _ hu'))
      (fun u' hu' => hnc u' (List.mem_cons_of_mem _ hu')), classicalRun_cons]

theorem classicalRun_mctDirtyCodes {N : ℕ} {ctrls borr : List ℕ} {tgt : ℕ}
    (h3 : 3 ≤ ctrls.length) (hb : borr.length + 2 = ctrls.length)
    (hnd : (tgt :: (ctrls ++ borr)).Nodup) (hlt : ∀ q ∈ tgt :: (ctrls ++ borr), q < N)
    (x : Fin N → Bool) :
    classicalRun (mctDirtyCodes ctrls borr tgt) x =
      Function.update x ⟨tgt, hlt tgt (List.mem_cons_self ..)⟩
        (x ⟨tgt, hlt tgt (List.mem_cons_self ..)⟩ ^^ ctrls.all (readBit x)) := by
  rcases ctrls with _ | ⟨c, cs⟩
  · simp at h3
  rcases borr with _ | ⟨b, bs⟩
  · simp at h3 hb; omega
  have ht_lt : tgt < N := hlt tgt (List.mem_cons_self ..)
  have hnd_sub : (cs ++ b :: bs).Nodup :=
    hnd.sublist (List.Sublist.cons tgt
      (List.Sublist.append (List.sublist_cons_self _ _) (List.Sublist.refl _)))
  have hlt_sub : ∀ q ∈ cs ++ b :: bs, q < N := fun q hq =>
    hlt q (List.mem_cons_of_mem _ (by simp only [List.mem_append, List.mem_cons] at hq ⊢; tauto))
  have hv_cls := vCycleCodes_isClassical (N := N) cs (b :: bs) hnd_sub hlt_sub
  have ht_not_mem : tgt ∉ (c :: cs) ++ (b :: bs) := (List.nodup_cons.mp hnd).1
  have ht_ne_c : tgt ≠ c := fun h => ht_not_mem (by simp [h])
  have ht_ne_b : tgt ≠ b := fun h => ht_not_mem (by simp [h])
  have ht_not_borr : tgt ∉ b :: bs := fun h => ht_not_mem (List.mem_append_right _ h)
  have hc_not_borr : c ∉ b :: bs :=
    (List.nodup_cons.mp (hnd.sublist (List.Sublist.cons tgt
      (List.Sublist.append (List.Sublist.cons_cons c (List.nil_sublist _))
        (List.Sublist.refl _))))).1
  set v := vCycleCodes cs (b :: bs)
  set g := (false, tgt, [c, b])
  set x₁ := classicalStep g x
  set x₂ := classicalRun v x₁
  set x₃ := classicalStep g x₂
  set x₄ := classicalRun v x₃
  have hv_nt : ∀ u ∈ v, target u ≠ tgt := fun u hu h =>
    ht_not_borr (h ▸ vCycleCodes_target_mem cs (b :: bs) u hu)
  have hv_nc : ∀ u ∈ v, tgt ∉ controls u := fun u hu hm =>
    ht_not_mem (by
      have h := vCycleCodes_controls_mem cs (b :: bs) u hu tgt hm
      simp only [List.mem_append, List.mem_cons] at h ⊢; tauto)
  have hx₁_eq : x₁ = Function.update x ⟨tgt, ht_lt⟩
      (x ⟨tgt, ht_lt⟩ ^^ (readBit x c && readBit x b)) := by
    simp [x₁, g, classicalStep, ht_lt]
  have hx₂_eq : x₂ = Function.update (classicalRun v x) ⟨tgt, ht_lt⟩
      (x ⟨tgt, ht_lt⟩ ^^ (readBit x c && readBit x b)) := by
    rw [show x₂ = classicalRun v x₁ from rfl, hx₁_eq,
      classicalRun_update_comm ht_lt hv_nt hv_nc]
  have hx₂_c : readBit x₂ c = readBit x c := by
    have hc_lt : c < N := hlt c (by simp)
    rw [hx₂_eq, readBit_of_lt _ hc_lt,
      Function.update_of_ne (fun h => ht_ne_c (congrArg Fin.val h).symm),
      ← readBit_of_lt (classicalRun v x) hc_lt]
    exact readBit_classicalRun_of_forall_ne
      (fun u hu h => hc_not_borr (by rw [← h]; exact vCycleCodes_target_mem cs (b :: bs) u hu)) x
  have hx₂_b : readBit x₂ b = (readBit x b ^^ cs.all (readBit x)) := by
    have hb_lt : b < N := hlt b (by simp)
    rw [hx₂_eq, readBit_of_lt _ hb_lt,
      Function.update_of_ne (fun h => ht_ne_b (congrArg Fin.val h).symm),
      ← readBit_of_lt (classicalRun v x) hb_lt]
    exact readBit_vCycleCodes_head cs b bs (by simp at h3; omega) (by simp at hb; omega)
      hnd_sub hlt_sub x
  have hx₃_eq : x₃ = Function.update (classicalRun v x) ⟨tgt, ht_lt⟩
      (x ⟨tgt, ht_lt⟩ ^^ (c :: cs).all (readBit x)) := by
    have hstep : x₃ = Function.update x₂ ⟨tgt, ht_lt⟩
        (x₂ ⟨tgt, ht_lt⟩ ^^ (readBit x₂ c && readBit x₂ b)) := by
      simp [x₃, g, classicalStep, ht_lt]
    rw [hstep, hx₂_c, hx₂_b]
    have hx₂_t : x₂ ⟨tgt, ht_lt⟩ = (x ⟨tgt, ht_lt⟩ ^^ (readBit x c && readBit x b)) := by
      rw [hx₂_eq, Function.update_self]
    rw [hx₂_t, hx₂_eq, Function.update_idem]
    congr 1
    simp only [List.all_cons]
    cases x ⟨tgt, ht_lt⟩ <;> cases readBit x c <;> cases readBit x b <;>
      cases cs.all (readBit x) <;> rfl
  have hx₄_eq : x₄ = Function.update x ⟨tgt, ht_lt⟩
      (x ⟨tgt, ht_lt⟩ ^^ (c :: cs).all (readBit x)) := by
    rw [show x₄ = classicalRun v x₃ from rfl, hx₃_eq,
      classicalRun_update_comm ht_lt hv_nt hv_nc,
      classicalRun_self_of_reverse_eq hv_cls (vCycleCodes_reverse cs (b :: bs)) x]
  simpa [mctDirtyCodes, classicalRun_cons, classicalRun_append, x₄, x₃, x₂, x₁, v, g] using hx₄_eq

/-! ### Exact permutation equivalence for `multiToffoliMatrix m` -/

/-- Basis permutation corresponding to the `(m + 1)`-qubit multi-controlled Toffoli `Λ_1^m(X)`. -/
def multiToffoliPerm (m : ℕ) : Equiv.Perm (Fin (m + 1) → Bool) where
  toFun x := Function.update x (Fin.last m)
    (x (Fin.last m) ^^ (List.finRange m).all fun i => x i.castSucc)
  invFun x := Function.update x (Fin.last m)
    (x (Fin.last m) ^^ (List.finRange m).all fun i => x i.castSucc)
  left_inv x := by
    dsimp only
    have hall : ((List.finRange m).all fun i =>
        Function.update x (Fin.last m)
          (x (Fin.last m) ^^ (List.finRange m).all fun j => x j.castSucc) i.castSucc) =
        (List.finRange m).all fun i => x i.castSucc :=
      all_eq_all_of_forall fun i _ => Function.update_of_ne (Fin.castSucc_ne_last i) _ _
    rw [hall]
    funext j
    by_cases hj : j = Fin.last m
    · subst hj; simp
    · simp [hj]
  right_inv x := by
    dsimp only
    have hall : ((List.finRange m).all fun i =>
        Function.update x (Fin.last m)
          (x (Fin.last m) ^^ (List.finRange m).all fun j => x j.castSucc) i.castSucc) =
        (List.finRange m).all fun i => x i.castSucc :=
      all_eq_all_of_forall fun i _ => Function.update_of_ne (Fin.castSucc_ne_last i) _ _
    rw [hall]
    funext j
    by_cases hj : j = Fin.last m
    · subst hj; simp
    · simp [hj]

private theorem ofFinMatrix_multiToffoliMatrix_eq_ofPerm (m : ℕ) :
    ofFinMatrix (multiToffoliMatrix m) = (Gate.ofPerm (multiToffoliPerm m) : Matrix _ _ ℂ) := by
  ext y x
  rw [ofFinMatrix_apply, multiToffoliMatrix_apply, Gate.ofPerm_apply]
  have hall_iff : bitsToNat x % 2 ^ m = 2 ^ m - 1 ↔
      ((List.finRange m).all fun i => x i.castSucc) = true := by
    have hlo : bitsToNat x % 2 ^ m = bitsToNat (fun i : Fin m => x i.castSucc) := by
      rw [bitsToNat_succ_last]
      have hlt := bitsToNat_lt (fun i : Fin m => x i.castSucc)
      cases x (Fin.last m)
      · simp [Nat.mod_eq_of_lt hlt]
      · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hlo]
    have hmax : ∀ (k : ℕ) (f : Fin k → Bool),
        bitsToNat f = 2 ^ k - 1 ↔ (List.finRange k).all f = true := by
      intro k
      induction k with
      | zero => intro f; simp [bitsToNat_zero]
      | succ k ih =>
        intro f
        rw [bitsToNat_succ, List.finRange_succ, List.all_cons, List.all_map, Bool.and_eq_true]
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        have hlt := bitsToNat_lt (fun i : Fin k => f i.succ)
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        constructor
        · intro h
          cases hf0 : f 0
          · simp only [hf0, Bool.false_eq_true, ↓reduceIte, zero_add] at h; omega
          · simp only [hf0, ↓reduceIte] at h
            exact ⟨rfl, (ih (fun i : Fin k => f i.succ)).mp (by omega)⟩
        · rintro ⟨hf0, htail⟩
          have hrec := (ih (fun i : Fin k => f i.succ)).mpr htail
          simp [hf0, hrec, hpow]; omega
    exact hmax m (fun i : Fin m => x i.castSucc)
  by_cases hctrl : bitsToNat x % 2 ^ m = 2 ^ m - 1
  · have ht : ((List.finRange m).all fun i => x i.castSucc) = true := hall_iff.mp hctrl
    simp only [hctrl, ↓reduceIte, bitsEquivFin_apply_val]
    have hσx : multiToffoliPerm m x = Function.update x (Fin.last m) (!x (Fin.last m)) := by
      simp [multiToffoliPerm, ht]
    have hflip : bitsToNat (multiToffoliPerm m x) = (bitsToNat x + 2 ^ m) % 2 ^ (m + 1) := by
      rw [hσx, bitsToNat_succ_last, bitsToNat_succ_last x, Function.update_self]
      have hlo_eq : (fun i : Fin m => Function.update x (Fin.last m) (!x (Fin.last m)) i.castSucc) =
          fun i : Fin m => x i.castSucc :=
        funext fun i => Function.update_of_ne (Fin.castSucc_ne_last i) _ _
      rw [hlo_eq]
      have hlt := bitsToNat_lt (fun i : Fin m => x i.castSucc)
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
      cases x (Fin.last m)
      · simp only [Bool.not_false, ↓reduceIte]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [show bitsToNat (fun i : Fin m => x i.castSucc) + 2 ^ m + 2 ^ m =
            bitsToNat (fun i : Fin m => x i.castSucc) + 2 ^ (m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hiff : bitsToNat y = (bitsToNat x + 2 ^ m) % 2 ^ (m + 1) ↔ y = multiToffoliPerm m x := by
      rw [← hflip, ← bitsEquivFin_apply_val, ← bitsEquivFin_apply_val,
        ← Fin.ext_iff, (bitsEquivFin (m + 1)).apply_eq_iff_eq]
    rw [if_congr hiff rfl rfl]
  · have hf : ((List.finRange m).all fun i => x i.castSucc) = false := by
      cases h : ((List.finRange m).all fun i => x i.castSucc)
      · rfl
      · exact absurd (hall_iff.mpr h) hctrl
    simp only [hctrl, ↓reduceIte, bitsEquivFin_apply_val]
    have hσx : multiToffoliPerm m x = x := by
      simp only [multiToffoliPerm, hf, Bool.xor_false, Equiv.coe_fn_mk]
      exact Function.update_eq_self _ _
    rw [hσx]
    have hiff : bitsEquivFin (m + 1) y = bitsEquivFin (m + 1) x ↔ y = x :=
      (bitsEquivFin (m + 1)).apply_eq_iff_eq
    rw [if_congr hiff rfl rfl]

/-- Unitarity of the `(m + 1)`-qubit multi-controlled Toffoli matrix `Λ_1^m(X)`. -/
theorem multiToffoliMatrix_mem_unitaryGroup (m : ℕ) :
    multiToffoliMatrix m ∈ unitaryGroup (Fin (2 ^ (m + 1))) ℂ := by
  rw [← Matrix.submatrix_equiv_mem_unitary (e₁ := bitsEquivFin (m + 1))
    (e₂ := bitsEquivFin (m + 1))]
  have hsub : (multiToffoliMatrix m).submatrix (bitsEquivFin (m + 1)) (bitsEquivFin (m + 1)) =
      ofFinMatrix (multiToffoliMatrix m) := by
    ext y x; simp [ofFinMatrix_apply]
  rw [hsub, ofFinMatrix_multiToffoliMatrix_eq_ofPerm]
  exact (Gate.ofPerm (multiToffoliPerm m)).2

theorem gateOfUnitary_multiToffoliMatrix_eq_ofPerm (m : ℕ) :
    gateOfUnitary (multiToffoliMatrix m) (multiToffoliMatrix_mem_unitaryGroup m) =
      Gate.ofPerm (multiToffoliPerm m) :=
  Subtype.ext ((gateOfUnitary_coe _ _).trans (ofFinMatrix_multiToffoliMatrix_eq_ofPerm m))

private theorem range_all_readBit_combineRegs {m a b : ℕ}
    (x : Fin (m + 1) → Bool) (y : Fin a → Bool) (z : Fin b → Bool) :
    (List.range m).all (readBit (combineRegs x y z)) =
      (List.finRange m).all (fun i => x i.castSucc) := by
  have hiff : (List.range m).all (readBit (combineRegs x y z)) = true ↔
      (List.finRange m).all (fun i => x i.castSucc) = true := by
    rw [List.all_eq_true, List.all_eq_true]
    constructor
    · intro h i _
      have hi := h i.val (List.mem_range.mpr i.isLt)
      rw [readBit_of_lt _ (by omega)] at hi
      change combineRegs x y z ⟨i.castSucc.val, _⟩ = true at hi
      rw [combineRegs_sys x y z i.castSucc] at hi
      exact hi
    · intro h k hk
      have hlt : k < m := List.mem_range.mp hk
      rw [readBit_of_lt _ (by omega)]
      change combineRegs x y z ⟨(⟨k, by omega⟩ : Fin (m + 1)).val, _⟩ = true
      rw [combineRegs_sys x y z ⟨k, by omega⟩]
      exact h ⟨k, hlt⟩ (List.mem_finRange _)
  cases h1 : (List.range m).all (readBit (combineRegs x y z)) <;>
    cases h2 : (List.finRange m).all (fun i => x i.castSucc) <;> simp_all

/-- **Lemma 1 (Part I) of `arXiv:2309.09350`** (lines 856–858):
for every `m ≥ 3`, the `(m + 1)`-qubit multi-controlled Toffoli gate `Λ_1^m(X)` can be
implemented using `0` ancillas, `m - 2` borrowed qubits, and **exact `4m - 8` Toffoli gates**. -/
theorem lemma_multiToffoli_part1 (m : ℕ) (hm : 3 ≤ m) :
    ∃ C : Circuit ((m + 1) + 0 + (m - 2)),
      Circuit.IsOver ToffoliOnly C ∧
      C.length = 4 * m - 8 ∧
      ImplementsWithAncillaBorrowed (m + 1) 0 (m - 2)
        (gateOfUnitary (multiToffoliMatrix m) (multiToffoliMatrix_mem_unitaryGroup m)) C := by
  let N := (m + 1) + 0 + (m - 2)
  let ctrls : List ℕ := List.range m
  let borr : List ℕ := (List.range (m - 2)).map (· + (m + 1))
  let gs := mctDirtyCodes ctrls borr m
  have hnd : (m :: (ctrls ++ borr)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, ?_⟩
    · simp only [ctrls, borr, List.mem_append, List.mem_range, List.mem_map] at h
      rcases h with h | ⟨k, _, hk⟩ <;> omega
    · rw [List.nodup_append]
      refine ⟨List.nodup_range, List.nodup_range.map (fun _ _ h => by omega), fun a ha b hb _ => ?_⟩
      simp only [ctrls, borr, List.mem_range, List.mem_map] at ha hb
      obtain ⟨k, _, rfl⟩ := hb; omega
  have hlt : ∀ q ∈ m :: (ctrls ++ borr), q < N := by
    intro q hq
    simp only [ctrls, borr, List.mem_cons, List.mem_append, List.mem_range, List.mem_map] at hq
    rcases hq with rfl | h | ⟨k, hk, rfl⟩ <;> omega
  have hcls : IsClassical N gs := mctDirtyCodes_isClassical hnd hlt
  have hlen : gs.length = 4 * m - 8 := by
    simpa [gs, ctrls] using mctDirtyCodes_length (ctrls := ctrls) (borr := borr) (tgt := m)
      (by simp [ctrls]; omega) (by simp [ctrls, borr]; omega)
  refine ⟨Circuit.ofCodes N gs,
    isOver_ofCodes_toffoliOnly (fun g hg => mctDirtyCodes_all_toffoli g hg),
    (length_ofCodes_of_wf fun g hg => (hcls g hg).2).trans hlen, ?_⟩
  rw [gateOfUnitary_multiToffoliMatrix_eq_ofPerm]
  refine implementsWithAncillaBorrowed_of_classical hcls (multiToffoliPerm m) fun x g => ?_
  rw [classicalRun_mctDirtyCodes (by simp [ctrls]; omega) (by simp [ctrls, borr]; omega) hnd hlt]
  have hbit : combineRegs x (fun _ : Fin 0 => false) g ⟨m, hlt m (List.mem_cons_self ..)⟩ =
      x (Fin.last m) := combineRegs_sys x (fun _ : Fin 0 => false) g (Fin.last m)
  rw [hbit, range_all_readBit_combineRegs]
  exact combineRegs_update_sys x (fun _ : Fin 0 => false) g (Fin.last m) _

/-! ### Lemma 1 (Part II): `≤ 8m` Toffolis with a single borrowed qubit -/

/-- Uniform helper: `mctDirtyAny cs bs tgt` handles both `|cs| = 2` (`1` Toffoli, `0` borrowed)
and `|cs| ≥ 3` (`mctDirtyCodes cs (bs.take (|cs| - 2)) tgt`). -/
def mctDirtyAny (cs bs : List ℕ) (tgt : ℕ) : List GateCode :=
  match cs with
  | [c₀, c₁] => [(false, tgt, [c₀, c₁])]
  | _ => mctDirtyCodes cs (bs.take (cs.length - 2)) tgt

theorem mctDirtyAny_length {cs bs : List ℕ} {tgt : ℕ}
    (h2 : 2 ≤ cs.length) (hb : cs.length - 2 ≤ bs.length) :
    (mctDirtyAny cs bs tgt).length ≤ 4 * cs.length - 7 := by
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, cs'⟩⟩⟩
  · simp at h2
  · simp at h2
  · simp [mctDirtyAny]
  · simp only [mctDirtyAny, List.length_cons]
    have hlen := mctDirtyCodes_length (ctrls := c₀ :: c₁ :: c₂ :: cs')
      (borr := bs.take ((c₀ :: c₁ :: c₂ :: cs').length - 2)) (tgt := tgt)
      (by simp) (by simp at hb ⊢; omega)
    simp only [List.length_cons] at hlen
    omega

theorem mctDirtyAny_all_toffoli {cs bs : List ℕ} {tgt : ℕ} (g : GateCode)
    (hg : g ∈ mctDirtyAny cs bs tgt) : g.1 = false ∧ g.2.2.length = 2 := by
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, cs'⟩⟩⟩
  · simp [mctDirtyAny, mctDirtyCodes] at hg
  · simp [mctDirtyAny, mctDirtyCodes] at hg
  · simp only [mctDirtyAny, List.mem_singleton] at hg; subst hg; exact ⟨rfl, rfl⟩
  · exact mctDirtyCodes_all_toffoli g hg

theorem mctDirtyAny_isClassical {N : ℕ} {cs bs : List ℕ} {tgt : ℕ}
    (hnd : (tgt :: (cs ++ bs)).Nodup) (hlt : ∀ q ∈ tgt :: (cs ++ bs), q < N) :
    IsClassical N (mctDirtyAny cs bs tgt) := by
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, cs'⟩⟩⟩
  · intro _ h; simp [mctDirtyAny, mctDirtyCodes] at h
  · intro _ h; simp [mctDirtyAny, mctDirtyCodes] at h
  · intro g hg
    simp only [mctDirtyAny, List.mem_singleton] at hg
    subst hg
    refine ⟨rfl, by simp, ?_, fun q hq => hlt q ?_⟩
    · exact hnd.sublist (List.Sublist.cons_cons tgt (List.sublist_append_left [c₀, c₁] bs))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp
  · have hsub : List.Sublist
        (tgt :: ((c₀ :: c₁ :: c₂ :: cs') ++ bs.take ((c₀ :: c₁ :: c₂ :: cs').length - 2)))
        (tgt :: ((c₀ :: c₁ :: c₂ :: cs') ++ bs)) :=
      List.Sublist.cons_cons tgt (List.Sublist.append (List.Sublist.refl _) (List.take_sublist _ _))
    exact mctDirtyCodes_isClassical (hnd.sublist hsub) fun q hq => hlt q (hsub.subset hq)

theorem classicalRun_mctDirtyAny {N : ℕ} {cs bs : List ℕ} {tgt : ℕ}
    (h2 : 2 ≤ cs.length) (hb : cs.length - 2 ≤ bs.length)
    (hnd : (tgt :: (cs ++ bs)).Nodup) (hlt : ∀ q ∈ tgt :: (cs ++ bs), q < N)
    (x : Fin N → Bool) :
    classicalRun (mctDirtyAny cs bs tgt) x =
      Function.update x ⟨tgt, hlt tgt (List.mem_cons_self ..)⟩
        (x ⟨tgt, hlt tgt (List.mem_cons_self ..)⟩ ^^ cs.all (readBit x)) := by
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, cs'⟩⟩⟩
  · simp at h2
  · simp at h2
  · have ht : tgt < N := hlt tgt (List.mem_cons_self ..)
    simp [mctDirtyAny, classicalStep, ht]
  · have hsub : List.Sublist
        (tgt :: ((c₀ :: c₁ :: c₂ :: cs') ++ bs.take ((c₀ :: c₁ :: c₂ :: cs').length - 2)))
        (tgt :: ((c₀ :: c₁ :: c₂ :: cs') ++ bs)) :=
      List.Sublist.cons_cons tgt (List.Sublist.append (List.Sublist.refl _) (List.take_sublist _ _))
    exact classicalRun_mctDirtyCodes (by simp) (by simp at hb ⊢; omega)
      (hnd.sublist hsub) (fun q hq => hlt q (hsub.subset hq)) x

/-- **Lemma 1(II) circuit**: `≤ 8m` Toffoli gates implementing `Λ_1^m(X)` (`m ≥ 3`) with a
single borrowed qubit `b` (splitting `ctrls` in half and borrowing each half for the other). -/
def mctOneBorrCodes (ctrls : List ℕ) (b tgt : ℕ) : List GateCode :=
  if ctrls.length ≤ 3 then
    mctDirtyCodes ctrls [b] tgt
  else
    let k := (ctrls.length + 1) / 2
    let c₁ := ctrls.take k
    let c₂ := ctrls.drop k
    let partA := mctDirtyAny (b :: c₂) c₁ tgt
    let partB := mctDirtyAny c₁ c₂ b
    partA ++ partB ++ partA ++ partB

theorem mctOneBorrCodes_length {ctrls : List ℕ} {b tgt : ℕ} (h3 : 3 ≤ ctrls.length) :
    (mctOneBorrCodes ctrls b tgt).length ≤ 8 * ctrls.length := by
  unfold mctOneBorrCodes
  split_ifs with hle
  · have hlen := mctDirtyCodes_length (ctrls := ctrls) (borr := [b]) (tgt := tgt)
      h3 (by simp; omega)
    omega
  · set k := (ctrls.length + 1) / 2
    have h4 : 4 ≤ ctrls.length := by omega
    have hk1 : (ctrls.take k).length = k := List.length_take_of_le (by omega)
    have hk2 : (ctrls.drop k).length = ctrls.length - k := List.length_drop
    have hA := mctDirtyAny_length (cs := b :: ctrls.drop k) (bs := ctrls.take k) (tgt := tgt)
      (by simp [hk2]; omega) (by simp [hk1, hk2]; omega)
    have hB := mctDirtyAny_length (cs := ctrls.take k) (bs := ctrls.drop k) (tgt := b)
      (by omega) (by omega)
    simp only [List.length_append, List.length_cons, hk1, hk2] at hA hB ⊢
    omega

theorem mctOneBorrCodes_all_toffoli {ctrls : List ℕ} {b tgt : ℕ} (g : GateCode)
    (hg : g ∈ mctOneBorrCodes ctrls b tgt) : g.1 = false ∧ g.2.2.length = 2 := by
  unfold mctOneBorrCodes at hg
  split_ifs at hg
  · exact mctDirtyCodes_all_toffoli g hg
  · simp only [List.mem_append] at hg
    rcases hg with ((h | h) | h) | h <;> exact mctDirtyAny_all_toffoli g h

private theorem perm_split_A (ctrls : List ℕ) (b tgt k : ℕ) :
    List.Perm (tgt :: ((b :: ctrls.drop k) ++ ctrls.take k)) (tgt :: b :: ctrls) :=
  List.Perm.cons tgt (List.Perm.cons b ((List.perm_append_comm).trans
    (by rw [List.take_append_drop])))

theorem mctOneBorrCodes_isClassical {N : ℕ} {ctrls : List ℕ} {b tgt : ℕ}
    (hnd : (tgt :: b :: ctrls).Nodup) (hlt : ∀ q ∈ tgt :: b :: ctrls, q < N) :
    IsClassical N (mctOneBorrCodes ctrls b tgt) := by
  unfold mctOneBorrCodes
  split_ifs
  · have hperm : List.Perm (tgt :: (ctrls ++ [b])) (tgt :: b :: ctrls) :=
      List.Perm.cons tgt (List.perm_append_singleton b ctrls)
    exact mctDirtyCodes_isClassical (hperm.nodup_iff.mpr hnd)
      (fun q hq => hlt q (hperm.subset hq))
  · set k := (ctrls.length + 1) / 2
    have hA : IsClassical N (mctDirtyAny (b :: ctrls.drop k) (ctrls.take k) tgt) :=
      mctDirtyAny_isClassical ((perm_split_A ctrls b tgt k).nodup_iff.mpr hnd)
        (fun q hq => hlt q ((perm_split_A ctrls b tgt k).subset hq))
    have hB : IsClassical N (mctDirtyAny (ctrls.take k) (ctrls.drop k) b) := by
      refine mctDirtyAny_isClassical
        (by rw [List.take_append_drop]; exact (List.nodup_cons.mp hnd).2)
        (fun q hq => hlt q (List.mem_cons_of_mem _ (by rwa [List.take_append_drop] at hq)))
    simp only [IsClassical.append]
    exact ⟨⟨⟨hA, hB⟩, hA⟩, hB⟩

theorem classicalRun_mctOneBorrCodes {N : ℕ} {ctrls : List ℕ} {b tgt : ℕ}
    (h3 : 3 ≤ ctrls.length)
    (hnd : (tgt :: b :: ctrls).Nodup) (hlt : ∀ q ∈ tgt :: b :: ctrls, q < N)
    (x : Fin N → Bool) :
    classicalRun (mctOneBorrCodes ctrls b tgt) x =
      Function.update x ⟨tgt, hlt tgt (List.mem_cons_self ..)⟩
        (x ⟨tgt, hlt tgt (List.mem_cons_self ..)⟩ ^^ ctrls.all (readBit x)) := by
  unfold mctOneBorrCodes
  split_ifs with hle
  · have hperm : List.Perm (tgt :: (ctrls ++ [b])) (tgt :: b :: ctrls) :=
      List.Perm.cons tgt (List.perm_append_singleton b ctrls)
    exact classicalRun_mctDirtyCodes h3 (by simp; omega)
      (hperm.nodup_iff.mpr hnd) (fun q hq => hlt q (hperm.subset hq)) x
  · set k := (ctrls.length + 1) / 2
    have h4 : 4 ≤ ctrls.length := by omega
    have hk1 : (ctrls.take k).length = k := List.length_take_of_le (by omega)
    have hk2 : (ctrls.drop k).length = ctrls.length - k := List.length_drop
    have ht_lt : tgt < N := hlt tgt (List.mem_cons_self ..)
    have hb_lt : b < N := hlt b (by simp)
    have htb_ne : tgt ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    have ht_not_ctrls : tgt ∉ ctrls := fun h =>
      (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ h)
    have hb_not_ctrls : b ∉ ctrls := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hrunA : ∀ y : Fin N → Bool,
        classicalRun (mctDirtyAny (b :: ctrls.drop k) (ctrls.take k) tgt) y =
          Function.update y ⟨tgt, ht_lt⟩
            (y ⟨tgt, ht_lt⟩ ^^ (readBit y b && (ctrls.drop k).all (readBit y))) := fun y => by
      simpa [List.all_cons] using classicalRun_mctDirtyAny
        (cs := b :: ctrls.drop k) (bs := ctrls.take k) (tgt := tgt)
        (by simp [hk2]; omega) (by simp [hk1, hk2]; omega)
        ((perm_split_A ctrls b tgt k).nodup_iff.mpr hnd)
        (fun q hq => hlt q ((perm_split_A ctrls b tgt k).subset hq)) y
    have hrunB : ∀ y : Fin N → Bool,
        classicalRun (mctDirtyAny (ctrls.take k) (ctrls.drop k) b) y =
          Function.update y ⟨b, hb_lt⟩ (y ⟨b, hb_lt⟩ ^^ (ctrls.take k).all (readBit y)) :=
      fun y => classicalRun_mctDirtyAny (cs := ctrls.take k) (bs := ctrls.drop k) (tgt := b)
        (by omega) (by omega) (by rw [List.take_append_drop]; exact (List.nodup_cons.mp hnd).2)
        (fun q hq => hlt q (List.mem_cons_of_mem _ (by rwa [List.take_append_drop] at hq))) y
    have hread_upd_ne : ∀ (y : Fin N → Bool) (p : Fin N) (val : Bool) (l : List ℕ),
        p.val ∉ l → l.all (readBit (Function.update y p val)) = l.all (readBit y) := by
      intro y p val l hp
      refine all_eq_all_of_forall fun q hq => ?_
      have hqp : q ≠ p.val := fun h => hp (h ▸ hq)
      by_cases hql : q < N
      · rw [readBit_of_lt _ hql, readBit_of_lt _ hql,
          Function.update_of_ne (fun h => hqp (congrArg Fin.val h))]
      · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
    have ht_not_c1 : tgt ∉ ctrls.take k := fun h => ht_not_ctrls (List.mem_of_mem_take h)
    have ht_not_c2 : tgt ∉ ctrls.drop k := fun h => ht_not_ctrls (List.mem_of_mem_drop h)
    have hb_not_c1 : b ∉ ctrls.take k := fun h => hb_not_ctrls (List.mem_of_mem_take h)
    have hb_not_c2 : b ∉ ctrls.drop k := fun h => hb_not_ctrls (List.mem_of_mem_drop h)
    have hsplit_all : ctrls.all (readBit x) =
        ((ctrls.take k).all (readBit x) && (ctrls.drop k).all (readBit x)) := by
      rw [← List.all_append, List.take_append_drop]
    have hfin_ne : (⟨tgt, ht_lt⟩ : Fin N) ≠ ⟨b, hb_lt⟩ := fun h => htb_ne (congrArg Fin.val h)
    simp only [classicalRun_append, hrunA, hrunB]
    rw [hread_upd_ne _ _ _ _ ht_not_c1, Function.update_of_ne hfin_ne.symm]
    set y₂ := Function.update
      (Function.update x ⟨tgt, ht_lt⟩
        (x ⟨tgt, ht_lt⟩ ^^ (readBit x b && (ctrls.drop k).all (readBit x))))
      ⟨b, hb_lt⟩ (x ⟨b, hb_lt⟩ ^^ (ctrls.take k).all (readBit x))
    have hy₂_t : y₂ ⟨tgt, ht_lt⟩ =
        (x ⟨tgt, ht_lt⟩ ^^ (readBit x b && (ctrls.drop k).all (readBit x))) := by
      simp [y₂, hfin_ne]
    have hy₂_b : readBit y₂ b = (readBit x b ^^ (ctrls.take k).all (readBit x)) := by
      rw [readBit_of_lt _ hb_lt, readBit_of_lt _ hb_lt]; simp [y₂]
    have hy₂_c2 : (ctrls.drop k).all (readBit y₂) = (ctrls.drop k).all (readBit x) := by
      dsimp only [y₂]; rw [hread_upd_ne _ _ _ _ hb_not_c2, hread_upd_ne _ _ _ _ ht_not_c2]
    have hy₂_c1 : (ctrls.take k).all (readBit y₂) = (ctrls.take k).all (readBit x) := by
      dsimp only [y₂]; rw [hread_upd_ne _ _ _ _ hb_not_c1, hread_upd_ne _ _ _ _ ht_not_c1]
    rw [hy₂_t, hy₂_b, hy₂_c2, hread_upd_ne _ _ _ _ ht_not_c1, hy₂_c1]
    funext i
    by_cases hi_t : i = ⟨tgt, ht_lt⟩
    · subst hi_t
      simp only [Function.update_of_ne hfin_ne, Function.update_self, hsplit_all]
      cases x ⟨tgt, ht_lt⟩ <;> cases readBit x b <;> cases (ctrls.take k).all (readBit x) <;>
        cases (ctrls.drop k).all (readBit x) <;> rfl
    · by_cases hi_b : i = ⟨b, hb_lt⟩
      · subst hi_b
        simp only [Function.update_self, Function.update_of_ne hfin_ne.symm, y₂]
        cases x ⟨b, hb_lt⟩ <;> cases (ctrls.take k).all (readBit x) <;> rfl
      · simp [y₂, hi_t, hi_b]

/-- **Lemma 1 (Part II) of `arXiv:2309.09350`** (lines 859–860):
for every `m ≥ 3`, the `(m + 1)`-qubit multi-controlled Toffoli gate `Λ_1^m(X)` can be
implemented using `0` ancillas, `1` borrowed qubit, and at most `8m` Toffoli gates. -/
theorem lemma_multiToffoli_part2 (m : ℕ) (hm : 3 ≤ m) :
    ∃ C : Circuit ((m + 1) + 0 + 1),
      Circuit.IsOver ToffoliOnly C ∧
      C.length ≤ 8 * m ∧
      ImplementsWithAncillaBorrowed (m + 1) 0 1
        (gateOfUnitary (multiToffoliMatrix m) (multiToffoliMatrix_mem_unitaryGroup m)) C := by
  let N := (m + 1) + 0 + 1
  let ctrls : List ℕ := List.range m
  let gs := mctOneBorrCodes ctrls (m + 1) m
  have hnd : (m :: (m + 1) :: ctrls).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, fun h => ?_, List.nodup_range⟩
    · simp only [ctrls, List.mem_cons, List.mem_range] at h; omega
    · simp only [ctrls, List.mem_range] at h; omega
  have hlt : ∀ q ∈ m :: (m + 1) :: ctrls, q < N := by
    intro q hq
    simp only [ctrls, List.mem_cons, List.mem_range] at hq
    rcases hq with rfl | rfl | h <;> omega
  have hcls : IsClassical N gs := mctOneBorrCodes_isClassical hnd hlt
  have hlen : gs.length ≤ 8 * m := by
    simpa [gs, ctrls] using mctOneBorrCodes_length (ctrls := ctrls) (b := m + 1) (tgt := m)
      (by simp [ctrls]; omega)
  refine ⟨Circuit.ofCodes N gs,
    isOver_ofCodes_toffoliOnly (fun g hg => mctOneBorrCodes_all_toffoli g hg),
    (length_ofCodes_of_wf fun g hg => (hcls g hg).2).le.trans hlen, ?_⟩
  rw [gateOfUnitary_multiToffoliMatrix_eq_ofPerm]
  refine implementsWithAncillaBorrowed_of_classical hcls (multiToffoliPerm m) fun x g => ?_
  rw [classicalRun_mctOneBorrCodes (by simp [ctrls]; omega) hnd hlt]
  have hbit : combineRegs x (fun _ : Fin 0 => false) g ⟨m, hlt m (List.mem_cons_self ..)⟩ =
      x (Fin.last m) := combineRegs_sys x (fun _ : Fin 0 => false) g (Fin.last m)
  rw [hbit, range_all_readBit_combineRegs]
  exact combineRegs_update_sys x (fun _ : Fin 0 => false) g (Fin.last m) _

end Papers.arxiv_2309_09350
