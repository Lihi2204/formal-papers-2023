module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Slote, "Parity vs. AC0 with simple
   quantum preprocessing", arXiv:2311.13679, https://arxiv.org/abs/2311.13679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2311_13679.AncillaFree
public import Papers.arxiv_2311_13679.Defs
import Papers.arxiv_2311_13679.Indistinguishability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part A): Quantum Lightcones, Conflict Graph, and Heisenberg Nonlocal Channels

Formalizes the lightcone geometry and Heisenberg nonlocal channel construction underlying
Lemma 3 (`lem:to-nlgs`) of `arXiv:2311.13679`:

- Exact forward/backward lightcones of layered 2-qubit quantum circuits (`forwardLightcone`,
  `backwardLightcone`), lightcone duality, cardinality bound `≤ 2 ^ d`, operator support
  propagation (`actsOn_conj_layeredQCircuit_forwardLightcone`), conflict graph degree bound
  `≤ 2 ^ d * (2 ^ d - 1)`, greedy maximal independent set extraction, and explicit counterexample
  to the `≤ 2 ^ d` conflict-graph degree claim in `main.tex:495`
  (`conflict_graph_degree_counterexample`).
- Heisenberg nonlocal channel (`qnc0ToVarNonlocalChannel`), exact simulation identity
  (`qnc0ToVarNonlocalChannel_flatChannel`), parity-game winning-probability conversion
  (`parityGameWinProb_eq_of_channel`), and assignment averaging (`exists_assignment_abs_corr_ge`).
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Matrix Cslib Cslib.BitString Cslib.Quantum
open scoped BigOperators ComplexOrder

/-! ### Forward/backward lightcones and conflict graph (Lemma 3 geometry) -/

/-- One-layer lightcone expansion: qubits in `A` together with all wires of gates in `L` touching
`A`. -/
@[expose] def layerLightconeStep {N : ℕ} (L : QuantumLayer N) (A : Finset (Fin N)) :
    Finset (Fin N) :=
  A ∪ L.gates.foldr
    (fun g acc => if ¬ Disjoint A (gateWireSet g) then gateWireSet g ∪ acc else acc) ∅

/-- Forward lightcone of a qubit subset `A` through a layered quantum circuit `C`. -/
@[expose] def forwardLightcone {N : ℕ} : LayeredQCircuit N → Finset (Fin N) → Finset (Fin N)
  | [], A => A
  | L :: C, A => forwardLightcone C (layerLightconeStep L A)

/-- Backward lightcone of a qubit subset `B` through a layered quantum circuit `C`. -/
@[expose] def backwardLightcone {N : ℕ} : LayeredQCircuit N → Finset (Fin N) → Finset (Fin N)
  | [], B => B
  | L :: C, B => layerLightconeStep L (backwardLightcone C B)

private theorem mem_foldr_lightcone {N : ℕ} (gs : List (PlacedGate N)) (A : Finset (Fin N))
    (q : Fin N) :
    q ∈ gs.foldr
        (fun g acc => if ¬ Disjoint A (gateWireSet g) then gateWireSet g ∪ acc else acc) ∅ ↔
      ∃ g ∈ gs, ¬ Disjoint A (gateWireSet g) ∧ q ∈ gateWireSet g := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases h : ¬ Disjoint A (gateWireSet g)
    · rw [ite_eq_left h, Finset.mem_union, ih]
      constructor
      · rintro (hq | ⟨g', hg', hd', hq'⟩)
        · exact ⟨g, Or.inl rfl, h, hq⟩
        · exact ⟨g', Or.inr hg', hd', hq'⟩
      · rintro ⟨g', rfl | hg', hd', hq'⟩
        · exact Or.inl hq'
        · exact Or.inr ⟨g', hg', hd', hq'⟩
    · rw [ite_eq_right h, ih]
      constructor
      · rintro ⟨g', hg', hd', hq'⟩; exact ⟨g', Or.inr hg', hd', hq'⟩
      · rintro ⟨g', rfl | hg', hd', hq'⟩
        · exact absurd hd' h
        · exact ⟨g', hg', hd', hq'⟩

/-- Membership characterization of `layerLightconeStep`: `q'` is reachable from `A` in one layer
iff `q' ∈ A` or some gate of `L` connects an element of `A` to `q'`. -/
theorem mem_layerLightconeStep {N : ℕ} (L : QuantumLayer N) (A : Finset (Fin N)) (q' : Fin N) :
    q' ∈ layerLightconeStep L A ↔
      q' ∈ A ∨ ∃ q ∈ A, ∃ g ∈ L.gates, q ∈ gateWireSet g ∧ q' ∈ gateWireSet g := by
  rw [layerLightconeStep, Finset.mem_union, mem_foldr_lightcone]
  constructor
  · rintro (h | ⟨g, hg, hnd, hq'⟩)
    · exact Or.inl h
    · obtain ⟨q, hqA, hqg⟩ := Finset.not_disjoint_iff.mp hnd
      exact Or.inr ⟨q, hqA, g, hg, hqg, hq'⟩
  · rintro (h | ⟨q, hqA, g, hg, hqg, hq'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hg, Finset.not_disjoint_iff.mpr ⟨q, hqA, hqg⟩, hq'⟩

/-- Single-layer lightcone expansion is additive over unions (biUnion of singletons). -/
theorem layerLightconeStep_eq_biUnion {N : ℕ} (L : QuantumLayer N) (A : Finset (Fin N)) :
    layerLightconeStep L A = A.biUnion fun q => layerLightconeStep L {q} := by
  ext q'
  simp only [Finset.mem_biUnion, mem_layerLightconeStep, Finset.mem_singleton]
  constructor
  · rintro (hq' | ⟨q, hqA, g, hg, hqg, hq'g⟩)
    · exact ⟨q', hq', Or.inl rfl⟩
    · exact ⟨q, hqA, Or.inr ⟨q, rfl, g, hg, hqg, hq'g⟩⟩
  · rintro ⟨q, hqA, h | ⟨u, hu, g, hg, hug, hq'g⟩⟩
    · subst h; exact Or.inl hqA
    · rw [hu] at hug; exact Or.inr ⟨q, hqA, g, hg, hug, hq'g⟩

/-- Single-layer lightcone symmetry: `q' ∈ L({q}) ↔ q ∈ L({q'})`. -/
theorem mem_layerLightconeStep_singleton_symm {N : ℕ} (L : QuantumLayer N) (q q' : Fin N) :
    q' ∈ layerLightconeStep L {q} ↔ q ∈ layerLightconeStep L {q'} := by
  simp only [mem_layerLightconeStep, Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro (rfl | ⟨g, hg, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨g, hg, h2, h1⟩
  · rintro (rfl | ⟨g, hg, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨g, hg, h2, h1⟩

/-- Every qubit has at most `2` qubits in its single-layer lightcone. -/
theorem card_layerLightconeStep_singleton_le_two {N : ℕ} (L : QuantumLayer N) (q : Fin N) :
    (layerLightconeStep L {q}).card ≤ 2 := by
  by_cases hex : ∃ g ∈ L.gates, q ∈ gateWireSet g
  · obtain ⟨g, hg, hqg⟩ := hex
    have hsub : layerLightconeStep L {q} ⊆ gateWireSet g := by
      intro q' hq'
      rw [mem_layerLightconeStep] at hq'
      rcases hq' with hq' | ⟨u, hu, g', hg', hug', hq'g'⟩
      · rw [Finset.mem_singleton.mp hq']; exact hqg
      · rw [Finset.mem_singleton.mp hu] at hug'
        -- Since `L.gates` are pairwise disjoint and both contain `q`, `g' = g`.
        have hEq : g' = g := by
          obtain ⟨i, hi⟩ := Finset.mem_image.mp hqg
          obtain ⟨j, hj⟩ := Finset.mem_image.mp hug'
          have hpw := L.pairwise_disjoint
          have hne_imp : ∀ (gs : List (PlacedGate N)),
              (gs.Pairwise fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j) →
              ∀ a b : PlacedGate N, a ∈ gs → b ∈ gs →
              (∃ i j, a.wires i = b.wires j) → a = b := by
            intro gs hpw' a b ha hb ⟨i', j', hij⟩
            induction gs with
            | nil => simp at ha
            | cons x xs ih =>
              obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw'
              rcases List.mem_cons.mp ha with rfl | ha' <;>
                rcases List.mem_cons.mp hb with rfl | hb'
              · rfl
              · exact absurd hij (hx b hb' i' j')
              · exact absurd hij.symm (hx a ha' j' i')
              · exact ih hxs ha' hb'
          exact hne_imp L.gates hpw g' g hg' hg ⟨j, i, hj.2.trans hi.2.symm⟩
        subst hEq; exact hq'g'
    exact (Finset.card_le_card hsub).trans ((card_gateWireSet g).le.trans (L.arity_le_two g hg))
  · push Not at hex
    have hsub : layerLightconeStep L {q} ⊆ {q} := by
      intro q' hq'
      rw [mem_layerLightconeStep] at hq'
      rcases hq' with hq' | ⟨u, hu, g, hg, hug, _⟩
      · exact hq'
      · rw [Finset.mem_singleton.mp hu] at hug
        exact absurd hug (hex g hg)
    exact (Finset.card_le_card hsub).trans (by simp)

/-- One layer at most doubles the size of any lightcone set. -/
theorem card_layerLightconeStep_le {N : ℕ} (L : QuantumLayer N) (A : Finset (Fin N)) :
    (layerLightconeStep L A).card ≤ 2 * A.card := by
  rw [layerLightconeStep_eq_biUnion]
  calc
    (A.biUnion fun q => layerLightconeStep L {q}).card
      ≤ ∑ q ∈ A, (layerLightconeStep L {q}).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ A, 2 := Finset.sum_le_sum fun q _ => card_layerLightconeStep_singleton_le_two L q
    _ = 2 * A.card := by simp [mul_comm]

/-- Forward lightcone is additive over subsets. -/
theorem forwardLightcone_eq_biUnion {N : ℕ} (C : LayeredQCircuit N) (A : Finset (Fin N)) :
    forwardLightcone C A = A.biUnion fun q => forwardLightcone C {q} := by
  induction C generalizing A with
  | nil => ext q; simp [forwardLightcone]
  | cons L C ih =>
    simp only [forwardLightcone]
    rw [ih (layerLightconeStep L A), layerLightconeStep_eq_biUnion L A, Finset.biUnion_biUnion]
    refine Finset.biUnion_congr rfl fun q _ => (ih (layerLightconeStep L {q})).symm

/-- Backward lightcone is additive over subsets. -/
theorem backwardLightcone_eq_biUnion {N : ℕ} (C : LayeredQCircuit N) (B : Finset (Fin N)) :
    backwardLightcone C B = B.biUnion fun q' => backwardLightcone C {q'} := by
  induction C with
  | nil => ext q; simp [backwardLightcone]
  | cons L C ih =>
    simp only [backwardLightcone]
    rw [ih, layerLightconeStep_eq_biUnion L (B.biUnion _), Finset.biUnion_biUnion]
    refine Finset.biUnion_congr rfl fun q' _ => (layerLightconeStep_eq_biUnion L _).symm

/-- Exact forward/backward lightcone duality: `q'` lies in the forward lightcone of `q` iff `q`
lies in the backward lightcone of `q'`. -/
theorem mem_forwardLightcone_iff_mem_backwardLightcone {N : ℕ} (C : LayeredQCircuit N)
    (q q' : Fin N) :
    q' ∈ forwardLightcone C {q} ↔ q ∈ backwardLightcone C {q'} := by
  induction C generalizing q with
  | nil => simp [forwardLightcone, backwardLightcone, eq_comm]
  | cons L C ih =>
    simp only [forwardLightcone, backwardLightcone]
    rw [forwardLightcone_eq_biUnion, Finset.mem_biUnion]
    conv_rhs => rw [layerLightconeStep_eq_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hq'u⟩
      exact ⟨u, (ih u).mp hq'u, (mem_layerLightconeStep_singleton_symm L q u).mp hu⟩
    · rintro ⟨u, hu, hqu⟩
      exact ⟨u, (mem_layerLightconeStep_singleton_symm L q u).mpr hqu, (ih u).mpr hu⟩

/-- Forward lightcone contains the starting subset. -/
theorem subset_forwardLightcone {N : ℕ} (C : LayeredQCircuit N) (A : Finset (Fin N)) :
    A ⊆ forwardLightcone C A := by
  induction C generalizing A with
  | nil => exact Finset.Subset.rfl
  | cons L C ih =>
    exact Finset.subset_union_left.trans (ih (layerLightconeStep L A))

/-- Cardinality of `forwardLightcone C A` is at most `2 ^ C.depth * A.card`. -/
theorem card_forwardLightcone_le {N : ℕ} (C : LayeredQCircuit N) (A : Finset (Fin N)) :
    (forwardLightcone C A).card ≤ 2 ^ C.depth * A.card := by
  induction C generalizing A with
  | nil => simp [forwardLightcone, LayeredQCircuit.depth_nil]
  | cons L C ih =>
    simp only [forwardLightcone, LayeredQCircuit.depth_cons, pow_succ] at ih ⊢
    exact (ih (layerLightconeStep L A)).trans <|
      (Nat.mul_le_mul_left _ (card_layerLightconeStep_le L A)).trans_eq (by ring)

/-- Cardinality of `backwardLightcone C B` is at most `2 ^ C.depth * B.card`. -/
theorem card_backwardLightcone_le {N : ℕ} (C : LayeredQCircuit N) (B : Finset (Fin N)) :
    (backwardLightcone C B).card ≤ 2 ^ C.depth * B.card := by
  induction C with
  | nil => simp [backwardLightcone, LayeredQCircuit.depth_nil]
  | cons L C ih =>
    simp only [backwardLightcone, LayeredQCircuit.depth_cons, pow_succ] at ih ⊢
    exact (card_layerLightconeStep_le L _).trans <|
      (Nat.mul_le_mul_left 2 ih).trans_eq (by ring)

/-- Conjugating an operator `M` supported on `A` by a parallel layer `L` yields an operator
supported on `layerLightconeStep L A`. -/
theorem actsOn_conj_layer_exact {N : ℕ} (L : QuantumLayer N) {A : Finset (Fin N)}
    {M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hM : ActsOn A M) :
    ActsOn (layerLightconeStep L A)
      ((Cslib.Quantum.Circuit.matrix L.gates : Matrix _ _ ℂ) * M *
        (Cslib.Quantum.Circuit.matrix L.gates : Matrix _ _ ℂ)ᴴ) := by
  suffices h : ∀ (gs : List (PlacedGate N)),
      (gs.Pairwise fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j) →
      ∀ (B : Finset (Fin N)) (K : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
        ActsOn B K →
        ActsOn (B ∪ gs.foldr
            (fun g acc => if ¬ Disjoint B (gateWireSet g) then gateWireSet g ∪ acc else acc) ∅)
          ((Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ) * K *
            (Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ)ᴴ) from
    h L.gates L.pairwise_disjoint A M hM
  intro gs hpw
  induction gs with
  | nil => intro B K hK; simpa using hK
  | cons g gs ih =>
    intro B K hK
    obtain ⟨hg_pw, hgs_pw⟩ := List.pairwise_cons.mp hpw
    have hconj :
        ((Cslib.Quantum.Circuit.matrix (g :: gs) : Matrix _ _ ℂ) * K *
          (Cslib.Quantum.Circuit.matrix (g :: gs) : Matrix _ _ ℂ)ᴴ) =
        (Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ) *
          ((g.matrix : Matrix _ _ ℂ) * K * (g.matrix : Matrix _ _ ℂ)ᴴ) *
          (Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ)ᴴ := by
      simp only [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    rw [hconj]
    by_cases hdisj : Disjoint B (gateWireSet g)
    · rw [(actsOn_conj_placedGate hK g).1 hdisj]
      simpa [List.foldr_cons, hdisj] using ih hgs_pw B K hK
    · have hstep := ih hgs_pw (B ∪ gateWireSet g) _ (actsOn_conj_placedGate hK g).2
      have hset :
          (B ∪ gateWireSet g) ∪ gs.foldr
            (fun g' acc => if ¬ Disjoint (B ∪ gateWireSet g) (gateWireSet g') then
              gateWireSet g' ∪ acc else acc) ∅ =
          B ∪ (g :: gs).foldr
            (fun g' acc => if ¬ Disjoint B (gateWireSet g') then
              gateWireSet g' ∪ acc else acc) ∅ := by
        ext q
        simp only [List.foldr_cons, ite_eq_left hdisj, Finset.mem_union, mem_foldr_lightcone]
        have hdisj_g (g' : PlacedGate N) (hg' : g' ∈ gs) :
            Disjoint (gateWireSet g) (gateWireSet g') := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu2
          exact hg_pw g' hg' i j hj.symm
        constructor
        · rintro ((hqB | hqg) | ⟨g', hg', hnd, hqg'⟩)
          · exact Or.inl hqB
          · exact Or.inr (Or.inl hqg)
          · have hndB : ¬ Disjoint B (gateWireSet g') := fun hd =>
              hnd (Finset.disjoint_union_left.mpr ⟨hd, hdisj_g g' hg'⟩)
            exact Or.inr (Or.inr ⟨g', hg', hndB, hqg'⟩)
        · rintro (hqB | hqg | ⟨g', hg', hndB, hqg'⟩)
          · exact Or.inl (Or.inl hqB)
          · exact Or.inl (Or.inr hqg)
          · have hnd : ¬ Disjoint (B ∪ gateWireSet g) (gateWireSet g') := fun hd =>
              hndB (Finset.disjoint_union_left.mp hd).1
            exact Or.inr ⟨g', hg', hnd, hqg'⟩
      rwa [hset] at hstep

/-- Conjugating `M` supported on `A` by `C.matrix` yields an operator supported on
`forwardLightcone C A`. -/
theorem actsOn_conj_layeredQCircuit_forwardLightcone {N : ℕ} (C : LayeredQCircuit N)
    {A : Finset (Fin N)} {M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hM : ActsOn A M) :
    ActsOn (forwardLightcone C A)
      ((C.matrix : Matrix _ _ ℂ) * M * (C.matrix : Matrix _ _ ℂ)ᴴ) := by
  induction C generalizing A M with
  | nil => simpa [forwardLightcone, LayeredQCircuit.matrix_nil] using hM
  | cons L C ih =>
    have hmat : ((LayeredQCircuit.matrix (L :: C) : unitaryGroup _ ℂ) : Matrix _ _ ℂ) =
        ((LayeredQCircuit.matrix C : unitaryGroup _ ℂ) : Matrix _ _ ℂ) *
          (Cslib.Quantum.Circuit.matrix L.gates).1 := by
      simp [LayeredQCircuit.matrix_cons]
    rw [hmat, Matrix.conjTranspose_mul]
    have hassoc :
        (((LayeredQCircuit.matrix C : unitaryGroup _ ℂ) : Matrix _ _ ℂ) *
          (Cslib.Quantum.Circuit.matrix L.gates).1) * M *
          ((Cslib.Quantum.Circuit.matrix L.gates).1ᴴ *
            ((LayeredQCircuit.matrix C : unitaryGroup _ ℂ) : Matrix _ _ ℂ)ᴴ) =
        ((LayeredQCircuit.matrix C : unitaryGroup _ ℂ) : Matrix _ _ ℂ) *
          ((Cslib.Quantum.Circuit.matrix L.gates).1 * M *
            (Cslib.Quantum.Circuit.matrix L.gates).1ᴴ) *
          ((LayeredQCircuit.matrix C : unitaryGroup _ ℂ) : Matrix _ _ ℂ)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    exact ih (actsOn_conj_layer_exact L hM)

/-- Every input qubit `j : Fin n` has at most `2 ^ d * (2 ^ d - 1)` other input qubits whose
forward lightcones intersect `L_j`. -/
theorem conflict_graph_degree_le {n m d : ℕ} (C : LayeredQCircuit (n + m)) (hd : C.depth ≤ d)
    (j : Fin n) :
    (Finset.univ.filter fun k : Fin n =>
      k ≠ j ∧ ¬ Disjoint (forwardLightcone C {Fin.castAdd m j})
        (forwardLightcone C {Fin.castAdd m k})).card ≤ 2 ^ d * (2 ^ d - 1) := by
  let L (u : Fin n) : Finset (Fin (n + m)) := forwardLightcone C {Fin.castAdd m u}
  have hsub : (Finset.univ.filter fun k : Fin n => k ≠ j ∧ ¬ Disjoint (L j) (L k)) ⊆
      (L j).biUnion fun q' => Finset.univ.filter fun k : Fin n => k ≠ j ∧ q' ∈ L k := by
    intro k hk
    obtain ⟨hkne, hnd⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨q', hq'j, hq'k⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.mem_biUnion.mpr ⟨q', hq'j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkne, hq'k⟩⟩
  have hinner (q' : Fin (n + m)) (hq'j : q' ∈ L j) :
      (Finset.univ.filter fun k : Fin n => k ≠ j ∧ q' ∈ L k).card ≤ 2 ^ d - 1 := by
    have hinj : ((Finset.univ.filter fun k : Fin n => k ≠ j ∧ q' ∈ L k).image
        (Fin.castAdd m)) ⊆ (backwardLightcone C {q'}).erase (Fin.castAdd m j) := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hkne, hq'k⟩ := (Finset.mem_filter.mp hk).2
      refine Finset.mem_erase.mpr ⟨fun heq => hkne (Fin.castAdd_injective n m heq), ?_⟩
      exact (mem_forwardLightcone_iff_mem_backwardLightcone C _ _).mp hq'k
    have hj_mem : Fin.castAdd m j ∈ backwardLightcone C {q'} :=
      (mem_forwardLightcone_iff_mem_backwardLightcone C _ _).mp hq'j
    have hcard_img : ((Finset.univ.filter fun k : Fin n => k ≠ j ∧ q' ∈ L k).image
        (Fin.castAdd m)).card = (Finset.univ.filter fun k : Fin n => k ≠ j ∧ q' ∈ L k).card :=
      Finset.card_image_of_injective _ (Fin.castAdd_injective n m)
    have hback : (backwardLightcone C {q'}).card ≤ 2 ^ d :=
      ((card_backwardLightcone_le C {q'}).trans (by simp)).trans
        (Nat.pow_le_pow_right (by norm_num) hd)
    have h1 := Finset.card_le_card hinj
    rw [hcard_img, Finset.card_erase_of_mem hj_mem] at h1
    omega
  have hLj : (L j).card ≤ 2 ^ d :=
    ((card_forwardLightcone_le C {Fin.castAdd m j}).trans (by simp)).trans
      (Nat.pow_le_pow_right (by norm_num) hd)
  calc
    (Finset.univ.filter fun k : Fin n => k ≠ j ∧ ¬ Disjoint (L j) (L k)).card
      ≤ ((L j).biUnion fun q' => Finset.univ.filter fun k : Fin n => k ≠ j ∧ q' ∈ L k).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ q' ∈ L j, (Finset.univ.filter fun k : Fin n => k ≠ j ∧ q' ∈ L k).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q' ∈ L j, (2 ^ d - 1) := Finset.sum_le_sum hinner
    _ = (L j).card * (2 ^ d - 1) := by simp
    _ ≤ 2 ^ d * (2 ^ d - 1) := Nat.mul_le_mul_right _ hLj

/-- Greedy maximal independent set bound for any graph on `Fin n` with max degree at most `Δ`. -/
theorem exists_independent_set_card_ge {n Δ : ℕ} (adj : Fin n → Fin n → Prop)
    [DecidableRel adj] (hsymm : ∀ u v, adj u v → adj v u)
    (hdeg : ∀ u, (Finset.univ.filter fun v => v ≠ u ∧ adj u v).card ≤ Δ) :
    ∃ S : Finset (Fin n),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ adj u v) ∧ n ≤ S.card * (Δ + 1) := by
  let Indep : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S => ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ adj u v
  have hne : Indep.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image Indep Finset.card hne
  have hSind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ adj u v := (Finset.mem_filter.mp hSmem).2
  refine ⟨S, hSind, ?_⟩
  have hcover : (Finset.univ : Finset (Fin n)) ⊆
      S.biUnion fun u => insert u (Finset.univ.filter fun v => v ≠ u ∧ adj u v) := by
    intro w _
    by_cases hwS : w ∈ S
    · exact Finset.mem_biUnion.mpr ⟨w, hwS, Finset.mem_insert_self w _⟩
    · -- Since `S` is maximal independent, `insert w S` cannot be independent.
      have hnot : insert w S ∉ Indep := fun hins => by
        have hle := hSmax (insert w S) hins
        rw [Finset.card_insert_of_notMem hwS] at hle
        omega
      simp only [Indep, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      obtain ⟨u, hu, v, hv, huv, hadj⟩ := hnot
      push Not at hadj
      rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact absurd rfl huv
      · exact Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hsymm _ _ hadj⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, hadj⟩)⟩
      · exact absurd hadj (hSind u huS v hvS huv)
  calc
    n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ ≤ (S.biUnion fun u => insert u (Finset.univ.filter fun v => v ≠ u ∧ adj u v)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ u ∈ S, (insert u (Finset.univ.filter fun v => v ≠ u ∧ adj u v)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, (Δ + 1) := Finset.sum_le_sum fun u _ =>
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hdeg u) 1)
    _ = S.card * (Δ + 1) := by simp

/-- Counterexample to the literal `degree ≤ 2 ^ d` claim in the proof of Lemma 3
(`main.tex:495`): a depth-`2` circuit on `n = 6` qubits (`m = 0`) using CNOT gates has vertex `0`
conflicting with all `5` other vertices, strictly exceeding `2 ^ 2 = 4`. -/
theorem conflict_graph_degree_counterexample :
    ∃ (C : LayeredQCircuit 6), C.depth = 2 ∧
      (Finset.univ.filter fun k : Fin 6 =>
        k ≠ 0 ∧ ¬ Disjoint (forwardLightcone C {0}) (forwardLightcone C {k})).card = 5 ∧
      2 ^ C.depth < (Finset.univ.filter fun k : Fin 6 =>
        k ≠ 0 ∧ ¬ Disjoint (forwardLightcone C {0}) (forwardLightcone C {k})).card := by
  let pairGate (a b : Fin 6) (hab : a ≠ b) : PlacedGate 6 :=
    ⟨2, Gate.cnot, ⟨fun i => if i = 0 then a else b, fun i j h => by
      fin_cases i <;> fin_cases j <;> simp_all [hab.symm]⟩⟩
  let L₁ : QuantumLayer 6 :=
    { gates := [pairGate 0 1 (by decide), pairGate 2 3 (by decide), pairGate 4 5 (by decide)]
      arity_le_two := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · rfl
        · rcases List.mem_cons.mp hg with rfl | hg
          · rfl
          · rcases List.mem_cons.mp hg with rfl | hg
            · rfl
            · simp at hg
      pairwise_disjoint := by
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · intro i j; fin_cases i <;> fin_cases j <;> decide
          · rcases List.mem_cons.mp hg with rfl | hg
            · intro i j; fin_cases i <;> fin_cases j <;> decide
            · simp at hg
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · intro i j; fin_cases i <;> fin_cases j <;> decide
          · simp at hg }
  let L₂ : QuantumLayer 6 :=
    { gates := [pairGate 0 2 (by decide), pairGate 1 4 (by decide)]
      arity_le_two := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · rfl
        · rcases List.mem_cons.mp hg with rfl | hg
          · rfl
          · simp at hg
      pairwise_disjoint := by
        refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · intro i j; fin_cases i <;> fin_cases j <;> decide
        · simp at hg }
  have hcard : (Finset.univ.filter fun k : Fin 6 =>
      k ≠ 0 ∧ ¬ Disjoint (forwardLightcone [L₁, L₂] {0})
        (forwardLightcone [L₁, L₂] {k})).card = 5 := by
    have heq : (Finset.univ.filter fun k : Fin 6 =>
        k ≠ 0 ∧ ¬ Disjoint (forwardLightcone [L₁, L₂] {0})
          (forwardLightcone [L₁, L₂] {k})) = (Finset.univ : Finset (Fin 6)).erase 0 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · exact fun h => h.1
      · intro hk
        refine ⟨hk, ?_⟩
        fin_cases k
        · exact absurd rfl hk
        all_goals
          refine Finset.not_disjoint_iff.mpr ?_
          first
          | exact ⟨0, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
    rw [heq]; decide
  exact ⟨[L₁, L₂], rfl, hcard, by rw [hcard]; decide⟩

/-! ### Heisenberg nonlocal channel construction and Lemma 3 (`lem:to-nlgs`) -/

/-- Single-qubit bit-flip operator `X_q` on qubit `q : Fin N`. -/
private noncomputable def pauliXMatrix {N : ℕ} (q : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fun y x => if y = Function.update x q (!(x q)) then 1 else 0

private theorem pauliXMatrix_mem_unitaryGroup {N : ℕ} (q : Fin N) :
    pauliXMatrix q ∈ unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hinv (z : Fin N → Bool) :
      Function.update (Function.update z q (!(z q))) q (!((Function.update z q (!(z q))) q)) =
        z := by
    funext i; by_cases hi : i = q <;> simp [hi]
  have hiff (z : Fin N → Bool) :
      y = Function.update z q (!(z q)) ↔ z = Function.update y q (!(y q)) := by
    constructor
    · rintro rfl; exact (hinv z).symm
    · rintro rfl; exact (hinv y).symm
  rw [Finset.sum_eq_single (Function.update y q (!(y q)))]
  · have hy : y = Function.update (Function.update y q (!(y q))) q
        (!(Function.update y q (!(y q)) q)) := (hinv y).symm
    simp only [pauliXMatrix, ← hy, ↓reduceIte, star_one, mul_one]
  · intro z _ hz
    have hny : y ≠ Function.update z q (!(z q)) := fun h => hz ((hiff z).mp h)
    simp [pauliXMatrix, hny]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem actsOn_pauliXMatrix {N : ℕ} (q : Fin N) : ActsOn {q} (pauliXMatrix q) := by
  intro x y
  simp only [pauliXMatrix, Finset.mem_singleton]
  by_cases hout : ∀ j, j ≠ q → x j = y j
  · rw [ite_eq_left hout]
    simp only [↓reduceIte]
    have hiff : (x = Function.update y q (!(y q))) ↔
        (fun i => if i = q then x i else false) =
          Function.update (fun i => if i = q then y i else false) q (!(y q)) := by
      constructor
      · rintro rfl; funext i; by_cases hi : i = q <;> simp [hi]
      · intro h; funext i
        by_cases hi : i = q
        · subst hi; simpa using congrFun h i
        · simpa [hi] using hout i hi
    exact if_congr hiff rfl rfl
  · rw [ite_eq_right hout]
    have hne : x ≠ Function.update y q (!(y q)) := by
      intro h; apply hout; intro j hj
      simpa [hj] using congrFun h j
    rw [ite_eq_right hne]

/-- Local matrix extracted on qubit subset `A` from an operator acting only on `A`. -/
private noncomputable def localMatrix {N : ℕ} (A : Finset (Fin N))
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : Matrix (A → Bool) (A → Bool) ℂ :=
  fun a b => M (fun j => if h : j ∈ A then a ⟨j, h⟩ else false)
    (fun j => if h : j ∈ A then b ⟨j, h⟩ else false)

private theorem localMatrix_mul {N : ℕ} {A : Finset (Fin N)}
    {M₁ M₂ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (h₁ : ActsOn A M₁) (_h₂ : ActsOn A M₂) :
    localMatrix A (M₁ * M₂) = localMatrix A M₁ * localMatrix A M₂ := by
  ext a b
  simp only [localMatrix, Matrix.mul_apply]
  let extA (u : A → Bool) : Fin N → Bool := fun j => if h : j ∈ A then u ⟨j, h⟩ else false
  let subA : Finset (Fin N → Bool) := Finset.univ.filter fun z => ∀ j ∉ A, z j = false
  have hfilt : ∑ z : Fin N → Bool, M₁ (extA a) z * M₂ z (extA b) =
      ∑ z ∈ subA, M₁ (extA a) z * M₂ z (extA b) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : ∀ j ∉ A, z j = false
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz, h₁ (extA a) z]
      have hne : ¬ ∀ j ∉ A, extA a j = z j := fun h =>
        hz fun j hj => by simpa [extA, hj] using (h j hj).symm
      rw [ite_eq_right hne, zero_mul]
  rw [hfilt]
  refine Finset.sum_nbij' (fun z j => z j.1) extA
    (fun _ _ => Finset.mem_univ _)
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp [extA, hj]⟩)
    (fun z hz => by
      funext j; by_cases hj : j ∈ A
      · simp [extA, hj]
      · simp [extA, hj, (Finset.mem_filter.mp hz).2 j hj])
    (fun u _ => by funext ⟨j, hj⟩; simp [extA, hj])
    (fun z hz => by
      have heq : extA (fun j => z j.1) = z := by
        funext j; by_cases hj : j ∈ A
        · simp [extA, hj]
        · simp [extA, hj, (Finset.mem_filter.mp hz).2 j hj]
      change M₁ (extA a) z * M₂ z (extA b) =
        M₁ (extA a) (extA (fun j => z j.1)) * M₂ (extA (fun j => z j.1)) (extA b)
      rw [heq])

private theorem localMatrix_mem_unitaryGroup {N : ℕ} {A : Finset (Fin N)}
    {M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hM : ActsOn A M)
    (hU : M ∈ unitaryGroup (Fin N → Bool) ℂ) :
    localMatrix A M ∈ unitaryGroup (A → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  have hct : (localMatrix A M)ᴴ = localMatrix A Mᴴ := by ext a b; rfl
  rw [hct, ← localMatrix_mul hM hM.conjTranspose, hU]
  ext a b
  simp only [localMatrix, Matrix.one_apply]
  have hiff : ((fun j => if h : j ∈ A then a ⟨j, h⟩ else false) =
      (fun j => if h : j ∈ A then b ⟨j, h⟩ else false)) ↔ a = b := by
    constructor
    · intro h; funext ⟨j, hj⟩; simpa [hj] using congrFun h j
    · rintro rfl; rfl
  exact if_congr hiff rfl rfl

/-- Tensor factorization of a product of operators acting on pairwise disjoint qubit subsets. -/
private theorem foldr_mul_disjoint_apply {N k : ℕ} (L : Fin k → Finset (Fin N))
    (hdisj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (M : Fin k → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hM : ∀ i, ActsOn (L i) (M i)) :
    ∀ (is : List (Fin k)), is.Nodup → ∀ (w₁ w₂ : Fin N → Bool),
      (is.foldr (fun i acc => M i * acc) (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) w₁ w₂ =
      if ∀ j, (∀ i ∈ is, j ∉ L i) → w₁ j = w₂ j then
        ∏ i ∈ is.toFinset, localMatrix (L i) (M i) (fun a => w₁ a.1) (fun a => w₂ a.1)
      else 0 := by
  intro is hnd
  induction is with
  | nil =>
    intro w₁ w₂
    simp only [List.foldr_nil, Matrix.one_apply, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, List.toFinset_nil, Finset.prod_empty]
    have hiff : (w₁ = w₂) ↔ ∀ j : Fin N, True → w₁ j = w₂ j := by simp [funext_iff]
    exact if_congr hiff rfl rfl
  | cons i is ih =>
    intro w₁ w₂
    obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hnd
    have hi_not_fs : i ∉ is.toFinset := by simpa using hi_not
    simp only [List.foldr_cons, Matrix.mul_apply, List.toFinset_cons,
      Finset.prod_insert hi_not_fs]
    let u₀ : Fin N → Bool := fun j => if j ∈ L i then w₂ j else w₁ j
    have hdisj_tail : ∀ r ∈ is, Disjoint (L i) (L r) := fun r hr =>
      hdisj i r (fun heq => hi_not (heq ▸ hr))
    by_cases hout : ∀ j, (∀ r ∈ i :: is, j ∉ L r) → w₁ j = w₂ j
    · rw [ite_eq_left hout]
      rw [Finset.sum_eq_single u₀]
      · have h1 : M i w₁ u₀ = localMatrix (L i) (M i) (fun a => w₁ a.1) (fun a => w₂ a.1) := by
          rw [hM i w₁ u₀, ite_eq_left (fun j hj => by simp [u₀, hj]), localMatrix]
          congr 1; funext j; by_cases hj : j ∈ L i <;> simp [u₀, hj]
        have h2 : (is.foldr (fun r acc => M r * acc)
              (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) u₀ w₂ =
            ∏ r ∈ is.toFinset, localMatrix (L r) (M r) (fun a => w₁ a.1) (fun a => w₂ a.1) := by
          rw [ih his_nd u₀ w₂]
          have hout' : ∀ j, (∀ r ∈ is, j ∉ L r) → u₀ j = w₂ j := by
            intro j hj
            by_cases hji : j ∈ L i
            · simp [u₀, hji]
            · simp only [u₀, hji, ↓reduceIte]
              exact hout j fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ hji) (hj r)
          rw [ite_eq_left hout']
          refine Finset.prod_congr rfl fun r hr => ?_
          have hri := hdisj_tail r (List.mem_toFinset.mp hr)
          congr 1; funext ⟨j, hjr⟩
          have hji : j ∉ L i := Finset.disjoint_right.mp hri hjr
          simp [u₀, hji]
        rw [h1, h2]
      · intro u _ hu
        rw [hM i w₁ u, ih his_nd u w₂]
        by_cases h1 : ∀ j ∉ L i, w₁ j = u j
        · by_cases h2 : ∀ j, (∀ r ∈ is, j ∉ L r) → u j = w₂ j
          · exfalso; apply hu; funext j
            by_cases hji : j ∈ L i
            · simp only [u₀, hji, ↓reduceIte]
              exact h2 j fun r hr => Finset.disjoint_left.mp (hdisj_tail r hr) hji
            · simp only [u₀, hji, ↓reduceIte]
              exact (h1 j hji).symm
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ u₀) h
    · rw [ite_eq_right hout]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [hM i w₁ u, ih his_nd u w₂]
      by_cases h1 : ∀ j ∉ L i, w₁ j = u j
      · have h2 : ¬ ∀ j, (∀ r ∈ is, j ∉ L r) → u j = w₂ j := fun h => hout fun j hj => by
          have hji : j ∉ L i := hj i List.mem_cons_self
          exact (h1 j hji).trans (h j fun r hr => hj r (List.mem_cons_of_mem _ hr))
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]

/-- Spliced `n`-bit input placing `z` on the independent set `S` (indexed via `eS : Fin n' ≃ S`)
and fixing coordinates outside `S` to `y`. -/
@[expose] def spliceInput {n n' : ℕ} (S : Finset (Fin n)) (eS : Fin n' ≃ S)
    (y : Fin n → Bool) (z : Fin n' → Bool) : Fin n → Bool :=
  fun j => if h : j ∈ S then z (eS.symm ⟨j, h⟩) else y j

/-- Heisenberg nonlocal channel associated to a `QNC0` circuit `C`, an independent set `S` of
input qubits with pairwise disjoint supersets `L i ⊇ forwardLightcone C {eS i}`, and a fixed
assignment `y` outside `S`. -/
noncomputable def qnc0ToVarNonlocalChannel {n m n' : ℕ} (C : QNC0Circuit n m)
    (S : Finset (Fin n)) (eS : Fin n' ≃ S) (y : Fin n → Bool)
    (L : Fin n' → Finset (Fin (n + m)))
    (hLsup : ∀ i, forwardLightcone C.circuit {Fin.castAdd m (eS i).1} ⊆ L i)
    (hLdisj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (k : Fin n' → ℕ) (eL : ∀ i, Fin (k i) ≃ L i)
    (mRef : ℕ) (eR : Fin mRef ≃ ((Finset.univ.biUnion L)ᶜ : Finset (Fin (n + m)))) :
    VarNonlocalChannel n' k mRef := by
  let U : Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ := C.circuit.matrix.1
  let V (i : Fin n') : Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ :=
    U * pauliXMatrix (Fin.castAdd m (eS i).1) * Uᴴ
  have hVacts (i : Fin n') : ActsOn (L i) (V i) :=
    (actsOn_conj_layeredQCircuit_forwardLightcone C.circuit
      (actsOn_pauliXMatrix (Fin.castAdd m (eS i).1))).mono (hLsup i)
  have hVunit (i : Fin n') : V i ∈ unitaryGroup (Fin (n + m) → Bool) ℂ := by
    have hX := pauliXMatrix_mem_unitaryGroup (Fin.castAdd m (eS i).1)
    have hU := C.circuit.matrix.2
    have hUs : Uᴴ ∈ unitaryGroup (Fin (n + m) → Bool) ℂ := Unitary.star_mem hU
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hX) hUs
  let W (i : Fin n') : Matrix (Fin (k i) → Bool) (Fin (k i) → Bool) ℂ :=
    (localMatrix (L i) (V i)).submatrix
      (fun u a => u ((eL i).symm a)) (fun u a => u ((eL i).symm a))
  have hWunit (i : Fin n') : W i ∈ unitaryGroup (Fin (k i) → Bool) ℂ := by
    let eqv : (Fin (k i) → Bool) ≃ (L i → Bool) :=
      Equiv.arrowCongr (eL i) (Equiv.refl Bool)
    have hsub : W i = (localMatrix (L i) (V i)).submatrix eqv eqv := by
      ext u v; rfl
    rw [hsub]
    exact Matrix.submatrix_equiv_mem_unitary.mpr
      (localMatrix_mem_unitaryGroup (hVacts i) (hVunit i))
  let x₀ : Fin n → Bool := spliceInput S eS y (fun _ => false)
  let Φ : Qubits (n + m) := C.outputState x₀
  -- Coordinate bijection packing `((Σ i, Fin (k i)) ⊕ Fin mRef) ≃ Fin (n + m)`.
  let coordEquiv : ((Σ i : Fin n', Fin (k i)) ⊕ Fin mRef) ≃ Fin (n + m) :=
    { toFun := fun s => match s with
        | Sum.inl ⟨i, j⟩ => (eL i j).1
        | Sum.inr r => (eR r).1
      invFun := fun q =>
        if h : q ∈ Finset.univ.biUnion L then
          let i := Classical.choose (Finset.mem_biUnion.mp h)
          have hi : q ∈ L i := (Classical.choose_spec (Finset.mem_biUnion.mp h)).2
          Sum.inl ⟨i, (eL i).symm ⟨q, hi⟩⟩
        else
          Sum.inr (eR.symm ⟨q, Finset.mem_compl.mpr h⟩)
      left_inv := fun s => by
        rcases s with ⟨i, j⟩ | r
        · have hmem : (eL i j).1 ∈ Finset.univ.biUnion L :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (eL i j).2⟩
          simp only [dite_eq_left hmem]
          have hch : ∀ (i' : Fin n') (hi' : (eL i j).1 ∈ L i'),
              (Sum.inl ⟨i', (eL i').symm ⟨(eL i j).1, hi'⟩⟩ :
                (Σ i : Fin n', Fin (k i)) ⊕ Fin mRef) = Sum.inl ⟨i, j⟩ := by
            intro i' hi'
            have hii' : i' = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (hLdisj i' i hne) hi' (eL i j).2
            subst hii'
            simp
          exact hch _ _
        · have hnot : (eR r).1 ∉ Finset.univ.biUnion L := Finset.mem_compl.mp (eR r).2
          simp [hnot]
      right_inv := fun q => by
        by_cases h : q ∈ Finset.univ.biUnion L
        · simp [h]
        · simp [h] }
  let stateEquiv : ((∀ i, Fin (k i) → Bool) × (Fin mRef → Bool)) ≃ (Fin (n + m) → Bool) :=
    { toFun := fun p q => match coordEquiv.symm q with
        | Sum.inl ⟨i, j⟩ => p.1 i j
        | Sum.inr r => p.2 r
      invFun := fun w => (fun i j => w (eL i j).1, fun r => w (eR r).1)
      left_inv := fun p => by
        ext i j
        · dsimp only
          have h1 : coordEquiv (Sum.inl ⟨i, j⟩) = (eL i j).1 := rfl
          rw [← h1, coordEquiv.symm_apply_apply]
        · dsimp only
          have h2 : coordEquiv (Sum.inr i) = (eR i).1 := rfl
          rw [← h2, coordEquiv.symm_apply_apply]
      right_inv := fun w => by
        funext q
        dsimp only
        cases h : coordEquiv.symm q with
        | inl ij =>
          have hq : coordEquiv (Sum.inl ij) = q := ((Equiv.symm_apply_eq coordEquiv).mp h).symm
          exact congrArg w hq
        | inr r =>
          have hq : coordEquiv (Sum.inr r) = q := ((Equiv.symm_apply_eq coordEquiv).mp h).symm
          exact congrArg w hq }
  let ψ : EuclideanSpace ℂ ((∀ i, Fin (k i) → Bool) × (Fin mRef → Bool)) :=
    WithLp.toLp 2 fun p => Φ.ofLp (stateEquiv p)
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = ‖Φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact stateEquiv.sum_comp (fun w => ‖Φ.ofLp w‖ ^ 2)
    rw [C.norm_outputState x₀] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  exact
    { ι := fun i => Fin (k i) → Bool
      fintypeι := fun _ => inferInstance
      decEqι := fun _ => inferInstance
      ιRef := Fin mRef → Bool
      fintypeRef := inferInstance
      decEqRef := inferInstance
      povm := fun i b => if b then POVM.basis.comap (W i) (hWunit i) else POVM.basis
      refPovm := POVM.basis
      state := ψ
      norm_state := hψ }

/-- Exact channel simulation identity for `qnc0ToVarNonlocalChannel`: the Heisenberg nonlocal
channel reproduces `C.channel (spliceInput S eS y z)` identically as `PMF`s. -/
theorem qnc0ToVarNonlocalChannel_flatChannel {n m n' : ℕ} (C : QNC0Circuit n m)
    (S : Finset (Fin n)) (eS : Fin n' ≃ S) (y : Fin n → Bool)
    (L : Fin n' → Finset (Fin (n + m)))
    (hLsup : ∀ i, forwardLightcone C.circuit {Fin.castAdd m (eS i).1} ⊆ L i)
    (hLdisj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (k : Fin n' → ℕ) (eL : ∀ i, Fin (k i) ≃ L i)
    (mRef : ℕ) (eR : Fin mRef ≃ ((Finset.univ.biUnion L)ᶜ : Finset (Fin (n + m))))
    (eCoord : ((Σ i : Fin n', Fin (k i)) ⊕ Fin mRef) ≃ Fin (n + m))
    (heL : ∀ i j, eCoord (Sum.inl ⟨i, j⟩) = (eL i j).1)
    (heR : ∀ r, eCoord (Sum.inr r) = (eR r).1)
    (z : Fin n' → Bool) :
    (qnc0ToVarNonlocalChannel C S eS y L hLsup hLdisj k eL mRef eR).flatChannel eCoord z =
      C.channel (spliceInput S eS y z) := by
  let N := qnc0ToVarNonlocalChannel C S eS y L hLsup hLdisj k eL mRef eR
  let U : Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ := C.circuit.matrix.1
  let V (i : Fin n') : Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ :=
    U * pauliXMatrix (Fin.castAdd m (eS i).1) * Uᴴ
  have hVacts (i : Fin n') : ActsOn (L i) (V i) :=
    (actsOn_conj_layeredQCircuit_forwardLightcone C.circuit
      (actsOn_pauliXMatrix (Fin.castAdd m (eS i).1))).mono (hLsup i)
  let x₀ : Fin n → Bool := spliceInput S eS y (fun _ => false)
  let Φ : Qubits (n + m) := C.outputState x₀
  -- Define the product unitary `T := ∏_i V_i^{z_i} = U * (∏_i X_i^{z_i}) * Uᴴ`.
  let Mz (i : Fin n') : Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ :=
    if z i then V i else 1
  have hMzActs (i : Fin n') : ActsOn (L i) (Mz i) := by
    dsimp only [Mz]; split_ifs
    · exact hVacts i
    · intro a b; simp only [Matrix.one_apply]
      by_cases hout : ∀ j ∉ L i, a j = b j
      · rw [ite_eq_left hout]
        have hiff : a = b ↔ (fun j => if j ∈ L i then a j else false) =
            (fun j => if j ∈ L i then b j else false) := by
          constructor
          · rintro rfl; rfl
          · intro h; funext j; by_cases hj : j ∈ L i
            · simpa [hj] using congrFun h j
            · exact hout j hj
        exact if_congr hiff rfl rfl
      · rw [ite_eq_right hout, ite_eq_right (fun h => hout fun j _ => congrFun h j)]
  let T : Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ :=
    (List.finRange n').foldr (fun i acc => Mz i * acc) 1
  let Xprod : Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ :=
    (List.finRange n').foldr
      (fun i acc => (if z i then pauliXMatrix (Fin.castAdd m (eS i).1) else 1) * acc) 1
  have hTU : T = U * Xprod * Uᴴ := by
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp C.circuit.matrix.2
    have hUUs : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp C.circuit.matrix.2
    have haux : ∀ (is : List (Fin n')),
        is.foldr (fun i acc => Mz i * acc) 1 =
          U * (is.foldr (fun i acc =>
            (if z i then pauliXMatrix (Fin.castAdd m (eS i).1) else 1) * acc) 1) * Uᴴ := by
      intro is
      induction is with
      | nil => simp [hUUs]
      | cons i is ih =>
        simp only [List.foldr_cons, ih]
        let rest := is.foldr (fun r acc =>
          (if z r then pauliXMatrix (Fin.castAdd m (eS r).1) else 1) * acc) 1
        by_cases hzi : z i = true
        · simp only [Mz, V, hzi, ↓reduceIte]
          change U * pauliXMatrix (Fin.castAdd m (eS i).1) * Uᴴ * (U * rest * Uᴴ) =
            U * (pauliXMatrix (Fin.castAdd m (eS i).1) * rest) * Uᴴ
          calc
            U * pauliXMatrix (Fin.castAdd m (eS i).1) * Uᴴ * (U * rest * Uᴴ)
              = U * pauliXMatrix (Fin.castAdd m (eS i).1) * (Uᴴ * U) * rest * Uᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = U * (pauliXMatrix (Fin.castAdd m (eS i).1) * rest) * Uᴴ := by
                  rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        · have hzF : z i = false := Bool.eq_false_iff.mpr hzi
          simp [Mz, hzF]
    exact haux (List.finRange n')
  -- `Xprod` maps `initState x₀ advice` to `initState (spliceInput S eS y z) advice`.
  have hXinit : Xprod *ᵥ (QNC0Circuit.initState x₀ C.advice).ofLp =
      (QNC0Circuit.initState (spliceInput S eS y z) C.advice).ofLp := by
    have hstep (is : List (Fin n')) (hnd : is.Nodup) :
        ∀ (w : Fin (n + m) → Bool),
        ((is.foldr (fun i acc =>
          (if z i then pauliXMatrix (Fin.castAdd m (eS i).1) else 1) * acc) 1) *ᵥ
            (QNC0Circuit.initState x₀ C.advice).ofLp) w =
        (QNC0Circuit.initState
          (fun j => if h : j ∈ S then
            (if eS.symm ⟨j, h⟩ ∈ is then z (eS.symm ⟨j, h⟩) else false) else y j)
          C.advice).ofLp w := by
      induction is with
      | nil =>
        intro w
        simp only [List.foldr_nil, Matrix.one_mulVec, List.not_mem_nil, ↓reduceIte]
        rfl
      | cons i is ih =>
        intro w
        obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.foldr_cons, ← Matrix.mulVec_mulVec]
        by_cases hzi : z i = true
        · simp only [hzi, ↓reduceIte]
          have hmul : (pauliXMatrix (Fin.castAdd m (eS i).1) *ᵥ
              ((is.foldr (fun r acc =>
                (if z r then pauliXMatrix (Fin.castAdd m (eS r).1) else 1) * acc) 1) *ᵥ
                  (QNC0Circuit.initState x₀ C.advice).ofLp)) w =
              ((is.foldr (fun r acc =>
                (if z r then pauliXMatrix (Fin.castAdd m (eS r).1) else 1) * acc) 1) *ᵥ
                  (QNC0Circuit.initState x₀ C.advice).ofLp)
                (Function.update w (Fin.castAdd m (eS i).1) (!(w (Fin.castAdd m (eS i).1)))) := by
            simp only [Matrix.mulVec, dotProduct, pauliXMatrix]
            rw [Finset.sum_eq_single
              (Function.update w (Fin.castAdd m (eS i).1) (!(w (Fin.castAdd m (eS i).1))))]
            · simp
            · intro u _ hu
              have hne : w ≠ Function.update u (Fin.castAdd m (eS i).1)
                  (!(u (Fin.castAdd m (eS i).1))) := by
                intro heq; apply hu; subst heq; funext q
                by_cases hq : q = Fin.castAdd m (eS i).1 <;> simp [hq]
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hmul, ih his_nd]
          simp only [QNC0Circuit.initState_ofLp]
          have hanc : (fun j : Fin m =>
              Function.update w (Fin.castAdd m (eS i).1) (!(w (Fin.castAdd m (eS i).1)))
                (Fin.natAdd n j)) = fun j : Fin m => w (Fin.natAdd n j) := by
            funext j
            have hne : Fin.natAdd n j ≠ Fin.castAdd m (eS i).1 := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [hne]
          rw [hanc]
          refine if_congr ?_ rfl rfl
          constructor
          · intro h j
            have hj := h j
            by_cases hje : j = (eS i).1
            · subst hje
              have hjS : (eS i).1 ∈ S := (eS i).2
              have hsym : eS.symm ⟨(eS i).1, hjS⟩ = i := eS.symm_apply_apply i
              simp only [Function.update_self, hjS, ↓reduceDIte, hsym, hi_not, ↓reduceIte,
                List.mem_cons_self, hzi] at hj ⊢
              cases hw : w (Fin.castAdd m (eS i).1) <;> simp_all
            · have hne : Fin.castAdd m j ≠ Fin.castAdd m (eS i).1 :=
                fun h => hje (Fin.castAdd_injective n m h)
              simp only [Function.update_of_ne hne] at hj
              by_cases hjS : j ∈ S
              · have hne' : eS.symm ⟨j, hjS⟩ ≠ i := fun h =>
                  hje (by
                    simpa [h] using (congrArg Subtype.val (eS.apply_symm_apply ⟨j, hjS⟩)).symm)
                simpa [hjS, List.mem_cons, hne'] using hj
              · simpa [hjS] using hj
          · intro h j
            have hj := h j
            by_cases hje : j = (eS i).1
            · subst hje
              have hjS : (eS i).1 ∈ S := (eS i).2
              have hsym : eS.symm ⟨(eS i).1, hjS⟩ = i := eS.symm_apply_apply i
              simp only [Function.update_self, hjS, ↓reduceDIte, hsym, hi_not, ↓reduceIte,
                List.mem_cons_self, hzi] at hj ⊢
              cases hw : w (Fin.castAdd m (eS i).1) <;> simp_all
            · have hne : Fin.castAdd m j ≠ Fin.castAdd m (eS i).1 :=
                fun h => hje (Fin.castAdd_injective n m h)
              simp only [Function.update_of_ne hne]
              by_cases hjS : j ∈ S
              · have hne' : eS.symm ⟨j, hjS⟩ ≠ i := fun h =>
                  hje (by
                    simpa [h] using (congrArg Subtype.val (eS.apply_symm_apply ⟨j, hjS⟩)).symm)
                simpa [hjS, List.mem_cons, hne'] using hj
              · simpa [hjS] using hj
        · have hzF : z i = false := Bool.eq_false_iff.mpr hzi
          simp only [hzF, Bool.false_eq_true, ↓reduceIte, Matrix.one_mulVec, ih his_nd]
          have harg : (fun j => if h : j ∈ S then
              if eS.symm ⟨j, h⟩ ∈ is then z (eS.symm ⟨j, h⟩) else false else y j) =
            (fun j => if h : j ∈ S then
              if eS.symm ⟨j, h⟩ ∈ i :: is then z (eS.symm ⟨j, h⟩) else false else y j) := by
            funext j
            by_cases hjS : j ∈ S
            · by_cases hje : eS.symm ⟨j, hjS⟩ = i
              · simp [hjS, hje, hi_not, hzF]
              · simp [hjS, List.mem_cons, hje]
            · simp [hjS]
          rw [harg]
    funext w
    rw [hstep (List.finRange n') (List.nodup_finRange n') w]
    have harg : (fun j => if h : j ∈ S then
        if eS.symm ⟨j, h⟩ ∈ List.finRange n' then z (eS.symm ⟨j, h⟩) else false else y j) =
      spliceInput S eS y z := by
      funext j; by_cases hjS : j ∈ S <;> simp [spliceInput, hjS]
    rw [harg]
  have hTΦ : T *ᵥ Φ.ofLp = (C.outputState (spliceInput S eS y z)).ofLp := by
    rw [hTU]
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp C.circuit.matrix.2
    change (U * Xprod * Uᴴ) *ᵥ (U *ᵥ (QNC0Circuit.initState x₀ C.advice).ofLp) =
      U *ᵥ (QNC0Circuit.initState (spliceInput S eS y z) C.advice).ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUU,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, hXinit]
  -- Compare PMFs pointwise at every `w : Fin (n + m) → Bool`.
  ext w
  let yP : ∀ i : Fin n', Fin (k i) → Bool := fun i j => w (eL i j).1
  let yR : Fin mRef → Bool := fun r => w (eR r).1
  have hpack : (fun idx : Fin (n + m) => match eCoord.symm idx with
      | Sum.inl ⟨i, j⟩ => yP i j
      | Sum.inr r => yR r) = w := by
    funext idx
    cases h : eCoord.symm idx with
    | inl ij =>
      have hidx : eCoord (Sum.inl ij) = idx := ((Equiv.symm_apply_eq eCoord).mp h).symm
      rw [← hidx, heL]
    | inr r =>
      have hidx : eCoord (Sum.inr r) = idx := ((Equiv.symm_apply_eq eCoord).mp h).symm
      rw [← hidx, heR]
  have huniq : ∀ yr : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool),
      (w = fun idx => match eCoord.symm idx with
        | Sum.inl ⟨i, j⟩ => yr.1 i j
        | Sum.inr r => yr.2 r) ↔ yr = (yP, yR) := by
    intro yr
    constructor
    · intro hw
      ext i j
      · have := congrFun hw (eL i j).1
        rw [← heL i j, Equiv.symm_apply_apply] at this
        simpa [yP, heL] using this.symm
      · have := congrFun hw (eR i).1
        rw [← heR i, Equiv.symm_apply_apply] at this
        simpa [yR, heR] using this.symm
    · rintro rfl; exact hpack.symm
  rw [VarNonlocalChannel.flatChannel_eq_map, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single (yP, yR)]
  · dsimp only
    split_ifs with h_eq
    swap
    · exact absurd hpack.symm h_eq
    rw [VarNonlocalChannel.jointPMF_apply,
      QNC0Circuit.channel_eq_measure, Cslib.Quantum.measure_apply]
    congr 1
    -- Prove `N.jointProb z yP yR = ‖(T *ᵥ Φ.ofLp) w‖ ^ 2`.
    rw [← hTΦ]
    have hprob_eq : (N.jointProb z yP yR : ℂ) = ((‖(T *ᵥ Φ.ofLp) w‖ ^ 2 : ℝ) : ℂ) := by
      rw [VarNonlocalChannel.ofReal_jointProb]
      -- Express `N.jointEffect z yP yR p q = star (T w (stateEquiv p)) * T w (stateEquiv q)`.
      let stateEquiv : ((∀ i, Fin (k i) → Bool) × (Fin mRef → Bool)) ≃ (Fin (n + m) → Bool) :=
        { toFun := fun p q => match eCoord.symm q with
            | Sum.inl ⟨i, j⟩ => p.1 i j
            | Sum.inr r => p.2 r
          invFun := fun u => (fun i j => u (eL i j).1, fun r => u (eR r).1)
          left_inv := fun p => by
            ext i j
            · simp [← heL, Equiv.symm_apply_apply]
            · simp [← heR, Equiv.symm_apply_apply]
          right_inv := fun u => by
            funext q
            dsimp only
            cases h : eCoord.symm q with
            | inl ij =>
              have hq : eCoord (Sum.inl ij) = q := ((Equiv.symm_apply_eq eCoord).mp h).symm
              dsimp only
              rw [← heL, hq]
            | inr r =>
              have hq : eCoord (Sum.inr r) = q := ((Equiv.symm_apply_eq eCoord).mp h).symm
              dsimp only
              rw [← heR, hq] }
      have hTentry (p : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool)) :
          T w (stateEquiv p) =
            (∏ i : Fin n',
              (if z i then
                localMatrix (L i) (V i) (fun a => yP i ((eL i).symm a))
                  (fun a => p.1 i ((eL i).symm a))
              else if yP i = p.1 i then 1 else 0)) *
            (if yR = p.2 then 1 else 0) := by
        dsimp only [T]
        rw [foldr_mul_disjoint_apply L hLdisj Mz hMzActs (List.finRange n')
          (List.nodup_finRange n') w (stateEquiv p)]
        have hfin : (List.finRange n').toFinset = Finset.univ := by ext i; simp
        rw [hfin]
        have hout_iff : (∀ j, (∀ i ∈ List.finRange n', j ∉ L i) → w j = stateEquiv p j) ↔
            yR = p.2 := by
          constructor
          · intro h; funext r
            have hnr : (eR r).1 ∉ Finset.univ.biUnion L := Finset.mem_compl.mp (eR r).2
            have hr := h (eR r).1 fun i _ hi =>
              hnr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
            simpa [yR, stateEquiv, ← heR, Equiv.symm_apply_apply] using hr
          · intro h j hj
            have hnot : j ∉ Finset.univ.biUnion L := by
              intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
              exact hj i (List.mem_finRange i) hi
            let r := eR.symm ⟨j, Finset.mem_compl.mpr hnot⟩
            have hjr : (eR r).1 = j := congrArg Subtype.val (eR.apply_symm_apply _)
            have he : eCoord (Sum.inr r) = j := (heR r).trans hjr
            have hval := congrFun h r
            rw [← he]
            simp only [stateEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
            simpa [yR, heR] using hval
        have hloc (i : Fin n') :
            localMatrix (L i) (Mz i) (fun a => w a.1) (fun a => stateEquiv p a.1) =
              if z i then
                localMatrix (L i) (V i) (fun a => yP i ((eL i).symm a))
                  (fun a => p.1 i ((eL i).symm a))
              else if yP i = p.1 i then 1 else 0 := by
          have ha : (fun a : L i => w a.1) = fun a => yP i ((eL i).symm a) := by
            funext a; simp [yP]
          have hb : (fun a : L i => stateEquiv p a.1) = fun a => p.1 i ((eL i).symm a) := by
            funext a
            have ha' : (eL i ((eL i).symm a)).1 = a.1 :=
              congrArg Subtype.val ((eL i).apply_symm_apply a)
            simp only [stateEquiv, Equiv.coe_fn_mk]
            rw [← ha', ← heL, Equiv.symm_apply_apply]
          rw [ha, hb]
          by_cases hzi : z i = true
          · simp [Mz, hzi]
          · have hzF : z i = false := Bool.eq_false_iff.mpr hzi
            simp only [Mz, hzF, Bool.false_eq_true, ↓reduceIte, localMatrix, Matrix.one_apply]
            have hiff : ((fun j => if h : j ∈ L i then yP i ((eL i).symm ⟨j, h⟩) else false) =
                (fun j => if h : j ∈ L i then p.1 i ((eL i).symm ⟨j, h⟩) else false)) ↔
                yP i = p.1 i := by
              constructor
              · intro h; funext t
                have ht := congrFun h (eL i t).1
                simpa [(eL i t).2] using ht
              · intro h; rw [h]
            exact if_congr hiff rfl rfl
        by_cases hR : yR = p.2
        · rw [ite_eq_left (hout_iff.mpr hR), ite_eq_left hR, mul_one]
          exact Finset.prod_congr rfl fun i _ => hloc i
        · rw [ite_eq_right (mt hout_iff.mp hR), ite_eq_right hR, mul_zero]
      have heff (p q : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool)) :
          N.jointEffect z yP yR p q = star (T w (stateEquiv p)) * T w (stateEquiv q) := by
        rw [hTentry p, hTentry q]
        rw [VarNonlocalChannel.jointEffect_apply (N := N) (p := p) (q := q)]
        simp only [star_mul', star_prod]
        rw [mul_mul_mul_comm]
        congr 1
        · rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [N, qnc0ToVarNonlocalChannel]
          by_cases hzi : z i = true
          · simp only [hzi, ↓reduceIte, POVM.comap, POVM.basis_effect, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.submatrix_apply]
            rw [Finset.sum_eq_single (yP i)]
            · rw [Finset.sum_eq_single (yP i)]
              · simp [V, U, mul_comm]
              · intro u _ hu; simp [Ne.symm hu]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro u _ hu
              refine mul_eq_zero_of_left (Finset.sum_eq_zero fun v _ => ?_) _
              simp [Ne.symm hu]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hzF : z i = false := Bool.eq_false_iff.mpr hzi
            simp only [hzF, Bool.false_eq_true, ↓reduceIte, POVM.basis_effect, Matrix.single_apply]
            by_cases h1 : yP i = p.1 i <;> by_cases h2 : yP i = q.1 i <;>
              simp [h1, h2, eq_comm]
        · dsimp only [N, qnc0ToVarNonlocalChannel]
          simp only [POVM.basis_effect, Matrix.single_apply]
          by_cases h1 : yR = p.2 <;> by_cases h2 : yR = q.2 <;> simp [h1, h2, eq_comm]
      have hstate_eq (p : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool)) :
          N.state.ofLp p = Φ.ofLp (stateEquiv p) := by
        dsimp only [N, qnc0ToVarNonlocalChannel, WithLp.ofLp_toLp]
        refine congrArg Φ.ofLp (funext fun q => ?_)
        cases hq : eCoord.symm q with
        | inl ij =>
          have hq' : (eL ij.1 ij.2).1 = q := by
            rw [← heL ij.1 ij.2, ((Equiv.symm_apply_eq eCoord).mp hq).symm]
          have hmem : q ∈ Finset.univ.biUnion L :=
            Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _, hq' ▸ (eL ij.1 ij.2).2⟩
          simp only [stateEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hq, dite_eq_left hmem]
          have hch : ∀ (i' : Fin n') (hi' : q ∈ L i'),
              p.1 i' ((eL i').symm ⟨q, hi'⟩) = p.1 ij.1 ij.2 := by
            intro i' hi'
            have hii' : i' = ij.1 := by
              by_contra hne
              exact Finset.disjoint_left.mp (hLdisj i' ij.1 hne) hi' (hq' ▸ (eL ij.1 ij.2).2)
            subst hii'
            have hsub : (⟨q, hi'⟩ : L ij.1) = eL ij.1 ij.2 := Subtype.ext hq'.symm
            rw [hsub, Equiv.symm_apply_apply]
          exact hch _ _
        | inr r =>
          have hq' : (eR r).1 = q := by
            rw [← heR r, ((Equiv.symm_apply_eq eCoord).mp hq).symm]
          have hnot : q ∉ Finset.univ.biUnion L := hq' ▸ Finset.mem_compl.mp (eR r).2
          simp only [stateEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hq, dite_eq_right hnot]
          have hsub : (⟨q, Finset.mem_compl.mpr hnot⟩ :
              ((Finset.univ.biUnion L)ᶜ : Finset (Fin (n + m)))) = eR r := Subtype.ext hq'.symm
          simp [hsub]
      have hdot : star N.state.ofLp ⬝ᵥ (N.jointEffect z yP yR *ᵥ N.state.ofLp) =
          star ((T *ᵥ Φ.ofLp) w) * (T *ᵥ Φ.ofLp) w := by
        conv_lhs => simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        have hlhs : ∑ p, ∑ q, star (N.state.ofLp p) * (N.jointEffect z yP yR p q * N.state.ofLp q) =
            (∑ p, star (T w (stateEquiv p) * Φ.ofLp (stateEquiv p))) *
            (∑ q, T w (stateEquiv q) * Φ.ofLp (stateEquiv q)) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [heff p q, hstate_eq p, hstate_eq q, star_mul']
          ring
        rw [hlhs, ← star_sum]
        have hsum : ∑ q, T w (stateEquiv q) * Φ.ofLp (stateEquiv q) = (T *ᵥ Φ.ofLp) w := by
          rw [stateEquiv.sum_comp (fun u => T w u * Φ.ofLp u)]
          rfl
        rw [hsum]
      rw [hdot, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    exact Complex.ofReal_injective hprob_eq
  · intro yr _ hyr
    split_ifs with h
    · exact absurd ((huniq yr).mp h) hyr
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Relationship between parity correlation and winning probability in a parity game:
`Pr[f(y) = Par(x)] = (1 + E[(f ∘ ch)(x) · Par(x)]) / 2`. -/
theorem parityGameWinProb_eq_of_channel {n Nout : ℕ} (f : BooleanFunction Nout)
    (ch : BoolChannel n Nout) :
    (𝔼 x : Fin n → Bool, (channelComp f ch x (parity n x)).toReal) =
      (1 + channelParityCorr f ch) / 2 := by
  have hpt (x : Fin n → Bool) :
      (channelComp f ch x (parity n x)).toReal =
        (1 + pmfSignExpect (channelComp f ch x) * signVal (parity n x)) / 2 := by
    have htot := sum_pmf_toReal (channelComp f ch x)
    rw [Fintype.sum_bool] at htot
    rw [pmfSignExpect_eq_expect, pmfExpect_eq_sum, Fintype.sum_bool, signVal_true, signVal_false]
    cases parity n x <;> simp only [signVal_false, signVal_true] <;> linarith
  simp_rw [hpt, channelParityCorr_eq_expect]
  rw [← Finset.expect_div, Finset.expect_add_distrib, Finset.expect_const]
  simp

/-- Averaging parity correlation over assignments `y` outside an independent set `S`. -/
theorem exists_assignment_abs_corr_ge {n m n' : ℕ} (C : QNC0Circuit n m)
    (f : BooleanFunction (n + m)) (S : Finset (Fin n)) (eS : Fin n' ≃ S) :
    ∃ y : Fin n → Bool,
      |channelParityCorr f C.channel| ≤
        |channelParityCorr f (fun z => C.channel (spliceInput S eS y z))| := by
  let splitIn : (Fin n → Bool) ≃ ((Sᶜ : Finset (Fin n)) → Bool) × (Fin n' → Bool) :=
    { toFun := fun x => (fun j => x j.1, fun i => x (eS i).1)
      invFun := fun p j =>
        if h : j ∈ S then p.2 (eS.symm ⟨j, h⟩) else p.1 ⟨j, Finset.mem_compl.mpr h⟩
      left_inv := fun x => by funext j; by_cases h : j ∈ S <;> simp [h]
      right_inv := fun p => by
        ext j
        · have hnot : j.1 ∉ S := Finset.mem_compl.mp j.2
          simp [hnot]
        · simp [(eS j).2] }
  have hpar (y : (Sᶜ : Finset (Fin n)) → Bool) (z : Fin n' → Bool) :
      signVal (parity n (splitIn.symm (y, z))) =
        signVal (parityOn (Sᶜ : Finset (Fin n))
            (fun j => if h : j ∈ Sᶜ then y ⟨j, h⟩ else false)) *
          signVal (parity n' z) := by
    simp only [parity]
    rw [← chi_eq_signVal_parityOn (S := Finset.univ),
      ← chi_eq_signVal_parityOn (S := (Sᶜ : Finset (Fin n))),
      ← chi_eq_signVal_parityOn (S := Finset.univ)]
    simp only [chi]
    rw [← Finset.prod_mul_prod_compl (Sᶜ : Finset (Fin n)), compl_compl]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hnot : j ∉ S := Finset.mem_compl.mp hj
      simp [splitIn, hj, hnot]
    · rw [← Finset.prod_coe_sort S fun j => (-1 : ℝ) ^ (splitIn.symm (y, z) j).toNat,
        ← eS.prod_comp (fun a : S => (-1 : ℝ) ^ (splitIn.symm (y, z) a.1).toNat)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [splitIn, (eS i).2]
  have havg : channelParityCorr f C.channel =
      𝔼 y : ((Sᶜ : Finset (Fin n)) → Bool),
        signVal (parityOn (Sᶜ : Finset (Fin n))
            (fun j => if h : j ∈ Sᶜ then y ⟨j, h⟩ else false)) *
          channelParityCorr f
            (fun z => C.channel
              (spliceInput S eS (fun j => if h : j ∈ Sᶜ then y ⟨j, h⟩ else false) z)) := by
    rw [channelParityCorr_eq_expect, Finset.expect_eq_sum_div_card]
    rw [← splitIn.symm.sum_comp, Fintype.sum_prod_type]
    have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) =
        ((Finset.univ : Finset ((Sᶜ : Finset (Fin n)) → Bool)).card : ℝ) *
          ((Finset.univ : Finset (Fin n' → Bool)).card : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_prod] using Fintype.card_congr splitIn)
    rw [hcard, Finset.expect_eq_sum_div_card, Finset.sum_div]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [channelParityCorr_eq_expect, Finset.expect_eq_sum_div_card, mul_div_assoc, div_div,
      ← mul_div_assoc, Finset.mul_sum,
      mul_comm ((Finset.univ : Finset (Fin n' → Bool)).card : ℝ)]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have hsp : splitIn.symm (y, z) =
        spliceInput S eS (fun j => if h : j ∈ Sᶜ then y ⟨j, h⟩ else false) z := by
      funext j
      by_cases h : j ∈ S
      · simp [splitIn, spliceInput, h]
      · have hc : j ∈ (Sᶜ : Finset (Fin n)) := Finset.mem_compl.mpr h
        simp [splitIn, spliceInput, h, hc]
    rw [hpar y z, hsp, channelComp_eq_map, channelComp_eq_map]
    ring
  by_contra hall
  push Not at hall
  have hlt : |channelParityCorr f C.channel| < |channelParityCorr f C.channel| := by
    calc
      |channelParityCorr f C.channel|
        = |𝔼 y : ((Sᶜ : Finset (Fin n)) → Bool),
            signVal (parityOn (Sᶜ : Finset (Fin n))
              (fun j => if h : j ∈ Sᶜ then y ⟨j, h⟩ else false)) *
              channelParityCorr f (fun z => C.channel (spliceInput S eS
                (fun j => if h : j ∈ Sᶜ then y ⟨j, h⟩ else false) z))| := by rw [havg]
      _ ≤ 𝔼 y : ((Sᶜ : Finset (Fin n)) → Bool),
            |signVal (parityOn (Sᶜ : Finset (Fin n))
              (fun j => if h : j ∈ Sᶜ then y ⟨j, h⟩ else false)) *
              channelParityCorr f (fun z => C.channel (spliceInput S eS
                (fun j => if h : j ∈ Sᶜ then y ⟨j, h⟩ else false) z))| := by
            rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, abs_div,
              Nat.abs_cast]
            exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
      _ < 𝔼 _y : ((Sᶜ : Finset (Fin n)) → Bool), |channelParityCorr f C.channel| := by
            rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
            refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr Fintype.card_pos)
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ => ?_
            rw [abs_mul, abs_signVal, one_mul]
            exact hall (fun j => if h : j ∈ Sᶜ then y ⟨j, h⟩ else false)
      _ = |channelParityCorr f C.channel| := by simp
  exact lt_irrefl _ hlt


end Papers.arxiv_2311_13679
