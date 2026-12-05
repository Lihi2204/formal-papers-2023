module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.Subroutines.Core

import Papers.arxiv_2303_02131.LowerBounds.Common
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wire-Embedding State Lifting and Parallel `SpacetimeCircuit` Composition

Provides general wire-embedding state lifting (`embedState`, `embedKet`, `eval_mapWires_embedKet`),
`SpacetimeCircuit.ofCircuit`, `SpacetimeCircuit.ofSingleLayer`, `{H, S, T, CNOT}` inverses
(`copyCircuitInv`, `parallelFredkin_selfInv`), and lockstep `parallelSpacetime`.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Finset Matrix

/-! ### Elementary Helpers on `circuitX`, `circuitSwap`, and `SpacetimeCircuit` -/

theorem circuitX_wires_mem {q : ℕ} (w : Fin q) :
    ∀ g ∈ circuitX w, ∀ i : Fin g.arity, g.wires i ∈ ({w} : Finset (Fin q)) := by
  intro g hg i
  simp only [circuitX_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    (rw [place1_wires_eq]; exact Finset.mem_singleton_self w)

theorem circuitX_implementsPerm {q : ℕ} (w : Fin q) :
    ImplementsPerm (circuitX w) (fun x => Function.update x w (!x w)) := by
  intro x
  have hm : Circuit.eval (circuitX w) (ket x) = (place1 Gate.not w).eval (ket x) := by
    simp [Circuit.eval, PlacedGate.eval, circuitX_matrix]
  rw [hm]
  change (PlacedGate.mk 1 (Gate.ofPerm _) (wire1 w)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1; funext j
  by_cases h : j = w
  · subst h
    refine (splitEquiv_symm_apply_wire (wire1 j) _ _ 0).trans ?_
    simp [Function.Involutive.toPerm]
  · have hnot : ¬∃ i, wire1 w i = j := by
      rintro ⟨i, hi⟩; fin_cases i; exact h hi.symm
    rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd]
    change x j = Function.update x w (!x w) j
    rw [Function.update_of_ne h]

theorem circuitSwap_wires_mem {q : ℕ} (a b : Fin q) (hab : a ≠ b) :
    ∀ g ∈ circuitSwap a b hab, ∀ i : Fin g.arity, g.wires i ∈ ({a, b} : Finset (Fin q)) := by
  intro g hg i
  simp only [circuitSwap_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    (rw [place2_wires_eq]; split_ifs <;> simp)

/-- Classical permutation for `SWAP(a, b)`. -/
@[expose] def swapPerm {q : ℕ} (a b : Fin q) (x : Fin q → Bool) : Fin q → Bool :=
  fun w => if w = a then x b else if w = b then x a else x w

theorem swapPerm_apply {q : ℕ} (a b : Fin q) (x : Fin q → Bool) (w : Fin q) :
    swapPerm a b x w = if w = a then x b else if w = b then x a else x w := rfl

theorem swapPerm_invol {q : ℕ} (a b : Fin q) (x : Fin q → Bool) :
    swapPerm a b (swapPerm a b x) = x := by
  funext w
  by_cases hwa : w = a
  · subst hwa
    by_cases hab : w = b
    · subst hab; simp [swapPerm]
    · simp [swapPerm, Ne.symm hab]
  · by_cases hwb : w = b
    · subst hwb; simp [swapPerm, hwa]
    · simp [swapPerm, hwa, hwb]

theorem circuitSwap_implementsPerm {q : ℕ} (a b : Fin q) (hab : a ≠ b) :
    ImplementsPerm (circuitSwap a b hab) (swapPerm a b) := by
  intro x
  simp only [circuitSwap_eq, Circuit.eval_cons, Circuit.eval_nil, place2_cnot_eval_ket]
  congr 1; funext w
  by_cases hwa : w = a
  · subst hwa
    simp only [swapPerm, ↓reduceIte, Function.update_of_ne hab, Function.update_self]
    cases x w <;> cases x b <;> rfl
  · by_cases hwb : w = b
    · subst hwb
      simp only [swapPerm, hwa, ↓reduceIte, Function.update_self, Function.update_of_ne hab,
        Function.update_of_ne hab.symm]
      cases x a <;> cases x w <;> rfl
    · simp [swapPerm, hwa, hwb]

/-! ### Wire-Embedding State Lifting (`embedState`, `embedKet`, `eval_mapWires_embedKet`) -/

/-- Override background bitstring `bg : Fin q₂ → Bool` on the image of `e : Fin q₁ ↪ Fin q₂`
with `x : Fin q₁ → Bool`. -/
noncomputable def embedState {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    (bg : Fin q₂ → Bool) (x : Fin q₁ → Bool) : Fin q₂ → Bool :=
  fun w => if h : ∃ i : Fin q₁, e i = w then x h.choose else bg w

@[simp]
theorem embedState_apply_emb {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    (bg : Fin q₂ → Bool) (x : Fin q₁ → Bool) (i : Fin q₁) :
    embedState e bg x (e i) = x i := by
  have hex : ∃ j : Fin q₁, e j = e i := ⟨i, rfl⟩
  simp only [embedState, hex, ↓reduceDIte]
  rw [e.injective hex.choose_spec]

theorem embedState_apply_not_mem {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    (bg : Fin q₂ → Bool) (x : Fin q₁ → Bool) (w : Fin q₂) (hw : ¬∃ i : Fin q₁, e i = w) :
    embedState e bg x w = bg w := by
  simp [embedState, hw]

theorem embedState_comp_emb {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    (bg : Fin q₂ → Bool) (x : Fin q₁ → Bool) :
    embedState e bg x ∘ e = x := by
  funext i; exact embedState_apply_emb e bg x i

theorem embedState_self {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂) (bg : Fin q₂ → Bool) :
    embedState e bg (bg ∘ e) = bg := by
  funext w
  by_cases h : ∃ i : Fin q₁, e i = w
  · rcases h with ⟨i, rfl⟩; simp
  · exact embedState_apply_not_mem e bg (bg ∘ e) w h

/-- Embed a quantum state `ψ : Qubits q₁` onto wires `e : Fin q₁ ↪ Fin q₂` with fixed classical
background `bg : Fin q₂ → Bool` on wires outside `range e`. -/
noncomputable def embedKet {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    (bg : Fin q₂ → Bool) : Qubits q₁ →ₗ[ℂ] Qubits q₂ where
  toFun ψ := WithLp.toLp 2 fun z : Fin q₂ → Bool =>
    if ∀ w : Fin q₂, (¬∃ i : Fin q₁, e i = w) → z w = bg w then ψ.ofLp (z ∘ e) else 0
  map_add' ψ₁ ψ₂ := by
    ext z; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext z; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp]
theorem embedKet_ket {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    (bg : Fin q₂ → Bool) (x : Fin q₁ → Bool) :
    embedKet e bg (ket x) = ket (embedState e bg x) := by
  ext z
  simp only [embedKet, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ket_apply]
  by_cases hbg : ∀ w : Fin q₂, (¬∃ i : Fin q₁, e i = w) → z w = bg w
  · rw [ite_eq_left hbg]
    refine if_congr ⟨fun h => funext fun w => ?_, fun h => ?_⟩ rfl rfl
    · by_cases hm : ∃ i : Fin q₁, e i = w
      · rcases hm with ⟨i, rfl⟩
        rw [embedState_apply_emb]; exact congrFun h i
      · rw [embedState_apply_not_mem e bg x w hm]; exact hbg w hm
    · rw [h, embedState_comp_emb]
  · rw [ite_eq_right hbg]
    have hne : z ≠ embedState e bg x := by
      intro hEq; apply hbg; intro w hw
      rw [hEq, embedState_apply_not_mem e bg x w hw]
    rw [ite_eq_right hne]

theorem norm_embedKet {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    (bg : Fin q₂ → Bool) (ψ : Qubits q₁) :
    ‖embedKet e bg ψ‖ = ‖ψ‖ := by
  classical
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [embedKet, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  let S : Finset (Fin q₂ → Bool) :=
    Finset.univ.filter fun z => ∀ w : Fin q₂, (¬∃ i : Fin q₁, e i = w) → z w = bg w
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_nbij' (fun z => z ∘ e) (embedState e bg) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x _
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun w hw => embedState_apply_not_mem e bg x w hw⟩
    · intro z hz
      have hbg := (Finset.mem_filter.mp hz).2
      funext w
      by_cases hm : ∃ i : Fin q₁, e i = w
      · rcases hm with ⟨i, rfl⟩; simp
      · rw [embedState_apply_not_mem e bg _ w hm, hbg w hm]
    · intro x _; exact embedState_comp_emb e bg x
    · intro z hz
      have hbg := (Finset.mem_filter.mp hz).2
      rw [ite_eq_left hbg]
  · intro z _ hz
    have hnbg : ¬(∀ w : Fin q₂, (¬∃ i : Fin q₁, e i = w) → z w = bg w) := by
      simpa [S] using hz
    rw [ite_eq_right hnbg]; simp

/-- **Universal Wire-Lifting Evaluation Theorem**: lifting any `Circuit q₁` along
`e : Fin q₁ ↪ Fin q₂` commutes with `embedKet e bg` on **arbitrary** quantum states `ψ`! -/
theorem Circuit.eval_mapWires_embedKet {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    (bg : Fin q₂ → Bool) (C : Circuit q₁) (ψ : Qubits q₁) :
    Circuit.eval (C.mapWires e) (embedKet e bg ψ) = embedKet e bg (Circuit.eval C ψ) := by
  classical
  have hgate : ∀ (g : PlacedGate q₁) (φ : Qubits q₁),
      (g.mapWires e).eval (embedKet e bg φ) = embedKet e bg (g.eval φ) := by
    intro g φ
    ext z
    simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, embedKet,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hmat_map (y : Fin q₂ → Bool) :
        ((g.mapWires e).matrix : Matrix _ _ ℂ) z y =
          if ∀ w : Fin q₂, (¬∃ i : Fin g.arity, (g.wires.trans e) i = w) → z w = y w then
            (g.gate : Matrix _ _ ℂ) (z ∘ (g.wires.trans e)) (y ∘ (g.wires.trans e)) else 0 := by
      rw [PlacedGate.matrix_apply]; rfl
    simp_rw [hmat_map, PlacedGate.matrix_apply]
    let S : Finset (Fin q₂ → Bool) :=
      Finset.univ.filter fun y => ∀ w : Fin q₂, (¬∃ i : Fin q₁, e i = w) → y w = bg w
    have hsum_sub :
        (∑ y : Fin q₂ → Bool,
          (if ∀ w : Fin q₂, (¬∃ i : Fin g.arity, (g.wires.trans e) i = w) → z w = y w then
            (g.gate : Matrix _ _ ℂ) (z ∘ (g.wires.trans e)) (y ∘ (g.wires.trans e)) else 0) *
          (if ∀ w : Fin q₂, (¬∃ i : Fin q₁, e i = w) → y w = bg w then φ.ofLp (y ∘ e) else 0)) =
        ∑ y ∈ S,
          (if ∀ w : Fin q₂, (¬∃ i : Fin g.arity, (g.wires.trans e) i = w) → z w = y w then
            (g.gate : Matrix _ _ ℂ) (z ∘ (g.wires.trans e)) (y ∘ (g.wires.trans e)) else 0) *
          φ.ofLp (y ∘ e) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [ite_eq_left (Finset.mem_filter.mp hy).2]
      · intro y _ hy
        have hnbg : ¬(∀ w : Fin q₂, (¬∃ i : Fin q₁, e i = w) → y w = bg w) := by
          simpa [S] using hy
        rw [ite_eq_right hnbg, mul_zero]
    rw [hsum_sub]
    by_cases hbg : ∀ w : Fin q₂, (¬∃ i : Fin q₁, e i = w) → z w = bg w
    · rw [ite_eq_left hbg]
      refine Finset.sum_nbij' (fun y => y ∘ e) (embedState e bg) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x _
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun w hw => embedState_apply_not_mem e bg x w hw⟩
      · intro y hy
        have hybg := (Finset.mem_filter.mp hy).2
        funext w
        by_cases hm : ∃ i : Fin q₁, e i = w
        · rcases hm with ⟨i, rfl⟩; simp
        · rw [embedState_apply_not_mem e bg _ w hm, hybg w hm]
      · intro x _; exact embedState_comp_emb e bg x
      · intro y hy
        have hybg := (Finset.mem_filter.mp hy).2
        congr 1
        refine if_congr ⟨fun h j hj => ?_, fun h w hw => ?_⟩ rfl rfl
        · exact h (e j) (by rintro ⟨i, hi⟩; exact hj ⟨i, e.injective hi⟩)
        · by_cases hm : ∃ j : Fin q₁, e j = w
          · rcases hm with ⟨j, rfl⟩
            exact h j (by rintro ⟨i, hi⟩; exact hw ⟨i, congrArg e hi⟩)
          · rw [hbg w hm, hybg w hm]
    · rw [ite_eq_right hbg]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hybg := (Finset.mem_filter.mp hy).2
      have hne : ¬(∀ w : Fin q₂, (¬∃ i : Fin g.arity, (g.wires.trans e) i = w) → z w = y w) := by
        intro hall; apply hbg; intro w hw
        have hnotg : ¬∃ i : Fin g.arity, (g.wires.trans e) i = w := by
          rintro ⟨i, hi⟩; exact hw ⟨g.wires i, hi⟩
        rw [hall w hnotg, hybg w hw]
      rw [ite_eq_right hne, zero_mul]
  induction C generalizing ψ with
  | nil => simp [Circuit.mapWires]
  | cons g C ih =>
    simp only [Circuit.mapWires, List.map_cons, Circuit.eval_cons]
    rw [hgate g ψ]
    exact ih (g.eval ψ)

theorem SpacetimeCircuit.eval_mapWires_embedKet {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    (bg : Fin q₂ → Bool) (C : SpacetimeCircuit q₁) (ψ : Qubits q₁) :
    (C.mapWires e).eval (embedKet e bg ψ) = embedKet e bg (C.eval ψ) := by
  rw [SpacetimeCircuit.eval_eq, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_mapWires]
  exact Circuit.eval_mapWires_embedKet e bg C.toCircuit ψ

theorem SpacetimeCircuit.eval_mapWires_ket {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    (C : SpacetimeCircuit q₁) (x : Fin q₂ → Bool) (y : Fin q₁ → Bool)
    (h : C.eval (ket (x ∘ e)) = ket y) :
    (C.mapWires e).eval (ket x) = ket (embedState e x y) := by
  have h1 : ket x = embedKet e x (ket (x ∘ e)) := by
    rw [embedKet_ket, embedState_self]
  rw [h1, SpacetimeCircuit.eval_mapWires_embedKet, h, embedKet_ket]

theorem SpacetimeCircuit.isOver_mapWires {q₁ q₂ : ℕ} {B : Set (Σ k, Gate k)}
    (e : Fin q₁ ↪ Fin q₂) {C : SpacetimeCircuit q₁} (hC : C.IsOver B) :
    (C.mapWires e).IsOver B := by
  intro g hg
  rw [SpacetimeCircuit.toCircuit_mapWires] at hg
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  exact hC g₀ hg₀

theorem SpacetimeCircuit.spacetimeAlloc_le_depth_mul_qubits {q : ℕ} (C : SpacetimeCircuit q) :
    C.spacetimeAlloc ≤ C.depth * q := by
  rw [SpacetimeCircuit.spacetimeAlloc_eq_sum_layers]
  calc ∑ t : Fin C.depth, C.layerActiveCount t
      ≤ ∑ _t : Fin C.depth, q := Finset.sum_le_sum fun t _ => by
        rw [SpacetimeCircuit.layerActiveCount_eq]
        calc ∑ i : Fin q, (if C.active t i = true then 1 else 0)
            ≤ ∑ _i : Fin q, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = q := by simp
    _ = C.depth * q := by simp

/-- Lift a sequential `Circuit q` (with positive gate arities) to a `SpacetimeCircuit q` with one
gate per layer. -/
def SpacetimeCircuit.ofCircuit {q : ℕ} (C : Circuit q)
    (hpos : ∀ g ∈ C, 0 < g.arity) : SpacetimeCircuit q where
  layers := C.map fun g => [g]
  wellFormed := by
    intro L hL
    rcases List.mem_map.mp hL with ⟨g, hg, rfl⟩
    refine ⟨fun g' hg' => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hg']; exact hpos g hg
  active := fun _ _ => true
  gate_active := fun _ _ _ _ => rfl

theorem SpacetimeCircuit.depth_ofCircuit {q : ℕ} (C : Circuit q) (hpos) :
    (SpacetimeCircuit.ofCircuit C hpos).depth = C.length := by
  simp [SpacetimeCircuit.ofCircuit, SpacetimeCircuit.depth_eq]

theorem SpacetimeCircuit.toCircuit_ofCircuit {q : ℕ} (C : Circuit q) (hpos) :
    (SpacetimeCircuit.ofCircuit C hpos).toCircuit = C := by
  change (C.map fun g => [g]).flatten = C
  clear hpos
  induction C with
  | nil => rfl
  | cons g C ih => simp [ih]

theorem SpacetimeCircuit.isOver_ofCircuit {q : ℕ} {B : Set (Σ k, Gate k)}
    (C : Circuit q) (hpos) (hC : C.IsOver B) :
    (SpacetimeCircuit.ofCircuit C hpos).IsOver B := by
  intro g hg; rw [SpacetimeCircuit.toCircuit_ofCircuit] at hg; exact hC g hg

/-- Wrap a single well-formed layer `L` into a 1-layer `SpacetimeCircuit q` whose active mask
marks all qubits touched by `L`. -/
def SpacetimeCircuit.ofSingleLayer {q : ℕ} (L : Layer q) (hwf : Layer.WellFormed L) :
    SpacetimeCircuit q where
  layers := [L]
  wellFormed := fun L' hL' => by rw [List.mem_singleton.mp hL']; exact hwf
  active := fun _ w => decide (w ∈ Layer.touchedQubits L)
  gate_active := fun t g hg i => by
    have ht0 : t.val = 0 := by have := t.isLt; simp only [List.length_singleton] at this; omega
    have hg' : g ∈ L := by simpa [ht0] using hg
    rw [decide_eq_true_eq]
    exact Layer.mem_touchedQubits.mpr ⟨g, hg', i, rfl⟩

theorem SpacetimeCircuit.depth_ofSingleLayer {q : ℕ} (L : Layer q) (hwf : Layer.WellFormed L) :
    (SpacetimeCircuit.ofSingleLayer L hwf).depth = 1 := by
  simp [SpacetimeCircuit.ofSingleLayer, SpacetimeCircuit.depth_eq]

theorem SpacetimeCircuit.toCircuit_ofSingleLayer {q : ℕ} (L : Layer q) (hwf : Layer.WellFormed L) :
    (SpacetimeCircuit.ofSingleLayer L hwf).toCircuit = L := by
  simp [SpacetimeCircuit.ofSingleLayer, SpacetimeCircuit.toCircuit_eq]

theorem SpacetimeCircuit.isOver_ofSingleLayer {q : ℕ} {B : Set (Σ k, Gate k)}
    (L : Layer q) (hwf : Layer.WellFormed L) (hL : L.IsOver B) :
    (SpacetimeCircuit.ofSingleLayer L hwf).IsOver B := by
  intro g hg; rw [SpacetimeCircuit.toCircuit_ofSingleLayer] at hg; exact hL g hg

/-- If two circuits are inverses on every computational basis ket, they are inverses on every
quantum state `ψ : Qubits q`. -/
theorem Circuit.eval_inv_of_ket {q : ℕ} (C₁ C₂ : Circuit q)
    (h : ∀ x : Fin q → Bool, Circuit.eval C₂ (Circuit.eval C₁ (ket x)) = ket x)
    (ψ : Qubits q) :
    Circuit.eval C₂ (Circuit.eval C₁ ψ) = ψ := by
  have hde : ψ = ∑ x : Fin q → Bool, ψ.ofLp x • ket x := by
    ext z; simp [Finset.sum_apply, ket_apply]
  conv_lhs => rw [hde]
  rw [map_sum, map_sum]
  conv_rhs => rw [hde]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul, h x]

theorem SpacetimeCircuit.eval_inv_of_ket {q : ℕ} (C₁ C₂ : SpacetimeCircuit q)
    (h : ∀ x : Fin q → Bool, C₂.eval (C₁.eval (ket x)) = ket x) (ψ : Qubits q) :
    C₂.eval (C₁.eval ψ) = ψ :=
  Circuit.eval_inv_of_ket C₁.toCircuit C₂.toCircuit h ψ

/-! ### Exact `{H, S, T, CNOT}` Inverses of `copyLayer`, `copyCircuit`, and `parallelFredkin` -/

theorem eval_copyLayer_selfInv (t : ℕ) (j : Fin t) (x : Fin (2 ^ t) → Bool) :
    Circuit.eval (copyLayer t j) (Circuit.eval (copyLayer t j) (ket x)) = ket x := by
  rw [eval_copyLayer_ket, eval_copyLayer_ket]
  congr 1; funext k
  by_cases h1 : 2 ^ j.val ≤ k.val ∧ k.val < 2 ^ (j.val + 1)
  · have hnot : ¬(2 ^ j.val ≤ k.val - 2 ^ j.val ∧ k.val - 2 ^ j.val < 2 ^ (j.val + 1)) := by
      have hp : 2 ^ (j.val + 1) = 2 ^ j.val * 2 := pow_succ 2 j.val; omega
    rw [dite_eq_left h1, dite_eq_left h1, dite_eq_right hnot]
    simp
  · rw [dite_eq_right h1, dite_eq_right h1]

/-- Exact `{H, S, T, CNOT}` inverse of `copyCircuit t`: reverses the `t` CNOT copy layers
(depth `t`, spacetime allocation `≤ t * 2^t`, exact inverse on every quantum state!). -/
noncomputable def copyCircuitInv (t : ℕ) : SpacetimeCircuit (2 ^ t) where
  layers := List.ofFn fun j : Fin t => copyLayer t ⟨t - 1 - j.val, by omega⟩
  wellFormed := by
    intro L hL; rcases List.mem_ofFn.mp hL with ⟨j, rfl⟩
    exact copyLayer_wellFormed t _
  active := fun j k => decide (k.val < 2 ^ (t - j.val))
  gate_active := fun j g hg a => by
    have hj_lt : j.val < t := by simpa using j.isLt
    have hg' : g ∈ copyLayer t ⟨t - 1 - j.val, by omega⟩ := by simpa using hg
    simp only [copyLayer_eq, List.mem_map] at hg'
    rcases hg' with ⟨k, _, rfl⟩
    simp only [decide_eq_true_eq]
    rw [place2_wires_eq]
    have hpow : 2 ^ (t - 1 - j.val + 1) = 2 ^ (t - j.val) := by congr 1; omega
    have hpow2 : 2 ^ (t - 1 - j.val + 1) = 2 ^ (t - 1 - j.val) * 2 := pow_succ 2 _
    split_ifs <;> (dsimp only; have := k.isLt; omega)

theorem depth_copyCircuitInv (t : ℕ) : (copyCircuitInv t).depth = t := by
  simp [copyCircuitInv, SpacetimeCircuit.depth_eq]

theorem isOver_copyCircuitInv_HSTCNOT (t : ℕ) : (copyCircuitInv t).IsOver gateSetHSTCNOT := by
  intro g hg
  rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
  rcases List.mem_ofFn.mp hL with ⟨j, rfl⟩
  exact copyLayer_isOver_HSTCNOT t _ g hgL

theorem eval_copyCircuitInv_copyCircuit (t : ℕ) (ψ : Qubits (2 ^ t)) :
    (copyCircuitInv t).eval ((copyCircuit t).eval ψ) = ψ := by
  have haux : ∀ (k : ℕ) (hk : k ≤ t) (x : Fin (2 ^ t) → Bool),
      Circuit.eval ((List.ofFn fun j : Fin k => copyLayer t ⟨k - 1 - j.val, by omega⟩).flatten)
        (Circuit.eval ((List.ofFn fun j : Fin k => copyLayer t ⟨j.val, by omega⟩).flatten)
          (ket x)) = ket x := by
    intro k hk; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have hfwd : (List.ofFn fun j : Fin (k + 1) => copyLayer t ⟨j.val, by omega⟩).flatten =
          (List.ofFn fun j : Fin k => copyLayer t ⟨j.val, by omega⟩).flatten ++
          copyLayer t ⟨k, hk⟩ := by
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        rfl
      have hrev : (List.ofFn fun j : Fin (k + 1) =>
          copyLayer t ⟨k + 1 - 1 - j.val, by omega⟩).flatten =
          copyLayer t ⟨k, hk⟩ ++
          (List.ofFn fun j : Fin k => copyLayer t ⟨k - 1 - j.val, by omega⟩).flatten := by
        rw [List.ofFn_succ, List.flatten_cons]
        congr 3; funext j; congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hfwd, hrev, Circuit.eval_append, Circuit.eval_append]
      have hmid_lin : ∀ φ : Qubits (2 ^ t),
          Circuit.eval (copyLayer t ⟨k, hk⟩) (Circuit.eval (copyLayer t ⟨k, hk⟩) φ) = φ :=
        Circuit.eval_inv_of_ket _ _ (eval_copyLayer_selfInv t ⟨k, hk⟩)
      rw [hmid_lin, ih (by omega) x]
  refine SpacetimeCircuit.eval_inv_of_ket (copyCircuit t) (copyCircuitInv t) (fun x => ?_) ψ
  exact haux t le_rfl x

theorem eval_copyCircuit_copyCircuitInv (t : ℕ) (ψ : Qubits (2 ^ t)) :
    (copyCircuit t).eval ((copyCircuitInv t).eval ψ) = ψ :=
  (copyCircuitInv t).eval.injective (eval_copyCircuitInv_copyCircuit t _)

theorem parallelFredkin_selfInv {q k : ℕ} (ctrl left right : Fin k → Fin q)
    (hcl : ∀ i, ctrl i ≠ left i) (hcr : ∀ i, ctrl i ≠ right i) (hlr : ∀ i, left i ≠ right i)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint ({ctrl i, left i, right i} : Finset (Fin q))
      ({ctrl j, left j, right j} : Finset (Fin q)))
    (ψ : Qubits q) :
    (parallelFredkin ctrl left right hcl hcr hlr hdisj).eval
      ((parallelFredkin ctrl left right hcl hcr hlr hdisj).eval ψ) = ψ := by
  refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ψ
  rw [eval_parallelFredkin_ket, eval_parallelFredkin_ket]
  congr 1; funext w
  have hmem_tri (u : Fin q) (j : Fin k) (h : u = left j ∨ u = right j) :
      u ∈ ({ctrl j, left j, right j} : Finset (Fin q)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h with hL | hR
    · exact Or.inr (Or.inl hL)
    · exact Or.inr (Or.inr hR)
  have hctrl_fixed : ∀ i : Fin k,
      parallelFredkinPerm ctrl left right x (ctrl i) = x (ctrl i) := by
    intro i
    rw [parallelFredkinPerm_apply]
    have hnot : ¬∃ j : Fin k, x (ctrl j) = true ∧ (ctrl i = left j ∨ ctrl i = right j) := by
      rintro ⟨j, _, hL | hR⟩
      · by_cases hij : i = j
        · subst hij; exact hcl i hL
        · exact Finset.disjoint_left.mp (hdisj i j hij)
            (by simp : ctrl i ∈ ({ctrl i, left i, right i} : Finset (Fin q)))
            (hmem_tri (ctrl i) j (Or.inl hL))
      · by_cases hij : i = j
        · subst hij; exact hcr i hR
        · exact Finset.disjoint_left.mp (hdisj i j hij)
            (by simp : ctrl i ∈ ({ctrl i, left i, right i} : Finset (Fin q)))
            (hmem_tri (ctrl i) j (Or.inr hR))
    exact dite_eq_right hnot
  conv_lhs => rw [parallelFredkinPerm_apply]
  have hiff : (∃ i : Fin k, parallelFredkinPerm ctrl left right x (ctrl i) = true ∧
      (w = left i ∨ w = right i)) ↔
      (∃ i : Fin k, x (ctrl i) = true ∧ (w = left i ∨ w = right i)) := by
    simp_rw [hctrl_fixed]
  by_cases hw : ∃ i : Fin k, x (ctrl i) = true ∧ (w = left i ∨ w = right i)
  · have hw' := hiff.mpr hw
    rw [dite_eq_left hw']
    have hch : hw'.choose = hw.choose := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hw'.choose hw.choose hne)
        (hmem_tri w hw'.choose hw'.choose_spec.2)
        (hmem_tri w hw.choose hw.choose_spec.2)
    rw [hch]
    set i := hw.choose
    have hi_ctrl : x (ctrl i) = true := hw.choose_spec.1
    rcases hw.choose_spec.2 with hL | hR
    · rw [ite_eq_left hL, parallelFredkinPerm_apply]
      have hR_ex : ∃ j : Fin k, x (ctrl j) = true ∧ (right i = left j ∨ right i = right j) :=
        ⟨i, hi_ctrl, Or.inr rfl⟩
      rw [dite_eq_left hR_ex]
      have hchR : hR_ex.choose = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hR_ex.choose i hne)
          (hmem_tri (right i) hR_ex.choose hR_ex.choose_spec.2)
          (hmem_tri (right i) i (Or.inr rfl))
      rw [hchR, ite_eq_right (hlr i).symm, hL]
    · rw [ite_eq_right (by rw [hR]; exact (hlr i).symm), parallelFredkinPerm_apply]
      have hL_ex : ∃ j : Fin k, x (ctrl j) = true ∧ (left i = left j ∨ left i = right j) :=
        ⟨i, hi_ctrl, Or.inl rfl⟩
      rw [dite_eq_left hL_ex]
      have hchL : hL_ex.choose = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hL_ex.choose i hne)
          (hmem_tri (left i) hL_ex.choose hL_ex.choose_spec.2)
          (hmem_tri (left i) i (Or.inl rfl))
      rw [hchL, ite_eq_left rfl, hR]
  · rw [dite_eq_right (mt hiff.mp hw), parallelFredkinPerm_apply, dite_eq_right hw]

/-! ### Parallel Composition of Disjoint `SpacetimeCircuit`s (`parallelSpacetime`) -/

/-- Helper extracting layer `r` of `C`, or the empty layer `[]` when `r ≥ C.layers.length`. -/
@[expose] def layerAt {q : ℕ} (C : SpacetimeCircuit q) (r : ℕ) : Layer q :=
  if h : r < C.layers.length then C.layers[r] else []

/-- Lockstep parallel composition of `k` `SpacetimeCircuit`s acting on pairwise disjoint wire
sets `S : Fin k → Finset (Fin q)` into a single `SpacetimeCircuit q` of depth `d`. -/
def parallelSpacetime {q k : ℕ} (d : ℕ) (SCs : Fin k → SpacetimeCircuit q)
    (S : Fin k → Finset (Fin q))
    (hwire : ∀ i, ∀ g ∈ (SCs i).toCircuit, ∀ a : Fin g.arity, g.wires a ∈ S i)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j)) :
    SpacetimeCircuit q where
  layers := List.ofFn fun r : Fin d =>
    (List.finRange k).flatMap fun i => layerAt (SCs i) r.val
  wellFormed := by
    intro L hL
    rcases List.mem_ofFn.mp hL with ⟨r, rfl⟩
    have hlayer_mem : ∀ (i : Fin k) (g : PlacedGate q),
        g ∈ layerAt (SCs i) r.val → g ∈ (SCs i).toCircuit := by
      intro i g hg
      unfold layerAt at hg
      split_ifs at hg with hr
      · exact List.mem_flatten.mpr ⟨(SCs i).layers[r.val], List.getElem_mem hr, hg⟩
      · cases hg
    have hlayer_wf : ∀ i : Fin k, Layer.WellFormed (layerAt (SCs i) r.val) := by
      intro i; unfold layerAt
      split_ifs with hr
      · exact (SCs i).wellFormed _ (List.getElem_mem hr)
      · exact ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
    refine ⟨?_, ?_⟩
    · intro g hg
      rcases List.mem_flatMap.mp hg with ⟨i, _, hi⟩
      exact (hlayer_wf i).1 g hi
    · have hpw : ∀ (is : List (Fin k)), is.Nodup →
          (is.flatMap fun i => layerAt (SCs i) r.val).Pairwise
            (fun g₁ g₂ => ∀ (a : Fin g₁.arity) (b : Fin g₂.arity), g₁.wires a ≠ g₂.wires b) := by
        intro is hnd
        induction is with
        | nil => simp
        | cons i is ih =>
          rcases List.nodup_cons.mp hnd with ⟨hi_not, hnd'⟩
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨(hlayer_wf i).2, ih hnd', fun g₁ hg₁ g₂ hg₂ a b hEq => ?_⟩
          rcases List.mem_flatMap.mp hg₂ with ⟨j, hj, hjg⟩
          have hne : i ≠ j := fun h => hi_not (h ▸ hj)
          have ha : g₁.wires a ∈ S i := hwire i g₁ (hlayer_mem i g₁ hg₁) a
          have hb : g₂.wires b ∈ S j := hwire j g₂ (hlayer_mem j g₂ hjg) b
          exact Finset.disjoint_left.mp (hdisj i j hne) ha (hEq ▸ hb)
      exact hpw (List.finRange k) (List.nodup_finRange k)
  active := fun _ w => decide (∃ i : Fin k, w ∈ S i)
  gate_active := fun t g hg a => by
    have hg' : g ∈ (List.finRange k).flatMap fun i => layerAt (SCs i) t.val := by
      simpa using hg
    rcases List.mem_flatMap.mp hg' with ⟨i, _, hi⟩
    simp only [decide_eq_true_eq]
    unfold layerAt at hi
    split_ifs at hi with hr
    · exact ⟨i, hwire i g (List.mem_flatten.mpr ⟨_, List.getElem_mem hr, hi⟩) a⟩
    · cases hi

theorem depth_parallelSpacetime {q k : ℕ} (d : ℕ) (SCs : Fin k → SpacetimeCircuit q)
    (S : Fin k → Finset (Fin q)) (hwire hdisj) :
    (parallelSpacetime d SCs S hwire hdisj).depth = d := by
  simp [parallelSpacetime, SpacetimeCircuit.depth_eq]

theorem isOver_parallelSpacetime {q k : ℕ} {B : Set (Σ m, Gate m)} (d : ℕ)
    (SCs : Fin k → SpacetimeCircuit q) (S : Fin k → Finset (Fin q)) (hwire hdisj)
    (hover : ∀ i, (SCs i).IsOver B) :
    (parallelSpacetime d SCs S hwire hdisj).IsOver B := by
  intro g hg
  rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
  rcases List.mem_ofFn.mp hL with ⟨r, rfl⟩
  rcases List.mem_flatMap.mp hgL with ⟨i, _, hi⟩
  unfold layerAt at hi
  split_ifs at hi with hr
  · exact hover i g (List.mem_flatten.mpr ⟨_, List.getElem_mem hr, hi⟩)
  · cases hi

theorem spacetimeAlloc_parallelSpacetime_le {q k : ℕ} (d : ℕ) (SCs : Fin k → SpacetimeCircuit q)
    (S : Fin k → Finset (Fin q)) (hwire hdisj) :
    (parallelSpacetime d SCs S hwire hdisj).spacetimeAlloc ≤ d * ∑ i : Fin k, (S i).card := by
  rw [SpacetimeCircuit.spacetimeAlloc_eq_sum_layers]
  calc ∑ t : Fin (parallelSpacetime d SCs S hwire hdisj).depth,
          (parallelSpacetime d SCs S hwire hdisj).layerActiveCount t
      ≤ ∑ _t : Fin (parallelSpacetime d SCs S hwire hdisj).depth, ∑ i : Fin k, (S i).card := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [SpacetimeCircuit.layerActiveCount_eq]
        change (∑ w : Fin q, if decide (∃ i : Fin k, w ∈ S i) = true then 1 else 0) ≤ _
        rw [Finset.sum_boole, Nat.cast_id]
        have hsub : (Finset.univ.filter fun w : Fin q =>
            decide (∃ i : Fin k, w ∈ S i) = true) ⊆ Finset.univ.biUnion S := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hw
          rcases hw with ⟨i, hi⟩
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = d * ∑ i : Fin k, (S i).card := by
        simp [depth_parallelSpacetime]

theorem matrix_parallelSpacetime {q k : ℕ} (d : ℕ) (SCs : Fin k → SpacetimeCircuit q)
    (S : Fin k → Finset (Fin q)) (hwire hdisj)
    (hdep : ∀ i, (SCs i).depth ≤ d) :
    (parallelSpacetime d SCs S hwire hdisj).matrix =
      Circuit.matrix ((List.finRange k).flatMap fun i => (SCs i).toCircuit) := by
  have hcomm_circ : ∀ (C₁ C₂ : Circuit q),
      (∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ (a : Fin g₁.arity) (b : Fin g₂.arity), g₁.wires a ≠ g₂.wires b) →
      Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
    intro C₁ C₂ hd
    induction C₁ with
    | nil => simp
    | cons g₁ C₁ ih₁ =>
      simp only [Circuit.matrix_cons]
      have hg₁ : g₁.matrix * Circuit.matrix C₂ = Circuit.matrix C₂ * g₁.matrix := by
        have h2 : ∀ (M : Circuit q),
            (∀ g₂ ∈ M, ∀ (a : Fin g₁.arity) (b : Fin g₂.arity), g₁.wires a ≠ g₂.wires b) →
            g₁.matrix * Circuit.matrix M = Circuit.matrix M * g₁.matrix := by
          intro M hM; induction M with
          | nil => simp
          | cons g₂ M ihM =>
            simp only [Circuit.matrix_cons]
            rw [← mul_assoc, ihM (fun x hx => hM x (List.mem_cons_of_mem _ hx)), mul_assoc,
              PlacedGate.matrix_comm_of_disjoint g₁ g₂ (hM g₂ (List.mem_cons_self ..)), ← mul_assoc]
        exact h2 C₂ fun g₂ hg₂ => hd g₁ (List.mem_cons_self ..) g₂ hg₂
      rw [mul_assoc, hg₁, ← mul_assoc,
        ih₁ (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b hb), mul_assoc]
  have haux : ∀ (r : ℕ), r ≤ d →
      Circuit.matrix ((List.ofFn fun t : Fin r =>
        (List.finRange k).flatMap fun i => layerAt (SCs i) t.val).flatten) =
      Circuit.matrix ((List.finRange k).flatMap fun i => (SCs i).prefixCircuit r) := by
    intro r hr
    induction r with
    | zero =>
      simp only [List.ofFn_zero, List.flatten_nil, SpacetimeCircuit.prefixCircuit_eq,
        List.take_zero]
      have hnil : ((List.finRange k).flatMap fun _ : Fin k => ([] : Circuit q)) = [] := by
        induction List.finRange k with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      rw [hnil]
    | succ r ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, Circuit.matrix_append]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hmerge : ∀ (is : List (Fin k)), is.Nodup →
          Circuit.matrix (is.flatMap fun i => layerAt (SCs i) r) *
          Circuit.matrix (is.flatMap fun i => (SCs i).prefixCircuit r) =
          Circuit.matrix (is.flatMap fun i => (SCs i).prefixCircuit (r + 1)) := by
        intro is hnd
        induction is with
        | nil => simp
        | cons i is ih_is =>
          rcases List.nodup_cons.mp hnd with ⟨hi_not, hnd'⟩
          simp only [List.flatMap_cons, Circuit.matrix_append]
          have hpre_succ : (SCs i).prefixCircuit (r + 1) =
              (SCs i).prefixCircuit r ++ layerAt (SCs i) r := by
            rw [SpacetimeCircuit.prefixCircuit_eq, SpacetimeCircuit.prefixCircuit_eq]
            dsimp only [layerAt]
            split_ifs with hlt
            · rw [List.take_succ_eq_append_getElem hlt,
                List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
            · have hge : (SCs i).layers.length ≤ r := Nat.le_of_not_lt hlt
              rw [List.append_nil, List.take_of_length_le hge, List.take_of_length_le (by omega)]
          have hd_i_is : ∀ (C₁ C₂ : Circuit q),
              (∀ g ∈ C₁, ∀ a : Fin g.arity, g.wires a ∈ S i) →
              (∀ g ∈ C₂, ∃ j ∈ is, ∀ b : Fin g.arity, g.wires b ∈ S j) →
              Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
            intro C₁ C₂ h1 h2
            refine hcomm_circ C₁ C₂ fun g₁ hg₁ g₂ hg₂ a b hEq => ?_
            rcases h2 g₂ hg₂ with ⟨j, hj, h2j⟩
            have hne : i ≠ j := fun h => hi_not (h ▸ hj)
            exact Finset.disjoint_left.mp (hdisj i j hne) (h1 g₁ hg₁ a) (hEq ▸ h2j b)
          have hmem_at : ∀ j g, g ∈ layerAt (SCs j) r → g ∈ (SCs j).toCircuit := by
            intro j g hg; unfold layerAt at hg; split_ifs at hg with hlt
            · exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, hg⟩
            · cases hg
          have hmem_pre : ∀ j g, g ∈ (SCs j).prefixCircuit r → g ∈ (SCs j).toCircuit := by
            intro j g hg
            rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
            exact List.mem_flatten.mpr ⟨L, List.mem_of_mem_take hL, hgL⟩
          have hcomm2 : Circuit.matrix (layerAt (SCs i) r) *
              Circuit.matrix (is.flatMap fun j => (SCs j).prefixCircuit r) =
              Circuit.matrix (is.flatMap fun j => (SCs j).prefixCircuit r) *
              Circuit.matrix (layerAt (SCs i) r) :=
            hd_i_is _ _ (fun g hg a => hwire i g (hmem_at i g hg) a)
              (fun g hg => by
                rcases List.mem_flatMap.mp hg with ⟨j, hj, hjg⟩
                exact ⟨j, hj, fun b => hwire j g (hmem_pre j g hjg) b⟩)
          rw [hpre_succ, Circuit.matrix_append]
          calc Circuit.matrix (is.flatMap fun j => layerAt (SCs j) r) *
                Circuit.matrix (layerAt (SCs i) r) *
                (Circuit.matrix (is.flatMap fun j => (SCs j).prefixCircuit r) *
                 Circuit.matrix ((SCs i).prefixCircuit r))
              = Circuit.matrix (is.flatMap fun j => layerAt (SCs j) r) *
                (Circuit.matrix (layerAt (SCs i) r) *
                 Circuit.matrix (is.flatMap fun j => (SCs j).prefixCircuit r)) *
                 Circuit.matrix ((SCs i).prefixCircuit r) := by simp [mul_assoc]
            _ = Circuit.matrix (is.flatMap fun j => layerAt (SCs j) r) *
                (Circuit.matrix (is.flatMap fun j => (SCs j).prefixCircuit r) *
                 Circuit.matrix (layerAt (SCs i) r)) *
                 Circuit.matrix ((SCs i).prefixCircuit r) := by rw [hcomm2]
            _ = (Circuit.matrix (is.flatMap fun j => layerAt (SCs j) r) *
                 Circuit.matrix (is.flatMap fun j => (SCs j).prefixCircuit r)) *
                (Circuit.matrix (layerAt (SCs i) r) *
                 Circuit.matrix ((SCs i).prefixCircuit r)) := by simp [mul_assoc]
            _ = Circuit.matrix (is.flatMap fun j => (SCs j).prefixCircuit (r + 1)) *
                (Circuit.matrix (layerAt (SCs i) r) *
                 Circuit.matrix ((SCs i).prefixCircuit r)) := by rw [ih_is hnd']
      exact hmerge (List.finRange k) (List.nodup_finRange k)
  have hD := haux d le_rfl
  have htake : ((List.finRange k).flatMap fun i => (SCs i).prefixCircuit d) =
      (List.finRange k).flatMap fun i => (SCs i).toCircuit := by
    refine List.flatMap_congr fun i _ => ?_
    rw [SpacetimeCircuit.prefixCircuit_eq, SpacetimeCircuit.toCircuit_eq]
    rw [List.take_of_length_le (hdep i)]
  rw [htake] at hD
  exact hD

/-- If two `parallelSpacetime` blocks on the same disjoint wire sets have pairwise-inverse
components (`SC2 i` inverts `SC1 i`), then the blocks are inverses on all quantum states! -/
theorem eval_parallelSpacetime_inv {q k : ℕ} (d₁ d₂ : ℕ)
    (SC1 SC2 : Fin k → SpacetimeCircuit q) (S : Fin k → Finset (Fin q))
    (hwire1 hwire2 hdisj) (hdep1 : ∀ i, (SC1 i).depth ≤ d₁) (hdep2 : ∀ i, (SC2 i).depth ≤ d₂)
    (hinv : ∀ i (ψ : Qubits q), (SC2 i).eval ((SC1 i).eval ψ) = ψ) (ψ : Qubits q) :
    (parallelSpacetime d₂ SC2 S hwire2 hdisj).eval
      ((parallelSpacetime d₁ SC1 S hwire1 hdisj).eval ψ) = ψ := by
  have hcomm_circ : ∀ (C₁ C₂ : Circuit q),
      (∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ (a : Fin g₁.arity) (b : Fin g₂.arity), g₁.wires a ≠ g₂.wires b) →
      Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
    intro C₁ C₂ hd
    induction C₁ with
    | nil => simp
    | cons g₁ C₁ ih₁ =>
      simp only [Circuit.matrix_cons]
      have hg₁ : g₁.matrix * Circuit.matrix C₂ = Circuit.matrix C₂ * g₁.matrix := by
        have h2 : ∀ (M : Circuit q),
            (∀ g₂ ∈ M, ∀ (a : Fin g₁.arity) (b : Fin g₂.arity), g₁.wires a ≠ g₂.wires b) →
            g₁.matrix * Circuit.matrix M = Circuit.matrix M * g₁.matrix := by
          intro M hM; induction M with
          | nil => simp
          | cons g₂ M ihM =>
            simp only [Circuit.matrix_cons]
            rw [← mul_assoc, ihM (fun x hx => hM x (List.mem_cons_of_mem _ hx)), mul_assoc,
              PlacedGate.matrix_comm_of_disjoint g₁ g₂ (hM g₂ (List.mem_cons_self ..)), ← mul_assoc]
        exact h2 C₂ fun g₂ hg₂ => hd g₁ (List.mem_cons_self ..) g₂ hg₂
      rw [mul_assoc, hg₁, ← mul_assoc,
        ih₁ (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b hb), mul_assoc]
  have hmat1 := matrix_parallelSpacetime d₁ SC1 S hwire1 hdisj hdep1
  have hmat2 := matrix_parallelSpacetime d₂ SC2 S hwire2 hdisj hdep2
  have hcancel : ∀ (is : List (Fin k)), is.Nodup → ∀ φ : Qubits q,
      Circuit.eval (is.flatMap fun i => (SC2 i).toCircuit)
        (Circuit.eval (is.flatMap fun i => (SC1 i).toCircuit) φ) = φ := by
    intro is hnd; induction is with
    | nil => intro φ; simp
    | cons i is ih =>
      intro φ
      rcases List.nodup_cons.mp hnd with ⟨hi_not, hnd'⟩
      simp only [List.flatMap_cons, Circuit.eval_append]
      have hcomm : Circuit.matrix (SC2 i).toCircuit *
          Circuit.matrix (is.flatMap fun j => (SC1 j).toCircuit) =
          Circuit.matrix (is.flatMap fun j => (SC1 j).toCircuit) *
          Circuit.matrix (SC2 i).toCircuit := by
        refine hcomm_circ _ _ fun g₁ hg₁ g₂ hg₂ a b hEq => ?_
        rcases List.mem_flatMap.mp hg₂ with ⟨j, hj, hjg⟩
        have hne : i ≠ j := fun h => hi_not (h ▸ hj)
        exact Finset.disjoint_left.mp (hdisj i j hne) (hwire2 i g₁ hg₁ a)
          (hEq ▸ hwire1 j g₂ hjg b)
      have hcomm_ev : ∀ φ', Circuit.eval (SC2 i).toCircuit
          (Circuit.eval (is.flatMap fun j => (SC1 j).toCircuit) φ') =
          Circuit.eval (is.flatMap fun j => (SC1 j).toCircuit)
            (Circuit.eval (SC2 i).toCircuit φ') := by
        intro φ'
        rw [← Circuit.eval_append, ← Circuit.eval_append]
        change (unitaryEquiv (Circuit.matrix ((is.flatMap fun j => (SC1 j).toCircuit) ++
          (SC2 i).toCircuit))) φ' =
          (unitaryEquiv (Circuit.matrix ((SC2 i).toCircuit ++
            (is.flatMap fun j => (SC1 j).toCircuit)))) φ'
        rw [Circuit.matrix_append, Circuit.matrix_append, hcomm]
      rw [hcomm_ev]
      have hi_inv : Circuit.eval (SC2 i).toCircuit (Circuit.eval (SC1 i).toCircuit φ) = φ :=
        hinv i φ
      rw [hi_inv, ih hnd' φ]
  change (unitaryEquiv (parallelSpacetime d₂ SC2 S hwire2 hdisj).matrix)
    ((unitaryEquiv (parallelSpacetime d₁ SC1 S hwire1 hdisj).matrix) ψ) = ψ
  rw [hmat1, hmat2]
  exact hcancel (List.finRange k) (List.nodup_finRange k) ψ

/-! ### Tight Parallel Spacetime Composition & Evaluation Lemmas -/

/-- Exact spacetime allocation of `copyCircuitInv t`: equals `(copyCircuit t).spacetimeAlloc`. -/
theorem spacetimeAlloc_copyCircuitInv_eq (t : ℕ) :
    (copyCircuitInv t).spacetimeAlloc = 2 * 2 ^ t - 2 := by
  rw [← spacetimeAlloc_copyCircuit t,
    SpacetimeCircuit.spacetimeAlloc_eq_sum_layers,
    SpacetimeCircuit.spacetimeAlloc_eq_sum_layers]
  let e : Fin (copyCircuitInv t).depth ≃ Fin (copyCircuit t).depth :=
    { toFun := fun j => ⟨t - 1 - j.val, by
        have hj : j.val < t := by simpa [depth_copyCircuitInv] using j.isLt
        have hd : (copyCircuit t).depth = t := depth_copyCircuit t
        omega⟩
      invFun := fun j => ⟨t - 1 - j.val, by
        have hj : j.val < t := by simpa [depth_copyCircuit] using j.isLt
        have hd : (copyCircuitInv t).depth = t := depth_copyCircuitInv t
        omega⟩
      left_inv := fun j => Fin.ext (by
        have hj : j.val < t := by simpa [depth_copyCircuitInv] using j.isLt
        dsimp; omega)
      right_inv := fun j => Fin.ext (by
        have hj : j.val < t := by simpa [depth_copyCircuit] using j.isLt
        dsimp; omega) }
  refine Fintype.sum_equiv e _ _ fun j => ?_
  have hj : j.val < t := by simpa [depth_copyCircuitInv] using j.isLt
  simp only [SpacetimeCircuit.layerActiveCount_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hact : (copyCircuitInv t).active j k = (copyCircuit t).active (e j) k := by
    change decide (k.val < 2 ^ (t - j.val)) = decide (k.val < 2 ^ ((e j).val + 1))
    have hexp : t - j.val = (e j).val + 1 := by dsimp [e]; omega
    rw [hexp]
  rw [hact]

theorem spacetimeAlloc_copyCircuitInv_le (t : ℕ) :
    (copyCircuitInv t).spacetimeAlloc ≤ 2 * 2 ^ t := by
  rw [spacetimeAlloc_copyCircuitInv_eq]; omega

/-- Tight parallel composition of `k` spacetime circuits on pairwise-disjoint wire sets `S i`:
has identical layers/unitary to `parallelSpacetime`, while marking a wire `w ∈ S i` active at
layer `t` only when `t < (SCs i).depth` and `(SCs i).active t w = true`. This preserves geometric
spacetime allocation bounds: `SA ≤ ∑ i, (SCs i).spacetimeAlloc`. -/
noncomputable def parallelSpacetimeTight {q k : ℕ} (d : ℕ)
    (SCs : Fin k → SpacetimeCircuit q) (S : Fin k → Finset (Fin q))
    (hwire : ∀ i, ∀ g ∈ (SCs i).toCircuit, ∀ a : Fin g.arity, g.wires a ∈ S i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) : SpacetimeCircuit q where
  layers := List.ofFn fun r : Fin d => (List.finRange k).flatMap fun i => layerAt (SCs i) r.val
  wellFormed := (parallelSpacetime d SCs S hwire hdisj).wellFormed
  active := fun t w =>
    decide (∃ i : Fin k, w ∈ S i ∧
      ∃ h : t.val < (SCs i).layers.length, (SCs i).active ⟨t.val, h⟩ w = true)
  gate_active := fun t g hg a => by
    have hg' : g ∈ (List.finRange k).flatMap fun i => layerAt (SCs i) t.val := by
      simpa using hg
    rcases List.mem_flatMap.mp hg' with ⟨i, _, hi⟩
    simp only [decide_eq_true_eq]
    unfold layerAt at hi
    split_ifs at hi with hlt
    · refine ⟨i, hwire i g (List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, hi⟩) a, hlt, ?_⟩
      exact (SCs i).gate_active ⟨t.val, hlt⟩ g hi a
    · cases hi

theorem toCircuit_parallelSpacetimeTight {q k : ℕ} (d : ℕ)
    (SCs : Fin k → SpacetimeCircuit q) (S : Fin k → Finset (Fin q)) (hwire hdisj) :
    (parallelSpacetimeTight d SCs S hwire hdisj).toCircuit =
      (parallelSpacetime d SCs S hwire hdisj).toCircuit := by
  simp [SpacetimeCircuit.toCircuit_eq, parallelSpacetimeTight, parallelSpacetime]

theorem eval_parallelSpacetimeTight {q k : ℕ} (d : ℕ)
    (SCs : Fin k → SpacetimeCircuit q) (S : Fin k → Finset (Fin q)) (hwire hdisj) :
    (parallelSpacetimeTight d SCs S hwire hdisj).eval =
      (parallelSpacetime d SCs S hwire hdisj).eval := by
  simp [SpacetimeCircuit.eval_eq, toCircuit_parallelSpacetimeTight]

theorem depth_parallelSpacetimeTight {q k : ℕ} (d : ℕ)
    (SCs : Fin k → SpacetimeCircuit q) (S : Fin k → Finset (Fin q)) (hwire hdisj) :
    (parallelSpacetimeTight d SCs S hwire hdisj).depth = d :=
  depth_parallelSpacetime d SCs S hwire hdisj

theorem isOver_parallelSpacetimeTight {q k : ℕ} {B : Set (Σ m, Gate m)} (d : ℕ)
    (SCs : Fin k → SpacetimeCircuit q) (S : Fin k → Finset (Fin q)) (hwire hdisj)
    (hover : ∀ i, (SCs i).IsOver B) :
    (parallelSpacetimeTight d SCs S hwire hdisj).IsOver B :=
  isOver_parallelSpacetime d SCs S hwire hdisj hover

theorem matrix_parallelSpacetimeTight {q k : ℕ} (d : ℕ)
    (SCs : Fin k → SpacetimeCircuit q) (S : Fin k → Finset (Fin q)) (hwire hdisj)
    (hdep : ∀ i, (SCs i).depth ≤ d) :
    (parallelSpacetimeTight d SCs S hwire hdisj).matrix =
      Circuit.matrix ((List.finRange k).flatMap fun i => (SCs i).toCircuit) :=
  matrix_parallelSpacetime d SCs S hwire hdisj hdep

theorem eval_parallelSpacetimeTight_inv {q k : ℕ} (d₁ d₂ : ℕ)
    (SC1 SC2 : Fin k → SpacetimeCircuit q) (S : Fin k → Finset (Fin q))
    (hwire1 hwire2 hdisj) (hdep1 : ∀ i, (SC1 i).depth ≤ d₁) (hdep2 : ∀ i, (SC2 i).depth ≤ d₂)
    (hinv : ∀ i (ψ : Qubits q), (SC2 i).eval ((SC1 i).eval ψ) = ψ) (ψ : Qubits q) :
    (parallelSpacetimeTight d₂ SC2 S hwire2 hdisj).eval
      ((parallelSpacetimeTight d₁ SC1 S hwire1 hdisj).eval ψ) = ψ :=
  eval_parallelSpacetime_inv d₁ d₂ SC1 SC2 S hwire1 hwire2 hdisj hdep1 hdep2 hinv ψ

theorem spacetimeAlloc_parallelSpacetimeTight_le {q k : ℕ} (d : ℕ)
    (SCs : Fin k → SpacetimeCircuit q) (S : Fin k → Finset (Fin q)) (hwire hdisj) :
    (parallelSpacetimeTight d SCs S hwire hdisj).spacetimeAlloc ≤
      ∑ i : Fin k, (SCs i).spacetimeAlloc := by
  let P := parallelSpacetimeTight d SCs S hwire hdisj
  rw [SpacetimeCircuit.spacetimeAlloc_eq_sum_layers]
  calc ∑ t : Fin P.depth, P.layerActiveCount t
      ≤ ∑ t : Fin P.depth, ∑ i : Fin k,
          if h : t.val < (SCs i).layers.length then
            (SCs i).layerActiveCount ⟨t.val, h⟩
          else 0 := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [SpacetimeCircuit.layerActiveCount_eq]
        have hcard : (∑ w : Fin q, if P.active t w = true then 1 else 0) =
            (Finset.univ.filter fun w : Fin q => P.active t w = true).card := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [hcard]
        let Fi : Fin k → Finset (Fin q) := fun i =>
          if h : t.val < (SCs i).layers.length then
            Finset.univ.filter fun w : Fin q => (SCs i).active ⟨t.val, h⟩ w = true
          else ∅
        have hsub : (Finset.univ.filter fun w : Fin q => P.active t w = true) ⊆
            Finset.univ.biUnion Fi := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P,
            parallelSpacetimeTight, decide_eq_true_eq] at hw
          rcases hw with ⟨i, _, hlt, hact⟩
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
          simp only [Fi, hlt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hact
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Fi]
        split_ifs with hlt
        · exact le_of_eq (by
            rw [SpacetimeCircuit.layerActiveCount_eq, Finset.sum_boole, Nat.cast_id]; rfl)
        · simp
    _ = ∑ i : Fin k, ∑ t : Fin P.depth,
          if h : t.val < (SCs i).layers.length then
            (SCs i).layerActiveCount ⟨t.val, h⟩
          else 0 := Finset.sum_comm
    _ ≤ ∑ i : Fin k, (SCs i).spacetimeAlloc := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [SpacetimeCircuit.spacetimeAlloc_eq_sum_layers]
        by_cases h0 : (SCs i).layers.length = 0
        · simp [h0]
        by_cases hd0 : P.depth = 0
        · have hzero : ∑ t : Fin P.depth,
              (if h : t.val < (SCs i).layers.length then
                (SCs i).layerActiveCount ⟨t.val, h⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun t _ => by have := t.isLt; omega
          rw [hzero]; exact Nat.zero_le _
        have hpos_i : 0 < (SCs i).layers.length := Nat.pos_of_ne_zero h0
        have hpos_p : 0 < P.depth := Nat.pos_of_ne_zero hd0
        let A : Finset (Fin P.depth) :=
          Finset.univ.filter fun t => t.val < (SCs i).layers.length
        let B : Finset (Fin (SCs i).depth) :=
          Finset.univ.filter fun s => s.val < P.depth
        have hsum_A :
            (∑ t : Fin P.depth,
              if h : t.val < (SCs i).layers.length then
                (SCs i).layerActiveCount ⟨t.val, h⟩ else 0) =
            ∑ t ∈ A, if h : t.val < (SCs i).layers.length then
              (SCs i).layerActiveCount ⟨t.val, h⟩ else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ A)]
          intro t _ ht
          have hnot : ¬(t.val < (SCs i).layers.length) := by simpa [A] using ht
          simp [hnot]
        rw [hsum_A]
        have hbij : (∑ t ∈ A, if h : t.val < (SCs i).layers.length then
              (SCs i).layerActiveCount ⟨t.val, h⟩ else 0) =
            ∑ s ∈ B, (SCs i).layerActiveCount s := by
          refine Finset.sum_nbij'
            (fun t => if h : t.val < (SCs i).layers.length then ⟨t.val, h⟩ else ⟨0, hpos_i⟩)
            (fun s => if h : s.val < P.depth then ⟨s.val, h⟩ else ⟨0, hpos_p⟩)
            ?_ ?_ ?_ ?_ ?_
          · intro t ht
            have h1 : t.val < (SCs i).layers.length := (Finset.mem_filter.mp ht).2
            simp only [B, h1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact t.isLt
          · intro s hs
            have h1 : s.val < P.depth := (Finset.mem_filter.mp hs).2
            simp only [A, h1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact s.isLt
          · intro t ht
            have h1 : t.val < (SCs i).layers.length := (Finset.mem_filter.mp ht).2
            simp only [h1, ↓reduceDIte, t.isLt]
          · intro s hs
            have h1 : s.val < P.depth := (Finset.mem_filter.mp hs).2
            have h2 : s.val < (SCs i).layers.length := s.isLt
            simp only [h1, h2, ↓reduceDIte]
          · intro t ht
            have h1 : t.val < (SCs i).layers.length := (Finset.mem_filter.mp ht).2
            simp only [h1, ↓reduceDIte]
        rw [hbij]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ B)

/-- General wire-disjointness helper for `mapWires`: every gate in `C.mapWires e` only touches
wires in `Finset.univ.map e`. -/
theorem wires_mapWires_mem {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂) (C : SpacetimeCircuit q₁)
    (g : PlacedGate q₂) (hg : g ∈ (C.mapWires e).toCircuit) (a : Fin g.arity) :
    g.wires a ∈ Finset.univ.map e := by
  rw [SpacetimeCircuit.toCircuit_mapWires] at hg
  rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
  exact Finset.mem_map.mpr ⟨g₀.wires a, Finset.mem_univ _, rfl⟩

/-- Master evaluation lemma for `parallelSpacetimeTight` of `k` disjointly embedded circuits
acting on a basis state `ket x`: if each `(Cs i).eval (ket (x ∘ e i))` equals a basis state
`ket (y i)`, then the parallel composition produces the combined updated basis state. -/
theorem eval_parallelSpacetimeTight_mapWires_ket {q q₀ k : ℕ} (d : ℕ)
    (Cs : Fin k → SpacetimeCircuit q₀) (e : Fin k → Fin q₀ ↪ Fin q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Finset.univ.map (e i)) (Finset.univ.map (e j)))
    (hdep : ∀ i, (Cs i).depth ≤ d)
    (x : Fin q → Bool) (y : Fin k → Fin q₀ → Bool)
    (heval : ∀ i : Fin k, (Cs i).eval (ket (x ∘ e i)) = ket (y i)) :
    (parallelSpacetimeTight d (fun i => (Cs i).mapWires (e i))
      (fun i => Finset.univ.map (e i)) (fun i => wires_mapWires_mem (e i) (Cs i)) hdisj).eval
      (ket x) =
    ket (fun w =>
      if h : ∃ i : Fin k, ∃ j : Fin q₀, e i j = w then
        y h.choose h.choose_spec.choose
      else x w) := by
  have he_inj {a₁ a₂ : Fin k} {j₁ j₂ : Fin q₀} (ha : a₁ = a₂) (he : e a₁ j₁ = e a₂ j₂) :
      j₁ = j₂ := by
    subst ha; exact (e a₁).injective he
  have hdep' : ∀ i, ((Cs i).mapWires (e i)).depth ≤ d := fun i => by
    rw [SpacetimeCircuit.depth_mapWires]; exact hdep i
  have hmat := matrix_parallelSpacetimeTight d (fun i => (Cs i).mapWires (e i))
    (fun i => Finset.univ.map (e i)) (fun i => wires_mapWires_mem (e i) (Cs i)) hdisj hdep'
  change (unitaryEquiv (parallelSpacetimeTight d _ _ _ _).matrix) (ket x) = _
  rw [hmat]
  change Circuit.eval ((List.finRange k).flatMap fun i => ((Cs i).mapWires (e i)).toCircuit)
    (ket x) = _
  have hstep : ∀ (ls : List (Fin k)) (z : Fin q → Bool),
      ls.Nodup → (∀ j ∈ ls, ∀ a : Fin q₀, z (e j a) = x (e j a)) →
      Circuit.eval (ls.flatMap fun j => ((Cs j).mapWires (e j)).toCircuit) (ket z) =
      ket (fun w =>
        if h : ∃ j ∈ ls, ∃ a : Fin q₀, e j a = w then
          y h.choose h.choose_spec.2.choose
        else z w) := by
    intro ls; induction ls with
    | nil => intro z _ _; simp
    | cons j ls ihls =>
      intro z hls hz
      rcases List.nodup_cons.mp hls with ⟨hj_not, hls'⟩
      simp only [List.flatMap_cons, Circuit.eval_append]
      have hcomp : z ∘ e j = x ∘ e j := funext fun a => hz j (List.mem_cons_self ..) a
      have hj_ev : Circuit.eval (((Cs j).mapWires (e j)).toCircuit) (ket z) =
          ket (embedState (e j) z (y j)) :=
        SpacetimeCircuit.eval_mapWires_ket (e j) (Cs j) z (y j) (by rw [hcomp]; exact heval j)
      rw [hj_ev, ihls _ hls']
      · congr 1; funext w
        by_cases hls_w : ∃ l ∈ ls, ∃ a : Fin q₀, e l a = w
        · have hall : ∃ l ∈ j :: ls, ∃ a : Fin q₀, e l a = w := by
            rcases hls_w with ⟨l, hl, a, ha⟩
            exact ⟨l, List.mem_cons_of_mem _ hl, a, ha⟩
          rw [dite_eq_left hls_w, dite_eq_left hall]
          have hEq_l : hls_w.choose = hall.choose := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj _ _ hne)
              (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hls_w.choose_spec.2.choose_spec⟩)
              (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hall.choose_spec.2.choose_spec⟩)
          have hEq_a : hls_w.choose_spec.2.choose = hall.choose_spec.2.choose :=
            he_inj hEq_l (hls_w.choose_spec.2.choose_spec.trans
              hall.choose_spec.2.choose_spec.symm)
          exact congrArg₂ y hEq_l hEq_a
        · rw [dite_eq_right hls_w]
          by_cases hj_w : ∃ a : Fin q₀, e j a = w
          · have hall : ∃ l ∈ j :: ls, ∃ a : Fin q₀, e l a = w := by
              rcases hj_w with ⟨a, ha⟩
              exact ⟨j, List.mem_cons_self .., a, ha⟩
            rw [dite_eq_left hall]
            rcases hj_w with ⟨a, rfl⟩
            rw [embedState_apply_emb]
            have hEq_l : hall.choose = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj _ _ hne)
                (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hall.choose_spec.2.choose_spec⟩)
                (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
            have hEq_a : hall.choose_spec.2.choose = a :=
              he_inj hEq_l hall.choose_spec.2.choose_spec
            exact (congrArg₂ y hEq_l hEq_a).symm
          · have hnot : ¬∃ l ∈ j :: ls, ∃ a : Fin q₀, e l a = w := by
              rintro ⟨l, hl, a, ha⟩
              rcases List.mem_cons.mp hl with rfl | hl'
              · exact hj_w ⟨a, ha⟩
              · exact hls_w ⟨l, hl', a, ha⟩
            rw [dite_eq_right hnot, embedState_apply_not_mem _ _ _ _ hj_w]
      · intro l hl a
        have hne : j ≠ l := fun h => hj_not (h ▸ hl)
        have hnot : ¬∃ b : Fin q₀, e j b = e l a := by
          rintro ⟨b, hb⟩
          exact Finset.disjoint_left.mp (hdisj j l hne)
            (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, hb⟩)
            (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        rw [embedState_apply_not_mem _ _ _ _ hnot, hz l (List.mem_cons_of_mem _ hl) a]
  rw [hstep (List.finRange k) x (List.nodup_finRange k) (fun _ _ _ => rfl)]
  congr 1; funext w
  by_cases h1 : ∃ i : Fin k, ∃ j : Fin q₀, e i j = w
  · have h2 : ∃ i ∈ List.finRange k, ∃ j : Fin q₀, e i j = w := by
      rcases h1 with ⟨i, j, hij⟩
      exact ⟨i, List.mem_finRange i, j, hij⟩
    rw [dite_eq_left h2, dite_eq_left h1]
    have hEq_i : h2.choose = h1.choose := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ _ hne)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, h2.choose_spec.2.choose_spec⟩)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, h1.choose_spec.choose_spec⟩)
    have hEq_j : h2.choose_spec.2.choose = h1.choose_spec.choose :=
      he_inj hEq_i (h2.choose_spec.2.choose_spec.trans h1.choose_spec.choose_spec.symm)
    exact congrArg₂ y hEq_i hEq_j
  · have h2 : ¬∃ i ∈ List.finRange k, ∃ j : Fin q₀, e i j = w := by
      rintro ⟨i, _, j, hij⟩; exact h1 ⟨i, j, hij⟩
    rw [dite_eq_right h2, dite_eq_right h1]

/-- Tensor-product evaluation lemma for `parallelSpacetimeTight`: if each block `i : Fin k` maps
`ket (x ∘ e i)` into a superposition `∑ a : α, coeff i a • ket (out i a)`, then the parallel
composition produces the exact product sum over `as : Fin k → α`! -/
theorem eval_parallelSpacetimeTight_mapWires_tensor {q q₀ k : ℕ} {α : Type*} [Fintype α] (d : ℕ)
    (Cs : Fin k → SpacetimeCircuit q₀) (e : Fin k → Fin q₀ ↪ Fin q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Finset.univ.map (e i)) (Finset.univ.map (e j)))
    (hdep : ∀ i, (Cs i).depth ≤ d)
    (x : Fin q → Bool) (coeff : Fin k → α → ℂ) (out : Fin k → α → (Fin q₀ → Bool))
    (heval : ∀ i : Fin k,
      (Cs i).eval (ket (x ∘ e i)) = ∑ a : α, coeff i a • ket (out i a)) :
    (parallelSpacetimeTight d (fun i => (Cs i).mapWires (e i))
      (fun i => Finset.univ.map (e i)) (fun i => wires_mapWires_mem (e i) (Cs i)) hdisj).eval
      (ket x) =
    ∑ as : Fin k → α, (∏ i : Fin k, coeff i (as i)) •
      ket (fun w =>
        if h : ∃ i : Fin k, ∃ j : Fin q₀, e i j = w then
          out h.choose (as h.choose) h.choose_spec.choose
        else x w) := by
  have he_inj {a₁ a₂ : Fin k} {j₁ j₂ : Fin q₀} (ha : a₁ = a₂) (he : e a₁ j₁ = e a₂ j₂) :
      j₁ = j₂ := by
    subst ha; exact (e a₁).injective he
  have hdep' : ∀ i, ((Cs i).mapWires (e i)).depth ≤ d := fun i => by
    rw [SpacetimeCircuit.depth_mapWires]; exact hdep i
  have hmat := matrix_parallelSpacetimeTight d (fun i => (Cs i).mapWires (e i))
    (fun i => Finset.univ.map (e i)) (fun i => wires_mapWires_mem (e i) (Cs i)) hdisj hdep'
  change (unitaryEquiv (parallelSpacetimeTight d _ _ _ _).matrix) (ket x) = _
  rw [hmat]
  change Circuit.eval ((List.finRange k).flatMap fun i => ((Cs i).mapWires (e i)).toCircuit)
    (ket x) = _
  have haux : ∀ (is : List (Fin k)) (z : Fin q → Bool),
      is.Nodup → (∀ i ∈ is, ∀ j : Fin q₀, z (e i j) = x (e i j)) →
      Circuit.eval (is.flatMap fun i => ((Cs i).mapWires (e i)).toCircuit) (ket z) =
      ∑ as : {i : Fin k // i ∈ is} → α,
        (∏ i : {i : Fin k // i ∈ is}, coeff i.1 (as i)) •
        ket (fun w =>
          if h : ∃ i : {i : Fin k // i ∈ is}, ∃ j : Fin q₀, e i.1 j = w then
            out h.choose.1 (as h.choose) h.choose_spec.choose
          else z w) := by
    intro is; induction is with
    | nil =>
      intro z _ _
      simp only [List.flatMap_nil, Circuit.eval_nil]
      let f0 : {i : Fin k // i ∈ ([] : List (Fin k))} → α :=
        fun x => False.elim (List.not_mem_nil x.2)
      rw [Finset.sum_eq_single f0
        (fun g _ hne => False.elim (hne (funext fun i => False.elim (List.not_mem_nil i.2))))
        (fun h => False.elim (h (Finset.mem_univ _)))]
      have hempty : ∀ w : Fin q,
          ¬∃ i : {i : Fin k // i ∈ ([] : List (Fin k))}, ∃ j : Fin q₀, e i.1 j = w := by
        rintro _ ⟨⟨_, hi⟩, _⟩; exact List.not_mem_nil hi
      have hprod1 : (∏ i : {i : Fin k // i ∈ ([] : List (Fin k))}, coeff i.1 (f0 i)) = 1 :=
        Finset.prod_eq_one fun i _ => False.elim (List.not_mem_nil i.2)
      rw [hprod1, one_smul]
      exact congrArg ket (funext fun w => by simp [hempty w])
    | cons i is ih =>
      intro z hnd hz
      rcases List.nodup_cons.mp hnd with ⟨hi_not, hnd'⟩
      simp only [List.flatMap_cons, Circuit.eval_append]
      have hcomp : z ∘ e i = x ∘ e i := funext fun j => hz i (List.mem_cons_self ..) j
      have h1 : Circuit.eval (((Cs i).mapWires (e i)).toCircuit) (ket z) =
          ∑ a : α, coeff i a • ket (embedState (e i) z (out i a)) := by
        have hkz : ket z = embedKet (e i) z (ket (z ∘ e i)) := by
          rw [embedKet_ket, embedState_self]
        change ((Cs i).mapWires (e i)).eval (ket z) = _
        rw [hkz, SpacetimeCircuit.eval_mapWires_embedKet, hcomp, heval i, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, embedKet_ket]
      rw [h1, map_sum]
      simp_rw [map_smul]
      have hsub : ∀ a : α,
          Circuit.eval (is.flatMap fun l => ((Cs l).mapWires (e l)).toCircuit)
            (ket (embedState (e i) z (out i a))) =
          ∑ as : {l : Fin k // l ∈ is} → α,
            (∏ l : {l : Fin k // l ∈ is}, coeff l.1 (as l)) •
            ket (fun w =>
              if h : ∃ l : {l : Fin k // l ∈ is}, ∃ j : Fin q₀, e l.1 j = w then
                out h.choose.1 (as h.choose) h.choose_spec.choose
              else embedState (e i) z (out i a) w) := by
        intro a
        refine ih (embedState (e i) z (out i a)) hnd' fun l hl j => ?_
        have hne : i ≠ l := fun h => hi_not (h ▸ hl)
        have hnot : ¬∃ b : Fin q₀, e i b = e l j := by
          rintro ⟨b, hb⟩
          exact Finset.disjoint_left.mp (hdisj i l hne)
            (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, hb⟩)
            (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        rw [embedState_apply_not_mem _ _ _ _ hnot, hz l (List.mem_cons_of_mem _ hl) j]
      simp_rw [hsub, Finset.smul_sum, smul_smul]
      rw [← Fintype.sum_prod_type']
      let splitEquiv : (α × ({l : Fin k // l ∈ is} → α)) ≃ ({l : Fin k // l ∈ i :: is} → α) :=
        { toFun := fun p ⟨l, hl⟩ =>
            if h : l = i then p.1
            else p.2 ⟨l, (List.mem_cons.mp hl).resolve_left h⟩
          invFun := fun f =>
            (f ⟨i, List.mem_cons_self ..⟩, fun ⟨l, hl⟩ => f ⟨l, List.mem_cons_of_mem _ hl⟩)
          left_inv := fun ⟨a, g⟩ => by
            ext
            · simp
            · rename_i l
              have hne : l.1 ≠ i := fun h => hi_not (h ▸ l.2)
              simp [hne]
          right_inv := fun f => by
            funext ⟨l, hl⟩
            by_cases h : l = i
            · subst h; simp
            · simp [h] }
      refine Fintype.sum_equiv splitEquiv _ _ fun ⟨a, g⟩ => ?_
      congr 1
      · let eIdx : Option {l : Fin k // l ∈ is} ≃ {l : Fin k // l ∈ i :: is} :=
          { toFun := fun o => match o with
              | none => ⟨i, List.mem_cons_self ..⟩
              | some ⟨l, hl⟩ => ⟨l, List.mem_cons_of_mem _ hl⟩
            invFun := fun ⟨l, hl⟩ =>
              if h : l = i then none
              else some ⟨l, (List.mem_cons.mp hl).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some l =>
                have hne : l.1 ≠ i := fun h => hi_not (h ▸ l.2)
                simp [hne]
            right_inv := fun ⟨l, hl⟩ => by
              by_cases h : l = i
              · subst h; simp
              · simp [h] }
        rw [← Fintype.prod_equiv eIdx _ _ (fun _ => rfl), Fintype.prod_option]
        congr 1
        · simp [eIdx, splitEquiv]
        · refine Finset.prod_congr rfl fun l _ => ?_
          have hne : l.1 ≠ i := fun h => hi_not (h ▸ l.2)
          simp [eIdx, splitEquiv, hne]
      · congr 1; funext w
        by_cases his_w : ∃ l : {l : Fin k // l ∈ is}, ∃ j : Fin q₀, e l.1 j = w
        · have hall : ∃ l : {l : Fin k // l ∈ i :: is}, ∃ j : Fin q₀, e l.1 j = w := by
            rcases his_w with ⟨⟨l, hl⟩, j, hj⟩
            exact ⟨⟨l, List.mem_cons_of_mem _ hl⟩, j, hj⟩
          rw [dite_eq_left his_w, dite_eq_left hall]
          have hEq_l : his_w.choose.1 = hall.choose.1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj _ _ hne)
              (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, his_w.choose_spec.choose_spec⟩)
              (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hall.choose_spec.choose_spec⟩)
          have hEq_j : his_w.choose_spec.choose = hall.choose_spec.choose :=
            he_inj hEq_l (his_w.choose_spec.choose_spec.trans hall.choose_spec.choose_spec.symm)
          have hne_i : hall.choose.1 ≠ i := fun h => hi_not (h ▸ hEq_l ▸ his_w.choose.2)
          have hval : splitEquiv (a, g) hall.choose = g his_w.choose := by
            simp only [splitEquiv, Equiv.coe_fn_mk, hne_i, ↓reduceDIte]
            exact congrArg g (Subtype.ext hEq_l.symm)
          rw [hval]
          exact congrFun (congrArg₂ out hEq_l rfl) _ |>.trans (congrArg _ hEq_j)
        · rw [dite_eq_right his_w]
          by_cases hi_w : ∃ j : Fin q₀, e i j = w
          · have hall : ∃ l : {l : Fin k // l ∈ i :: is}, ∃ j : Fin q₀, e l.1 j = w := by
              rcases hi_w with ⟨j, hj⟩
              exact ⟨⟨i, List.mem_cons_self ..⟩, j, hj⟩
            rw [dite_eq_left hall]
            rcases hi_w with ⟨j, rfl⟩
            rw [embedState_apply_emb]
            have hEq_l : hall.choose.1 = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj _ _ hne)
                (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hall.choose_spec.choose_spec⟩)
                (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
            have hEq_j : hall.choose_spec.choose = j :=
              he_inj hEq_l hall.choose_spec.choose_spec
            have hval : splitEquiv (a, g) hall.choose = a := by
              simp only [splitEquiv, Equiv.coe_fn_mk, hEq_l, ↓reduceDIte]
            rw [hval]
            exact (congrFun (congrArg₂ out hEq_l rfl) _ |>.trans (congrArg _ hEq_j)).symm
          · have hnot : ¬∃ l : {l : Fin k // l ∈ i :: is}, ∃ j : Fin q₀, e l.1 j = w := by
              rintro ⟨⟨l, hl⟩, j, hj⟩
              rcases List.mem_cons.mp hl with rfl | hl'
              · exact hi_w ⟨j, hj⟩
              · exact his_w ⟨⟨l, hl'⟩, j, hj⟩
            rw [dite_eq_right hnot, embedState_apply_not_mem _ _ _ _ hi_w]
  rw [haux (List.finRange k) x (List.nodup_finRange k) (fun _ _ _ => rfl)]
  let eFin : {i : Fin k // i ∈ List.finRange k} ≃ Fin k :=
    { toFun := fun i => i.1
      invFun := fun i => ⟨i, List.mem_finRange i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv (Equiv.arrowCongr eFin (Equiv.refl α)) _ _ fun as => ?_
  congr 1
  · exact Fintype.prod_equiv eFin _ _ fun _ => rfl
  · congr 1; funext w
    by_cases h1 : ∃ i : Fin k, ∃ j : Fin q₀, e i j = w
    · have h2 : ∃ i : {i : Fin k // i ∈ List.finRange k}, ∃ j : Fin q₀, e i.1 j = w := by
        rcases h1 with ⟨i, j, hij⟩
        exact ⟨⟨i, List.mem_finRange i⟩, j, hij⟩
      rw [dite_eq_left h2, dite_eq_left h1]
      have hEq_i : h2.choose.1 = h1.choose := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj _ _ hne)
          (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, h2.choose_spec.choose_spec⟩)
          (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, h1.choose_spec.choose_spec⟩)
      have hEq_j : h2.choose_spec.choose = h1.choose_spec.choose :=
        he_inj hEq_i (h2.choose_spec.choose_spec.trans h1.choose_spec.choose_spec.symm)
      have hval : (Equiv.arrowCongr eFin (Equiv.refl α)) as h1.choose = as h2.choose := by
        simp only [Equiv.arrowCongr_apply]
        exact congrArg as (Subtype.ext hEq_i.symm)
      rw [hval]
      exact congrFun (congrArg₂ out hEq_i rfl) _ |>.trans (congrArg _ hEq_j)
    · have h2 : ¬∃ i : {i : Fin k // i ∈ List.finRange k}, ∃ j : Fin q₀, e i.1 j = w := by
        rintro ⟨⟨i, _⟩, j, hij⟩; exact h1 ⟨i, j, hij⟩
      rw [dite_eq_right h2, dite_eq_right h1]

end Papers.arxiv_2303_02131
