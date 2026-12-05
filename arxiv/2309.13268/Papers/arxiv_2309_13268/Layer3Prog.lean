module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.Layer4Prog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Layer 3 Exact Search and Layer-2 Phase Oracle

This module instantiates Layer 3 (`main.tex:486-502, 732`) of Guanzhong Li and Lvzhou Li,
*Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`) as concrete
`QProg` programs built directly on `layer4FiberProg`:

* `layer3FiberProg`: exact Long search over `z ∈ [n] \ (R₁ ∪ R₂ ∪ {y})` (`N₃ = n - r₁ - r₂ - 1`)
  using `k₃ = ⌈√N₃⌉` iterations (`2 * k₃ * q₄ = O(n^(6.5/7))` queries).
* `layer2PhaseOracleFiber`: exact uncomputation `A₃† ∘ O₃(θ) ∘ A₃` adding phase `e^{iθ}` iff
  `|R₁ ∩ Δ| = 1`, `|R₂ ∩ Δ| = 1`, and `y ∉ Δ` (`main.tex:732`), using `(4 * k₃ + 2) * q₄`
  queries (always even).
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum
open scoped InnerProductSpace BigOperators

/-! ### 1. Layer 3 Exact Search (`layer3FiberProg`) and Layer-2 Phase Oracle -/

/-- Classical control register `(R₁, R₂, G₁₂, y)` passed into Layer 3 (`main.tex:732`). -/
@[ext] structure L3Ctrl (n M r₁ r₂ : ℕ) where
  /-- Outer `r₁`-subset `R₁`. -/
  R₁ : SubsetCard n r₁
  /-- Disjoint `r₂`-subset `R₂`. -/
  R₂ : SubsetCard n r₂
  /-- Stored `r₁ × r₂` edge-weight submatrix `G_{R₁, R₂}`. -/
  G₁₂ : L1DataMat M r₁ r₂
  /-- Current Layer-2 walk vertex `y ∈ [n] \ (R₁ ∪ R₂)`, excluded from Layer 3's search domain so
  that Layer 2 marks precisely `|R₁ ∩ Δ| = 1 ∧ |R₂ ∩ Δ| = 1 ∧ y ∉ Δ` (`main.tex:732`). -/
  y : Fin n
  deriving DecidableEq

/-- Equivalence between `L3Ctrl` and nested products (for `Fintype`). -/
def L3Ctrl.equivProd (n M r₁ r₂ : ℕ) :
    L3Ctrl n M r₁ r₂ ≃ SubsetCard n r₁ × SubsetCard n r₂ × L1DataMat M r₁ r₂ × Fin n where
  toFun c := (c.R₁, c.R₂, c.G₁₂, c.y)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _⟩ ↦ rfl

instance (n M r₁ r₂ : ℕ) : Fintype (L3Ctrl n M r₁ r₂) :=
  Fintype.ofEquiv _ (L3Ctrl.equivProd n M r₁ r₂).symm

/-- Layer-3 workspace combining the boxed Layer-4 workspace with the candidate index
`Fin (n - r₁ - r₂ - 1)` into `[n] \ (R₁ ∪ R₂ ∪ {y})`. -/
abbrev L3Work (n M r₁ r₂ m : ℕ) := L4WorkBox M r₁ r₂ m × Fin (n - r₁ - r₂ - 1)

/-- Vertex `z ∈ [n] \ (R₁ ∪ R₂ ∪ {y})` corresponding to `idx : Fin (n - r₁ - r₂ - 1)`. -/
@[expose] def l3Vertex {n M r₁ r₂ : ℕ} (hn : 0 < n) (c₃ : L3Ctrl n M r₁ r₂)
    (idx : Fin (n - r₁ - r₂ - 1)) : Fin n :=
  let rem : Finset (Fin n) := Finset.univ \ insert c₃.y (c₃.R₁.val ∪ c₃.R₂.val)
  if h : rem.card = n - r₁ - r₂ - 1 then rem.orderEmbOfFin h idx else ⟨0, hn⟩

/-- Lifting a Layer-3 control `c₃` and candidate index `idx` to a Layer-4 control `L4Ctrl`. -/
@[expose] def l3ToL4Ctrl {n M r₁ r₂ : ℕ} (hn : 0 < n) (c₃ : L3Ctrl n M r₁ r₂)
    (idx : Fin (n - r₁ - r₂ - 1)) : L4Ctrl n M r₁ r₂ :=
  ⟨c₃.R₁, c₃.R₂, c₃.G₁₂, l3Vertex hn c₃ idx⟩

theorem l3ToL4Ctrl_R₁ {n M r₁ r₂ : ℕ} (hn : 0 < n) (c₃ : L3Ctrl n M r₁ r₂)
    (idx : Fin (n - r₁ - r₂ - 1)) : (l3ToL4Ctrl hn c₃ idx).R₁ = c₃.R₁ := rfl

theorem l3ToL4Ctrl_R₂ {n M r₁ r₂ : ℕ} (hn : 0 < n) (c₃ : L3Ctrl n M r₁ r₂)
    (idx : Fin (n - r₁ - r₂ - 1)) : (l3ToL4Ctrl hn c₃ idx).R₂ = c₃.R₂ := rfl

theorem l3ToL4Ctrl_G₁₂ {n M r₁ r₂ : ℕ} (hn : 0 < n) (c₃ : L3Ctrl n M r₁ r₂)
    (idx : Fin (n - r₁ - r₂ - 1)) : (l3ToL4Ctrl hn c₃ idx).G₁₂ = c₃.G₁₂ := rfl

theorem l3ToL4Ctrl_z {n M r₁ r₂ : ℕ} (hn : 0 < n) (c₃ : L3Ctrl n M r₁ r₂)
    (idx : Fin (n - r₁ - r₂ - 1)) : (l3ToL4Ctrl hn c₃ idx).z = l3Vertex hn c₃ idx := rfl

/-- Validity of a Layer-3 control fiber `c₃ = (R₁, R₂, G₁₂, y)` relative to `G`. -/
@[expose] def L3FiberValid {n M r₁ r₂ : ℕ} (G : WeightedGraph n M) (c₃ : L3Ctrl n M r₁ r₂) : Prop :=
  Disjoint c₃.R₁.val c₃.R₂.val ∧ c₃.y ∉ c₃.R₁.val ∧ c₃.y ∉ c₃.R₂.val ∧
    c₃.G₁₂ = dataMatrix G c₃.R₁ c₃.R₂

private theorem card_l3Rem {n M r₁ r₂ : ℕ} {G : WeightedGraph n M} {c₃ : L3Ctrl n M r₁ r₂}
    (hval : L3FiberValid G c₃) :
    (Finset.univ \ insert c₃.y (c₃.R₁.val ∪ c₃.R₂.val)).card = n - r₁ - r₂ - 1 := by
  have hy_not : c₃.y ∉ c₃.R₁.val ∪ c₃.R₂.val := by
    rw [Finset.mem_union, not_or]; exact ⟨hval.2.1, hval.2.2.1⟩
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem hy_not, Finset.card_union_of_disjoint hval.1,
    c₃.R₁.prop, c₃.R₂.prop]; omega

theorem l3Vertex_surjective {n M r₁ r₂ : ℕ} (hn : 0 < n) {G : WeightedGraph n M}
    {c₃ : L3Ctrl n M r₁ r₂} (hval : L3FiberValid G c₃) {u : Fin n}
    (hu₁ : u ∉ c₃.R₁.val) (hu₂ : u ∉ c₃.R₂.val) (huy : u ≠ c₃.y) :
    ∃ idx : Fin (n - r₁ - r₂ - 1), l3Vertex hn c₃ idx = u := by
  set rem : Finset (Fin n) := Finset.univ \ insert c₃.y (c₃.R₁.val ∪ c₃.R₂.val)
  have hcard : rem.card = n - r₁ - r₂ - 1 := card_l3Rem hval
  have hmem : u ∈ rem := by
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, not_or, not_or]
    exact ⟨Finset.mem_univ _, huy, hu₁, hu₂⟩
  refine ⟨(rem.orderIsoOfFin hcard).symm ⟨u, hmem⟩, ?_⟩
  unfold l3Vertex; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hcard)]
  exact congrArg Subtype.val ((rem.orderIsoOfFin hcard).apply_symm_apply ⟨u, hmem⟩)

theorem l3Vertex_injective {n M r₁ r₂ : ℕ} (hn : 0 < n) {G : WeightedGraph n M}
    {c₃ : L3Ctrl n M r₁ r₂} (hval : L3FiberValid G c₃) :
    Function.Injective (l3Vertex hn c₃) := by
  intro i j hij
  set rem : Finset (Fin n) := Finset.univ \ insert c₃.y (c₃.R₁.val ∪ c₃.R₂.val)
  have hcard : rem.card = n - r₁ - r₂ - 1 := card_l3Rem hval
  unfold l3Vertex at hij; dsimp only at hij
  rw [dite_eq_left_of_eq_true (eq_true hcard), dite_eq_left_of_eq_true (eq_true hcard)] at hij
  exact (rem.orderEmbOfFin hcard).injective hij

/-- Whenever `c₃` is valid, `l3ToL4Ctrl hn c₃ idx` is a valid Layer-4 fiber with `z ≠ c₃.y`. -/
theorem l3ToL4Ctrl_valid {n M r₁ r₂ : ℕ} (hn : 0 < n) {G : WeightedGraph n M}
    {c₃ : L3Ctrl n M r₁ r₂} (hval : L3FiberValid G c₃) (idx : Fin (n - r₁ - r₂ - 1)) :
    L4FiberValid G (l3ToL4Ctrl hn c₃ idx) ∧ l3Vertex hn c₃ idx ≠ c₃.y := by
  set rem : Finset (Fin n) := Finset.univ \ insert c₃.y (c₃.R₁.val ∪ c₃.R₂.val)
  have hy_not : c₃.y ∉ c₃.R₁.val ∪ c₃.R₂.val := by
    rw [Finset.mem_union, not_or]; exact ⟨hval.2.1, hval.2.2.1⟩
  have hcard : rem.card = n - r₁ - r₂ - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hy_not, Finset.card_union_of_disjoint hval.1,
      c₃.R₁.prop, c₃.R₂.prop]; omega
  have hmem : l3Vertex hn c₃ idx ∈ rem := by
    unfold l3Vertex; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hcard)]
    exact Finset.orderEmbOfFin_mem rem hcard idx
  have hnot_ins := (Finset.mem_sdiff.mp hmem).2
  rw [Finset.mem_insert, Finset.mem_union, not_or, not_or] at hnot_ins
  exact ⟨⟨hval.1, hnot_ins.2.1, hnot_ins.2.2, hval.2.2.2⟩, hnot_ins.1⟩

/-- Layer-3 phase oracle `O₃(θ)` controlled on `idx : Fin (n - r₁ - r₂ - 1)` via exact
uncomputation `A₄† ∘ diagPhase(M₄, θ) ∘ A₄`, making `2 * q₄` queries. -/
noncomputable def l3PhaseOracle {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) (θ : ℝ) :
    QProg (Fin n × Fin n) (WeightBits M) (L3Work n M r₁ r₂ m) :=
  let q₄ := 5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)
  QProg.controlled (2 * q₄)
    (fun idx : Fin (n - r₁ - r₂ - 1) ↦
      let c₄ := l3ToL4Ctrl hn c₃ idx
      QProg.conjExact (layer4FiberProgBox hn hr₁ hr₂ d c₄)
        (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPredBox (m := m) d c₄) θ)))
    (fun idx ↦ by
      simp only [QProg.queries_conjExact, queries_layer4FiberProgBox, QProg.queries_ofUnitary,
        add_zero, q₄])

@[simp] theorem queries_l3PhaseOracle {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) (θ : ℝ) :
    (l3PhaseOracle (m := m) hn hr₁ hr₂ d c₃ θ).queries =
      2 * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)) := by
  simp [l3PhaseOracle]

private theorem eval_l3PhaseOracle_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) {c₃ : L3Ctrl n M r₁ r₂}
    (hval : L3FiberValid G c₃) (idx : Fin (n - r₁ - r₂ - 1)) {i₁ : Fin r₁} {i₂ : Fin r₂}
    (huniq : L4FiberUniqueMarked G d (l3ToL4Ctrl hn c₃ idx) i₁ i₂) (θ : ℝ) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let w₀ := l4DefaultWorkBox (M := M) (by omega : m < r₁) (by omega : m < r₂)
    (l3PhaseOracle (m := m) hn (by omega) (by omega) d c₃ θ).eval (weightOracleStep M) G.weight
        (ket (zeroIdx, (0 : WeightBits M), (w₀, idx))) =
      Complex.exp (Complex.I * (θ : ℂ)) •
        ket (zeroIdx, (0 : WeightBits M), (w₀, idx)) := by
  intro zeroIdx w₀
  rw [l3PhaseOracle, QProg.eval_controlled]
  have h1 := eval_layer4FiberProgBox_marked hn hm hr₁ hr₂ hsmall G d
    (l3ToL4Ctrl_valid hn hval idx).1 huniq
  have hconj := QProg.eval_conjExact_eigen
    (layer4FiberProgBox hn (by omega) (by omega) d (l3ToL4Ctrl hn c₃ idx))
    (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPredBox (m := m) d (l3ToL4Ctrl hn c₃ idx)) θ))
    G.weight (ket (zeroIdx, (0 : WeightBits M), l4DefaultWorkBox (M := M) (by omega) (by omega)))
    (Complex.exp (Complex.I * (θ : ℂ)))
    (by
      rw [QProg.eval_ofUnitary, diagPhaseUnitary_eq_markedPhaseShift,
        markedPhaseShift_of_mem _ h1.1])
  ext ⟨i, v, w, idx'⟩
  rw [fiberUnitary_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hidx : idx' = idx
  · subst hidx
    have hslice : (WithLp.toLp 2 fun p : (Fin n × Fin n) × WeightBits M × L4WorkBox M r₁ r₂ m ↦
        (ket (zeroIdx, (0 : WeightBits M),
          (l4DefaultWorkBox (M := M) (by omega) (by omega), idx'))).ofLp
          (p.1, p.2.1, p.2.2, idx')) =
        ket (zeroIdx, (0 : WeightBits M), l4DefaultWorkBox (M := M) (by omega) (by omega)) := by
      ext ⟨a, b, c⟩; simp [ket_apply]
    rw [hslice, hconj]; simp [ket_apply, w₀]
  · have hzero : (WithLp.toLp 2 fun p : (Fin n × Fin n) × WeightBits M × L4WorkBox M r₁ r₂ m ↦
        (ket (zeroIdx, (0 : WeightBits M),
          (l4DefaultWorkBox (M := M) (by omega) (by omega), idx))).ofLp
          (p.1, p.2.1, p.2.2, idx')) = 0 := by
      ext ⟨a, b, c⟩; simp [ket_apply, hidx]
    rw [hzero, map_zero]; simp [ket_apply, hidx]

private theorem eval_l3PhaseOracle_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (G : WeightedGraph n M) (d : Fin M) {c₃ : L3Ctrl n M r₁ r₂}
    (hval : L3FiberValid G c₃) (idx : Fin (n - r₁ - r₂ - 1))
    (hunm : L4FiberUnmarked G d (l3ToL4Ctrl hn c₃ idx)) (θ : ℝ) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    (l3PhaseOracle (m := m) hn hr₁ hr₂ d c₃ θ).eval (weightOracleStep M) G.weight
        (ket (zeroIdx, (0 : WeightBits M), (l4DefaultWorkBox (M := M) hr₁ hr₂, idx))) =
      ket (zeroIdx, (0 : WeightBits M), (l4DefaultWorkBox (M := M) hr₁ hr₂, idx)) := by
  intro zeroIdx
  rw [l3PhaseOracle, QProg.eval_controlled]
  have h1 := eval_layer4FiberProgBox_unmarked hn hr₁ hr₂ G d (l3ToL4Ctrl_valid hn hval idx).1 hunm
  have hconj := QProg.eval_conjExact_eigen
    (layer4FiberProgBox hn hr₁ hr₂ d (l3ToL4Ctrl hn c₃ idx))
    (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPredBox (m := m) d (l3ToL4Ctrl hn c₃ idx)) θ))
    G.weight (ket (zeroIdx, (0 : WeightBits M), l4DefaultWorkBox (M := M) hr₁ hr₂)) 1
    (by
      rw [QProg.eval_ofUnitary, diagPhaseUnitary_eq_markedPhaseShift,
        markedPhaseShift_of_mem_orthogonal _ h1.1, one_smul])
  rw [one_smul] at hconj
  ext ⟨i, v, w, idx'⟩
  rw [fiberUnitary_apply]
  by_cases hidx : idx' = idx
  · subst hidx
    have hslice : (WithLp.toLp 2 fun p : (Fin n × Fin n) × WeightBits M × L4WorkBox M r₁ r₂ m ↦
        (ket (zeroIdx, (0 : WeightBits M),
          (l4DefaultWorkBox (M := M) hr₁ hr₂, idx'))).ofLp (p.1, p.2.1, p.2.2, idx')) =
        ket (zeroIdx, (0 : WeightBits M), l4DefaultWorkBox (M := M) hr₁ hr₂) := by
      ext ⟨a, b, c⟩; simp [ket_apply]
    rw [hslice, hconj]; simp [ket_apply]
  · have hzero : (WithLp.toLp 2 fun p : (Fin n × Fin n) × WeightBits M × L4WorkBox M r₁ r₂ m ↦
        (ket (zeroIdx, (0 : WeightBits M),
          (l4DefaultWorkBox (M := M) hr₁ hr₂, idx))).ofLp (p.1, p.2.1, p.2.2, idx')) = 0 := by
      ext ⟨a, b, c⟩; simp [ket_apply, hidx]
    rw [hzero, map_zero]; simp [ket_apply, hidx]

/-- Layer-3 iteration count `k₃ = ⌈√(n - r₁ - r₂ - 1)⌉ = O(√n)`. -/
@[expose] noncomputable def l3IterCount (n r₁ r₂ : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ))

theorem l3IterCount_le (n r₁ r₂ : ℕ) :
    (l3IterCount n r₁ r₂ : ℝ) ≤ Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) + 1 :=
  (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le

/-- Default initial state `|φ₀₃⟩ = |(0, 0), 0, (defaultWorkBox₄, 0)⟩` for Layer 3. -/
noncomputable def l3InitKet {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) :
    ValueState (Fin n × Fin n) (WeightBits M) (L3Work n M r₁ r₂ m) :=
  ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), (l4DefaultWorkBox (M := M) hr₁ hr₂, ⟨0, hN₃⟩))

/-- Uniform superposition over the `N₃ = n - r₁ - r₂ - 1` candidate vertices
`idx : Fin (n - r₁ - r₂ - 1)` with clean Layer-4 ancillas `l4DefaultWorkBox`. -/
noncomputable def l3UnifState {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂) :
    ValueState (Fin n × Fin n) (WeightBits M) (L3Work n M r₁ r₂ m) :=
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  ((Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) : ℂ)⁻¹) •
    ∑ idx : Fin (n - r₁ - r₂ - 1),
      ket (zeroIdx, (0 : WeightBits M), (l4DefaultWorkBox (M := M) hr₁ hr₂, idx))

/-- Concrete Layer-3 exact search program `layer3FiberProg`, using `k₃ = l3IterCount n r₁ r₂`
iterations of Long's exact algorithm (`2 * k₃ * q₄ = O(n^(6.5/7))` queries). -/
noncomputable def layer3FiberProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) :
    QProg (Fin n × Fin n) (WeightBits M) (L3Work n M r₁ r₂ m) :=
  let k₃ := l3IterCount n r₁ r₂
  let α₃ := longAlpha (1 / Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ)) k₃
  let φ₀ := l3InitKet (M := M) hn hr₁ hr₂ hN₃
  let U_S := unitaryMapUnit φ₀ (l3UnifState hn hr₁ hr₂)
  QProg.longBoost (QProg.ofUnitary U_S) (l3PhaseOracle (m := m) hn hr₁ hr₂ d c₃ α₃)
    (initPhaseShift φ₀ (-α₃)) k₃

@[simp] theorem queries_layer3FiberProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) :
    (layer3FiberProg (m := m) hn hr₁ hr₂ hN₃ d c₃).queries =
      l3IterCount n r₁ r₂ * (2 * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))) := by
  simp [layer3FiberProg]

/-- Layer-3 subspace spanned by the `N₃` clean states `|0, 0, (defaultWorkBox₄, idx)⟩`. -/
noncomputable def l3CleanSubspace {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂) :
    Submodule ℂ (ValueState (Fin n × Fin n) (WeightBits M) (L3Work n M r₁ r₂ m)) :=
  Submodule.span ℂ (Set.range fun idx : Fin (n - r₁ - r₂ - 1) ↦
    ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), (l4DefaultWorkBox (M := M) hr₁ hr₂, idx)))

/-- A valid Layer-3 fiber has a unique marked index `idx₀ : Fin (n - r₁ - r₂ - 1)` (with unique
pair `(i₁, i₂)` in `R₁ × R₂`), and all other indices `idx ≠ idx₀` are unmarked. -/
@[expose] def L3FiberUniqueMarked {n M r₁ r₂ : ℕ} (hn : 0 < n) (G : WeightedGraph n M) (d : Fin M)
    (c₃ : L3Ctrl n M r₁ r₂) (idx₀ : Fin (n - r₁ - r₂ - 1)) : Prop :=
  (∃ i₁ : Fin r₁, ∃ i₂ : Fin r₂, L4FiberUniqueMarked G d (l3ToL4Ctrl hn c₃ idx₀) i₁ i₂) ∧
    ∀ idx : Fin (n - r₁ - r₂ - 1), idx ≠ idx₀ → L4FiberUnmarked G d (l3ToL4Ctrl hn c₃ idx)

/-- A valid Layer-3 fiber has no marked index `idx : Fin (n - r₁ - r₂ - 1)`. -/
@[expose] def L3FiberUnmarked {n M r₁ r₂ : ℕ} (hn : 0 < n) (G : WeightedGraph n M) (d : Fin M)
    (c₃ : L3Ctrl n M r₁ r₂) : Prop :=
  ∀ idx : Fin (n - r₁ - r₂ - 1), L4FiberUnmarked G d (l3ToL4Ctrl hn c₃ idx)

private theorem norm_l3UnifState {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) : ‖l3UnifState (M := M) hn hr₁ hr₂‖ = 1 := by
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hNpos : (0 : ℝ) < ((n - r₁ - r₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hN₃
  have hsq : ‖l3UnifState (M := M) hn hr₁ hr₂‖ ^ 2 = 1 := by
    have hC : ⟪l3UnifState (M := M) hn hr₁ hr₂, l3UnifState (M := M) hn hr₁ hr₂⟫_ℂ = 1 := by
      unfold l3UnifState
      rw [inner_smul_left, inner_smul_right, sum_inner]
      have hsum : (∑ idx : Fin (n - r₁ - r₂ - 1),
          ⟪ket (zeroIdx, (0 : WeightBits M), (l4DefaultWorkBox (M := M) hr₁ hr₂, idx)),
            ∑ j : Fin (n - r₁ - r₂ - 1),
              ket (zeroIdx, (0 : WeightBits M),
                (l4DefaultWorkBox (M := M) hr₁ hr₂, j))⟫_ℂ) =
          ((n - r₁ - r₂ - 1 : ℕ) : ℂ) := by
        have hterm : ∀ idx : Fin (n - r₁ - r₂ - 1),
            ⟪ket (zeroIdx, (0 : WeightBits M), (l4DefaultWorkBox (M := M) hr₁ hr₂, idx)),
              ∑ j : Fin (n - r₁ - r₂ - 1),
                ket (zeroIdx, (0 : WeightBits M),
                  (l4DefaultWorkBox (M := M) hr₁ hr₂, j))⟫_ℂ = 1 := by
          intro idx; rw [inner_sum, Finset.sum_eq_single idx]
          · exact inner_ket_self _
          · intro j _ hji
            refine inner_ket_ne ?_
            intro h; exact hji (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [hterm]
      rw [hsum, map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hNpos.le, ← Complex.ofReal_natCast,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hNpos.ne')]
    rw [inner_self_eq_norm_sq_to_K] at hC
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      Complex.ofReal_inj] at hC
    exact hC
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])

/-- **Layer-3 Exactness on Marked Fibers**: On every valid uniquely-marked Layer-3 fiber `c₃`
(marked at `idx₀`), `layer3FiberProg` maps `l3InitKet` with norm `1` onto the unique target ray
`ℂ ∙ |0, 0, (defaultWorkBox₄, idx₀)⟩`. -/
theorem eval_layer3FiberProg_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) {c₃ : L3Ctrl n M r₁ r₂} {idx₀ : Fin (n - r₁ - r₂ - 1)}
    (hval : L3FiberValid G c₃) (huniq : L3FiberUniqueMarked hn G d c₃ idx₀) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let hr₁' : m < r₁ := by omega
    let hr₂' : m < r₂ := by omega
    let res := (layer3FiberProg (m := m) hn hr₁' hr₂' hN₃ d c₃).eval (weightOracleStep M) G.weight
      (l3InitKet hn hr₁' hr₂' hN₃)
    res ∈ (ℂ ∙ ket (zeroIdx, (0 : WeightBits M),
      (l4DefaultWorkBox (M := M) hr₁' hr₂', idx₀))) ∧ ‖res‖ = 1 := by
  intro zeroIdx hr₁' hr₂' res
  set φ₀ := l3InitKet (M := M) hn hr₁' hr₂' hN₃
  set e : Fin (n - r₁ - r₂ - 1) → ValueState (Fin n × Fin n) (WeightBits M) (L3Work n M r₁ r₂ m) :=
    fun idx ↦ ket (zeroIdx, (0 : WeightBits M), (l4DefaultWorkBox (M := M) hr₁' hr₂', idx))
  set V := l3CleanSubspace (M := M) hn hr₁' hr₂'
  set MSub : Submodule ℂ (ValueState (Fin n × Fin n) (WeightBits M) (L3Work n M r₁ r₂ m)) :=
    ℂ ∙ e idx₀
  have hUS : (QProg.ofUnitary (unitaryMapUnit φ₀ (l3UnifState hn hr₁' hr₂'))).eval
      (weightOracleStep M) G.weight φ₀ = l3UnifState hn hr₁' hr₂' := by
    rw [QProg.eval_ofUnitary]
    exact unitaryMapUnit_apply (norm_ket _) (norm_l3UnifState hn hr₁' hr₂' hN₃)
  have hNpos : (0 : ℝ) < ((n - r₁ - r₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hN₃
  have hproj : (MSub.starProjection (l3UnifState hn hr₁' hr₂') :
      ValueState (Fin n × Fin n) (WeightBits M) (L3Work n M r₁ r₂ m)) =
      ((Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) : ℂ)⁻¹) • e idx₀ := by
    have hrem : l3UnifState hn hr₁' hr₂' -
        ((Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) : ℂ)⁻¹) • e idx₀ ∈ MSubᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_ket_self, mul_one]
      have hinner : ⟪e idx₀, l3UnifState hn hr₁' hr₂'⟫_ℂ =
          ((Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) : ℂ)⁻¹) := by
        unfold l3UnifState
        rw [inner_smul_right, inner_sum, Finset.sum_eq_single idx₀]
        · rw [inner_ket_self, mul_one]
        · intro j _ hji
          refine inner_ket_ne ?_
          intro h; exact hji (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, sub_self, mul_zero]
    have hker : MSub.starProjection (l3UnifState hn hr₁' hr₂' -
        ((Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) : ℂ)⁻¹) • e idx₀) = 0 :=
      LinearMap.mem_ker.mp ((Submodule.ker_starProjection MSub).symm ▸ hrem)
    conv_lhs => rw [show l3UnifState hn hr₁' hr₂' =
      ((Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) : ℂ)⁻¹) • e idx₀ +
        (l3UnifState hn hr₁' hr₂' -
          ((Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) : ℂ)⁻¹) • e idx₀) by abel]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr
        (Submodule.smul_mem MSub _ (Submodule.mem_span_singleton_self _)), hker, add_zero]
  have hproj_norm : ‖MSub.starProjection (l3UnifState hn hr₁' hr₂')‖ =
      1 / Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) := by
    rw [hproj, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_ket, mul_one, one_div]
  have hO_eq : ∀ x ∈ V,
      (l3PhaseOracle (m := m) hn hr₁' hr₂' d c₃
        (longAlpha (1 / Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ)) (l3IterCount n r₁ r₂))).eval
          (weightOracleStep M) G.weight x =
        markedPhaseShift MSub
          (longAlpha (1 / Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ)) (l3IterCount n r₁ r₂)) x := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2])
      (fun a _ _ h1 ↦ by rw [map_smul, map_smul, h1]) hx
    rintro _ ⟨idx, rfl⟩
    by_cases hidx : idx = idx₀
    · subst hidx
      obtain ⟨i₁, i₂, hi⟩ := huniq.1
      rw [eval_l3PhaseOracle_marked hn hm hr₁ hr₂ hsmall G d hval idx hi,
        markedPhaseShift_of_mem _ (Submodule.mem_span_singleton_self _)]
    · rw [eval_l3PhaseOracle_unmarked hn hr₁' hr₂' G d hval idx (huniq.2 idx hidx),
        markedPhaseShift_of_mem_orthogonal]
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      have hne : ⟪e idx₀, e idx⟫_ℂ = 0 := inner_ket_ne (fun h ↦
        hidx (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm)
      rw [inner_smul_left, hne, mul_zero]
  have hsin_le : Real.sin (Real.pi / (4 * (l3IterCount n r₁ r₂ : ℝ) + 2)) ≤
      1 / Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) := by
    have hk_ge : Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) ≤ (l3IterCount n r₁ r₂ : ℝ) :=
      Nat.le_ceil _
    have hden_pos : (0 : ℝ) < 4 * (l3IterCount n r₁ r₂ : ℝ) + 2 := by positivity
    have h1 := Real.sin_le (div_nonneg Real.pi_pos.le hden_pos.le)
    have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
    have h2 : Real.pi / (4 * (l3IterCount n r₁ r₂ : ℝ) + 2) ≤
        1 / Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hden_pos (Real.sqrt_pos.mpr hNpos)]
      nlinarith only [hk_ge, hpi, Real.sqrt_pos.mpr hNpos]
    exact le_trans h1 h2
  have hp_pos : (0 : ℝ) < 1 / Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) := by positivity
  exact QProg.eval_longBoost_exact
    (QProg.ofUnitary (unitaryMapUnit φ₀ (l3UnifState hn hr₁' hr₂')))
    (l3PhaseOracle (m := m) hn hr₁' hr₂' d c₃
      (longAlpha (1 / Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ)) (l3IterCount n r₁ r₂)))
    G.weight V MSub φ₀ (norm_ket _)
    (by
      rw [hUS]; unfold l3UnifState
      exact Submodule.smul_mem V _
        (Submodule.sum_mem V fun idx _ ↦ Submodule.subset_span ⟨idx, rfl⟩))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨idx₀, rfl⟩))
    hO_eq
    (by rw [hUS, hproj_norm]; exact hp_pos)
    (by rw [hUS, hproj_norm]; exact sin_eq_mul_sin_longAlpha hp_pos hsin_le)

/-- **Layer-3 Exactness on Unmarked Fibers**: On every valid unmarked Layer-3 fiber `c₃`,
`layer3FiberProg` keeps `l3InitKet` inside `l3CleanSubspace`. -/
theorem eval_layer3FiberProg_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M) (d : Fin M)
    {c₃ : L3Ctrl n M r₁ r₂} (hval : L3FiberValid G c₃) (hunm : L3FiberUnmarked hn G d c₃) :
    (layer3FiberProg (m := m) hn hr₁ hr₂ hN₃ d c₃).eval (weightOracleStep M) G.weight
        (l3InitKet hn hr₁ hr₂ hN₃) ∈ l3CleanSubspace hn hr₁ hr₂ := by
  set φ₀ := l3InitKet (M := M) hn hr₁ hr₂ hN₃
  set V := l3CleanSubspace (M := M) hn hr₁ hr₂
  have hUS : (QProg.ofUnitary (unitaryMapUnit φ₀ (l3UnifState hn hr₁ hr₂))).eval
      (weightOracleStep M) G.weight φ₀ = l3UnifState hn hr₁ hr₂ := by
    rw [QProg.eval_ofUnitary]
    exact unitaryMapUnit_apply (norm_ket _) (norm_l3UnifState hn hr₁ hr₂ hN₃)
  exact QProg.eval_longBoost_unmarked
    (QProg.ofUnitary (unitaryMapUnit φ₀ (l3UnifState hn hr₁ hr₂)))
    (l3PhaseOracle (m := m) hn hr₁ hr₂ d c₃
      (longAlpha (1 / Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ)) (l3IterCount n r₁ r₂)))
    G.weight V φ₀ (norm_ket _)
    (by
      rw [hUS]; unfold l3UnifState
      exact Submodule.smul_mem V _
        (Submodule.sum_mem V fun idx _ ↦ Submodule.subset_span ⟨idx, rfl⟩))
    (l3IterCount n r₁ r₂)
    (longAlpha (1 / Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ)) (l3IterCount n r₁ r₂))
    (fun x hx ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2])
        (fun a _ _ h1 ↦ by rw [map_smul, h1]) hx
      rintro _ ⟨idx, rfl⟩
      exact eval_l3PhaseOracle_unmarked hn hr₁ hr₂ G d hval idx (hunm idx) _)

/-- Exact Layer-2 checking phase oracle `O₂(θ) = A₃† ∘ O₃(θ) ∘ A₃` on a Layer-3 fiber `c₃`,
making `(4 * k₃ + 2) * q₄ = O(n^(6.5/7))` queries (always even). -/
noncomputable def layer2PhaseOracleFiber {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) (θ : ℝ) :
    QProg (Fin n × Fin n) (WeightBits M) (L3Work n M r₁ r₂ m) :=
  QProg.conjExact (layer3FiberProg (m := m) hn hr₁ hr₂ hN₃ d c₃)
    (l3PhaseOracle (m := m) hn hr₁ hr₂ d c₃ θ)

@[simp] theorem queries_layer2PhaseOracleFiber {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) (θ : ℝ) :
    (layer2PhaseOracleFiber (m := m) hn hr₁ hr₂ hN₃ d c₃ θ).queries =
      (4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)) := by
  simp only [layer2PhaseOracleFiber, QProg.queries_conjExact, queries_layer3FiberProg,
    queries_l3PhaseOracle]
  ring

/-- `layer2PhaseOracleFiber` always uses an even number of oracle queries (so `QProg.phaseToBitFlip`
applies directly in Layer 2). -/
theorem even_queries_layer2PhaseOracleFiber {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) (θ : ℝ) :
    Even (layer2PhaseOracleFiber (m := m) hn hr₁ hr₂ hN₃ d c₃ θ).queries := by
  rw [queries_layer2PhaseOracleFiber]
  refine ⟨(2 * l3IterCount n r₁ r₂ + 1) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)), ?_⟩
  ring

/-- On a uniquely-marked Layer-3 fiber `c₃`, `layer2PhaseOracleFiber θ` multiplies `l3InitKet` by
exact phase `e^{iθ}` and leaves all ancillas cleanly restored. -/
theorem eval_layer2PhaseOracleFiber_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) {c₃ : L3Ctrl n M r₁ r₂} {idx₀ : Fin (n - r₁ - r₂ - 1)}
    (hval : L3FiberValid G c₃) (huniq : L3FiberUniqueMarked hn G d c₃ idx₀) (θ : ℝ) :
    (layer2PhaseOracleFiber (m := m) hn (by omega) (by omega) hN₃ d c₃ θ).eval
        (weightOracleStep M) G.weight (l3InitKet hn (by omega) (by omega) hN₃) =
      Complex.exp (Complex.I * (θ : ℂ)) • l3InitKet hn (by omega) (by omega) hN₃ := by
  have h3 := eval_layer3FiberProg_marked hn hm hr₁ hr₂ hN₃ hsmall G d hval huniq
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h3.1
  obtain ⟨i₁, i₂, hi⟩ := huniq.1
  refine QProg.eval_conjExact_eigen _ _ G.weight _ _ ?_
  rw [← ha, map_smul, eval_l3PhaseOracle_marked hn hm hr₁ hr₂ hsmall G d hval idx₀ hi θ,
    smul_comm]

/-- On an unmarked Layer-3 fiber `c₃`, `layer2PhaseOracleFiber θ` acts as the identity on
`l3InitKet`. -/
theorem eval_layer2PhaseOracleFiber_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M) (d : Fin M)
    {c₃ : L3Ctrl n M r₁ r₂} (hval : L3FiberValid G c₃) (hunm : L3FiberUnmarked hn G d c₃)
    (θ : ℝ) :
    (layer2PhaseOracleFiber (m := m) hn hr₁ hr₂ hN₃ d c₃ θ).eval
        (weightOracleStep M) G.weight (l3InitKet hn hr₁ hr₂ hN₃) =
      l3InitKet hn hr₁ hr₂ hN₃ := by
  have h3 := eval_layer3FiberProg_unmarked hn hr₁ hr₂ hN₃ G d hval hunm
  have h1 := QProg.eval_conjExact_eigen (layer3FiberProg (m := m) hn hr₁ hr₂ hN₃ d c₃)
    (l3PhaseOracle (m := m) hn hr₁ hr₂ d c₃ θ) G.weight (l3InitKet hn hr₁ hr₂ hN₃) 1
    (by
      rw [one_smul]
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2])
        (fun a _ _ h1 ↦ by rw [map_smul, h1]) h3
      rintro _ ⟨idx, rfl⟩
      exact eval_l3PhaseOracle_unmarked hn hr₁ hr₂ G d hval idx (hunm idx) θ)
  rwa [one_smul] at h1

/-! ### 2. Boxed Layer-3 Workspace (`L3WorkBox`) for Layer 2 Composition -/

/-- Boxed Layer-3 workspace structure wrapping `(l4, idx)` so Layer 2 can control Layer 3
without deep nested `Prod` recursion during `DecidableEq` synthesis. -/
@[ext] structure L3WorkBox (n M r₁ r₂ m : ℕ) where
  /-- Boxed Layer-4 workspace. -/
  l4 : L4WorkBox M r₁ r₂ m
  /-- Candidate third-vertex index in `[n] \ (R₁ ∪ R₂ ∪ {y})`. -/
  idx : Fin (n - r₁ - r₂ - 1)
  deriving DecidableEq

/-- Equivalence between `L3WorkBox` and `L3Work`. -/
def L3WorkBox.equivWork (n M r₁ r₂ m : ℕ) : L3WorkBox n M r₁ r₂ m ≃ L3Work n M r₁ r₂ m where
  toFun b := (b.l4, b.idx)
  invFun w := ⟨w.1, w.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance (n M r₁ r₂ m : ℕ) : Fintype (L3WorkBox n M r₁ r₂ m) :=
  Fintype.ofEquiv _ (L3WorkBox.equivWork n M r₁ r₂ m).symm

/-- Default boxed Layer-3 initial workspace state. -/
@[expose] def l3DefaultWorkBox {n M r₁ r₂ m : ℕ} (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) : L3WorkBox n M r₁ r₂ m :=
  ⟨l4DefaultWorkBox hr₁ hr₂, ⟨0, hN₃⟩⟩

/-- Default boxed Layer-3 initial ket. -/
@[expose] noncomputable def l3InitKetBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) :
    ValueState (Fin n × Fin n) (WeightBits M) (L3WorkBox n M r₁ r₂ m) :=
  ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃)

theorem l3InitKetBox_eq_ket {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) :
    l3InitKetBox (M := M) (m := m) hn hr₁ hr₂ hN₃ =
      ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M),
        l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃) :=
  rfl

/-- Boxed Layer-2 checking phase oracle acting on `L3WorkBox`. -/
noncomputable def layer2PhaseOracleFiberBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) (θ : ℝ) :
    QProg (Fin n × Fin n) (WeightBits M) (L3WorkBox n M r₁ r₂ m) :=
  (layer2PhaseOracleFiber (m := m) hn hr₁ hr₂ hN₃ d c₃ θ).reindexWork
    (L3WorkBox.equivWork n M r₁ r₂ m).symm

@[simp] theorem queries_layer2PhaseOracleFiberBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) (θ : ℝ) :
    (layer2PhaseOracleFiberBox (m := m) hn hr₁ hr₂ hN₃ d c₃ θ).queries =
      (4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)) := by
  simp [layer2PhaseOracleFiberBox]

theorem even_queries_layer2PhaseOracleFiberBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) (θ : ℝ) :
    Even (layer2PhaseOracleFiberBox (m := m) hn hr₁ hr₂ hN₃ d c₃ θ).queries := by
  rw [layer2PhaseOracleFiberBox, QProg.queries_reindexWork]
  exact even_queries_layer2PhaseOracleFiber hn hr₁ hr₂ hN₃ d c₃ θ

private noncomputable def l3WorkBoxIso (n M r₁ r₂ m : ℕ) :
    ValueState (Fin n × Fin n) (WeightBits M) (L3Work n M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L3WorkBox n M r₁ r₂ m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (L3WorkBox.equivWork n M r₁ r₂ m).symm))

private theorem l3WorkBoxIso_ket {n M r₁ r₂ m : ℕ}
    (i : Fin n × Fin n) (v : WeightBits M) (w : L3Work n M r₁ r₂ m) :
    l3WorkBoxIso n M r₁ r₂ m (ket (i, v, w)) =
      ket (i, v, (L3WorkBox.equivWork n M r₁ r₂ m).symm w) := by
  ext ⟨i', v', b'⟩
  change (ket (i, v, w)).ofLp (i', v', L3WorkBox.equivWork n M r₁ r₂ m b') = _
  simp only [ket_apply, Prod.mk.injEq]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨rfl, rfl, hw⟩; exact ⟨rfl, rfl, by rw [← hw, Equiv.symm_apply_apply]⟩
  · rintro ⟨rfl, rfl, hw⟩; exact ⟨rfl, rfl, by rw [hw, Equiv.apply_symm_apply]⟩

private theorem l3WorkBoxIso_symm_ket {n M r₁ r₂ m : ℕ}
    (i : Fin n × Fin n) (v : WeightBits M) (b : L3WorkBox n M r₁ r₂ m) :
    (l3WorkBoxIso n M r₁ r₂ m).symm (ket (i, v, b)) =
      ket (i, v, L3WorkBox.equivWork n M r₁ r₂ m b) := by
  rw [LinearIsometryEquiv.symm_apply_eq, l3WorkBoxIso_ket, Equiv.symm_apply_apply]

/-- Boxed Layer-2 phase oracle on a uniquely-marked Layer-3 fiber `c₃`. -/
theorem eval_layer2PhaseOracleFiberBox_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) {c₃ : L3Ctrl n M r₁ r₂} {idx₀ : Fin (n - r₁ - r₂ - 1)}
    (hval : L3FiberValid G c₃) (huniq : L3FiberUniqueMarked hn G d c₃ idx₀) (θ : ℝ) :
    (layer2PhaseOracleFiberBox (m := m) hn (by omega) (by omega) hN₃ d c₃ θ).eval
        (weightOracleStep M) G.weight (l3InitKetBox hn (by omega) (by omega) hN₃) =
      Complex.exp (Complex.I * (θ : ℂ)) • l3InitKetBox hn (by omega) (by omega) hN₃ := by
  rw [layer2PhaseOracleFiberBox, QProg.eval_reindexWork]
  change l3WorkBoxIso n M r₁ r₂ m ((layer2PhaseOracleFiber hn _ _ hN₃ d c₃ θ).eval
    (weightOracleStep M) G.weight ((l3WorkBoxIso n M r₁ r₂ m).symm (l3InitKetBox hn _ _ hN₃))) = _
  rw [l3InitKetBox, l3WorkBoxIso_symm_ket]
  have h1 := eval_layer2PhaseOracleFiber_marked hn hm hr₁ hr₂ hN₃ hsmall G d hval huniq θ
  change l3WorkBoxIso n M r₁ r₂ m ((layer2PhaseOracleFiber hn _ _ hN₃ d c₃ θ).eval
    (weightOracleStep M) G.weight (l3InitKet hn _ _ hN₃)) = _
  rw [h1, map_smul, l3InitKet, l3WorkBoxIso_ket]; rfl

/-- Boxed Layer-2 phase oracle on an unmarked Layer-3 fiber `c₃`. -/
theorem eval_layer2PhaseOracleFiberBox_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M) (d : Fin M)
    {c₃ : L3Ctrl n M r₁ r₂} (hval : L3FiberValid G c₃) (hunm : L3FiberUnmarked hn G d c₃)
    (θ : ℝ) :
    (layer2PhaseOracleFiberBox (m := m) hn hr₁ hr₂ hN₃ d c₃ θ).eval
        (weightOracleStep M) G.weight (l3InitKetBox hn hr₁ hr₂ hN₃) =
      l3InitKetBox hn hr₁ hr₂ hN₃ := by
  rw [layer2PhaseOracleFiberBox, QProg.eval_reindexWork]
  change l3WorkBoxIso n M r₁ r₂ m ((layer2PhaseOracleFiber hn _ _ hN₃ d c₃ θ).eval
    (weightOracleStep M) G.weight ((l3WorkBoxIso n M r₁ r₂ m).symm (l3InitKetBox hn _ _ hN₃))) = _
  rw [l3InitKetBox, l3WorkBoxIso_symm_ket]
  have h1 := eval_layer2PhaseOracleFiber_unmarked hn hr₁ hr₂ hN₃ G d hval hunm θ
  change l3WorkBoxIso n M r₁ r₂ m ((layer2PhaseOracleFiber hn _ _ hN₃ d c₃ θ).eval
    (weightOracleStep M) G.weight (l3InitKet hn _ _ hN₃)) = _
  rw [h1, l3InitKet, l3WorkBoxIso_ket]; rfl

/-- Boxed Layer-3 subspace spanned by the `N₃` clean states `|0, 0, ⟨defaultWorkBox₄, idx⟩⟩`. -/
@[expose] noncomputable def l3CleanSubspaceBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) :
    Submodule ℂ (ValueState (Fin n × Fin n) (WeightBits M) (L3WorkBox n M r₁ r₂ m)) :=
  Submodule.span ℂ (Set.range fun idx : Fin (n - r₁ - r₂ - 1) ↦
    ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), ⟨l4DefaultWorkBox (M := M) hr₁ hr₂, idx⟩))

theorem l3CleanSubspaceBox_induction {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    {p : ValueState (Fin n × Fin n) (WeightBits M) (L3WorkBox n M r₁ r₂ m) → Prop}
    (hgen : ∀ idx : Fin (n - r₁ - r₂ - 1),
      p (ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), ⟨l4DefaultWorkBox (M := M) hr₁ hr₂, idx⟩)))
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : ℂ) x, p x → p (c • x))
    {x : ValueState (Fin n × Fin n) (WeightBits M) (L3WorkBox n M r₁ r₂ m)}
    (hx : x ∈ l3CleanSubspaceBox hn hr₁ hr₂) : p x := by
  refine Submodule.span_induction ?_ h0 (fun _ _ _ _ ha hb ↦ hadd _ _ ha hb)
    (fun c _ _ ha ↦ hsmul c _ ha) hx
  rintro _ ⟨idx, rfl⟩; exact hgen idx

/-- Boxed Layer-3 exact search program acting on `L3WorkBox`. -/
noncomputable def layer3FiberProgBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) :
    QProg (Fin n × Fin n) (WeightBits M) (L3WorkBox n M r₁ r₂ m) :=
  (layer3FiberProg (m := m) hn hr₁ hr₂ hN₃ d c₃).reindexWork
    (L3WorkBox.equivWork n M r₁ r₂ m).symm

@[simp] theorem queries_layer3FiberProgBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (c₃ : L3Ctrl n M r₁ r₂) :
    (layer3FiberProgBox (m := m) hn hr₁ hr₂ hN₃ d c₃).queries =
      l3IterCount n r₁ r₂ * (2 * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))) := by
  simp [layer3FiberProgBox]

/-- Boxed Layer-3 exactness on uniquely-marked fibers: `layer3FiberProgBox` maps `l3InitKetBox`
onto a unit vector in the span of `|0, 0, ⟨defaultWorkBox₄, idx₀⟩⟩`. -/
theorem eval_layer3FiberProgBox_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) {c₃ : L3Ctrl n M r₁ r₂} {idx₀ : Fin (n - r₁ - r₂ - 1)}
    (hval : L3FiberValid G c₃) (huniq : L3FiberUniqueMarked hn G d c₃ idx₀) :
    let res := (layer3FiberProgBox (m := m) hn (by omega) (by omega) hN₃ d c₃).eval
      (weightOracleStep M) G.weight (l3InitKetBox hn (by omega) (by omega) hN₃)
    res ∈ Submodule.span ℂ
      ({ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M),
        (⟨l4DefaultWorkBox (M := M) (by omega) (by omega), idx₀⟩ : L3WorkBox n M r₁ r₂ m))} :
        Set _) ∧ ‖res‖ = 1 := by
  have h3 := eval_layer3FiberProg_marked hn hm hr₁ hr₂ hN₃ hsmall G d hval huniq
  have hres : (layer3FiberProgBox (m := m) hn (by omega) (by omega) hN₃ d c₃).eval
      (weightOracleStep M) G.weight (l3InitKetBox hn (by omega) (by omega) hN₃) =
      l3WorkBoxIso n M r₁ r₂ m
        ((layer3FiberProg (m := m) hn (by omega) (by omega) hN₃ d c₃).eval
          (weightOracleStep M) G.weight (l3InitKet hn (by omega) (by omega) hN₃)) := by
    rw [layer3FiberProgBox, QProg.eval_reindexWork]
    change l3WorkBoxIso n M r₁ r₂ m ((layer3FiberProg hn _ _ hN₃ d c₃).eval
      (weightOracleStep M) G.weight ((l3WorkBoxIso n M r₁ r₂ m).symm (l3InitKetBox hn _ _ hN₃))) = _
    rw [l3InitKetBox, l3WorkBoxIso_symm_ket]; rfl
  refine ⟨?_, ?_⟩
  · rw [hres]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h3.1
    rw [← ha, map_smul, l3WorkBoxIso_ket]
    exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
  · rw [hres, LinearIsometryEquiv.norm_map]; exact h3.2

/-- Boxed Layer-3 exactness on unmarked fibers: `layer3FiberProgBox` maps `l3InitKetBox` into
`l3CleanSubspaceBox`. -/
theorem eval_layer3FiberProgBox_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M) (d : Fin M)
    {c₃ : L3Ctrl n M r₁ r₂} (hval : L3FiberValid G c₃) (hunm : L3FiberUnmarked hn G d c₃) :
    (layer3FiberProgBox (m := m) hn hr₁ hr₂ hN₃ d c₃).eval (weightOracleStep M) G.weight
        (l3InitKetBox hn hr₁ hr₂ hN₃) ∈ l3CleanSubspaceBox hn hr₁ hr₂ := by
  have h3 := eval_layer3FiberProg_unmarked hn hr₁ hr₂ hN₃ G d hval hunm
  have hres : (layer3FiberProgBox (m := m) hn hr₁ hr₂ hN₃ d c₃).eval (weightOracleStep M) G.weight
      (l3InitKetBox hn hr₁ hr₂ hN₃) =
      l3WorkBoxIso n M r₁ r₂ m
        ((layer3FiberProg (m := m) hn hr₁ hr₂ hN₃ d c₃).eval (weightOracleStep M) G.weight
          (l3InitKet hn hr₁ hr₂ hN₃)) := by
    rw [layer3FiberProgBox, QProg.eval_reindexWork]
    change l3WorkBoxIso n M r₁ r₂ m ((layer3FiberProg hn _ _ hN₃ d c₃).eval
      (weightOracleStep M) G.weight ((l3WorkBoxIso n M r₁ r₂ m).symm (l3InitKetBox hn _ _ hN₃))) = _
    rw [l3InitKetBox, l3WorkBoxIso_symm_ket]; rfl
  rw [hres]
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun a _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ a h1) h3
  rintro _ ⟨idx, rfl⟩
  rw [l3WorkBoxIso_ket]
  exact Submodule.subset_span ⟨idx, rfl⟩

end Papers.arxiv_2309_13268
