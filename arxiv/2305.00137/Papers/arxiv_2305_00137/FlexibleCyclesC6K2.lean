module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.FlexibleCyclesBox

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Explicit Simple 8-Cycles in `C₆ □ K₂`

Formalization of the `(6, 2)` simple 8-cycle families of Section V.B
(`graph/flexible_cycle6.tex`, `SC_QLDPC_QuantumJournal.tex:1126`):

1. Exact vertex and path parametrization of `C₆ = tannerGraph ex12bBaseA` and
   `K₂ = tannerGraph ex12bBaseB`, plus the absence of simple 4-cycles in `C₆`.
2. Construction of the `6` rigid `P₄ × K₂` 8-cycles (`c6k2RigidBoxWalk i`, `i : Fin 6`) and the
   `30 = 5 × 6` flexible `(k + 1, 5 - k)` 8-cycles (`c6k2FlexBoxWalk k start`) in `C₆ □ K₂`,
   pairwise distinctness, and alternating-sum evaluation (`0` vs. `s_a`).

Exhaustiveness (`36 = 6 + 30`) and the general `(6, 2)` HGP lifting bijection appear in
`FlexibleCyclesC6K2Lift`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_00137

section C6AndK2Graph

private theorem fin6_ofNat_add (a b : ℕ) :
    Fin.ofNat 6 (a + b) = Fin.ofNat 6 a + Fin.ofNat 6 b := by
  ext; simp [Fin.val_add]

private theorem fin6_ofNat_succ (a : ℕ) : Fin.ofNat 6 (a + 1) = Fin.ofNat 6 a + 1 :=
  fin6_ofNat_add a 1

private theorem fin6_ofNat_zero : Fin.ofNat 6 0 = 0 := rfl

private theorem fin6_ofNat_one : Fin.ofNat 6 1 = 1 := rfl

/-- Cyclic vertex equivalence `Fin 6 ≃ Fin 3 ⊕ Fin 3` for `C₆ = tannerGraph ex12bBaseA`. -/
def c6Vertex : Fin 6 ≃ Fin 3 ⊕ Fin 3 where
  toFun
    | 0 => Sum.inr 0
    | 1 => Sum.inl 0
    | 2 => Sum.inr 1
    | 3 => Sum.inl 1
    | 4 => Sum.inr 2
    | 5 => Sum.inl 2
  invFun
    | Sum.inr 0 => 0
    | Sum.inl 0 => 1
    | Sum.inr 1 => 2
    | Sum.inl 1 => 3
    | Sum.inr 2 => 4
    | Sum.inl 2 => 5
  left_inv x := by fin_cases x <;> rfl
  right_inv v := by
    rcases v with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

@[simp] theorem c6Vertex_0 : c6Vertex 0 = Sum.inr 0 := by rfl
@[simp] theorem c6Vertex_1 : c6Vertex 1 = Sum.inl 0 := by rfl
@[simp] theorem c6Vertex_2 : c6Vertex 2 = Sum.inr 1 := by rfl
@[simp] theorem c6Vertex_3 : c6Vertex 3 = Sum.inl 1 := by rfl
@[simp] theorem c6Vertex_4 : c6Vertex 4 = Sum.inr 2 := by rfl
@[simp] theorem c6Vertex_5 : c6Vertex 5 = Sum.inl 2 := by rfl

/-- Vertex equivalence `Fin 2 ≃ Fin 1 ⊕ Fin 1` for `K₂ = tannerGraph ex12bBaseB`. -/
def k2Vertex : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun
    | 0 => Sum.inr 0
    | 1 => Sum.inl 0
  invFun
    | Sum.inr 0 => 0
    | Sum.inl 0 => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv v := by
    rcases v with i | j
    · fin_cases i; rfl
    · fin_cases j; rfl

@[simp] theorem k2Vertex_0 : k2Vertex 0 = Sum.inr 0 := by rfl
@[simp] theorem k2Vertex_1 : k2Vertex 1 = Sum.inl 0 := by rfl

theorem c6Vertex_adj_iff (x y : Fin 6) :
    (tannerGraph ex12bBaseA).Adj (c6Vertex x) (c6Vertex y) ↔ y = x + 1 ∨ x = y + 1 := by
  fin_cases x <;> fin_cases y <;> decide

theorem k2Vertex_adj_iff (x y : Fin 2) :
    (tannerGraph ex12bBaseB).Adj (k2Vertex x) (k2Vertex y) ↔ x ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

theorem c6_step_fwd (x : Fin 6) :
    (tannerGraph ex12bBaseA).Adj (c6Vertex x) (c6Vertex (x + 1)) :=
  (c6Vertex_adj_iff x (x + 1)).mpr (Or.inl rfl)

theorem c6_step_bwd (x : Fin 6) :
    (tannerGraph ex12bBaseA).Adj (c6Vertex x) (c6Vertex (x - 1)) :=
  (c6Vertex_adj_iff x (x - 1)).mpr (Or.inr (by abel))

theorem k2_step (b : Fin 2) :
    (tannerGraph ex12bBaseB).Adj (k2Vertex b) (k2Vertex (b + 1)) :=
  (k2Vertex_adj_iff b (b + 1)).mpr (by fin_cases b <;> decide)

private theorem c6_no_len4_step_sum {d₀ d₁ d₂ d₃ : Fin 6}
    (h0 : d₀ = 1 ∨ d₀ = 5) (h1 : d₁ = 1 ∨ d₁ = 5)
    (h2 : d₂ = 1 ∨ d₂ = 5) (h3 : d₃ = 1 ∨ d₃ = 5)
    (h01 : d₀ + d₁ ≠ 0) (h12 : d₁ + d₂ ≠ 0) : d₀ + d₁ + d₂ + d₃ ≠ 0 := by
  intro hsum
  revert h01 h12 hsum
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> decide

private theorem c6_diff_step {a b : Fin 6}
    (hab : (tannerGraph ex12bBaseA).Adj (c6Vertex a) (c6Vertex b)) :
    b - a = 1 ∨ b - a = 5 := by
  fin_cases a <;> fin_cases b <;> revert hab <;> decide

/-- `C₆ = tannerGraph ex12bBaseA` has no simple 4-cycle. -/
theorem c6_no_len4_isCycle {u : Fin 3 ⊕ Fin 3}
    (w : (tannerGraph ex12bBaseA).Walk u u) (hw : w.IsCycle) : w.length ≠ 4 := by
  intro hlen
  rcases w with _ | ⟨h01, w1⟩; · simp at hlen
  rcases w1 with _ | ⟨h12, w2⟩; · simp at hlen
  rcases w2 with _ | ⟨h23, w3⟩; · simp at hlen
  rcases w3 with _ | ⟨h30, w4⟩; · simp at hlen
  cases w4 with
  | cons _ _ => simp at hlen
  | nil =>
    rename_i v₁ v₂ v₃
    let x₀ := c6Vertex.symm u
    let x₁ := c6Vertex.symm v₁
    let x₂ := c6Vertex.symm v₂
    let x₃ := c6Vertex.symm v₃
    have hu0 : c6Vertex x₀ = u := c6Vertex.apply_symm_apply u
    have hv1 : c6Vertex x₁ = v₁ := c6Vertex.apply_symm_apply v₁
    have hv2 : c6Vertex x₂ = v₂ := c6Vertex.apply_symm_apply v₂
    have hv3 : c6Vertex x₃ = v₃ := c6Vertex.apply_symm_apply v₃
    have s0 := c6_diff_step (hu0 ▸ hv1 ▸ h01)
    have s1 := c6_diff_step (hv1 ▸ hv2 ▸ h12)
    have s2 := c6_diff_step (hv2 ▸ hv3 ▸ h23)
    have s3 := c6_diff_step (hv3 ▸ hu0 ▸ h30)
    have hnd : ([v₁, v₂, v₃, u] : List (Fin 3 ⊕ Fin 3)).Nodup := hw.support_nodup
    have h02 : (x₁ - x₀) + (x₂ - x₁) ≠ 0 := by
      intro heq
      have hx : x₀ = x₂ := by
        calc x₀ = x₂ - ((x₁ - x₀) + (x₂ - x₁)) := by abel
          _ = x₂ := by rw [heq, sub_zero]
      have hu2 : u = v₂ := c6Vertex.symm.injective hx
      rw [hu2] at hnd
      simp at hnd
    have h13 : (x₂ - x₁) + (x₃ - x₂) ≠ 0 := by
      intro heq
      have hx : x₁ = x₃ := by
        calc x₁ = x₃ - ((x₂ - x₁) + (x₃ - x₂)) := by abel
          _ = x₃ := by rw [heq, sub_zero]
      have hv13 : v₁ = v₃ := c6Vertex.symm.injective hx
      rw [hv13] at hnd
      simp at hnd
    have hsum : (x₁ - x₀) + (x₂ - x₁) + (x₃ - x₂) + (x₀ - x₃) = 0 := by abel
    exact c6_no_len4_step_sum s0 s1 s2 s3 h02 h13 hsum

/-- Canonical clockwise path of length `L` starting at `c6Vertex x` in `C₆`. -/
def c6FwdPath (x : Fin 6) : (L : ℕ) →
    (tannerGraph ex12bBaseA).Walk (c6Vertex x) (c6Vertex (x + Fin.ofNat 6 L))
  | 0 => SimpleGraph.Walk.nil.copy rfl (by rw [fin6_ofNat_zero, add_zero])
  | L + 1 =>
    (SimpleGraph.Walk.cons (c6_step_fwd x) (c6FwdPath (x + 1) L)).copy rfl (by
      congr 1; rw [fin6_ofNat_succ]; abel)

/-- Canonical counterclockwise path of length `L` starting at `c6Vertex x` in `C₆`. -/
def c6BwdPath (x : Fin 6) : (L : ℕ) →
    (tannerGraph ex12bBaseA).Walk (c6Vertex x) (c6Vertex (x - Fin.ofNat 6 L))
  | 0 => SimpleGraph.Walk.nil.copy rfl (by rw [fin6_ofNat_zero, sub_zero])
  | L + 1 =>
    (SimpleGraph.Walk.cons (c6_step_bwd x) (c6BwdPath (x - 1) L)).copy rfl (by
      congr 1; rw [fin6_ofNat_succ]; abel)

@[simp]
theorem c6FwdPath_length (x : Fin 6) : ∀ L : ℕ, (c6FwdPath x L).length = L
  | 0 => by simp [c6FwdPath]
  | L + 1 => by simp [c6FwdPath, c6FwdPath_length (x + 1) L]

@[simp]
theorem c6BwdPath_length (x : Fin 6) : ∀ L : ℕ, (c6BwdPath x L).length = L
  | 0 => by simp [c6BwdPath]
  | L + 1 => by simp [c6BwdPath, c6BwdPath_length (x - 1) L]

theorem c6FwdPath_getVert (x : Fin 6) : ∀ (L k : ℕ), k ≤ L →
    (c6FwdPath x L).getVert k = c6Vertex (x + Fin.ofNat 6 k)
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [c6FwdPath, walk_getVert_copy, SimpleGraph.Walk.getVert_zero, fin6_ofNat_zero, add_zero]
  | L + 1, 0, _ => by
    rw [c6FwdPath, walk_getVert_copy, SimpleGraph.Walk.getVert_zero, fin6_ofNat_zero, add_zero]
  | L + 1, k + 1, hk => by
    rw [c6FwdPath, walk_getVert_copy, SimpleGraph.Walk.getVert_cons_succ,
      c6FwdPath_getVert (x + 1) L k (Nat.succ_le_succ_iff.mp hk)]
    congr 1; rw [fin6_ofNat_succ]; abel

theorem c6BwdPath_getVert (x : Fin 6) : ∀ (L k : ℕ), k ≤ L →
    (c6BwdPath x L).getVert k = c6Vertex (x - Fin.ofNat 6 k)
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [c6BwdPath, walk_getVert_copy, SimpleGraph.Walk.getVert_zero, fin6_ofNat_zero, sub_zero]
  | L + 1, 0, _ => by
    rw [c6BwdPath, walk_getVert_copy, SimpleGraph.Walk.getVert_zero, fin6_ofNat_zero, sub_zero]
  | L + 1, k + 1, hk => by
    rw [c6BwdPath, walk_getVert_copy, SimpleGraph.Walk.getVert_cons_succ,
      c6BwdPath_getVert (x - 1) L k (Nat.succ_le_succ_iff.mp hk)]
    congr 1; rw [fin6_ofNat_succ]; abel

private theorem fin6_succ_add (x : Fin 6) (t : ℕ) :
    x + 1 + Fin.ofNat 6 t = x + Fin.ofNat 6 (t + 1) := by
  rw [fin6_ofNat_succ]; abel

private theorem fin6_succ_sub (x : Fin 6) (t : ℕ) :
    x - 1 - Fin.ofNat 6 t = x - Fin.ofNat 6 (t + 1) := by
  rw [fin6_ofNat_succ]; abel

theorem mem_edges_c6FwdPath_iff (x : Fin 6) : ∀ (L : ℕ) (e : Sym2 (Fin 3 ⊕ Fin 3)),
    e ∈ (c6FwdPath x L).edges ↔
      ∃ t : ℕ, t < L ∧
        e = s(c6Vertex (x + Fin.ofNat 6 t), c6Vertex (x + Fin.ofNat 6 t + 1))
  | 0, e => by simp [c6FwdPath]
  | L + 1, e => by
    rw [c6FwdPath, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, List.mem_cons,
      mem_edges_c6FwdPath_iff (x + 1) L]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ L, by rw [fin6_ofNat_zero, add_zero]⟩
      · exact ⟨t + 1, Nat.succ_lt_succ ht, by rw [fin6_succ_add]⟩
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | zero => left; rw [fin6_ofNat_zero, add_zero]
      | succ t =>
        right
        exact ⟨t, Nat.succ_lt_succ_iff.mp ht, by rw [fin6_succ_add]⟩

theorem mem_edges_c6BwdPath_iff (x : Fin 6) : ∀ (L : ℕ) (e : Sym2 (Fin 3 ⊕ Fin 3)),
    e ∈ (c6BwdPath x L).edges ↔
      ∃ t : ℕ, t < L ∧
        e = s(c6Vertex (x - Fin.ofNat 6 t), c6Vertex (x - Fin.ofNat 6 t - 1))
  | 0, e => by simp [c6BwdPath]
  | L + 1, e => by
    rw [c6BwdPath, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, List.mem_cons,
      mem_edges_c6BwdPath_iff (x - 1) L]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ L, by rw [fin6_ofNat_zero, sub_zero]⟩
      · exact ⟨t + 1, Nat.succ_lt_succ ht, by rw [fin6_succ_sub]⟩
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | zero => left; rw [fin6_ofNat_zero, sub_zero]
      | succ t =>
        right
        exact ⟨t, Nat.succ_lt_succ_iff.mp ht, by rw [fin6_succ_sub]⟩

theorem mem_edges_c6BwdPath_iff_fwd (x : Fin 6) (L : ℕ) (e : Sym2 (Fin 3 ⊕ Fin 3)) :
    e ∈ (c6BwdPath x L).edges ↔ e ∈ (c6FwdPath (x - Fin.ofNat 6 L) L).edges := by
  rw [mem_edges_c6BwdPath_iff, mem_edges_c6FwdPath_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨L - 1 - t, by omega, ?_⟩
    have h2 : L - 1 - t + (t + 1) = L := by omega
    have hc : Fin.ofNat 6 (L - 1 - t) + Fin.ofNat 6 (t + 1) = Fin.ofNat 6 L := by
      rw [← fin6_ofNat_add, h2]
    have hsub : Fin.ofNat 6 (L - 1 - t) = Fin.ofNat 6 L - 1 - Fin.ofNat 6 t := by
      calc Fin.ofNat 6 (L - 1 - t)
          = Fin.ofNat 6 L - Fin.ofNat 6 (t + 1) := eq_sub_of_add_eq hc
        _ = Fin.ofNat 6 L - 1 - Fin.ofNat 6 t := by rw [fin6_ofNat_succ]; abel
    have ha :
        x - Fin.ofNat 6 L + (Fin.ofNat 6 L - 1 - Fin.ofNat 6 t) = x - Fin.ofNat 6 t - 1 := by
      abel
    rw [hsub, Sym2.eq_swap, ha, sub_add_cancel]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨L - 1 - t, by omega, ?_⟩
    have h2 : L - 1 - t + (t + 1) = L := by omega
    have hc : Fin.ofNat 6 (L - 1 - t) + Fin.ofNat 6 (t + 1) = Fin.ofNat 6 L := by
      rw [← fin6_ofNat_add, h2]
    have hsub : Fin.ofNat 6 (L - 1 - t) = Fin.ofNat 6 L - 1 - Fin.ofNat 6 t := by
      calc Fin.ofNat 6 (L - 1 - t)
          = Fin.ofNat 6 L - Fin.ofNat 6 (t + 1) := eq_sub_of_add_eq hc
        _ = Fin.ofNat 6 L - 1 - Fin.ofNat 6 t := by rw [fin6_ofNat_succ]; abel
    have ha :
        x - (Fin.ofNat 6 L - 1 - Fin.ofNat 6 t) = x - Fin.ofNat 6 L + Fin.ofNat 6 t + 1 := by
      abel
    rw [hsub, Sym2.eq_swap, ha, add_sub_cancel_right]

private theorem c6FwdPath_congr (x : Fin 6) {a b : ℕ} (h : a = b) :
    c6FwdPath x a = (c6FwdPath x b).copy rfl (by rw [h]) := by
  subst h; rfl

private theorem c6BwdPath_congr (x : Fin 6) {a b : ℕ} (h : a = b) :
    c6BwdPath x a = (c6BwdPath x b).copy rfl (by rw [h]) := by
  subst h; rfl

private theorem c6FwdPath_congr_start {m : ℕ} (P : Matrix (Fin 3) (Fin 3) (Fin (m + 1)))
    {x₁ x₂ : Fin 6} (hx : x₁ = x₂) (L : ℕ) :
    walkAltSum P (c6FwdPath x₁ L) = walkAltSum P (c6FwdPath x₂ L) := by
  subst hx; rfl

private theorem c6BwdPath_congr_start {m : ℕ} (P : Matrix (Fin 3) (Fin 3) (Fin (m + 1)))
    {x₁ x₂ : Fin 6} (hx : x₁ = x₂) (L : ℕ) :
    walkAltSum P (c6BwdPath x₁ L) = walkAltSum P (c6BwdPath x₂ L) := by
  subst hx; rfl

theorem walkAltSum_c6FwdPath_add {m : ℕ} (P : Matrix (Fin 3) (Fin 3) (Fin (m + 1)))
    (x : Fin 6) : ∀ L₁ L₂ : ℕ,
    walkAltSum P (c6FwdPath x (L₁ + L₂)) =
      walkAltSum P (c6FwdPath x L₁) + walkAltSum P (c6FwdPath (x + Fin.ofNat 6 L₁) L₂)
  | 0, L₂ => by
    rw [c6FwdPath_congr x (Nat.zero_add L₂), walkAltSum_copy, c6FwdPath, walkAltSum_copy,
      walkAltSum_nil, zero_add, fin6_ofNat_zero, add_zero]
  | L₁ + 1, L₂ => by
    have hadd : L₁ + 1 + L₂ = (L₁ + L₂) + 1 := by omega
    have ih := walkAltSum_c6FwdPath_add P (x + 1) L₁ L₂
    have hs : walkAltSum P (c6FwdPath (x + 1 + Fin.ofNat 6 L₁) L₂) =
        walkAltSum P (c6FwdPath (x + Fin.ofNat 6 (L₁ + 1)) L₂) :=
      c6FwdPath_congr_start P (fin6_succ_add x L₁) L₂
    calc walkAltSum P (c6FwdPath x (L₁ + 1 + L₂))
        = walkAltSum P (c6FwdPath x ((L₁ + L₂) + 1)) := by
          rw [c6FwdPath_congr x hadd, walkAltSum_copy]
      _ = tannerEdgeWeight P (c6Vertex x) (c6Vertex (x + 1)) +
            walkAltSum P (c6FwdPath (x + 1) (L₁ + L₂)) := by
          rw [c6FwdPath, walkAltSum_copy, walkAltSum_cons]
      _ = (tannerEdgeWeight P (c6Vertex x) (c6Vertex (x + 1)) +
            walkAltSum P (c6FwdPath (x + 1) L₁)) +
            walkAltSum P (c6FwdPath (x + 1 + Fin.ofNat 6 L₁) L₂) := by
          rw [ih, ← add_assoc]
      _ = walkAltSum P (c6FwdPath x (L₁ + 1)) +
            walkAltSum P (c6FwdPath (x + Fin.ofNat 6 (L₁ + 1)) L₂) := by
          rw [c6FwdPath, walkAltSum_copy, walkAltSum_cons, hs]

theorem walkAltSum_c6BwdPath_add {m : ℕ} (P : Matrix (Fin 3) (Fin 3) (Fin (m + 1)))
    (x : Fin 6) : ∀ L₁ L₂ : ℕ,
    walkAltSum P (c6BwdPath x (L₁ + L₂)) =
      walkAltSum P (c6BwdPath x L₁) + walkAltSum P (c6BwdPath (x - Fin.ofNat 6 L₁) L₂)
  | 0, L₂ => by
    rw [c6BwdPath_congr x (Nat.zero_add L₂), walkAltSum_copy, c6BwdPath, walkAltSum_copy,
      walkAltSum_nil, zero_add, fin6_ofNat_zero, sub_zero]
  | L₁ + 1, L₂ => by
    have hadd : L₁ + 1 + L₂ = (L₁ + L₂) + 1 := by omega
    have ih := walkAltSum_c6BwdPath_add P (x - 1) L₁ L₂
    have hs : walkAltSum P (c6BwdPath (x - 1 - Fin.ofNat 6 L₁) L₂) =
        walkAltSum P (c6BwdPath (x - Fin.ofNat 6 (L₁ + 1)) L₂) :=
      c6BwdPath_congr_start P (fin6_succ_sub x L₁) L₂
    calc walkAltSum P (c6BwdPath x (L₁ + 1 + L₂))
        = walkAltSum P (c6BwdPath x ((L₁ + L₂) + 1)) := by
          rw [c6BwdPath_congr x hadd, walkAltSum_copy]
      _ = tannerEdgeWeight P (c6Vertex x) (c6Vertex (x - 1)) +
            walkAltSum P (c6BwdPath (x - 1) (L₁ + L₂)) := by
          rw [c6BwdPath, walkAltSum_copy, walkAltSum_cons]
      _ = (tannerEdgeWeight P (c6Vertex x) (c6Vertex (x - 1)) +
            walkAltSum P (c6BwdPath (x - 1) L₁)) +
            walkAltSum P (c6BwdPath (x - 1 - Fin.ofNat 6 L₁) L₂) := by
          rw [ih, ← add_assoc]
      _ = walkAltSum P (c6BwdPath x (L₁ + 1)) +
            walkAltSum P (c6BwdPath (x - Fin.ofNat 6 (L₁ + 1)) L₂) := by
          rw [c6BwdPath, walkAltSum_copy, walkAltSum_cons, hs]

theorem walkAltSum_c6BwdPath_eq_neg {m : ℕ} (P : Matrix (Fin 3) (Fin 3) (Fin (m + 1)))
    (x : Fin 6) : ∀ L : ℕ,
    walkAltSum P (c6BwdPath (x + Fin.ofNat 6 L) L) = -walkAltSum P (c6FwdPath x L)
  | 0 => by simp [c6BwdPath, c6FwdPath]
  | L + 1 => by
    have ih := walkAltSum_c6BwdPath_eq_neg P x L
    have hstep : walkAltSum P (c6BwdPath (x + Fin.ofNat 6 (L + 1)) 1) =
        -walkAltSum P (c6FwdPath (x + Fin.ofNat 6 L) 1) := by
      simp only [c6BwdPath, c6FwdPath, walkAltSum_copy, walkAltSum_cons, walkAltSum_nil, add_zero]
      have hx : x + Fin.ofNat 6 (L + 1) - 1 = x + Fin.ofNat 6 L := by
        rw [fin6_ofNat_succ]; abel
      have hy : x + Fin.ofNat 6 L + 1 = x + Fin.ofNat 6 (L + 1) := by
        rw [fin6_ofNat_succ]; abel
      rw [hx, hy, tannerEdgeWeight_symm]
    have hl1 : L + 1 = 1 + L := by omega
    have hl2 : L + 1 = L + 1 := rfl
    have hxsub : walkAltSum P (c6BwdPath (x + Fin.ofNat 6 (L + 1) - Fin.ofNat 6 1) L) =
        walkAltSum P (c6BwdPath (x + Fin.ofNat 6 L) L) :=
      c6BwdPath_congr_start P (by rw [fin6_ofNat_succ, fin6_ofNat_one]; abel) L
    rw [c6BwdPath_congr (x + Fin.ofNat 6 (L + 1)) hl1, walkAltSum_copy,
      walkAltSum_c6BwdPath_add, hstep, hxsub, ih,
      c6FwdPath_congr x hl2, walkAltSum_copy, walkAltSum_c6FwdPath_add]
    ring

theorem walkAltSum_c6FwdPath_six {m : ℕ} (a₁ a₂ a₃ a₄ a₅ a₆ : Fin (m + 1)) (start : Fin 6) :
    let sa : ℤ := (a₁ : ℕ) - (a₂ : ℕ) + (a₃ : ℕ) - (a₄ : ℕ) + (a₅ : ℕ) - (a₆ : ℕ)
    walkAltSum (ex12bPartA a₁ a₂ a₃ a₄ a₅ a₆) (c6FwdPath start 6) = sa := by
  have h00 : ex12bPartA a₁ a₂ a₃ a₄ a₅ a₆ 0 0 = a₁ := rfl
  have h01 : ex12bPartA a₁ a₂ a₃ a₄ a₅ a₆ 0 1 = a₂ := rfl
  have h11 : ex12bPartA a₁ a₂ a₃ a₄ a₅ a₆ 1 1 = a₃ := rfl
  have h12 : ex12bPartA a₁ a₂ a₃ a₄ a₅ a₆ 1 2 = a₄ := rfl
  have h22 : ex12bPartA a₁ a₂ a₃ a₄ a₅ a₆ 2 2 = a₅ := rfl
  have h20 : ex12bPartA a₁ a₂ a₃ a₄ a₅ a₆ 2 0 = a₆ := rfl
  fin_cases start <;>
  · simp only [c6FwdPath, walkAltSum_copy, walkAltSum_cons, walkAltSum_nil, add_zero,
      tannerEdgeWeight_inr_inl, tannerEdgeWeight_inl_inr, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Fin.ofNat_eq_cast, Nat.cast_ofNat, Fin.reduceAdd,
      c6Vertex_0, c6Vertex_1, c6Vertex_2, c6Vertex_3, c6Vertex_4, c6Vertex_5,
      h00, h01, h11, h12, h22, h20]
    ring

private theorem c6_isPath_edges_eq_fwd_or_bwd_aux :
    ∀ (L : ℕ) {u v : Fin 3 ⊕ Fin 3} (q : (tannerGraph ex12bBaseA).Walk u v),
      q.IsPath → q.length = L → 0 < L → ∀ {x y : Fin 6}, c6Vertex x = u → c6Vertex y = v →
      (y = x + Fin.ofNat 6 L ∧ ∀ e, e ∈ q.edges ↔ e ∈ (c6FwdPath x L).edges) ∨
      (y = x - Fin.ofNat 6 L ∧ ∀ e, e ∈ q.edges ↔ e ∈ (c6BwdPath x L).edges)
  | 0, _, _, _, _, hlen, _, _, _, _, _ => by omega
  | 1, u, v, q, _, hlen, _, x, y, hx, hy => by
    rcases q with _ | ⟨h0, q1⟩; · simp at hlen
    cases q1 with
    | cons _ _ => simp at hlen
    | nil =>
      subst hx; subst hy
      rcases (c6Vertex_adj_iff x y).mp h0 with rfl | hxy
      · left
        refine ⟨by rw [fin6_ofNat_one], fun e ↦ ?_⟩
        simp [c6FwdPath]
      · right
        have hy' : y = x - 1 := by
          calc y = (y + 1) - 1 := by abel
            _ = x - 1 := by rw [← hxy]
        subst hy'
        refine ⟨by rw [fin6_ofNat_one], fun e ↦ ?_⟩
        simp [c6BwdPath]
  | L + 2, u, v, q, hq, hlen, _, x, y, hx, hy => by
    rcases q with _ | ⟨h0, q1⟩; · simp at hlen
    rcases q1 with _ | ⟨h1, q2⟩; · simp at hlen
    rename_i z z₂
    subst hx; subst hy
    let x₁ := c6Vertex.symm z
    have hx₁ : c6Vertex x₁ = z := c6Vertex.apply_symm_apply z
    have h0' : (tannerGraph ex12bBaseA).Adj (c6Vertex x) (c6Vertex x₁) := hx₁ ▸ h0
    have hq1_path : (SimpleGraph.Walk.cons h1 q2).IsPath := hq.of_cons
    have hq1_len : (SimpleGraph.Walk.cons h1 q2).length = L + 1 := by
      simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega
    have ih := c6_isPath_edges_eq_fwd_or_bwd_aux (L + 1)
      (SimpleGraph.Walk.cons h1 q2) hq1_path hq1_len (by omega) hx₁ rfl
    have hnot_mem : c6Vertex x ∉ (SimpleGraph.Walk.cons h1 q2).support := by
      have hnd := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rcases (c6Vertex_adj_iff x x₁).mp h0' with hx1 | hx1
    · rcases ih with ⟨hy, he⟩ | ⟨hy, he⟩
      · left
        refine ⟨by rw [hy, hx1, fin6_ofNat_succ (L + 1)]; abel, fun e ↦ ?_⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons, he e, ← hx₁, hx1]
        conv_rhs =>
          rw [c6FwdPath, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, List.mem_cons]
      · exfalso
        have hstep1 : s(c6Vertex x₁, c6Vertex (x₁ - 1)) ∈ (SimpleGraph.Walk.cons h1 q2).edges :=
          (he s(c6Vertex x₁, c6Vertex (x₁ - 1))).mpr (by simp [c6BwdPath])
        have hx_eq : x₁ - 1 = x := by rw [hx1]; abel
        rw [hx_eq] at hstep1
        exact hnot_mem ((SimpleGraph.Walk.cons h1 q2).snd_mem_support_of_mem_edges hstep1)
    · have hx1' : x₁ = x - 1 := by
        calc x₁ = (x₁ + 1) - 1 := by abel
          _ = x - 1 := by rw [← hx1]
      rcases ih with ⟨hy, he⟩ | ⟨hy, he⟩
      · exfalso
        have hstep1 : s(c6Vertex x₁, c6Vertex (x₁ + 1)) ∈ (SimpleGraph.Walk.cons h1 q2).edges :=
          (he s(c6Vertex x₁, c6Vertex (x₁ + 1))).mpr (by simp [c6FwdPath])
        have hx_eq : x₁ + 1 = x := hx1.symm
        rw [hx_eq] at hstep1
        exact hnot_mem ((SimpleGraph.Walk.cons h1 q2).snd_mem_support_of_mem_edges hstep1)
      · right
        refine ⟨by rw [hy, hx1', fin6_ofNat_succ (L + 1)]; abel, fun e ↦ ?_⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons, he e, ← hx₁, hx1']
        conv_rhs =>
          rw [c6BwdPath, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, List.mem_cons]

theorem c6_isPath_edges_eq_fwd_or_bwd (L : ℕ) {x y : Fin 6}
    (q : (tannerGraph ex12bBaseA).Walk (c6Vertex x) (c6Vertex y))
    (hq : q.IsPath) (hlen : q.length = L) (hpos : 0 < L) :
    (y = x + Fin.ofNat 6 L ∧ ∀ e, e ∈ q.edges ↔ e ∈ (c6FwdPath x L).edges) ∨
    (y = x - Fin.ofNat 6 L ∧ ∀ e, e ∈ q.edges ↔ e ∈ (c6BwdPath x L).edges) :=
  c6_isPath_edges_eq_fwd_or_bwd_aux L q hq hlen hpos rfl rfl

end C6AndK2Graph

section C6K2Cycles

private def k2StepBox (x : Fin 6) (b : Fin 2) :
    ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)).Walk
      (c6Vertex x, k2Vertex b) (c6Vertex x, k2Vertex (b + 1)) :=
  .cons (SimpleGraph.boxProd_adj_right.mpr (k2_step b)) .nil

private theorem k2StepBox_ofBoxProdLeft (x : Fin 6) (b : Fin 2) :
    (k2StepBox x b).ofBoxProdLeft = .nil := by
  have h : k2StepBox x b = (SimpleGraph.Walk.cons (k2_step b) .nil).boxProdRight
      (tannerGraph ex12bBaseA) (c6Vertex x) := rfl
  rw [h, ofBoxProdLeft_boxProdRight]

private theorem k2StepBox_ofBoxProdRight (x : Fin 6) (b : Fin 2) :
    (k2StepBox x b).ofBoxProdRight = .cons (k2_step b) .nil := by
  rw [k2StepBox, ofBoxProdRight_cons_right _ (k2_step b)]
  rfl

@[simp]
private theorem k2StepBox_length (x : Fin 6) (b : Fin 2) : (k2StepBox x b).length = 1 := rfl

private theorem walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : w.support = u :: w.support.tail := by
  cases w <;> rfl

private theorem support_boxProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} (w : G.Walk a₁ a₂) :
    (w.boxProdLeft H b).support = w.support.map (fun a ↦ (a, b)) := by
  induction w with
  | nil => rfl
  | @cons u v _ h rest ih =>
    change (u, b) :: (rest.boxProdLeft H b).support = _
    rw [ih]; rfl

private theorem edges_boxProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} (w : G.Walk a₁ a₂) :
    (w.boxProdLeft H b).edges = w.edges.map (Sym2.map fun a ↦ (a, b)) := by
  induction w with
  | nil => rfl
  | @cons u v _ h rest ih =>
    change s((u, b), (v, b)) :: (rest.boxProdLeft H b).edges = _
    rw [ih]; rfl

private theorem length_boxProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} (w : G.Walk a₁ a₂) :
    (w.boxProdLeft H b).length = w.length :=
  SimpleGraph.Walk.length_map _ _

private theorem mem_edges_boxProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (b : W) {a₁ a₂ : V} (w : G.Walk a₁ a₂) (e : Sym2 (V × W)) :
    e ∈ (w.boxProdLeft H b).edges ↔
      ∃ e₀ ∈ w.edges, Sym2.map (fun a ↦ (a, b)) e₀ = e := by
  rw [edges_boxProdLeft, List.mem_map]

private theorem walkAltSum_k2Step_pair {m : ℕ} (Pb : Matrix (Fin 1) (Fin 1) (Fin (m + 1))) :
    walkAltSum Pb (.cons (k2_step 0) .nil) +
      (0 + walkAltSum Pb (.cons (k2_step 1) .nil)) = 0 := by
  rw [walkAltSum_cons, walkAltSum_nil, add_zero, walkAltSum_cons, walkAltSum_nil, add_zero]
  have h01 : k2Vertex (0 + 1 : Fin 2) = Sum.inl 0 := rfl
  have h11 : k2Vertex (1 + 1 : Fin 2) = Sum.inr 0 := rfl
  rw [k2Vertex_0, k2Vertex_1, h01, h11, tannerEdgeWeight_symm]
  ring

private theorem c6FwdPath_support (x : Fin 6) : ∀ L : ℕ,
    (c6FwdPath x L).support = (List.range (L + 1)).map fun t ↦ c6Vertex (x + Fin.ofNat 6 t)
  | 0 => by simp [c6FwdPath]
  | L + 1 => by
    rw [c6FwdPath, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      c6FwdPath_support (x + 1) L]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, fin6_ofNat_zero, add_zero]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    rw [fin6_succ_add]

private theorem c6BwdPath_support (x : Fin 6) : ∀ L : ℕ,
    (c6BwdPath x L).support = (List.range (L + 1)).map fun t ↦ c6Vertex (x - Fin.ofNat 6 t)
  | 0 => by simp [c6BwdPath]
  | L + 1 => by
    rw [c6BwdPath, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      c6BwdPath_support (x - 1) L]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, fin6_ofNat_zero, sub_zero]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    rw [fin6_succ_sub]

private theorem fin6_ofNat_injOn_lt_six {a b : ℕ} (ha : a < 6) (hb : b < 6)
    (heq : Fin.ofNat 6 a = Fin.ofNat 6 b) : a = b := by
  have hval := congrArg Fin.val heq
  simpa [Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval

private theorem c6FwdPath_support_nodup (x : Fin 6) {L : ℕ} (hL : L < 6) :
    (c6FwdPath x L).support.Nodup := by
  rw [c6FwdPath_support]
  refine List.Nodup.map_on (fun a ha b hb heq ↦ ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  exact fin6_ofNat_injOn_lt_six (by omega) (by omega)
    (add_left_cancel (c6Vertex.injective heq))

private theorem c6BwdPath_support_nodup (x : Fin 6) {L : ℕ} (hL : L < 6) :
    (c6BwdPath x L).support.Nodup := by
  rw [c6BwdPath_support]
  refine List.Nodup.map_on (fun a ha b hb heq ↦ ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  have hsub : x - Fin.ofNat 6 a = x - Fin.ofNat 6 b := c6Vertex.injective heq
  have hfin : Fin.ofNat 6 a = Fin.ofNat 6 b := by
    calc Fin.ofNat 6 a = x - (x - Fin.ofNat 6 a) := by abel
      _ = x - (x - Fin.ofNat 6 b) := by rw [hsub]
      _ = Fin.ofNat 6 b := by abel
  exact fin6_ofNat_injOn_lt_six (by omega) (by omega) hfin

private theorem boxK2_cycle_support_tail_nodup {u₀ u₁ : Fin 3 ⊕ Fin 3}
    (p₀ : (tannerGraph ex12bBaseA).Walk u₀ u₁) (hp₀ : p₀.support.Nodup)
    (p₁ : (tannerGraph ex12bBaseA).Walk u₁ u₀) (hp₁ : p₁.support.Nodup) :
    let q₀ := p₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)
    let q₁ := p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)
    (q₀.support.tail ++ q₁.support ++ [(u₀, k2Vertex 0)]).Nodup := by
  intro q₀ q₁
  have hq0 : q₀.support.Nodup := by
    rw [support_boxProdLeft]
    exact hp₀.map (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  have hq1 : q₁.support.Nodup := by
    rw [support_boxProdLeft]
    exact hp₁.map (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  have hdisj : List.Disjoint q₀.support q₁.support := by
    intro v hv0 hv1
    rw [support_boxProdLeft, List.mem_map] at hv0 hv1
    rcases hv0 with ⟨_, _, rfl⟩
    rcases hv1 with ⟨_, _, heq⟩
    exact absurd (k2Vertex.injective (Prod.ext_iff.mp heq).2) (by decide)
  have hnod : (q₀.support ++ q₁.support).Nodup :=
    List.nodup_append.mpr ⟨hq0, hq1, List.disjoint_iff_ne.mp hdisj⟩
  have hhead : q₀.support = (u₀, k2Vertex 0) :: q₀.support.tail := walk_support_eq_cons q₀
  have hperm : List.Perm (q₀.support.tail ++ q₁.support ++ [(u₀, k2Vertex 0)])
      (q₀.support ++ q₁.support) := by
    rw [List.append_assoc]
    exact ((List.perm_append_singleton (u₀, k2Vertex 0) q₁.support).append_left _).trans
      (List.perm_middle.trans (by rw [← List.cons_append, ← hhead]))
  exact hperm.nodup_iff.mpr hnod

/-- The `6` rigid `P₄ × K₂` simple 8-cycles in `C₆ □ K₂` (`i : Fin 6`). -/
def c6k2RigidBoxWalk (i : Fin 6) :
    ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)).Walk
      (c6Vertex i, k2Vertex 0) (c6Vertex i, k2Vertex 0) :=
  ((c6FwdPath i 3).boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
    ((k2StepBox (i + Fin.ofNat 6 3) 0).append
      ((((c6BwdPath (i + Fin.ofNat 6 3) 3).copy rfl
        (congrArg c6Vertex (by abel))).boxProdLeft
          (tannerGraph ex12bBaseB) (k2Vertex 1)).append
        (k2StepBox i 1)))

@[simp]
theorem c6k2RigidBoxWalk_length (i : Fin 6) : (c6k2RigidBoxWalk i).length = 8 := by
  rw [c6k2RigidBoxWalk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.length_append, length_boxProdLeft, c6FwdPath_length, k2StepBox_length,
    length_boxProdLeft, SimpleGraph.Walk.length_copy, c6BwdPath_length, k2StepBox_length]

theorem c6k2RigidBoxWalk_isCycle (i : Fin 6) : (c6k2RigidBoxWalk i).IsCycle := by
  refine isCycle_of_three_le_length_nodup _ (by simp) ?_
  let p₀ := c6FwdPath i 3
  let p₁ := (c6BwdPath (i + Fin.ofNat 6 3) 3).copy rfl (congrArg c6Vertex (by abel))
  let q₀ := p₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)
  let q₁ := p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)
  have hsup : (c6k2RigidBoxWalk i).support =
      q₀.support ++ q₁.support ++ [(c6Vertex i, k2Vertex 0)] := by
    change (q₀.append ((k2StepBox (i + Fin.ofNat 6 3) 0).append
      (q₁.append (k2StepBox i 1)))).support = _
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_append]
    simp only [k2StepBox, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons, List.cons_append, List.nil_append, List.append_assoc]
    rw [walk_support_eq_cons q₁]
    rfl
  have hhead : q₀.support = (c6Vertex i, k2Vertex 0) :: q₀.support.tail :=
    walk_support_eq_cons q₀
  have htail : (c6k2RigidBoxWalk i).support.tail =
      q₀.support.tail ++ q₁.support ++ [(c6Vertex i, k2Vertex 0)] := by
    conv_lhs =>
      rw [hsup, List.append_assoc, hhead, List.cons_append, List.tail_cons, ← List.append_assoc]
  rw [htail]
  exact boxK2_cycle_support_tail_nodup p₀ (c6FwdPath_support_nodup i (by omega))
    p₁ (by simpa [p₁] using c6BwdPath_support_nodup (i + Fin.ofNat 6 3) (by omega))

theorem c6k2RigidBoxWalk_altSum_eq_zero {m : ℕ} (i : Fin 6)
    (Pa : Matrix (Fin 3) (Fin 3) (Fin (m + 1))) (Pb : Matrix (Fin 1) (Fin 1) (Fin (m + 1))) :
    walkAltSum (hgpPartition m Pa Pb) (ofBoxWalk (c6k2RigidBoxWalk i)) = 0 := by
  rw [walkAltSum_ofBoxWalk]
  have hL : (c6k2RigidBoxWalk i).ofBoxProdLeft =
      (c6FwdPath i 3).append ((SimpleGraph.Walk.nil).append
        (((c6BwdPath (i + Fin.ofNat 6 3) 3).copy rfl (congrArg c6Vertex (by abel))).append
          .nil)) := by
    simp [c6k2RigidBoxWalk, ofBoxProdLeft_append, SimpleGraph.Walk.ofBoxProdLeft_boxProdLeft,
      k2StepBox_ofBoxProdLeft]
  have hR : (c6k2RigidBoxWalk i).ofBoxProdRight =
      SimpleGraph.Walk.nil.append ((SimpleGraph.Walk.cons (k2_step 0) .nil).append
        (SimpleGraph.Walk.nil.append (SimpleGraph.Walk.cons (k2_step 1) .nil))) := by
    simp [c6k2RigidBoxWalk, ofBoxProdRight_append, ofBoxProdRight_boxProdLeft,
      k2StepBox_ofBoxProdRight]
  have hwL : walkAltSum Pa (c6k2RigidBoxWalk i).ofBoxProdLeft = 0 := by
    rw [hL, walkAltSum_append, walkAltSum_append, walkAltSum_append, walkAltSum_nil,
      walkAltSum_nil, zero_add, add_zero, walkAltSum_copy, walkAltSum_c6BwdPath_eq_neg]
    ring
  have hwR : walkAltSum Pb (c6k2RigidBoxWalk i).ofBoxProdRight = 0 := by
    rw [hR, walkAltSum_append, walkAltSum_nil, zero_add, walkAltSum_append,
      walkAltSum_append, walkAltSum_nil]
    exact walkAltSum_k2Step_pair Pb
  rw [hwL, hwR, add_zero]

/-- Unoriented simple 8-cycle for `c6k2RigidBoxWalk i`. -/
def c6k2RigidSimple (i : Fin 6) :
    SimpleGraph.SimpleCycle ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)) :=
  SimpleGraph.SimpleCycle.ofWalk (c6k2RigidBoxWalk i) (c6k2RigidBoxWalk_isCycle i)

theorem c6k2RigidSimple_def (i : Fin 6) :
    c6k2RigidSimple i =
      SimpleGraph.SimpleCycle.ofWalk (c6k2RigidBoxWalk i) (c6k2RigidBoxWalk_isCycle i) := by
  rfl

@[simp]
theorem c6k2RigidSimple_length (i : Fin 6) : (c6k2RigidSimple i).length = 8 := by
  simp [c6k2RigidSimple]

theorem mem_edges_c6k2RigidSimple_iff (i : Fin 6)
    (e : Sym2 ((Fin 3 ⊕ Fin 3) × (Fin 1 ⊕ Fin 1))) :
    e ∈ (c6k2RigidSimple i).edges ↔
      (∃ t : ℕ, t < 3 ∧
        e = s((c6Vertex (i + Fin.ofNat 6 t), k2Vertex 0),
          (c6Vertex (i + Fin.ofNat 6 t + 1), k2Vertex 0))) ∨
      (∃ t : ℕ, t < 3 ∧
        e = s((c6Vertex (i + Fin.ofNat 6 t), k2Vertex 1),
          (c6Vertex (i + Fin.ofNat 6 t + 1), k2Vertex 1))) ∨
      e = s((c6Vertex i, k2Vertex 0), (c6Vertex i, k2Vertex 1)) ∨
      e = s((c6Vertex (i + Fin.ofNat 6 3), k2Vertex 0),
        (c6Vertex (i + Fin.ofNat 6 3), k2Vertex 1)) := by
  rw [c6k2RigidSimple, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, c6k2RigidBoxWalk,
    SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append]
  simp only [List.mem_append, mem_edges_boxProdLeft, SimpleGraph.Walk.edges_copy,
    k2StepBox, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨e₀, he₀, rfl⟩ | he₀ | ⟨e₀, he₀, rfl⟩ | he₀)
    · rw [mem_edges_c6FwdPath_iff] at he₀
      rcases he₀ with ⟨t, ht, rfl⟩
      exact Or.inl ⟨t, ht, rfl⟩
    · rw [he₀]
      exact Or.inr (Or.inr (Or.inr rfl))
    · have hsub : i + Fin.ofNat 6 3 - Fin.ofNat 6 3 = i := by abel
      have he₀' := (mem_edges_c6BwdPath_iff_fwd (i + Fin.ofNat 6 3) 3 e₀).mp he₀
      rw [hsub, mem_edges_c6FwdPath_iff] at he₀'
      rcases he₀' with ⟨t, ht, rfl⟩
      exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
    · rw [he₀, Sym2.eq_swap]
      exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl)
    · left
      exact ⟨_, (mem_edges_c6FwdPath_iff i 3 _).mpr ⟨t, ht, rfl⟩, rfl⟩
    · right; right; left
      have hsub : i + Fin.ofNat 6 3 - Fin.ofNat 6 3 = i := by abel
      have hb : s(c6Vertex (i + Fin.ofNat 6 t), c6Vertex (i + Fin.ofNat 6 t + 1)) ∈
          (c6BwdPath (i + Fin.ofNat 6 3) 3).edges := by
        rw [mem_edges_c6BwdPath_iff_fwd, hsub, mem_edges_c6FwdPath_iff]
        exact ⟨t, ht, rfl⟩
      exact ⟨_, hb, rfl⟩
    · right; right; right
      exact Sym2.eq_swap
    · right; left; rfl

theorem c6k2RigidSimple_injective : Function.Injective c6k2RigidSimple := by
  intro i j hij
  have hv : s((c6Vertex i, k2Vertex 0), (c6Vertex i, k2Vertex 1)) ∈
      (c6k2RigidSimple j).edges := by
    rw [← hij, mem_edges_c6k2RigidSimple_iff]
    exact Or.inr (Or.inr (Or.inl rfl))
  rw [mem_edges_c6k2RigidSimple_iff] at hv
  rcases hv with ⟨t, _, heq⟩ | ⟨t, _, heq⟩ | heq | heq
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      exact absurd (k2Vertex.injective (Prod.ext_iff.mp h2).2) (by decide)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact c6Vertex.injective (Prod.ext_iff.mp h1).1
    · exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)
  · rw [Sym2.eq_iff] at heq
    have hij3 : i = j + Fin.ofNat 6 3 := by
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact c6Vertex.injective (Prod.ext_iff.mp h1).1
      · exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)
    subst hij3
    have hh : s((c6Vertex (j + Fin.ofNat 6 3), k2Vertex 0),
        (c6Vertex (j + Fin.ofNat 6 3 + 1), k2Vertex 0)) ∈ (c6k2RigidSimple j).edges := by
      rw [← hij, mem_edges_c6k2RigidSimple_iff]
      exact Or.inl ⟨0, by omega, by rw [fin6_ofNat_zero, add_zero]⟩
    rw [mem_edges_c6k2RigidSimple_iff] at hh
    rcases hh with ⟨t, ht, heq'⟩ | ⟨_, _, heq'⟩ | heq' | heq'
    · rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hfin : Fin.ofNat 6 t = Fin.ofNat 6 3 := by
          have := c6Vertex.injective (Prod.ext_iff.mp h1).1
          exact add_left_cancel this.symm
        exact absurd (fin6_ofNat_injOn_lt_six (by omega) (by omega) hfin) (by omega)
      · have hx1 : j + Fin.ofNat 6 t + 1 = j + Fin.ofNat 6 3 :=
          (c6Vertex.injective (Prod.ext_iff.mp h1).1).symm
        have hx2 : j + Fin.ofNat 6 t = j + Fin.ofNat 6 3 + 1 :=
          (c6Vertex.injective (Prod.ext_iff.mp h2).1).symm
        have h1' : Fin.ofNat 6 t + 1 = Fin.ofNat 6 3 := by
          rw [add_assoc] at hx1; exact add_left_cancel hx1
        have h2' : Fin.ofNat 6 t = Fin.ofNat 6 3 + 1 := by
          rw [add_assoc] at hx2; exact add_left_cancel hx2
        have h20 : (2 : Fin 6) = 0 := by
          calc (2 : Fin 6) = (Fin.ofNat 6 t + 1) - (Fin.ofNat 6 t - 1) := by abel
            _ = Fin.ofNat 6 3 - ((Fin.ofNat 6 3 + 1) - 1) := by rw [h1', h2']
            _ = 0 := by abel
        exact absurd h20 (by decide)
    · rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)
    · rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp (by first | exact h2 | exact h1)).2)
          (by decide)
    · rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp (by first | exact h2 | exact h1)).2)
          (by decide)


/-- The `30 = 5 × 6` flexible `(k + 1, 5 - k)` simple 8-cycles in `C₆ □ K₂`. -/
def c6k2FlexBoxWalk (k : Fin 5) (start : Fin 6) :
    ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)).Walk
      (c6Vertex start, k2Vertex 0) (c6Vertex start, k2Vertex 0) :=
  ((c6FwdPath start (k.val + 1)).boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)).append
    ((k2StepBox (start + Fin.ofNat 6 (k.val + 1)) 0).append
      ((((c6FwdPath (start + Fin.ofNat 6 (k.val + 1)) (5 - k.val)).copy rfl
        (congrArg c6Vertex (by
          have hk : (k.val + 1) + (5 - k.val) = 6 := by omega
          rw [add_assoc, ← fin6_ofNat_add, hk, show Fin.ofNat 6 6 = 0 by decide,
            add_zero]))).boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)).append
        (k2StepBox start 1)))

@[simp]
theorem c6k2FlexBoxWalk_length (k : Fin 5) (start : Fin 6) :
    (c6k2FlexBoxWalk k start).length = 8 := by
  rw [c6k2FlexBoxWalk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.length_append, length_boxProdLeft, c6FwdPath_length, k2StepBox_length,
    length_boxProdLeft, SimpleGraph.Walk.length_copy, c6FwdPath_length, k2StepBox_length]
  omega

theorem c6k2FlexBoxWalk_isCycle (k : Fin 5) (start : Fin 6) :
    (c6k2FlexBoxWalk k start).IsCycle := by
  refine isCycle_of_three_le_length_nodup _ (by simp) ?_
  let p₀ := c6FwdPath start (k.val + 1)
  let p₁ := (c6FwdPath (start + Fin.ofNat 6 (k.val + 1)) (5 - k.val)).copy rfl
    (congrArg c6Vertex (by
      have hk : (k.val + 1) + (5 - k.val) = 6 := by omega
      rw [add_assoc, ← fin6_ofNat_add, hk, show Fin.ofNat 6 6 = 0 by decide, add_zero]))
  let q₀ := p₀.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 0)
  let q₁ := p₁.boxProdLeft (tannerGraph ex12bBaseB) (k2Vertex 1)
  have hsup : (c6k2FlexBoxWalk k start).support =
      q₀.support ++ q₁.support ++ [(c6Vertex start, k2Vertex 0)] := by
    change (q₀.append ((k2StepBox (start + Fin.ofNat 6 (k.val + 1)) 0).append
      (q₁.append (k2StepBox start 1)))).support = _
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_append]
    simp only [k2StepBox, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons, List.cons_append, List.nil_append, List.append_assoc]
    rw [walk_support_eq_cons q₁]
    rfl
  have hhead : q₀.support = (c6Vertex start, k2Vertex 0) :: q₀.support.tail :=
    walk_support_eq_cons q₀
  have htail : (c6k2FlexBoxWalk k start).support.tail =
      q₀.support.tail ++ q₁.support ++ [(c6Vertex start, k2Vertex 0)] := by
    conv_lhs =>
      rw [hsup, List.append_assoc, hhead, List.cons_append, List.tail_cons, ← List.append_assoc]
  rw [htail]
  exact boxK2_cycle_support_tail_nodup p₀ (c6FwdPath_support_nodup start (by omega))
    p₁ (by simpa [p₁] using c6FwdPath_support_nodup (start + Fin.ofNat 6 (k.val + 1)) (by omega))

theorem c6k2FlexBoxWalk_ofBoxProdLeft_eq (k : Fin 5) (start : Fin 6) :
    (c6k2FlexBoxWalk k start).ofBoxProdLeft =
      (c6FwdPath start (k.val + 1)).append ((SimpleGraph.Walk.nil).append
        (((c6FwdPath (start + Fin.ofNat 6 (k.val + 1)) (5 - k.val)).copy rfl
          (congrArg c6Vertex (by
            have hk : (k.val + 1) + (5 - k.val) = 6 := by omega
            rw [add_assoc, ← fin6_ofNat_add, hk,
              show Fin.ofNat 6 6 = 0 by decide, add_zero]))).append .nil)) := by
  simp [c6k2FlexBoxWalk, ofBoxProdLeft_append, SimpleGraph.Walk.ofBoxProdLeft_boxProdLeft,
    k2StepBox_ofBoxProdLeft]

theorem c6k2FlexBoxWalk_ofBoxProdRight_eq (k : Fin 5) (start : Fin 6) :
    (c6k2FlexBoxWalk k start).ofBoxProdRight =
      SimpleGraph.Walk.nil.append ((SimpleGraph.Walk.cons (k2_step 0) .nil).append
        (SimpleGraph.Walk.nil.append (SimpleGraph.Walk.cons (k2_step 1) .nil))) := by
  simp [c6k2FlexBoxWalk, ofBoxProdRight_append, ofBoxProdRight_boxProdLeft,
    k2StepBox_ofBoxProdRight]

theorem c6k2FlexBoxWalk_altSum_eq_six {m : ℕ} (k : Fin 5) (start : Fin 6)
    (Pa : Matrix (Fin 3) (Fin 3) (Fin (m + 1))) (Pb : Matrix (Fin 1) (Fin 1) (Fin (m + 1))) :
    walkAltSum (hgpPartition m Pa Pb) (ofBoxWalk (c6k2FlexBoxWalk k start)) =
      walkAltSum Pa (c6FwdPath start 6) := by
  rw [walkAltSum_ofBoxWalk]
  have hwL : walkAltSum Pa (c6k2FlexBoxWalk k start).ofBoxProdLeft =
      walkAltSum Pa (c6FwdPath start 6) := by
    rw [c6k2FlexBoxWalk_ofBoxProdLeft_eq, walkAltSum_append, walkAltSum_append, walkAltSum_append,
      walkAltSum_nil, walkAltSum_nil, zero_add, add_zero, walkAltSum_copy,
      ← walkAltSum_c6FwdPath_add, show (k.val + 1) + (5 - k.val) = 6 by omega]
  have hwR : walkAltSum Pb (c6k2FlexBoxWalk k start).ofBoxProdRight = 0 := by
    rw [c6k2FlexBoxWalk_ofBoxProdRight_eq, walkAltSum_append, walkAltSum_nil, zero_add,
      walkAltSum_append, walkAltSum_append, walkAltSum_nil]
    exact walkAltSum_k2Step_pair Pb
  rw [hwL, hwR, add_zero]

theorem c6k2FlexBoxWalk_altSum_ex12b {m : ℕ} (k : Fin 5) (start : Fin 6)
    (a₁ a₂ a₃ a₄ a₅ a₆ b : Fin (m + 1)) :
    let sa : ℤ := (a₁ : ℕ) - (a₂ : ℕ) + (a₃ : ℕ) - (a₄ : ℕ) + (a₅ : ℕ) - (a₆ : ℕ)
    walkAltSum (hgpPartition m (ex12bPartA a₁ a₂ a₃ a₄ a₅ a₆) (ex12bPartB b))
      (ofBoxWalk (c6k2FlexBoxWalk k start)) = sa := by
  rw [c6k2FlexBoxWalk_altSum_eq_six, walkAltSum_c6FwdPath_six]

/-- Unoriented simple 8-cycle for `c6k2FlexBoxWalk k start`. -/
def c6k2FlexSimple (k : Fin 5) (start : Fin 6) :
    SimpleGraph.SimpleCycle ((tannerGraph ex12bBaseA) □ (tannerGraph ex12bBaseB)) :=
  SimpleGraph.SimpleCycle.ofWalk (c6k2FlexBoxWalk k start) (c6k2FlexBoxWalk_isCycle k start)

theorem c6k2FlexSimple_def (k : Fin 5) (start : Fin 6) :
    c6k2FlexSimple k start =
      SimpleGraph.SimpleCycle.ofWalk (c6k2FlexBoxWalk k start)
        (c6k2FlexBoxWalk_isCycle k start) := by
  rfl

@[simp]
theorem c6k2FlexSimple_length (k : Fin 5) (start : Fin 6) :
    (c6k2FlexSimple k start).length = 8 := by
  simp [c6k2FlexSimple]

theorem mem_edges_c6k2FlexSimple_iff (k : Fin 5) (start : Fin 6)
    (e : Sym2 ((Fin 3 ⊕ Fin 3) × (Fin 1 ⊕ Fin 1))) :
    e ∈ (c6k2FlexSimple k start).edges ↔
      (∃ t : ℕ, t < k.val + 1 ∧
        e = s((c6Vertex (start + Fin.ofNat 6 t), k2Vertex 0),
          (c6Vertex (start + Fin.ofNat 6 t + 1), k2Vertex 0))) ∨
      (∃ t : ℕ, t < 5 - k.val ∧
        e = s((c6Vertex (start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t), k2Vertex 1),
          (c6Vertex (start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t + 1), k2Vertex 1))) ∨
      e = s((c6Vertex start, k2Vertex 0), (c6Vertex start, k2Vertex 1)) ∨
      e = s((c6Vertex (start + Fin.ofNat 6 (k.val + 1)), k2Vertex 0),
        (c6Vertex (start + Fin.ofNat 6 (k.val + 1)), k2Vertex 1)) := by
  rw [c6k2FlexSimple, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, c6k2FlexBoxWalk,
    SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append]
  simp only [List.mem_append, mem_edges_boxProdLeft, SimpleGraph.Walk.edges_copy,
    k2StepBox, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨e₀, he₀, rfl⟩ | he₀ | ⟨e₀, he₀, rfl⟩ | he₀)
    · rw [mem_edges_c6FwdPath_iff] at he₀
      rcases he₀ with ⟨t, ht, rfl⟩
      exact Or.inl ⟨t, ht, rfl⟩
    · rw [he₀]
      exact Or.inr (Or.inr (Or.inr rfl))
    · rw [mem_edges_c6FwdPath_iff] at he₀
      rcases he₀ with ⟨t, ht, rfl⟩
      exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
    · rw [he₀, Sym2.eq_swap]
      exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl)
    · left
      exact ⟨_, (mem_edges_c6FwdPath_iff start (k.val + 1) _).mpr ⟨t, ht, rfl⟩, rfl⟩
    · right; right; left
      exact ⟨_, (mem_edges_c6FwdPath_iff (start + Fin.ofNat 6 (k.val + 1)) (5 - k.val) _).mpr
        ⟨t, ht, rfl⟩, rfl⟩
    · right; right; right
      exact Sym2.eq_swap
    · right; left; rfl

theorem c6k2FlexSimple_injective :
    Function.Injective (fun p : Fin 5 × Fin 6 ↦ c6k2FlexSimple p.1 p.2) := by
  rintro ⟨k, start⟩ ⟨k', start'⟩ hij
  dsimp only at hij
  have hv : s((c6Vertex start, k2Vertex 0), (c6Vertex start, k2Vertex 1)) ∈
      (c6k2FlexSimple k' start').edges := by
    rw [← hij, mem_edges_c6k2FlexSimple_iff]
    exact Or.inr (Or.inr (Or.inl rfl))
  rw [mem_edges_c6k2FlexSimple_iff] at hv
  have hstart : start = start' := by
    rcases hv with ⟨t, _, heq⟩ | ⟨t, _, heq⟩ | heq | heq
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp h2).2) (by decide)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact c6Vertex.injective (Prod.ext_iff.mp h1).1
      · exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)
    · rw [Sym2.eq_iff] at heq
      have hmid : start = start' + Fin.ofNat 6 (k'.val + 1) := by
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact c6Vertex.injective (Prod.ext_iff.mp h1).1
        · exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)
      have hh : s((c6Vertex start, k2Vertex 0), (c6Vertex (start + 1), k2Vertex 0)) ∈
          (c6k2FlexSimple k' start').edges := by
        rw [← hij, mem_edges_c6k2FlexSimple_iff]
        exact Or.inl ⟨0, Nat.zero_lt_succ k.val, by rw [fin6_ofNat_zero, add_zero]⟩
      rw [mem_edges_c6k2FlexSimple_iff] at hh
      rcases hh with ⟨t, ht, heq'⟩ | ⟨_, _, heq'⟩ | heq' | heq'
      · rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hx := c6Vertex.injective (Prod.ext_iff.mp h1).1
          rw [hmid] at hx
          exact absurd (fin6_ofNat_injOn_lt_six (by omega) (by omega)
            (add_left_cancel hx.symm)) (by omega)
        · have hx1 := c6Vertex.injective (Prod.ext_iff.mp h1).1
          have hx2 := c6Vertex.injective (Prod.ext_iff.mp h2).1
          rw [hmid] at hx1 hx2
          have h1' : Fin.ofNat 6 (k'.val + 1) = Fin.ofNat 6 t + 1 := by
            rw [add_assoc] at hx1; exact add_left_cancel hx1
          have h2' : Fin.ofNat 6 (k'.val + 1) + 1 = Fin.ofNat 6 t := by
            rw [add_assoc] at hx2; exact add_left_cancel hx2
          have h20 : (2 : Fin 6) = 0 := by
            calc (2 : Fin 6) = (Fin.ofNat 6 t + 1) - (Fin.ofNat 6 t - 1) := by abel
              _ = Fin.ofNat 6 (k'.val + 1) - ((Fin.ofNat 6 (k'.val + 1) + 1) - 1) := by
                  rw [← h1', ← h2']
              _ = 0 := by abel
          exact absurd h20 (by decide)
      · rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)
      · rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
          exact absurd (k2Vertex.injective (Prod.ext_iff.mp (by first | exact h2 | exact h1)).2)
            (by decide)
      · rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
          exact absurd (k2Vertex.injective (Prod.ext_iff.mp (by first | exact h2 | exact h1)).2)
            (by decide)
  subst hstart
  have hv2 : s((c6Vertex (start + Fin.ofNat 6 (k.val + 1)), k2Vertex 0),
      (c6Vertex (start + Fin.ofNat 6 (k.val + 1)), k2Vertex 1)) ∈
      (c6k2FlexSimple k' start).edges := by
    rw [← hij, mem_edges_c6k2FlexSimple_iff]
    exact Or.inr (Or.inr (Or.inr rfl))
  rw [mem_edges_c6k2FlexSimple_iff] at hv2
  rcases hv2 with ⟨t, _, heq⟩ | ⟨t, _, heq⟩ | heq | heq
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      exact absurd (k2Vertex.injective (Prod.ext_iff.mp h2).2) (by decide)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h0 := add_left_cancel (c6Vertex.injective (Prod.ext_iff.mp h1).1 |>.trans
        (by rw [add_zero]))
      have : Fin.ofNat 6 (k.val + 1) = Fin.ofNat 6 0 := h0
      exact absurd (fin6_ofNat_injOn_lt_six (by omega) (by omega) this) (by omega)
    · exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hfin := add_left_cancel (c6Vertex.injective (Prod.ext_iff.mp h1).1)
      have hkval := fin6_ofNat_injOn_lt_six (by omega) (by omega) hfin
      refine Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    · exact absurd (k2Vertex.injective (Prod.ext_iff.mp h1).2) (by decide)

theorem c6k2RigidSimple_ne_c6k2FlexSimple (i : Fin 6) (k : Fin 5) (start : Fin 6) :
    c6k2RigidSimple i ≠ c6k2FlexSimple k start := by
  intro h
  have h0 : s((c6Vertex i, k2Vertex 0), (c6Vertex (i + 1), k2Vertex 0)) ∈
      (c6k2FlexSimple k start).edges := by
    rw [← h, mem_edges_c6k2RigidSimple_iff]
    exact Or.inl ⟨0, by omega, by rw [fin6_ofNat_zero, add_zero]⟩
  have h1 : s((c6Vertex i, k2Vertex 1), (c6Vertex (i + 1), k2Vertex 1)) ∈
      (c6k2FlexSimple k start).edges := by
    rw [← h, mem_edges_c6k2RigidSimple_iff]
    exact Or.inr (Or.inl ⟨0, by omega, by rw [fin6_ofNat_zero, add_zero]⟩)
  rw [mem_edges_c6k2FlexSimple_iff] at h0 h1
  have ht0 : ∃ t₀ : ℕ, t₀ < k.val + 1 ∧ i = start + Fin.ofNat 6 t₀ := by
    rcases h0 with ⟨t₀, ht₀, heq⟩ | ⟨_, _, heq⟩ | heq | heq
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact ⟨t₀, ht₀, c6Vertex.injective (Prod.ext_iff.mp ha).1⟩
      · have h20 : (2 : Fin 6) = 0 := by
          have ha' : i = start + Fin.ofNat 6 t₀ + 1 :=
            c6Vertex.injective (Prod.ext_iff.mp ha).1
          have hb' : i + 1 = start + Fin.ofNat 6 t₀ :=
            c6Vertex.injective (Prod.ext_iff.mp hb).1
          calc (2 : Fin 6) = (i + 1) - (i - 1) := by abel
            _ = (start + Fin.ofNat 6 t₀) - (start + Fin.ofNat 6 t₀ + 1 - 1) := by rw [hb', ha']
            _ = 0 := by abel
        exact absurd h20 (by decide)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp ha).2) (by decide)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hb⟩ | ⟨ha, _⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp (by first | exact hb | exact ha)).2)
          (by decide)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hb⟩ | ⟨ha, _⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp (by first | exact hb | exact ha)).2)
          (by decide)
  have ht1 : ∃ t₁ : ℕ, t₁ < 5 - k.val ∧ i = start + Fin.ofNat 6 (k.val + 1 + t₁) := by
    rcases h1 with ⟨_, _, heq⟩ | ⟨t₁, ht₁, heq⟩ | heq | heq
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp ha).2) (by decide)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · refine ⟨t₁, ht₁, ?_⟩
        rw [fin6_ofNat_add, ← add_assoc]
        exact c6Vertex.injective (Prod.ext_iff.mp ha).1
      · have h20 : (2 : Fin 6) = 0 := by
          have ha' : i = start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t₁ + 1 :=
            c6Vertex.injective (Prod.ext_iff.mp ha).1
          have hb' : i + 1 = start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t₁ :=
            c6Vertex.injective (Prod.ext_iff.mp hb).1
          calc (2 : Fin 6) = (i + 1) - (i - 1) := by abel
            _ = (start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t₁) -
                  (start + Fin.ofNat 6 (k.val + 1) + Fin.ofNat 6 t₁ + 1 - 1) := by rw [hb', ha']
            _ = 0 := by abel
        exact absurd h20 (by decide)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp (by first | exact ha | exact hb)).2)
          (by decide)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩ <;>
        exact absurd (k2Vertex.injective (Prod.ext_iff.mp (by first | exact ha | exact hb)).2)
          (by decide)
  rcases ht0 with ⟨t₀, ht₀, hi0⟩
  rcases ht1 with ⟨t₁, ht₁, hi1⟩
  have heq_fin : Fin.ofNat 6 t₀ = Fin.ofNat 6 (k.val + 1 + t₁) :=
    add_left_cancel (hi0.symm.trans hi1)
  exact absurd (fin6_ofNat_injOn_lt_six (by omega) (by omega) heq_fin) (by omega)

end C6K2Cycles

end Papers.arxiv_2305_00137
