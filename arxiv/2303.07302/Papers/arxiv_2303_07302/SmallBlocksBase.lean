module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Papers.arxiv_2303_07302.BlockFramework
import Papers.arxiv_2303_07302.KutinLNN

/-!
# Small-Block Reflection Infrastructure and `p = 2` / Single-Block Solvers

This module provides:

1. A kernel-verified reflection bridge turning concrete lists of gate pairs (`RawLayer`,
   `RawCircuit`) over `Fin (2 * p)` into `CNOTCircuit G` on `Fin p ⊕ Fin p` with exact depth and
   row-XOR semantics.
2. **Width-2 ladder** (`width2LadderPair`) Problem 1 (`depth ≤ 4`) and Problem 2 (`depth ≤ 4`)
   bounds from Table 2 (`main.tex:856-857`).
3. Single-block **Problem 3** bounds: `SolvesProblem3 (⊤ : SimpleGraph (Fin 2)) 3` and
   `SolvesProblem3 grid2x2Graph 20` (via `kutin_lnn_depth 4`).

## Main definitions

- `grid2x2Graph`: the `2 × 2` grid (`C_4`) on `Fin 4` matching a single `2 × 2` block in
  `grid2x4Pair`.
- `finSumEquiv`: canonical bijection `Fin p ⊕ Fin p ≃ Fin (2 * p)` sending `inl a ↦ a` and
  `inr a ↦ p + a`.

## Main results

- `width2LadderPair_solvesProblem1`: `SolvesProblem1 width2LadderPair 4`.
- `width2LadderPair_solvesProblem2`: `SolvesProblem2 width2LadderPair 4`.
- `solvesProblem3_complete2`: `SolvesProblem3 (⊤ : SimpleGraph (Fin 2)) 3`.
- `solvesProblem3_grid2x2`: `SolvesProblem3 grid2x2Graph 20`.
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Canonical `2 × 2` Block Graph and `Fin p ⊕ Fin p ≃ Fin (2 * p)` -/

/-- The `2 × 2` grid (`C_4`) on `Fin 4` with vertex numbering `0=(0,0), 1=(1,0), 2=(0,1), 3=(1,1)`
matching each `2 × 2` block of `grid2x4Pair`. -/
def grid2x2Graph : SimpleGraph (Fin 4) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

theorem grid2x2Graph_adj {a b : Fin 4} :
    grid2x2Graph.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
  rfl

/-- Canonical bijection `Fin p ⊕ Fin p ≃ Fin (2 * p)`: `inl a ↦ a`, `inr a ↦ p + a`. -/
def finSumEquiv (p : ℕ) : Fin p ⊕ Fin p ≃ Fin (2 * p) where
  toFun
    | Sum.inl a => ⟨a.val, by omega⟩
    | Sum.inr a => ⟨p + a.val, by omega⟩
  invFun x :=
    if h : x.val < p then Sum.inl ⟨x.val, h⟩
    else Sum.inr ⟨x.val - p, by omega⟩
  left_inv := by
    rintro (a | a)
    · simp [a.isLt]
    · have h : ¬(p + a.val < p) := by omega
      simp [h]
  right_inv := by
    intro x
    by_cases h : x.val < p
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega

theorem finSumEquiv_inl {p : ℕ} (a : Fin p) :
    (finSumEquiv p (Sum.inl a)).val = a.val := by
  rfl

theorem finSumEquiv_inr {p : ℕ} (a : Fin p) :
    (finSumEquiv p (Sum.inr a)).val = p + a.val := by
  rfl

/-! ## Kernel-Verified Raw Layer / Circuit Reflection Bridge -/

/-- A raw CNOT layer on `Fin n` represented as a list of `(ctrl, tgt)` index pairs. -/
abbrev RawLayer (n : ℕ) := List (Fin n × Fin n)

/-- A raw CNOT circuit on `Fin n` represented as a list of raw layers. -/
abbrev RawCircuit (n : ℕ) := List (RawLayer n)

/-- Boolean validity check for a raw layer relative to a decidable adjacency predicate `adj`:
every gate satisfies `adj` and all gate endpoints are pairwise distinct. -/
@[expose] def validRawLayer {n : ℕ} (adj : Fin n → Fin n → Bool) (L : RawLayer n) : Bool :=
  (L.all fun g ↦ adj g.1 g.2) &&
    (L.flatMap fun g ↦ [g.1, g.2]).Nodup

/-- Boolean validity check for a raw circuit. -/
@[expose] def validRawCircuit {n : ℕ} (adj : Fin n → Fin n → Bool) (C : RawCircuit n) : Bool :=
  C.all (validRawLayer adj)

/-- Apply one raw layer to a row-indexed state `f : Fin n → α` (using `XOR` / addition on `α`). -/
@[expose] def applyRawLayer {n : ℕ} {α : Type*} [Add α] (L : RawLayer n)
    (f : Fin n → α) (i : Fin n) : α :=
  match L.find? (fun g ↦ g.2 == i) with
  | some g => f g.2 + f g.1
  | none => f i

/-- Apply a raw circuit (list of layers, head executed first) to a row-indexed state. -/
@[expose] def applyRawCircuit {n : ℕ} {α : Type*} [Add α] :
    RawCircuit n → (Fin n → α) → (Fin n → α)
  | [], f => f
  | L :: Ls, f => applyRawCircuit Ls (applyRawLayer L f)

theorem validRawCircuit_map {n : ℕ} {α : Type*} (adj : Fin n → Fin n → Bool)
    (f : α → RawLayer n) (xs : List α) :
    validRawCircuit adj (xs.map f) = true ↔ ∀ x ∈ xs, validRawLayer adj (f x) = true := by
  simp [validRawCircuit]

theorem applyRawLayer_nil {n : ℕ} {α : Type*} [Add α] (f : Fin n → α) (i : Fin n) :
    applyRawLayer [] f i = f i :=
  rfl

theorem applyRawLayer_cons {n : ℕ} {α : Type*} [Add α] (g : Fin n × Fin n) (L : RawLayer n)
    (f : Fin n → α) (i : Fin n) :
    applyRawLayer (g :: L) f i = if g.2 = i then f g.2 + f g.1 else applyRawLayer L f i := by
  unfold applyRawLayer
  by_cases h : g.2 = i
  · subst h; simp
  · have hb : (g.2 == i) = false := beq_eq_false_iff_ne.mpr h
    simp [hb, h]

theorem applyRawCircuit_cons {n : ℕ} {α : Type*} [Add α] (L : RawLayer n) (Ls : RawCircuit n)
    (f : Fin n → α) :
    applyRawCircuit (L :: Ls) f = applyRawCircuit Ls (applyRawLayer L f) :=
  rfl

private theorem nodup_flatMap_pair_disjoint {n : ℕ} (L : RawLayer n)
    (hnd : (L.flatMap fun g ↦ [g.1, g.2]).Nodup) :
    (∀ g ∈ L, g.1 ≠ g.2) ∧
    L.Pairwise (fun g₁ g₂ ↦ g₁.1 ≠ g₂.1 ∧ g₁.1 ≠ g₂.2 ∧ g₁.2 ≠ g₂.1 ∧ g₁.2 ≠ g₂.2) := by
  induction L with
  | nil => simp
  | cons g tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.mem_flatMap, not_or] at hnd
    rcases hnd with ⟨⟨hg_ne, hg1_not⟩, hg2_not, htl_nd⟩
    obtain ⟨ih_ne, ih_pw⟩ := ih htl_nd
    refine ⟨fun g' hg' ↦ ?_, List.pairwise_cons.mpr ⟨fun g' hg' ↦ ?_, ih_pw⟩⟩
    · rcases List.mem_cons.mp hg' with rfl | hmem
      · exact hg_ne
      · exact ih_ne g' hmem
    · refine ⟨fun h ↦ hg1_not ⟨g', hg', by simp [h]⟩,
              fun h ↦ hg1_not ⟨g', hg', by simp [h]⟩,
              fun h ↦ hg2_not ⟨g', hg', by simp [h]⟩,
              fun h ↦ hg2_not ⟨g', hg', by simp [h]⟩⟩

private theorem buildCNOTLayer_of_valid {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : SimpleGraph V} (e : V ≃ Fin n) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v : Fin n, adj u v = true → G.Adj (e.symm u) (e.symm v))
    (L : RawLayer n) (hval : validRawLayer adj L = true) :
    ∃ layer : CNOTLayer G,
      ∀ {β : Type*} (M : Matrix V β (ZMod 2)) (i : Fin n) (j : β),
        (layer.toMatrix * M) (e.symm i) j =
          applyRawLayer L (fun k ↦ M (e.symm k) j) i := by
  simp only [validRawLayer, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨hall, hnd⟩
  obtain ⟨_, hpw⟩ := nodup_flatMap_pair_disjoint L hnd
  let mkG : {g : Fin n × Fin n // g ∈ L} → CNOTGate G := fun g ↦
    { ctrl := e.symm g.1.1
      tgt := e.symm g.1.2
      adj := hadj g.1.1 g.1.2 (hall g.1 g.2) }
  have hdisj : (L.attach.map mkG).Pairwise CNOTGate.Disjoint := by
    rw [List.pairwise_map]
    have hmap : (L.attach.map fun x ↦ x.1) = L := by
      simpa using (List.attach_map_val (l := L) (f := id))
    have hpw_att : L.attach.Pairwise
        (fun g₁ g₂ ↦ g₁.1.1 ≠ g₂.1.1 ∧ g₁.1.1 ≠ g₂.1.2 ∧ g₁.1.2 ≠ g₂.1.1 ∧ g₁.1.2 ≠ g₂.1.2) := by
      have h1 : (L.attach.map fun x ↦ x.1).Pairwise
          (fun g₁ g₂ ↦ g₁.1 ≠ g₂.1 ∧ g₁.1 ≠ g₂.2 ∧ g₁.2 ≠ g₂.1 ∧ g₁.2 ≠ g₂.2) := by
        rw [hmap]; exact hpw
      exact List.pairwise_map.mp h1
    refine hpw_att.imp fun h ↦ (CNOTGate.disjoint_iff_support ..).mpr ?_
    rw [CNOTGate.support_eq, CNOTGate.support_eq, Set.disjoint_left]
    intro v hv1 hv2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h' | h'
    · exact h.1 (e.symm.injective h')
    · exact h.2.1 (e.symm.injective h')
    · exact h.2.2.1 (e.symm.injective h')
    · exact h.2.2.2 (e.symm.injective h')
  let layer : CNOTLayer G := ⟨L.attach.map mkG, hdisj⟩
  refine ⟨layer, fun M i j ↦ ?_⟩
  unfold applyRawLayer
  cases hfind : L.find? (fun g ↦ g.2 == i) with
  | none =>
    refine CNOTLayer.toMatrix_mul_apply_of_not_tgt layer M (e.symm i) j fun g hg heq ↦ ?_
    simp only [layer, List.mem_map] at hg
    rcases hg with ⟨g', _, rfl⟩
    have htgt : g'.1.2 = i := (e.symm.injective heq).symm
    have hnone := List.find?_eq_none.mp hfind g'.1 g'.2
    simp [htgt] at hnone
  | some g =>
    have hg_mem : g ∈ L := List.mem_of_find?_eq_some hfind
    have hg_eq : g.2 = i := by
      have hp := List.find?_some hfind
      simpa using hp
    have hgate_mem : mkG ⟨g, hg_mem⟩ ∈ layer.gates :=
      List.mem_map.mpr ⟨⟨g, hg_mem⟩, List.mem_attach _ _, rfl⟩
    have hmul := CNOTLayer.toMatrix_mul_apply_of_mem layer M hgate_mem j
    simpa [mkG, hg_eq] using hmul

/-- Lift a validated `RawCircuit` to a kernel `CNOTCircuit G` preserving depth and row-XOR
action. -/
theorem buildCNOTCircuit_of_valid {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : SimpleGraph V} (e : V ≃ Fin n) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v : Fin n, adj u v = true → G.Adj (e.symm u) (e.symm v))
    (C : RawCircuit n) (hval : validRawCircuit adj C = true) :
    ∃ circ : CNOTCircuit G,
      circ.depth = C.length ∧
      ∀ {β : Type*} (M : Matrix V β (ZMod 2)) (i : Fin n) (j : β),
        (circ.toMatrix * M) (e.symm i) j =
          applyRawCircuit C (fun k ↦ M (e.symm k) j) i := by
  induction C with
  | nil =>
    refine ⟨CNOTCircuit.empty, by simp [CNOTCircuit.depth_empty], fun M i j ↦ ?_⟩
    simp [CNOTCircuit.toMatrix_empty, applyRawCircuit]
  | cons L Ls ih =>
    simp only [validRawCircuit, List.all_cons, Bool.and_eq_true] at hval
    obtain ⟨layer, hlayer⟩ := buildCNOTLayer_of_valid e adj hadj L hval.1
    obtain ⟨circRest, hdepth, hrest⟩ := ih hval.2
    refine ⟨(CNOTCircuit.singleLayer layer).append circRest, ?_, fun M i j ↦ ?_⟩
    · rw [CNOTCircuit.depth_append, CNOTCircuit.depth_singleLayer, hdepth, List.length_cons]
      omega
    · rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_singleLayer, Matrix.mul_assoc, hrest]
      simp only [applyRawCircuit]
      congr 1
      ext k
      exact hlayer M k j

/-! ## Generic RCEF Reduction for Problem 1 (`main.tex:774-794`) -/

private theorem zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  fin_cases x
  · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (zero_ne_one h).elim⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩

/-- A `2p × p` binary matrix `B` is in **reduced column-echelon form** with strictly increasing
row pivots `piv : Fin p → Fin (2 * p)`: row `piv j` is the `j`-th standard basis vector `e_j`, and
every row strictly above `piv j` has `0` in column `j`. -/
def IsRCEF {p : ℕ} (B : Matrix (Fin p ⊕ Fin p) (Fin p) (ZMod 2))
    (piv : Fin p → Fin (2 * p)) : Prop :=
  StrictMono piv ∧
  (∀ j k : Fin p, B ((finSumEquiv p).symm (piv j)) k = if j = k then 1 else 0) ∧
  (∀ (i : Fin (2 * p)) (j : Fin p), i < piv j → B ((finSumEquiv p).symm i) j = 0)

/-- Every full-rank `2p × p` binary matrix can be put into reduced column-echelon form via right
multiplication by an invertible `R ∈ GL_p(F_2)`. -/
theorem exists_rcef_mul_right {p : ℕ} (B : Matrix (Fin p ⊕ Fin p) (Fin p) (ZMod 2))
    (hB : B.rank = p) :
    ∃ (R : Matrix (Fin p) (Fin p) (ZMod 2)) (piv : Fin p → Fin (2 * p)),
      IsUnit R ∧ IsRCEF (B * R) piv := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- For `k ≤ 2p`, let `S_k` be the subspace spanned by the first `k` rows of `B`.
  -- The `p` jump indices `i` where `row i ∉ span {row r | r < i}` form the strictly increasing
  -- pivot set `piv : Fin p → Fin (2 * p)`, and the pivot submatrix `P` is invertible!
  let row : Fin (2 * p) → (Fin p → ZMod 2) := fun i j ↦ B ((finSumEquiv p).symm i) j
  let isPiv : Fin (2 * p) → Prop := fun i ↦
    row i ∉ Submodule.span (ZMod 2) (Set.range fun r : {r : Fin (2 * p) // r < i} ↦ row r.1)
  classical
  let pivSet : Finset (Fin (2 * p)) := Finset.univ.filter isPiv
  -- The pivot rows are linearly independent.
  have hpiv_li : LinearIndependent (ZMod 2) (fun x : pivSet ↦ row x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex : ∃ x : pivSet, c x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne hall
    let nz : Finset pivSet := Finset.univ.filter fun x ↦ c x ≠ 0
    have hnz_ne : nz.Nonempty := by
      rcases hex with ⟨x, hx⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image nz (fun x : pivSet ↦ x.1) hnz_ne
    have hcm1 : c m = 1 := (zmod2_ne_zero_iff _).mp (Finset.mem_filter.mp hm_mem).2
    have hrow_m : row m.1 = ∑ x ∈ nz.erase m, c x • row x.1 := by
      have hsum_nz : ∑ x ∈ nz, c x • row x.1 = 0 := by
        rw [← hc]
        refine Finset.sum_subset (Finset.subset_univ nz) fun x _ hx ↦ ?_
        have h0 : c x = 0 := by
          by_contra h'; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        rw [h0, zero_smul]
      rw [← Finset.add_sum_erase _ _ hm_mem, hcm1, one_smul] at hsum_nz
      have hadd := congrArg (fun v ↦ v + ∑ x ∈ nz.erase m, c x • row x.1) hsum_nz
      have hdbl : ∀ v : Fin p → ZMod 2, v + v = 0 := fun v ↦ by
        ext j
        have hx : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> rfl
        exact hx (v j)
      rw [add_assoc, hdbl, add_zero, zero_add] at hadd
      exact hadd
    have hm_piv : isPiv m.1 := (Finset.mem_filter.mp m.2).2
    apply hm_piv
    rw [hrow_m]
    refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ ?_
    have hx_le : x.1 ≤ m.1 := hm_max x (Finset.mem_of_mem_erase hx)
    have hx_ne : x.1 ≠ m.1 := fun heq ↦ (Finset.ne_of_mem_erase hx) (Subtype.ext heq)
    have hx_lt : x.1 < m.1 := lt_of_le_of_ne hx_le hx_ne
    exact Submodule.subset_span ⟨⟨x.1, hx_lt⟩, rfl⟩
  -- Every row is in the span of pivot rows ≤ it (by strong induction on `i.val`).
  have hspan_le : ∀ i : Fin (2 * p),
      row i ∈ Submodule.span (ZMod 2)
        (Set.range fun x : {x : Fin (2 * p) // x ∈ pivSet ∧ x ≤ i} ↦ row x.1) := by
    intro i
    induction h : i.val using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      by_cases hp : isPiv i
      · exact Submodule.subset_span
          ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, le_rfl⟩, rfl⟩
      · have hmem : row i ∈ Submodule.span (ZMod 2)
            (Set.range fun r : {r : Fin (2 * p) // r < i} ↦ row r.1) := by
          unfold isPiv at hp; push Not at hp; exact hp
        refine Submodule.span_le.mpr ?_ hmem
        rintro _ ⟨⟨r, hr⟩, rfl⟩
        have hsub := ih r.val (by omega) r rfl
        refine Submodule.span_mono ?_ hsub
        rintro _ ⟨⟨x, hx_piv, hx_le⟩, rfl⟩
        exact ⟨⟨x, hx_piv, hx_le.trans (le_of_lt hr)⟩, rfl⟩
  -- The pivot rows span all of `Fin p → ZMod 2`, hence `pivSet.card = p`.
  have hfull_span : Submodule.span (ZMod 2) (Set.range fun x : pivSet ↦ row x.1) = ⊤ := by
    have hBT : B.transpose.rank = p := (Matrix.rank_transpose B).trans hB
    have hrange_top : LinearMap.range B.transpose.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hBT)
    apply le_antisymm
    · exact le_top
    · rw [← hrange_top]
      rintro _ ⟨v, rfl⟩
      have hv : B.transpose.mulVec v =
          ∑ i : Fin (2 * p), v ((finSumEquiv p).symm i) • row i := by
        ext j
        change (∑ x : Fin p ⊕ Fin p, B x j * v x) = _
        rw [← Equiv.sum_comp (finSumEquiv p).symm]
        simp [row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [Matrix.mulVecLin_apply, hv]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.span_mono ?_ (hspan_le i)
      rintro _ ⟨⟨x, hx, _⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let bas : Module.Basis pivSet (ZMod 2) (Fin p → ZMod 2) :=
    Module.Basis.mk hpiv_li (le_of_eq hfull_span.symm)
  have hcard : pivSet.card = p := by
    have h1 := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun, Fintype.card_coe] at h1
    exact h1.symm
  -- Order the `p` pivots in strictly increasing order `piv : Fin p → Fin (2 * p)`.
  let oiso : Fin p ≃o pivSet := pivSet.orderIsoOfFin hcard
  let piv : Fin p → Fin (2 * p) := fun j ↦ (oiso j).1
  have hpiv_strict : StrictMono piv := fun a b hab ↦ oiso.strictMono hab
  -- The `p × p` matrix `P` whose `j`-th row is `row (piv j)` is invertible!
  let P : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun j k ↦ row (piv j) k
  have hP_li : LinearIndependent (ZMod 2) (fun j : Fin p ↦ fun k : Fin p ↦ P j k) := by
    have hcomp : (fun j : Fin p ↦ fun k : Fin p ↦ P j k) = (fun x : pivSet ↦ row x.1) ∘ oiso := rfl
    rw [hcomp]
    exact hpiv_li.comp oiso oiso.injective
  have hP_unit : IsUnit P := by
    have hinj : Function.Injective P.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hsum : ∑ j : Fin p, v j • (fun k : Fin p ↦ P j k) = 0 := by
        ext k
        have hk := congrFun hv k
        change (∑ j : Fin p, P j k * v j) = 0 at hk
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hk
      ext j
      exact Fintype.linearIndependent_iff.mp hP_li v hsum j
    have hsurj : Function.Surjective P.transpose.mulVecLin :=
      (LinearMap.injective_iff_surjective (f := P.transpose.mulVecLin)).mp hinj
    let e := LinearEquiv.ofBijective P.transpose.mulVecLin ⟨hinj, hsurj⟩
    let Q : Matrix (Fin p) (Fin p) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
    have h1 : P.transpose * Q = 1 := by
      ext i j
      have h := congrFun (e.apply_symm_apply (Pi.single j 1)) i
      change (P.transpose.mulVec (e.symm (Pi.single j 1))) i =
        (Pi.single j (1 : ZMod 2) : Fin p → ZMod 2) i at h
      simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply,
        Pi.single_apply, Matrix.one_apply] using h
    have h2 : Q * P.transpose = 1 := by
      ext i j
      have h := congrFun (e.symm_apply_apply (Pi.single j 1)) i
      have hcol : e (Pi.single j 1) = fun k ↦ P.transpose k j := by
        ext k
        change (P.transpose.mulVec (Pi.single j 1)) k = P.transpose k j
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol] at h
      have hlin : e.symm (fun k ↦ P.transpose k j) = Q.mulVec (fun k ↦ P.transpose k j) := by
        change e.symm.toLinearMap _ = (Matrix.toLin' Q) _; simp [Q]
      rw [hlin] at h
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h
    have hunitT : IsUnit P.transpose := ⟨⟨P.transpose, Q, h1, h2⟩, rfl⟩
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunitT
  -- Take `R = P⁻¹`: `P * R = 1` gives `(B * R)[piv j, k] = δ_{j,k}` and rows `< piv j` vanish.
  rcases hP_unit with ⟨uP, huP⟩
  let R : Matrix (Fin p) (Fin p) (ZMod 2) := uP.inv
  have hPR : P * R = 1 := by rw [← huP]; exact uP.val_inv
  refine ⟨R, piv, ⟨uP⁻¹, rfl⟩, hpiv_strict, ?_, ?_⟩
  · intro j k
    have h := congrFun (congrFun hPR j) k
    simpa [P, row, Matrix.mul_apply, Matrix.one_apply] using h
  · intro i j hij
    have hmem := hspan_le i
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    have hBR : (B * R) ((finSumEquiv p).symm i) j =
        ∑ k : Fin p, row i k * R k j := rfl
    rw [hBR, ← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hsum : ∑ k : Fin p, c x * row x.1 k * R k j =
        c x * ∑ k : Fin p, row x.1 k * R k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    let m : Fin p := oiso.symm ⟨x.1, x.2.1⟩
    have hxm : x.1 = piv m := by simp [piv, m]
    have hmj : m ≠ j := by
      intro hm
      subst hm
      have hle : piv m ≤ i := hxm ▸ x.2.2
      exact absurd (lt_of_lt_of_le hij hle) (lt_irrefl _)
    have hPmul : ∑ k : Fin p, row x.1 k * R k j = (P * R) m j := by
      simp [P, hxm, Matrix.mul_apply]
    rw [hPmul, hPR, Matrix.one_apply]
    simp [hmj]

/-! ## Width-2 Ladder (`p = 2`) Problem 1 (`≤ 4`) and Problem 2 (`≤ 4`) -/

private def w2Adj (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 0, 2 | 2, 0 | 1, 3 | 3, 1 => true
  | _, _ => false

private theorem w2Adj_sound (u v : Fin 4) (h : w2Adj u v = true) :
    width2LadderPair.Adj ((finSumEquiv 2).symm u) ((finSumEquiv 2).symm v) := by
  rw [width2LadderPair_adj]
  fin_cases u <;> fin_cases v <;> simp [w2Adj, finSumEquiv] at h ⊢

/-- Explicit depth-`≤ 4` Problem 1 solver on `width2LadderPair` for all 35 RCEF `4 × 2` matrices,
keyed by `(r0, r1, r2, r3) : Fin 4 × Fin 4 × Fin 4 × Fin 4`. -/
private def w2P1Solver (r0 r1 r2 r3 : Fin 4) : RawCircuit 4 :=
  match r0.val, r1.val, r2.val, r3.val with
  | 1, 2, 0, 0 => []
  | 1, 2, 0, 2 => [[(1, 3)]]
  | 1, 2, 1, 0 => [[(0, 2)]]
  | 1, 2, 1, 2 => [[(0, 2), (1, 3)]]
  | 1, 0, 0, 2 => [[(3, 1)], [(1, 3)]]
  | 1, 0, 1, 2 => [[(0, 2), (3, 1)], [(1, 3)]]
  | 1, 2, 2, 2 => [[(3, 2)], [(1, 3)]]
  | 1, 2, 0, 3 => [[(0, 1)], [(1, 3)]]
  | 1, 2, 3, 3 => [[(0, 1), (3, 2)], [(1, 3)]]
  | 0, 1, 2, 0 => [[(2, 0)], [(0, 2)]]
  | 0, 1, 2, 1 => [[(2, 0), (1, 3)], [(0, 2)]]
  | 1, 2, 1, 1 => [[(2, 3)], [(0, 2)]]
  | 1, 2, 3, 0 => [[(1, 0)], [(0, 2)]]
  | 0, 0, 1, 2 => [[(2, 0), (3, 1)], [(0, 2), (1, 3)]]
  | 1, 2, 1, 3 => [[(2, 3)], [(0, 2), (1, 3)]]
  | 1, 2, 3, 2 => [[(3, 2)], [(0, 2), (1, 3)]]
  | 1, 2, 2, 3 => [[(0, 1), (3, 2)], [(0, 2), (1, 3)]]
  | 1, 2, 3, 1 => [[(1, 0), (2, 3)], [(0, 2), (1, 3)]]
  | 1, 0, 2, 2 => [[(3, 2)], [(3, 1)], [(1, 3)]]
  | 1, 1, 0, 2 => [[(0, 1)], [(3, 1)], [(1, 3)]]
  | 1, 1, 2, 2 => [[(0, 1), (3, 2)], [(3, 1)], [(1, 3)]]
  | 1, 0, 2, 3 => [[(3, 2)], [(0, 2), (3, 1)], [(1, 3)]]
  | 1, 1, 1, 2 => [[(0, 1)], [(0, 2), (3, 1)], [(1, 3)]]
  | 1, 1, 2, 3 => [[(0, 1), (3, 2)], [(0, 2), (3, 1)], [(1, 3)]]
  | 1, 2, 2, 0 => [[(1, 3)], [(3, 2)], [(1, 3)]]
  | 1, 2, 0, 1 => [[(1, 3)], [(0, 1)], [(1, 3)]]
  | 1, 2, 2, 1 => [[(0, 2), (1, 3)], [(0, 1), (3, 2)], [(1, 3)]]
  | 0, 1, 2, 2 => [[(2, 3)], [(2, 0)], [(0, 2)]]
  | 1, 1, 2, 0 => [[(1, 0)], [(2, 0)], [(0, 2)]]
  | 0, 1, 2, 3 => [[(2, 3)], [(2, 0), (1, 3)], [(0, 2)]]
  | 1, 1, 2, 1 => [[(1, 0)], [(2, 0), (1, 3)], [(0, 2)]]
  | 0, 1, 1, 2 => [[(2, 0), (3, 1)], [(2, 3)], [(0, 2), (1, 3)]]
  | 1, 0, 2, 1 => [[(2, 0), (3, 1)], [(3, 2)], [(0, 2), (1, 3)]]
  | 1, 0, 2, 0 => [[(2, 3)], [(3, 2)], [(3, 1)], [(1, 3)]]
  | 0, 1, 0, 2 => [[(1, 0)], [(0, 1)], [(3, 1)], [(1, 3)]]
  | _, _, _, _ => []

private def rowCode2 (v0 v1 : ZMod 2) : Fin 4 :=
  ⟨v0.val + 2 * v1.val, by
    have h0 := ZMod.val_lt v0; have h1 := ZMod.val_lt v1; omega⟩

private def codeToRow2 (c : Fin 4) : Fin 2 → ZMod 2 :=
  fun j ↦ if j = 0 then (c.val % 2 : ℕ) else (c.val / 2 : ℕ)

private theorem codeToRow2_rowCode2 (v0 v1 : ZMod 2) (j : Fin 2) :
    codeToRow2 (rowCode2 v0 v1) j = if j = 0 then v0 else v1 := by
  fin_cases v0 <;> fin_cases v1 <;> fin_cases j <;> decide

private def isRcefCode2 (p0 p1 : Fin 4) (r0 r1 r2 r3 : Fin 4) : Bool :=
  let row : Fin 4 → Fin 4 := ![r0, r1, r2, r3]
  (p0 < p1) &&
  (row p0 == 1) && (row p1 == 2) &&
  ((List.finRange 4).all fun i ↦ if i < p0 then row i % 2 == 0 else true) &&
  ((List.finRange 4).all fun i ↦ if i < p1 then row i / 2 == 0 else true)

private def validPivPairs2 : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def checkW2P1 : Bool :=
  (List.finRange 4).all fun r0 ↦
  (List.finRange 4).all fun r1 ↦
  (List.finRange 4).all fun r2 ↦
  (List.finRange 4).all fun r3 ↦
    if validPivPairs2.any (fun pp ↦ isRcefCode2 pp.1 pp.2 r0 r1 r2 r3) then
      let C := w2P1Solver r0 r1 r2 r3
      let f0 : Fin 4 → ZMod 2 := fun i ↦ codeToRow2 (![r0, r1, r2, r3] i) 0
      let f1 : Fin 4 → ZMod 2 := fun i ↦ codeToRow2 (![r0, r1, r2, r3] i) 1
      validRawCircuit w2Adj C && (C.length ≤ 4) &&
      (applyRawCircuit C f0 2 == 0) && (applyRawCircuit C f0 3 == 0) &&
      (applyRawCircuit C f1 2 == 0) && (applyRawCircuit C f1 3 == 0)
    else true

private theorem checkW2P1_eq_true : checkW2P1 = true := by
  decide

/-- **Width-2 ladder Problem 1 (`main.tex:856`)**: `SolvesProblem1 width2LadderPair 4`. -/
theorem width2LadderPair_solvesProblem1 : SolvesProblem1 width2LadderPair 4 := by
  rw [solvesProblem1_iff]
  intro B hB
  obtain ⟨R, piv, hR_unit, hRCEF⟩ := exists_rcef_mul_right B hB
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) (ZMod 2) := B * R
  let r : Fin 4 → Fin 4 := fun i ↦
    rowCode2 (M ((finSumEquiv 2).symm i) 0) (M ((finSumEquiv 2).symm i) 1)
  have hlt : piv 0 < piv 1 := hRCEF.1 (by decide : (0 : Fin 2) < 1)
  have his : isRcefCode2 (piv 0) (piv 1) (r 0) (r 1) (r 2) (r 3) = true := by
    have hrow_eq : (![r 0, r 1, r 2, r 3] : Fin 4 → Fin 4) = r := by
      ext i; fin_cases i <;> rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hp0 : r (piv 0) = 1 := by
      have h00 := hRCEF.2.1 0 0; have h01 := hRCEF.2.1 0 1
      simp only [↓reduceIte, zero_ne_one] at h00 h01
      apply Fin.ext
      simp [r, M, h00, h01, rowCode2, hv1]
    have hp1 : r (piv 1) = 2 := by
      have h10 := hRCEF.2.1 1 0; have h11 := hRCEF.2.1 1 1
      simp only [↓reduceIte, one_ne_zero] at h10 h11
      apply Fin.ext
      simp [r, M, h10, h11, rowCode2, hv1]
    have hlt0 : ∀ i : Fin 4, i < piv 0 → r i % 2 = 0 := by
      intro i hi
      have h0 := hRCEF.2.2 i 0 hi
      have hv : (r i).val % 2 = 0 := by
        simp only [r, M, rowCode2, h0, ZMod.val_zero, zero_add]
        omega
      exact Fin.ext hv
    have hlt1 : ∀ i : Fin 4, i < piv 1 → r i / 2 = 0 := by
      intro i hi
      have h1 := hRCEF.2.2 i 1 hi
      have hv : (r i).val / 2 = 0 := by
        have hlt2 := ZMod.val_lt ((B * R) ((finSumEquiv 2).symm i) 0)
        simp only [r, M, rowCode2, h1, ZMod.val_zero, mul_zero, add_zero]
        omega
      exact Fin.ext hv
    simp only [isRcefCode2, hrow_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨⟨⟨⟨hlt, hp0⟩, hp1⟩, fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · split <;> simp_all
    · split <;> simp_all
  have hmem_piv : (piv 0, piv 1) ∈ validPivPairs2 := by
    generalize hp0 : piv 0 = q0 at hlt ⊢
    generalize hp1 : piv 1 = q1 at hlt ⊢
    fin_cases q0 <;> fin_cases q1 <;> simp [validPivPairs2] at hlt ⊢
  have hany : validPivPairs2.any (fun pp ↦ isRcefCode2 pp.1 pp.2 (r 0) (r 1) (r 2) (r 3)) = true :=
    List.any_eq_true.mpr ⟨(piv 0, piv 1), hmem_piv, his⟩
  have hchk := checkW2P1_eq_true
  simp only [checkW2P1, List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hspec := hchk (r 0) (r 1) (r 2) (r 3)
  simp only [hany, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hspec
  let rawC := w2P1Solver (r 0) (r 1) (r 2) (r 3)
  obtain ⟨circ, hdepth, hact⟩ :=
    buildCNOTCircuit_of_valid (finSumEquiv 2) w2Adj w2Adj_sound rawC hspec.1.1.1.1.1
  refine ⟨circ, by rw [hdepth]; exact hspec.1.1.1.1.2, ?_⟩
  rw [← solvesProblem1_of_mul_right hR_unit circ]
  intro a j
  have hrow_eq : (![r 0, r 1, r 2, r 3] : Fin 4 → Fin 4) = r := by
    ext i; fin_cases i <;> rfl
  have hf_eq : ∀ (j₀ : Fin 2) (k : Fin 4),
      codeToRow2 (![r 0, r 1, r 2, r 3] k) j₀ = M ((finSumEquiv 2).symm k) j₀ := by
    intro j₀ k
    rw [hrow_eq]
    simp only [r, codeToRow2_rowCode2]
    fin_cases j₀ <;> rfl
  have hidx : Sum.inr a = (finSumEquiv 2).symm (finSumEquiv 2 (Sum.inr a)) := by simp
  rw [hidx, hact M (finSumEquiv 2 (Sum.inr a)) j]
  have hfun : (fun k ↦ M ((finSumEquiv 2).symm k) j) =
      (fun k ↦ codeToRow2 (![r 0, r 1, r 2, r 3] k) j) := by
    ext k; exact (hf_eq j k).symm
  rw [hfun]
  fin_cases a <;> fin_cases j
  · exact hspec.1.1.1.2
  · exact hspec.1.2
  · exact hspec.1.1.2
  · exact hspec.2

/-- Explicit depth-`≤ 4` Problem 2 solver on `width2LadderPair` for all 16 canonical `2 × 2`
matrices `[[A, I], [I, 0]]`, keyed by `a00 + 2*a01 + 4*a10 + 8*a11`. -/
private def w2P2Solver (key : Fin 16) : RawCircuit 4 :=
  match key.val with
  | 0 => [[(0, 2), (1, 3)], [(2, 0), (3, 1)], [(0, 2), (1, 3)]]
  | 1 => [[(1, 3)], [(0, 2), (3, 1)], [(2, 0), (1, 3)]]
  | 2 => [[(0, 2), (1, 3)], [(2, 0), (3, 1)], [(3, 2)], [(0, 2), (1, 3)]]
  | 3 => [[(3, 1)], [(3, 2)], [(0, 2), (1, 3)], [(2, 0), (3, 1)]]
  | 4 => [[(0, 2), (1, 3)], [(2, 0), (3, 1)], [(2, 3)], [(0, 2), (1, 3)]]
  | 5 => [[(3, 1)], [(2, 3)], [(0, 2), (1, 3)], [(2, 0), (3, 1)]]
  | 6 => [[(3, 1)], [(1, 0), (2, 3)], [(0, 2), (1, 3)], [(2, 0), (3, 1)]]
  | 7 => [[(0, 1), (3, 2)], [(0, 2), (1, 3)], [(2, 0), (3, 1)]]
  | 8 => [[(0, 2)], [(2, 0), (1, 3)], [(0, 2), (3, 1)]]
  | 9 => [[(0, 2), (1, 3)], [(2, 0), (3, 1)]]
  | 10 => [[(0, 2), (1, 3)], [(2, 0), (3, 1)], [(1, 0)], [(0, 2)]]
  | 11 => [[(3, 2)], [(0, 2), (1, 3)], [(2, 0), (3, 1)]]
  | 12 => [[(0, 2), (1, 3)], [(2, 0), (3, 1)], [(2, 3)], [(0, 2)]]
  | 13 => [[(2, 3)], [(0, 2), (1, 3)], [(2, 0), (3, 1)]]
  | 14 => [[(1, 0), (2, 3)], [(0, 2), (1, 3)], [(2, 0), (3, 1)]]
  | 15 => [[(3, 1)], [(0, 1), (3, 2)], [(0, 2), (1, 3)], [(2, 0), (3, 1)]]
  | _ => []

private def keyMat2 (key : Fin 16) (i j : Fin 2) : ZMod 2 :=
  ((key.val / 2 ^ (i.val * 2 + j.val)) % 2 : ℕ)

private def mat2ToKey (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Fin 16 :=
  ⟨(A 0 0).val + 2 * (A 0 1).val + 4 * (A 1 0).val + 8 * (A 1 1).val, by
    have h00 := ZMod.val_lt (A 0 0); have h01 := ZMod.val_lt (A 0 1)
    have h10 := ZMod.val_lt (A 1 0); have h11 := ZMod.val_lt (A 1 1); omega⟩

private theorem keyMat2_code (a00 a01 a10 a11 : ZMod 2) (i j : Fin 2) :
    keyMat2
      ⟨a00.val + 2 * a01.val + 4 * a10.val + 8 * a11.val, by
        have h00 := ZMod.val_lt a00; have h01 := ZMod.val_lt a01
        have h10 := ZMod.val_lt a10; have h11 := ZMod.val_lt a11; omega⟩
      i j = !![a00, a01; a10, a11] i j := by
  fin_cases a00 <;> fin_cases a01 <;> fin_cases a10 <;> fin_cases a11 <;>
    fin_cases i <;> fin_cases j <;> decide

private theorem keyMat2_mat2ToKey (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Fin 2) :
    keyMat2 (mat2ToKey A) i j = A i j := by
  rw [mat2ToKey, keyMat2_code]
  fin_cases i <;> fin_cases j <;> rfl

private def canonCol2 (key : Fin 16) (col : Fin 4) : Fin 4 → ZMod 2 :=
  fun r ↦
    if hr : r.val < 2 then
      if hc : col.val < 2 then keyMat2 key ⟨r.val, hr⟩ ⟨col.val, hc⟩
      else if r.val = col.val - 2 then 1 else 0
    else
      if col.val < 2 then
        if r.val - 2 = col.val then 1 else 0
      else 0

private def checkW2P2 : Bool :=
  (List.finRange 16).all fun key ↦
    let C := w2P2Solver key
    validRawCircuit w2Adj C && (C.length ≤ 4) &&
    (applyRawCircuit C (canonCol2 key 2) 0 == 0) &&
    (applyRawCircuit C (canonCol2 key 2) 1 == 0) &&
    (applyRawCircuit C (canonCol2 key 3) 0 == 0) &&
    (applyRawCircuit C (canonCol2 key 3) 1 == 0) &&
    (applyRawCircuit C (canonCol2 key 0) 2 == 0) &&
    (applyRawCircuit C (canonCol2 key 0) 3 == 0) &&
    (applyRawCircuit C (canonCol2 key 1) 2 == 0) &&
    (applyRawCircuit C (canonCol2 key 1) 3 == 0)

private theorem checkW2P2_eq_true : checkW2P2 = true := by
  decide

/-- **Width-2 ladder Problem 2 (`main.tex:857`)**: `SolvesProblem2 width2LadderPair 4`. -/
theorem width2LadderPair_solvesProblem2 : SolvesProblem2 width2LadderPair 4 := by
  rw [solvesProblem2_iff_canonical]
  intro A
  let key := mat2ToKey A
  have hchk := checkW2P2_eq_true
  simp only [checkW2P2, List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hspec := hchk key
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hspec
  obtain ⟨circ, hdepth, hact⟩ :=
    buildCNOTCircuit_of_valid (finSumEquiv 2) w2Adj w2Adj_sound (w2P2Solver key)
      hspec.1.1.1.1.1.1.1.1.1
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) := Matrix.fromBlocks A 1 1 0
  have hcol_eq : ∀ (c : Fin 4),
      (fun k : Fin 4 ↦ M ((finSumEquiv 2).symm k) ((finSumEquiv 2).symm c)) = canonCol2 key c := by
    intro c; ext k
    fin_cases c <;> fin_cases k <;>
      simp [M, finSumEquiv, canonCol2, key, keyMat2_mat2ToKey]
  refine ⟨circ, by rw [hdepth]; exact hspec.1.1.1.1.1.1.1.1.2, ?_, ?_⟩
  · intro a b
    have ha : Sum.inl a = (finSumEquiv 2).symm (finSumEquiv 2 (Sum.inl a)) := by simp
    have hb : Sum.inr b = (finSumEquiv 2).symm (finSumEquiv 2 (Sum.inr b)) := by simp
    rw [ha, hb, hact M, hcol_eq]
    fin_cases a <;> fin_cases b
    · exact hspec.1.1.1.1.1.1.1.2
    · exact hspec.1.1.1.1.1.2
    · exact hspec.1.1.1.1.1.1.2
    · exact hspec.1.1.1.1.2
  · intro a b
    have ha : Sum.inr a = (finSumEquiv 2).symm (finSumEquiv 2 (Sum.inr a)) := by simp
    have hb : Sum.inl b = (finSumEquiv 2).symm (finSumEquiv 2 (Sum.inl b)) := by simp
    rw [ha, hb, hact M, hcol_eq]
    fin_cases a <;> fin_cases b
    · exact hspec.1.1.1.2
    · exact hspec.1.2
    · exact hspec.1.1.2
    · exact hspec.2

/-! ## Single-Block Problem 3 Bounds (`Fin 2` and `2 × 2` Grid) -/

/-- Any invertible `2 × 2` binary matrix is synthesized on `K_2` in depth at most `3`. -/
theorem solvesProblem3_complete2 : SolvesProblem3 (⊤ : SimpleGraph (Fin 2)) 3 := by
  rw [solvesProblem3_iff]
  intro A hA
  rw [synthesizes_iff_reduce]
  let g01 : CNOTGate (⊤ : SimpleGraph (Fin 2)) := ⟨0, 1, by decide⟩
  let g10 : CNOTGate (⊤ : SimpleGraph (Fin 2)) := ⟨1, 0, by decide⟩
  let c01 : CNOTCircuit (⊤ : SimpleGraph (Fin 2)) := CNOTCircuit.singleGate g01
  let c10 : CNOTCircuit (⊤ : SimpleGraph (Fin 2)) := CNOTCircuit.singleGate g10
  have hdet : A.det ≠ 0 := by
    have hu := (Matrix.isUnit_iff_isUnit_det A).mp hA
    exact IsUnit.ne_zero hu
  generalize ha00 : A 0 0 = a00
  generalize ha01 : A 0 1 = a01
  generalize ha10 : A 1 0 = a10
  generalize ha11 : A 1 1 = a11
  have hA_eq : A = !![a00, a01; a10, a11] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha00, ha01, ha10, ha11]
  rw [hA_eq] at hdet ⊢
  fin_cases a00 <;> fin_cases a01 <;> fin_cases a10 <;> fin_cases a11
  · exact absurd (by decide) hdet
  · exact absurd (by decide) hdet
  · exact absurd (by decide) hdet
  · exact absurd (by decide) hdet
  · exact absurd (by decide) hdet
  · exact absurd (by decide) hdet
  · refine ⟨(c01.append c10).append c01, by
        simp [c01, c10, CNOTCircuit.depth_append, CNOTCircuit.depth_singleGate], ?_⟩
    ext i j
    simp only [c01, c10, CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_singleGate,
      Matrix.mul_assoc, CNOTGate.toMatrix_mul_apply, g01, g10]
    fin_cases i <;> fin_cases j <;> decide
  · refine ⟨c10.append c01, by
        simp [c01, c10, CNOTCircuit.depth_append, CNOTCircuit.depth_singleGate], ?_⟩
    ext i j
    simp only [c01, c10, CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_singleGate,
      Matrix.mul_assoc, CNOTGate.toMatrix_mul_apply, g01, g10]
    fin_cases i <;> fin_cases j <;> decide
  · exact absurd (by decide) hdet
  · refine ⟨CNOTCircuit.empty, by simp [CNOTCircuit.depth_empty], ?_⟩
    ext i j; simp only [CNOTCircuit.toMatrix_empty, Matrix.one_mul]
    fin_cases i <;> fin_cases j <;> decide
  · exact absurd (by decide) hdet
  · refine ⟨c01, by simp [c01, CNOTCircuit.depth_singleGate], ?_⟩
    ext i j
    simp only [c01, CNOTCircuit.toMatrix_singleGate, CNOTGate.toMatrix_mul_apply, g01]
    fin_cases i <;> fin_cases j <;> decide
  · exact absurd (by decide) hdet
  · refine ⟨c10, by simp [c10, CNOTCircuit.depth_singleGate], ?_⟩
    ext i j
    simp only [c10, CNOTCircuit.toMatrix_singleGate, CNOTGate.toMatrix_mul_apply, g10]
    fin_cases i <;> fin_cases j <;> decide
  · refine ⟨c01.append c10, by
        simp [c01, c10, CNOTCircuit.depth_append, CNOTCircuit.depth_singleGate], ?_⟩
    ext i j
    simp only [c01, c10, CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_singleGate,
      Matrix.mul_assoc, CNOTGate.toMatrix_mul_apply, g01, g10]
    fin_cases i <;> fin_cases j <;> decide
  · exact absurd (by decide) hdet

/-- Any invertible `4 × 4` binary matrix is synthesized on the `2 × 2` grid `grid2x2Graph`
in depth at most `20` (via the Hamiltonian path `0 - 1 - 3 - 2` and `kutin_lnn_depth`). -/
theorem solvesProblem3_grid2x2 : SolvesProblem3 grid2x2Graph 20 := by
  rw [solvesProblem3_iff]
  intro A hA
  let e : Fin 4 ≃ Fin 4 :=
    { toFun := ![0, 1, 3, 2]
      invFun := ![0, 1, 3, 2]
      left_inv := by intro x; fin_cases x <;> decide
      right_inv := by intro x; fin_cases x <;> decide }
  let H : SimpleGraph (Fin 4) := (SimpleGraph.pathGraph 4).map e.toEmbedding
  have hH_le : H ≤ grid2x2Graph := by
    intro u v huv
    rw [SimpleGraph.map_adj] at huv
    rcases huv with ⟨x, y, hxy, rfl, rfl⟩
    rw [SimpleGraph.pathGraph_adj] at hxy
    rw [grid2x2Graph_adj]
    fin_cases x <;> fin_cases y <;> simp [e] at hxy ⊢
  let iso : SimpleGraph.pathGraph 4 ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨a, b, hab, ha, hb⟩
          have hax : a = x := e.injective ha
          have hby : b = y := e.injective hb
          rwa [← hax, ← hby]
        · intro h; exact ⟨x, y, h, rfl, rfl⟩ }
  exact (synthesizes_of_iso iso (fun B hB ↦ kutin_lnn_depth B hB) A hA).mono_graph hH_le

end Papers.arxiv_2303_07302

end
