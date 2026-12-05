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
import Mathlib.Tactic.IntervalCases

/-!
# Construction and Exact Count of Flexible 8-Cycles in `C₄ □ C₄`

Exact construction, alternating-sum computation, injectivity, and cardinality (`2 × 124 = 248`) of
the parametric flexible simple 8-cycles induced by two 4-cycles in
`C₄ □ C₄ = tannerGraph ex12aBase □ tannerGraph ex12aBase`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_00137

section C4Geometry

theorem fin4_ofNat_add (a b : ℕ) :
    Fin.ofNat 4 (a + b) = Fin.ofNat 4 a + Fin.ofNat 4 b := by
  ext; simp [Fin.val_add]

theorem fin4_ofNat_succ (a : ℕ) : Fin.ofNat 4 (a + 1) = Fin.ofNat 4 a + 1 :=
  fin4_ofNat_add a 1

private theorem fin4_ofNat_zero : Fin.ofNat 4 0 = 0 := rfl

private theorem fin4_ofNat_four : Fin.ofNat 4 4 = 0 := by decide

private theorem fin4_step_succ (x s : Fin 4) (L : ℕ) :
    x + s + Fin.ofNat 4 L * s = x + Fin.ofNat 4 (L + 1) * s := by
  rw [fin4_ofNat_succ, add_mul, one_mul, add_assoc, add_comm s]

/-- Equivalence indexing the 4 vertices of `C₄ = tannerGraph ex12aBase` cyclically:
`0 ↦ inr 0`, `1 ↦ inl 0`, `2 ↦ inr 1`, `3 ↦ inl 1`. -/
def c4Vertex : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun
    | 0 => Sum.inr 0
    | 1 => Sum.inl 0
    | 2 => Sum.inr 1
    | 3 => Sum.inl 1
  invFun
    | Sum.inr 0 => 0
    | Sum.inl 0 => 1
    | Sum.inr 1 => 2
    | Sum.inl 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by rcases y with y | y <;> fin_cases y <;> rfl

theorem c4Vertex_0 : c4Vertex 0 = Sum.inr 0 := by rfl
theorem c4Vertex_1 : c4Vertex 1 = Sum.inl 0 := by rfl
theorem c4Vertex_2 : c4Vertex 2 = Sum.inr 1 := by rfl
theorem c4Vertex_3 : c4Vertex 3 = Sum.inl 1 := by rfl

theorem c4Vertex_adj_iff (x y : Fin 4) :
    (tannerGraph ex12aBase).Adj (c4Vertex x) (c4Vertex y) ↔ y = x + 1 ∨ y = x - 1 := by
  fin_cases x <;> fin_cases y <;> decide

/-- Directed step in `Fin 4`: `+1` when `sgn = true`, `-1` (`= 3`) when `sgn = false`. -/
abbrev c4Step (sgn : Bool) : Fin 4 := if sgn then 1 else 3

theorem c4Step_true : c4Step true = 1 := by rfl

theorem c4Step_false : c4Step false = 3 := by rfl

theorem c4_step_dir (sgn : Bool) (x : Fin 4) :
    (tannerGraph ex12aBase).Adj (c4Vertex x) (c4Vertex (x + c4Step sgn)) := by
  cases sgn
  · exact (c4Vertex_adj_iff _ _).mpr (Or.inr (by fin_cases x <;> decide))
  · exact (c4Vertex_adj_iff _ _).mpr (Or.inl (by simp [c4Step]))

/-- Directed path of length `L` starting at `c4Vertex x` in `C₄` with step `c4Step sgn`. -/
def c4DirPath (sgn : Bool) (x : Fin 4) : (L : ℕ) →
    (tannerGraph ex12aBase).Walk (c4Vertex x) (c4Vertex (x + Fin.ofNat 4 L * c4Step sgn))
  | 0 => SimpleGraph.Walk.nil.copy rfl (by rw [fin4_ofNat_zero, zero_mul, add_zero])
  | L + 1 =>
    (SimpleGraph.Walk.cons (c4_step_dir sgn x) (c4DirPath sgn (x + c4Step sgn) L)).copy rfl
      (congrArg c4Vertex (fin4_step_succ x (c4Step sgn) L))

/-- Forward (`+1`) path of length `L` starting at `c4Vertex x` in `C₄`. -/
def c4FwdPath (x : Fin 4) (L : ℕ) :
    (tannerGraph ex12aBase).Walk (c4Vertex x) (c4Vertex (x + Fin.ofNat 4 L)) :=
  (c4DirPath true x L).copy rfl (by simp [c4Step_true])

theorem c4FwdPath_def (x : Fin 4) (L : ℕ) :
    c4FwdPath x L = (c4DirPath true x L).copy rfl (by simp [c4Step_true]) := by rfl

@[simp]
theorem c4DirPath_length (sgn : Bool) (x : Fin 4) : ∀ L : ℕ, (c4DirPath sgn x L).length = L
  | 0 => by simp [c4DirPath]
  | L + 1 => by simp [c4DirPath, c4DirPath_length sgn (x + c4Step sgn) L]

@[simp]
theorem c4FwdPath_length (x : Fin 4) (L : ℕ) : (c4FwdPath x L).length = L := by
  simp [c4FwdPath]

theorem c4DirPath_getVert (sgn : Bool) (x : Fin 4) : ∀ (L k : ℕ), k ≤ L →
    (c4DirPath sgn x L).getVert k = c4Vertex (x + Fin.ofNat 4 k * c4Step sgn)
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [c4DirPath, walk_getVert_copy, SimpleGraph.Walk.getVert_zero, fin4_ofNat_zero, zero_mul,
      add_zero]
  | L + 1, 0, _ => by
    rw [c4DirPath, walk_getVert_copy, SimpleGraph.Walk.getVert_zero, fin4_ofNat_zero, zero_mul,
      add_zero]
  | L + 1, k + 1, hk => by
    rw [c4DirPath, walk_getVert_copy, SimpleGraph.Walk.getVert_cons_succ,
      c4DirPath_getVert sgn (x + c4Step sgn) L k (Nat.succ_le_succ_iff.mp hk)]
    exact congrArg c4Vertex (fin4_step_succ x (c4Step sgn) k)

theorem c4FwdPath_getVert (x : Fin 4) (L k : ℕ) (hk : k ≤ L) :
    (c4FwdPath x L).getVert k = c4Vertex (x + Fin.ofNat 4 k) := by
  rw [c4FwdPath, walk_getVert_copy, c4DirPath_getVert true x L k hk, c4Step_true, mul_one]

theorem mem_edges_c4DirPath_iff (sgn : Bool) (x : Fin 4) :
    ∀ (L : ℕ) (e : Sym2 (Fin 2 ⊕ Fin 2)),
      e ∈ (c4DirPath sgn x L).edges ↔
        ∃ t : ℕ, t < L ∧
          e = s(c4Vertex (x + Fin.ofNat 4 t * c4Step sgn),
            c4Vertex (x + Fin.ofNat 4 t * c4Step sgn + c4Step sgn))
  | 0, e => by simp [c4DirPath]
  | L + 1, e => by
    rw [c4DirPath, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, List.mem_cons,
      mem_edges_c4DirPath_iff sgn (x + c4Step sgn) L e]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ L, by simp⟩
      · refine ⟨t + 1, Nat.succ_lt_succ ht, ?_⟩
        rw [fin4_step_succ x (c4Step sgn) t]
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | zero => left; simp
      | succ t' =>
        right
        refine ⟨t', Nat.succ_lt_succ_iff.mp ht, ?_⟩
        rw [fin4_step_succ x (c4Step sgn) t']

theorem mem_edges_c4FwdPath_iff (x : Fin 4) (L : ℕ) (e : Sym2 (Fin 2 ⊕ Fin 2)) :
    e ∈ (c4FwdPath x L).edges ↔
      ∃ t : ℕ, t < L ∧ e = s(c4Vertex (x + Fin.ofNat 4 t), c4Vertex (x + Fin.ofNat 4 t + 1)) := by
  rw [c4FwdPath, SimpleGraph.Walk.edges_copy, mem_edges_c4DirPath_iff]
  simp [c4Step_true]

theorem walkAltSum_c4DirPath_add (sgn : Bool) {m : ℕ}
    (P : Matrix (Fin 2) (Fin 2) (Fin (m + 1))) (x : Fin 4) :
    ∀ L₁ L₂ : ℕ,
      walkAltSum P (c4DirPath sgn x L₁) +
        walkAltSum P (c4DirPath sgn (x + Fin.ofNat 4 L₁ * c4Step sgn) L₂) =
      walkAltSum P (c4DirPath sgn x (L₁ + L₂))
  | 0, L₂ => by
    have h0 : x + Fin.ofNat 4 0 * c4Step sgn = x := by simp
    rw [c4DirPath, walkAltSum_copy, walkAltSum_nil, zero_add, h0, Nat.zero_add]
  | L₁ + 1, L₂ => by
    have hs : x + Fin.ofNat 4 (L₁ + 1) * c4Step sgn =
        (x + c4Step sgn) + Fin.ofNat 4 L₁ * c4Step sgn :=
      (fin4_step_succ x (c4Step sgn) L₁).symm
    have ih := walkAltSum_c4DirPath_add sgn P (x + c4Step sgn) L₁ L₂
    rw [Nat.succ_add]
    rw [c4DirPath, walkAltSum_copy, walkAltSum_cons]
    conv_rhs => rw [c4DirPath, walkAltSum_copy, walkAltSum_cons]
    rw [hs, add_assoc, ih]

private theorem fin4_ofNat_lt_four_inj {a b : ℕ} (ha : a < 4) (hb : b < 4)
    (heq : Fin.ofNat 4 a = Fin.ofNat 4 b) : a = b := by
  have hval := congrArg Fin.val heq
  simpa [Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval

/-- `c4FwdPath 0 4` is a simple 4-cycle in `C₄`. -/
theorem c4FwdPath_four_isCycle : (c4FwdPath 0 4).IsCycle := by
  refine isCycle_of_three_le_length_nodup _ (by simp) ?_
  have hsup : (c4FwdPath 0 4).support =
      (List.range 5).map fun t ↦ c4Vertex (Fin.ofNat 4 t) := by
    have hmap : ∀ {u v : Fin 2 ⊕ Fin 2} (w : (tannerGraph ex12aBase).Walk u v),
        w.support = (List.range (w.length + 1)).map w.getVert := by
      intro u v w
      induction w with
      | nil => rfl
      | cons h rest ih =>
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.length_cons,
          List.range_succ_eq_map, List.map_cons, List.map_map, ih]
        rfl
    rw [hmap, c4FwdPath_length]
    refine List.map_congr_left fun t ht ↦ ?_
    rw [List.mem_range] at ht
    rw [c4FwdPath_getVert 0 4 t (by omega), zero_add]
  have htail : (c4FwdPath 0 4).support.tail =
      (List.range 4).map fun t ↦ c4Vertex (Fin.ofNat 4 (t + 1)) := by
    rw [hsup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rfl
  rw [htail]
  refine List.Nodup.map_on (fun a ha b hb heq ↦ ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  have hfin : Fin.ofNat 4 (a + 1) = Fin.ofNat 4 (b + 1) := c4Vertex.injective heq
  interval_cases a <;> interval_cases b <;> simp_all [Fin.ofNat]

/-- Exact alternating sum of `c4FwdPath 0 4` on `ex12aPart a₁ a₂ a₃ a₄`. -/
theorem walkAltSum_c4FwdPath_four {m : ℕ} (a₁ a₂ a₃ a₄ : Fin (m + 1)) :
    walkAltSum (ex12aPart a₁ a₂ a₃ a₄) (c4FwdPath 0 4) =
      (a₁ : ℕ) - (a₂ : ℕ) + (a₄ : ℕ) - (a₃ : ℕ) := by
  rw [c4FwdPath, walkAltSum_copy]
  simp only [c4DirPath, walkAltSum_copy, walkAltSum_cons, walkAltSum_nil, c4Step_true]
  have h0 : c4Vertex 0 = Sum.inr 0 := rfl
  have h1 : c4Vertex (0 + 1) = Sum.inl 0 := rfl
  have h2 : c4Vertex (0 + 1 + 1) = Sum.inr 1 := rfl
  have h3 : c4Vertex (0 + 1 + 1 + 1) = Sum.inl 1 := rfl
  have h4 : c4Vertex (0 + 1 + 1 + 1 + 1) = Sum.inr 0 := rfl
  rw [h0, h1, h2, h3, h4]
  simp only [tannerEdgeWeight_inr_inl, tannerEdgeWeight_inl_inr, ex12aPart_def]
  simp [Matrix.of_apply]
  ring

/-- Alternating sum of `c4DirPath sgn x 4` equals `± walkAltSum P (c4FwdPath 0 4)`. -/
theorem walkAltSum_c4DirPath_four (sgn : Bool) {m : ℕ}
    (P : Matrix (Fin 2) (Fin 2) (Fin (m + 1))) (x : Fin 4) :
    walkAltSum P (c4DirPath sgn x 4) =
      if sgn then walkAltSum P (c4FwdPath 0 4) else -walkAltSum P (c4FwdPath 0 4) := by
  have hstep : ∀ s (y : Fin 4),
      walkAltSum P (c4DirPath s y 4) =
        ∑ t : Fin 4, tannerEdgeWeight P (c4Vertex (y + t * c4Step s))
          (c4Vertex (y + (t + 1) * c4Step s)) := by
    intro s y
    rw [walkAltSum_eq_sum_range_getVert, c4DirPath_length, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [c4DirPath_getVert s y 4 t.val (by omega), c4DirPath_getVert s y 4 (t.val + 1) (by omega)]
    have hft : Fin.ofNat 4 t.val = t := Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt t.isLt])
    have hft1 : Fin.ofNat 4 (t.val + 1) = t + 1 := by
      rw [fin4_ofNat_succ, hft]
    rw [hft, hft1]
  cases sgn
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hstep false x, c4FwdPath, walkAltSum_copy, hstep true 0]
    simp only [c4Step_false, c4Step_true, zero_add, mul_one]
    fin_cases x <;>
      simp [Fin.sum_univ_four, c4Vertex, tannerEdgeWeight_inr_inl, tannerEdgeWeight_inl_inr] <;>
      ring
  · simp only [↓reduceIte]
    rw [hstep true x, c4FwdPath, walkAltSum_copy, hstep true 0]
    simp only [c4Step_true, mul_one, zero_add]
    have hshift : ∀ t : Fin 4, x + (t + 1) = (x + t) + 1 := fun t ↦ by ac_rfl
    simp only [hshift]
    exact Equiv.sum_comp (Equiv.addLeft x) fun t : Fin 4 ↦
      tannerEdgeWeight P (c4Vertex t) (c4Vertex (t + 1))

end C4Geometry

section C4FlexConstruction

/-- Weak compositions `(c₀, c₁, c₂, c₃)` of `4` vertical `C₄`-steps with each `c i < 4`
(cardinality `31`). -/
abbrev C4Comp31 : Type :=
  {c : Fin 4 → ℕ // (∑ i : Fin 4, c i) = 4 ∧ ∀ i : Fin 4, c i < 4}

instance instDecidableEqC4Comp31 : DecidableEq C4Comp31 :=
  inferInstanceAs (DecidableEq {c : Fin 4 → ℕ // (∑ i : Fin 4, c i) = 4 ∧ ∀ i : Fin 4, c i < 4})

/-- Finset of all `31` quadruples `(c₀, c₁, c₂, c₃) : (Fin 4)⁴` summing to `4`. -/
@[expose] def c4Comp31TupleFinset : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun t ↦ t.1.val + t.2.1.val + t.2.2.1.val + t.2.2.2.val = 4

theorem c4Comp31TupleFinset_def :
    c4Comp31TupleFinset =
      Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
        t.1.val + t.2.1.val + t.2.2.1.val + t.2.2.2.val = 4 := by rfl

theorem c4Comp31TupleFinset_card : c4Comp31TupleFinset.card = 31 := by decide

/-- Equivalence between `C4Comp31` and `c4Comp31TupleFinset`. -/
@[expose] def c4Comp31Equiv :
    C4Comp31 ≃ {t : Fin 4 × Fin 4 × Fin 4 × Fin 4 // t ∈ c4Comp31TupleFinset} where
  toFun c :=
    ⟨(⟨c.1 0, c.2.2 0⟩, ⟨c.1 1, c.2.2 1⟩, ⟨c.1 2, c.2.2 2⟩, ⟨c.1 3, c.2.2 3⟩), by
      have hs := c.2.1
      rw [Fin.sum_univ_four] at hs
      simpa [c4Comp31TupleFinset, add_assoc] using hs⟩
  invFun t :=
    ⟨![t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val], by
      refine ⟨?_, fun i ↦ by fin_cases i <;> simp⟩
      have ht := t.2
      simp only [c4Comp31TupleFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [Fin.sum_univ_four]
      simpa [add_assoc] using ht⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv t := by
    rcases t with ⟨⟨a, b, c, d⟩, ht⟩
    rfl

@[simp]
theorem c4Comp31Equiv_apply (c : C4Comp31) :
    (c4Comp31Equiv c).1 =
      (⟨c.1 0, c.2.2 0⟩, ⟨c.1 1, c.2.2 1⟩, ⟨c.1 2, c.2.2 2⟩, ⟨c.1 3, c.2.2 3⟩) := by rfl

instance instFintypeC4Comp31 : Fintype C4Comp31 :=
  Fintype.ofEquiv {t : Fin 4 × Fin 4 × Fin 4 × Fin 4 // t ∈ c4Comp31TupleFinset} c4Comp31Equiv.symm

theorem card_c4Comp31 : Fintype.card C4Comp31 = 31 := by
  rw [Fintype.card_congr c4Comp31Equiv, Fintype.card_coe, c4Comp31TupleFinset_card]

theorem c4Comp31_sum_four (c : C4Comp31) :
    c.1 0 + c.1 1 + c.1 2 + c.1 3 = 4 := by
  have hs := c.2.1
  rw [Fin.sum_univ_four] at hs
  omega

theorem fin4_y4_eq (y₀ s : Fin 4) (c : C4Comp31) :
    y₀ + Fin.ofNat 4 (c.1 0) * s + Fin.ofNat 4 (c.1 1) * s + Fin.ofNat 4 (c.1 2) * s +
      Fin.ofNat 4 (c.1 3) * s = y₀ := by
  have h4 : c.1 0 + (c.1 1 + (c.1 2 + c.1 3)) = 4 := by
    have := c4Comp31_sum_four c; omega
  rw [add_assoc, add_assoc, add_assoc, ← add_mul, ← add_mul, ← add_mul, ← fin4_ofNat_add,
    ← fin4_ofNat_add, ← fin4_ofNat_add, h4, fin4_ofNat_four, zero_mul, add_zero]

/-- Parametric walk `c4c4FlexBoxWalk sgn y₀ c` of length `8` in `C₄ □ C₄`. -/
def c4c4FlexBoxWalk (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk
      (c4Vertex 0, c4Vertex y₀) (c4Vertex 0, c4Vertex y₀) :=
  let s := c4Step sgn
  let y₁ := y₀ + Fin.ofNat 4 (c.1 0) * s
  let y₂ := y₁ + Fin.ofNat 4 (c.1 1) * s
  let y₃ := y₂ + Fin.ofNat 4 (c.1 2) * s
  let w₀ := ((c4DirPath sgn y₀ (c.1 0)).boxProdRight (tannerGraph ex12aBase) (c4Vertex 0)).append
    (.cons (SimpleGraph.boxProd_adj_left.mpr (c4_step_dir true 0)) .nil)
  let w₁ := ((c4DirPath sgn y₁ (c.1 1)).boxProdRight (tannerGraph ex12aBase) (c4Vertex 1)).append
    (.cons (SimpleGraph.boxProd_adj_left.mpr (c4_step_dir true 1)) .nil)
  let w₂ := ((c4DirPath sgn y₂ (c.1 2)).boxProdRight (tannerGraph ex12aBase) (c4Vertex 2)).append
    (.cons (SimpleGraph.boxProd_adj_left.mpr (c4_step_dir true 2)) .nil)
  let w₃ := ((c4DirPath sgn y₃ (c.1 3)).boxProdRight (tannerGraph ex12aBase) (c4Vertex 3)).append
    (.cons (SimpleGraph.boxProd_adj_left.mpr (c4_step_dir true 3)) .nil)
  ((w₀.append (w₁.append (w₂.append w₃))).copy rfl (by
    refine Prod.ext (congrArg c4Vertex (by decide)) (congrArg c4Vertex ?_)
    exact fin4_y4_eq y₀ s c))

@[simp]
theorem c4c4FlexBoxWalk_length (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    (c4c4FlexBoxWalk sgn y₀ c).length = 8 := by
  have hlen : ∀ {b₁ b₂ : Fin 2 ⊕ Fin 2} (w : (tannerGraph ex12aBase).Walk b₁ b₂)
      (a : Fin 2 ⊕ Fin 2), (w.boxProdRight (tannerGraph ex12aBase) a).length = w.length :=
    fun w a ↦ SimpleGraph.Walk.length_map _ w
  dsimp only [c4c4FlexBoxWalk]
  simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append, hlen,
    c4DirPath_length, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
  have hs := c4Comp31_sum_four c
  omega

theorem support_boxProdRight {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (a : V) : ∀ {b₁ b₂ : W} (w : H.Walk b₁ b₂),
      (w.boxProdRight G a).support = w.support.map (fun b ↦ (a, b))
  | _, _, .nil => rfl
  | _, _, .cons h rest => by
    change (_, _) :: (rest.boxProdRight G a).support = _
    rw [support_boxProdRight a rest]; rfl

private theorem c4DirPath_support (sgn : Bool) (y : Fin 4) : ∀ L : ℕ,
    (c4DirPath sgn y L).support =
      (List.range (L + 1)).map fun t ↦ c4Vertex (y + Fin.ofNat 4 t * c4Step sgn)
  | 0 => by simp [c4DirPath]
  | L + 1 => by
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons]
    rw [c4DirPath, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      c4DirPath_support sgn (y + c4Step sgn) L, List.map_map]
    congr 1
    · simp
    · refine List.map_congr_left fun t _ ↦ ?_
      exact congrArg c4Vertex (fin4_step_succ y (c4Step sgn) t)

private theorem fin4_mul_c4Step_inj (sgn : Bool) {a b : ℕ} (ha : a < 4) (hb : b < 4)
    (heq : Fin.ofNat 4 a * c4Step sgn = Fin.ofNat 4 b * c4Step sgn) : a = b := by
  have h1 : Fin.ofNat 4 a = Fin.ofNat 4 b := by
    cases sgn
    · have hsq : c4Step false * c4Step false = 1 := by decide
      calc Fin.ofNat 4 a = Fin.ofNat 4 a * (c4Step false * c4Step false) := by rw [hsq, mul_one]
        _ = (Fin.ofNat 4 a * c4Step false) * c4Step false := (mul_assoc _ _ _).symm
        _ = (Fin.ofNat 4 b * c4Step false) * c4Step false := by rw [heq]
        _ = Fin.ofNat 4 b * (c4Step false * c4Step false) := mul_assoc _ _ _
        _ = Fin.ofNat 4 b := by rw [hsq, mul_one]
    · simpa [c4Step_true] using heq
  exact fin4_ofNat_lt_four_inj ha hb h1

private theorem c4DirPath_support_nodup (sgn : Bool) (y : Fin 4) {L : ℕ} (hL : L < 4) :
    (c4DirPath sgn y L).support.Nodup := by
  rw [c4DirPath_support]
  refine List.Nodup.map_on (fun a ha b hb heq ↦ ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  have hinj := c4Vertex.injective heq
  have hdiff : Fin.ofNat 4 a * c4Step sgn = Fin.ofNat 4 b * c4Step sgn := by
    calc Fin.ofNat 4 a * c4Step sgn = (y + Fin.ofNat 4 a * c4Step sgn) - y := by abel
      _ = (y + Fin.ofNat 4 b * c4Step sgn) - y := by rw [hinj]
      _ = Fin.ofNat 4 b * c4Step sgn := by abel
  exact fin4_mul_c4Step_inj sgn (by omega) (by omega) hdiff

private theorem walk_support_tail_append_cons {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (h : G.Adj v z) :
    (p.append (.cons h .nil)).support.tail = p.support.tail ++ [z] := by
  cases p with
  | nil => rfl
  | cons _ p' => simp [SimpleGraph.Walk.support_append]

private theorem walk_append_support_tail_c4 {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {w : V} (q : G.Walk v w) :
    (p.append q).support.tail = p.support.tail ++ q.support.tail := by
  cases p with
  | nil => rfl
  | cons _ p' => simp [SimpleGraph.Walk.support_append]

private theorem walk_support_eq_head_cons_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support = u :: p.support.tail := by
  cases p <;> rfl

theorem c4c4FlexBoxWalk_isCycle (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    (c4c4FlexBoxWalk sgn y₀ c).IsCycle := by
  refine isCycle_of_three_le_length_nodup _ (by rw [c4c4FlexBoxWalk_length]; omega) ?_
  let s := c4Step sgn
  let y₁ := y₀ + Fin.ofNat 4 (c.1 0) * s
  let y₂ := y₁ + Fin.ofNat 4 (c.1 1) * s
  let y₃ := y₂ + Fin.ofNat 4 (c.1 2) * s
  let p₀ := c4DirPath sgn y₀ (c.1 0)
  let p₁ := c4DirPath sgn y₁ (c.1 1)
  let p₂ := c4DirPath sgn y₂ (c.1 2)
  let p₃ := c4DirPath sgn y₃ (c.1 3)
  let L₀ := (p₀.support.map fun b ↦ (c4Vertex 0, b))
  let L₁ := (p₁.support.map fun b ↦ (c4Vertex 1, b))
  let L₂ := (p₂.support.map fun b ↦ (c4Vertex 2, b))
  let L₃ := (p₃.support.map fun b ↦ (c4Vertex 3, b))
  have htail :
      (c4c4FlexBoxWalk sgn y₀ c).support.tail =
        (p₀.support.tail.map fun b ↦ (c4Vertex 0, b)) ++
        ((c4Vertex 1, c4Vertex y₁) :: (p₁.support.tail.map fun b ↦ (c4Vertex 1, b))) ++
        ((c4Vertex 2, c4Vertex y₂) :: (p₂.support.tail.map fun b ↦ (c4Vertex 2, b))) ++
        ((c4Vertex 3, c4Vertex y₃) :: (p₃.support.tail.map fun b ↦ (c4Vertex 3, b))) ++
        [(c4Vertex 0, c4Vertex y₀)] := by
    dsimp only [c4c4FlexBoxWalk]
    let w₀ := ((c4DirPath sgn y₀ (c.1 0)).boxProdRight (tannerGraph ex12aBase) (c4Vertex 0)).append
      (.cons (SimpleGraph.boxProd_adj_left.mpr (c4_step_dir true 0)) .nil)
    let w₁ := ((c4DirPath sgn y₁ (c.1 1)).boxProdRight (tannerGraph ex12aBase) (c4Vertex 1)).append
      (.cons (SimpleGraph.boxProd_adj_left.mpr (c4_step_dir true 1)) .nil)
    let w₂ := ((c4DirPath sgn y₂ (c.1 2)).boxProdRight (tannerGraph ex12aBase) (c4Vertex 2)).append
      (.cons (SimpleGraph.boxProd_adj_left.mpr (c4_step_dir true 2)) .nil)
    rw [SimpleGraph.Walk.support_copy, walk_append_support_tail_c4 w₀,
      walk_append_support_tail_c4 w₁, walk_append_support_tail_c4 w₂]
    dsimp only [w₀, w₁, w₂]
    rw [walk_support_tail_append_cons, walk_support_tail_append_cons,
      walk_support_tail_append_cons, walk_support_tail_append_cons]
    simp only [support_boxProdRight, List.map_tail, c4Step_true]
    have h01 : (0 : Fin 4) + 1 = 1 := rfl
    have h12 : (1 : Fin 4) + 1 = 2 := rfl
    have h23 : (2 : Fin 4) + 1 = 3 := rfl
    have h30 : (3 : Fin 4) + 1 = 0 := rfl
    have hlast :
        (c4Vertex 0, c4Vertex (y₃ + Fin.ofNat 4 (c.1 3) * s)) = (c4Vertex 0, c4Vertex y₀) :=
      Prod.ext rfl (congrArg c4Vertex (fin4_y4_eq y₀ s c))
    rw [h01, h12, h23, h30, hlast]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hperm : List.Perm (c4c4FlexBoxWalk sgn y₀ c).support.tail (L₀ ++ L₁ ++ L₂ ++ L₃) := by
    rw [htail]
    have hL₀ : L₀ = (c4Vertex 0, c4Vertex y₀) :: (p₀.support.tail.map fun b ↦ (c4Vertex 0, b)) := by
      conv_lhs => dsimp [L₀]; rw [walk_support_eq_head_cons_tail p₀, List.map_cons]
    have hL₁ : L₁ = (c4Vertex 1, c4Vertex y₁) :: (p₁.support.tail.map fun b ↦ (c4Vertex 1, b)) := by
      conv_lhs => dsimp [L₁]; rw [walk_support_eq_head_cons_tail p₁, List.map_cons]
    have hL₂ : L₂ = (c4Vertex 2, c4Vertex y₂) :: (p₂.support.tail.map fun b ↦ (c4Vertex 2, b)) := by
      conv_lhs => dsimp [L₂]; rw [walk_support_eq_head_cons_tail p₂, List.map_cons]
    have hL₃ : L₃ = (c4Vertex 3, c4Vertex y₃) :: (p₃.support.tail.map fun b ↦ (c4Vertex 3, b)) := by
      conv_lhs => dsimp [L₃]; rw [walk_support_eq_head_cons_tail p₃, List.map_cons]
    rw [hL₀, hL₁, hL₂, hL₃]
    have hrot := List.perm_append_comm
      (l₁ := (p₀.support.tail.map fun b ↦ (c4Vertex 0, b)) ++
        ((c4Vertex 1, c4Vertex y₁) :: (p₁.support.tail.map fun b ↦ (c4Vertex 1, b))) ++
        ((c4Vertex 2, c4Vertex y₂) :: (p₂.support.tail.map fun b ↦ (c4Vertex 2, b))) ++
        ((c4Vertex 3, c4Vertex y₃) :: (p₃.support.tail.map fun b ↦ (c4Vertex 3, b))))
      (l₂ := [(c4Vertex 0, c4Vertex y₀)])
    simpa [List.append_assoc] using hrot
  rw [hperm.nodup_iff]
  have hn0 : L₀.Nodup :=
    (c4DirPath_support_nodup sgn y₀ (c.2.2 0)).map (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hn1 : L₁.Nodup :=
    (c4DirPath_support_nodup sgn y₁ (c.2.2 1)).map (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hn2 : L₂.Nodup :=
    (c4DirPath_support_nodup sgn y₂ (c.2.2 2)).map (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hn3 : L₃.Nodup :=
    (c4DirPath_support_nodup sgn y₃ (c.2.2 3)).map (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hdisj : ∀ (x₁ x₂ : Fin 4) (s₁ s₂ : List (Fin 2 ⊕ Fin 2)), x₁ ≠ x₂ →
      ∀ u ∈ (s₁.map fun b ↦ (c4Vertex x₁, b)),
      ∀ v ∈ (s₂.map fun b ↦ (c4Vertex x₂, b)), u ≠ v := by
    intro x₁ x₂ s₁ s₂ hne u hu v hv heq
    rw [List.mem_map] at hu hv
    rcases hu with ⟨_, _, rfl⟩
    rcases hv with ⟨_, _, rfl⟩
    exact hne (c4Vertex.injective (Prod.mk.inj heq).1)
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hn0, hn1, hdisj 0 1 _ _ (by decide)⟩, hn2, fun v hv01 w hw2 ↦ ?_⟩, hn3,
    fun v hv012 w hw3 ↦ ?_⟩
  · rcases List.mem_append.mp hv01 with hv0 | hv1
    · exact hdisj 0 2 _ _ (by decide) v hv0 w hw2
    · exact hdisj 1 2 _ _ (by decide) v hv1 w hw2
  · rcases List.mem_append.mp hv012 with hv01 | hv2
    · rcases List.mem_append.mp hv01 with hv0 | hv1
      · exact hdisj 0 3 _ _ (by decide) v hv0 w hw3
      · exact hdisj 1 3 _ _ (by decide) v hv1 w hw3
    · exact hdisj 2 3 _ _ (by decide) v hv2 w hw3

private theorem ofBoxProdLeft_copy {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    {p q p' q' : V × W} (w : (G □ H).Walk p q) (hp : p = p') (hq : q = q') :
    (w.copy hp hq).ofBoxProdLeft =
      w.ofBoxProdLeft.copy (congrArg Prod.fst hp) (congrArg Prod.fst hq) := by
  subst hp; subst hq; rfl

private theorem ofBoxProdRight_copy {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    {p q p' q' : V × W} (w : (G □ H).Walk p q) (hp : p = p') (hq : q = q') :
    (w.copy hp hq).ofBoxProdRight =
      w.ofBoxProdRight.copy (congrArg Prod.snd hp) (congrArg Prod.snd hq) := by
  subst hp; subst hq; rfl

theorem c4c4FlexBoxWalk_ofBoxProdLeft_eq (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    (c4c4FlexBoxWalk sgn y₀ c).ofBoxProdLeft =
      ((c4FwdPath 0 4).copy rfl (by simp)) := by
  dsimp only [c4c4FlexBoxWalk]
  rw [ofBoxProdLeft_copy]
  simp only [ofBoxProdLeft_append, ofBoxProdLeft_boxProdRight, SimpleGraph.Walk.nil_append,
    ofBoxProdLeft_cons_left _ (c4_step_dir true _)]
  rfl

private theorem ofBoxProdRight_boxProdRight {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] (a : V) :
    ∀ {b₁ b₂ : W} (w : H.Walk b₁ b₂),
      (w.boxProdRight G a).ofBoxProdRight = w
  | _, _, .nil => rfl
  | _, _, .cons h rest => by
    change (SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_right.mpr h)
      (rest.boxProdRight G a)).ofBoxProdRight = SimpleGraph.Walk.cons h rest
    rw [ofBoxProdRight_cons_right _ h, ofBoxProdRight_boxProdRight a rest]

theorem c4c4FlexBoxWalk_ofBoxProdRight_eq (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    (c4c4FlexBoxWalk sgn y₀ c).ofBoxProdRight =
      let s := c4Step sgn
      let y₁ := y₀ + Fin.ofNat 4 (c.1 0) * s
      let y₂ := y₁ + Fin.ofNat 4 (c.1 1) * s
      let y₃ := y₂ + Fin.ofNat 4 (c.1 2) * s
      ((c4DirPath sgn y₀ (c.1 0)).append
        ((c4DirPath sgn y₁ (c.1 1)).append
          ((c4DirPath sgn y₂ (c.1 2)).append (c4DirPath sgn y₃ (c.1 3))))).copy rfl
        (congrArg c4Vertex (fin4_y4_eq y₀ s c)) := by
  have hnil : ∀ a b : Fin 2 ⊕ Fin 2,
      (SimpleGraph.Walk.nil :
        ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)).Walk (a, b) (a, b)).ofBoxProdRight =
        .nil := fun _ _ ↦ rfl
  dsimp only [c4c4FlexBoxWalk]
  rw [ofBoxProdRight_copy]
  simp only [ofBoxProdRight_append, ofBoxProdRight_boxProdRight, ofBoxProdRight_cons_left,
    hnil, SimpleGraph.Walk.append_nil]

theorem c4c4FlexBoxWalk_altSum (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) {m : ℕ}
    (Pa Pb : Matrix (Fin 2) (Fin 2) (Fin (m + 1))) :
    walkAltSum (hgpPartition m Pa Pb) (ofBoxWalk (c4c4FlexBoxWalk sgn y₀ c)) =
      walkAltSum Pa (c4FwdPath 0 4) +
        (if sgn then walkAltSum Pb (c4FwdPath 0 4) else -walkAltSum Pb (c4FwdPath 0 4)) := by
  rw [walkAltSum_ofBoxWalk, c4c4FlexBoxWalk_ofBoxProdLeft_eq, c4c4FlexBoxWalk_ofBoxProdRight_eq]
  rw [walkAltSum_copy, walkAltSum_copy]
  rw [walkAltSum_append, walkAltSum_append, walkAltSum_append]
  rw [walkAltSum_c4DirPath_add, walkAltSum_c4DirPath_add, walkAltSum_c4DirPath_add]
  have hs4 : c.1 0 + c.1 1 + c.1 2 + c.1 3 = 4 := c4Comp31_sum_four c
  have hadd : c.1 0 + (c.1 1 + (c.1 2 + c.1 3)) = 4 := by omega
  rw [hadd, walkAltSum_c4DirPath_four sgn Pb y₀]

/-- Exact alternating sum on `ex12aPart a₁ a₂ a₃ a₄` and `ex12aPart b₁ b₂ b₃ b₄`. -/
theorem c4c4FlexBoxWalk_altSum_ex12a (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) {m : ℕ}
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin (m + 1)) :
    let sa : ℤ := (a₁ : ℕ) - (a₂ : ℕ) + (a₄ : ℕ) - (a₃ : ℕ)
    let sb : ℤ := (b₁ : ℕ) - (b₂ : ℕ) + (b₄ : ℕ) - (b₃ : ℕ)
    walkAltSum (hgpPartition m (ex12aPart a₁ a₂ a₃ a₄) (ex12aPart b₁ b₂ b₃ b₄))
      (ofBoxWalk (c4c4FlexBoxWalk sgn y₀ c)) = if sgn then sa + sb else sa - sb := by
  rw [c4c4FlexBoxWalk_altSum, walkAltSum_c4FwdPath_four, walkAltSum_c4FwdPath_four]
  cases sgn <;> simp; ring

/-- Unoriented simple 8-cycle for `c4c4FlexBoxWalk sgn y₀ c`. -/
def c4c4FlexSimple (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    SimpleGraph.SimpleCycle ((tannerGraph ex12aBase) □ (tannerGraph ex12aBase)) :=
  SimpleGraph.SimpleCycle.ofWalk (c4c4FlexBoxWalk sgn y₀ c) (c4c4FlexBoxWalk_isCycle sgn y₀ c)

theorem c4c4FlexSimple_def (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4c4FlexSimple sgn y₀ c =
      SimpleGraph.SimpleCycle.ofWalk (c4c4FlexBoxWalk sgn y₀ c)
        (c4c4FlexBoxWalk_isCycle sgn y₀ c) := by
  rfl

@[simp]
theorem c4c4FlexSimple_length (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    (c4c4FlexSimple sgn y₀ c).length = 8 := by
  simp [c4c4FlexSimple]

/-- Vertical `y`-coordinate at the start of the `x`-th column (`0 ≤ x ≤ 3`) of
`c4c4FlexBoxWalk sgn y₀ c`. -/
def c4FlexBase (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) : Fin 4 → Fin 4
  | 0 => y₀
  | 1 => y₀ + Fin.ofNat 4 (c.1 0) * c4Step sgn
  | 2 => y₀ + Fin.ofNat 4 (c.1 0 + c.1 1) * c4Step sgn
  | 3 => y₀ + Fin.ofNat 4 (c.1 0 + c.1 1 + c.1 2) * c4Step sgn

/-- Vertical `y`-coordinate at which the `x`-th horizontal step `x → x + 1` occurs in
`c4c4FlexBoxWalk sgn y₀ c`. -/
def c4FlexHLevel (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) : Fin 4 → Fin 4
  | 0 => y₀ + Fin.ofNat 4 (c.1 0) * c4Step sgn
  | 1 => y₀ + Fin.ofNat 4 (c.1 0 + c.1 1) * c4Step sgn
  | 2 => y₀ + Fin.ofNat 4 (c.1 0 + c.1 1 + c.1 2) * c4Step sgn
  | 3 => y₀

@[simp]
theorem c4FlexBase_zero (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4FlexBase sgn y₀ c 0 = y₀ := by rfl

@[simp]
theorem c4FlexBase_one (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4FlexBase sgn y₀ c 1 = y₀ + Fin.ofNat 4 (c.1 0) * c4Step sgn := by rfl

@[simp]
theorem c4FlexBase_two (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4FlexBase sgn y₀ c 2 = y₀ + Fin.ofNat 4 (c.1 0 + c.1 1) * c4Step sgn := by rfl

@[simp]
theorem c4FlexBase_three (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4FlexBase sgn y₀ c 3 = y₀ + Fin.ofNat 4 (c.1 0 + c.1 1 + c.1 2) * c4Step sgn := by rfl

@[simp]
theorem c4FlexHLevel_zero (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4FlexHLevel sgn y₀ c 0 = y₀ + Fin.ofNat 4 (c.1 0) * c4Step sgn := by rfl

@[simp]
theorem c4FlexHLevel_one (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4FlexHLevel sgn y₀ c 1 = y₀ + Fin.ofNat 4 (c.1 0 + c.1 1) * c4Step sgn := by rfl

@[simp]
theorem c4FlexHLevel_two (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4FlexHLevel sgn y₀ c 2 = y₀ + Fin.ofNat 4 (c.1 0 + c.1 1 + c.1 2) * c4Step sgn := by rfl

@[simp]
theorem c4FlexHLevel_three (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) :
    c4FlexHLevel sgn y₀ c 3 = y₀ := by rfl

theorem c4FlexHLevel_eq_add (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31) (x : Fin 4) :
    c4FlexHLevel sgn y₀ c x =
      c4FlexBase sgn y₀ c x + Fin.ofNat 4 (c.1 x) * c4Step sgn := by
  fin_cases x
  · simp
  · change y₀ + Fin.ofNat 4 (c.1 0 + c.1 1) * c4Step sgn =
      y₀ + Fin.ofNat 4 (c.1 0) * c4Step sgn + Fin.ofNat 4 (c.1 1) * c4Step sgn
    rw [fin4_ofNat_add, add_mul, add_assoc]
  · change y₀ + Fin.ofNat 4 (c.1 0 + c.1 1 + c.1 2) * c4Step sgn =
      y₀ + Fin.ofNat 4 (c.1 0 + c.1 1) * c4Step sgn + Fin.ofNat 4 (c.1 2) * c4Step sgn
    rw [fin4_ofNat_add, add_mul, add_assoc]
  · change y₀ = y₀ + Fin.ofNat 4 (c.1 0 + c.1 1 + c.1 2) * c4Step sgn +
      Fin.ofNat 4 (c.1 3) * c4Step sgn
    rw [add_assoc, ← add_mul, ← fin4_ofNat_add, c4Comp31_sum_four, fin4_ofNat_four,
      zero_mul, add_zero]

theorem edges_boxProdRight {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (a : V) {b₁ b₂ : W} (w : H.Walk b₁ b₂) :
    (w.boxProdRight G a).edges = w.edges.map (Sym2.map fun b ↦ (a, b)) := by
  induction w with
  | nil => rfl
  | @cons u v _ h rest ih =>
    change s((a, u), (a, v)) :: (rest.boxProdRight G a).edges = _
    rw [ih]; rfl

theorem mem_edges_boxProdRight {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (a : V) {b₁ b₂ : W} (w : H.Walk b₁ b₂) (e : Sym2 (V × W)) :
    e ∈ (w.boxProdRight G a).edges ↔
      ∃ e₀ ∈ w.edges, Sym2.map (fun b ↦ (a, b)) e₀ = e := by
  rw [edges_boxProdRight, List.mem_map]

theorem mem_edges_c4c4FlexSimple_iff (sgn : Bool) (y₀ : Fin 4) (c : C4Comp31)
    (e : Sym2 ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2))) :
    e ∈ (c4c4FlexSimple sgn y₀ c).edges ↔
      (∃ x : Fin 4,
        e = s((c4Vertex x, c4Vertex (c4FlexHLevel sgn y₀ c x)),
              (c4Vertex (x + 1), c4Vertex (c4FlexHLevel sgn y₀ c x)))) ∨
      (∃ (x : Fin 4) (t : ℕ), t < c.1 x ∧
        e = s((c4Vertex x, c4Vertex (c4FlexBase sgn y₀ c x + Fin.ofNat 4 t * c4Step sgn)),
              (c4Vertex x, c4Vertex
                (c4FlexBase sgn y₀ c x + Fin.ofNat 4 t * c4Step sgn + c4Step sgn)))) := by
  rw [c4c4FlexSimple, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
  dsimp only [c4c4FlexBoxWalk]
  rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append,
    SimpleGraph.Walk.edges_append]
  simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    mem_edges_boxProdRight, mem_edges_c4DirPath_iff]
  have hy1 : y₀ + Fin.ofNat 4 (c.1 0) * c4Step sgn = c4FlexBase sgn y₀ c 1 := rfl
  have hy2 : y₀ + Fin.ofNat 4 (c.1 0) * c4Step sgn + Fin.ofNat 4 (c.1 1) * c4Step sgn =
      c4FlexBase sgn y₀ c 2 := by
    simp only [c4FlexBase_two, fin4_ofNat_add, add_mul, add_assoc]
  have hy3 : y₀ + Fin.ofNat 4 (c.1 0) * c4Step sgn + Fin.ofNat 4 (c.1 1) * c4Step sgn +
      Fin.ofNat 4 (c.1 2) * c4Step sgn = c4FlexBase sgn y₀ c 3 := by
    simp only [c4FlexBase_three, fin4_ofNat_add, add_mul, add_assoc]
  have hy4 : y₀ + Fin.ofNat 4 (c.1 0) * c4Step sgn + Fin.ofNat 4 (c.1 1) * c4Step sgn +
      Fin.ofNat 4 (c.1 2) * c4Step sgn + Fin.ofNat 4 (c.1 3) * c4Step sgn = y₀ := by
    rw [hy3]
    simpa [c4FlexHLevel_three] using (c4FlexHLevel_eq_add sgn y₀ c 3).symm
  have h01 : (0 : Fin 4) + c4Step true = 1 := by simp [c4Step_true]
  have h12 : (1 : Fin 4) + c4Step true = 2 := by simp [c4Step_true]
  have h23 : (2 : Fin 4) + c4Step true = 3 := by simp [c4Step_true]
  have h30 : (3 : Fin 4) + c4Step true = 0 := by decide
  constructor
  · rintro ((⟨_, ⟨t, ht, rfl⟩, rfl⟩ | rfl) | (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | rfl) |
      (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | rfl) | (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | rfl))
    · exact Or.inr ⟨0, t, ht, rfl⟩
    · exact Or.inl ⟨0, by rw [h01]; rfl⟩
    · exact Or.inr ⟨1, t, ht, by rw [hy1]; rfl⟩
    · exact Or.inl ⟨1, by rw [h12, hy2]; rfl⟩
    · exact Or.inr ⟨2, t, ht, by rw [hy2]; rfl⟩
    · exact Or.inl ⟨2, by rw [h23, hy3]; rfl⟩
    · exact Or.inr ⟨3, t, ht, by rw [hy3]; rfl⟩
    · exact Or.inl ⟨3, by rw [h30, hy4]; rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨x, t, ht, rfl⟩)
    · fin_cases x
      · left; right; rw [h01]; rfl
      · right; left; right; rw [h12, hy2]; rfl
      · right; right; left; right; rw [h23, hy3]; rfl
      · right; right; right; right; rw [h30, hy4]; rfl
    · fin_cases x
      · left; left; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      · right; left; left; refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩; rw [hy1]; rfl
      · right; right; left; left; refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩; rw [hy2]; rfl
      · right; right; right; left; refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩; rw [hy3]; rfl

theorem c4c4FlexSimple_injective :
    Function.Injective fun p : Bool × Fin 4 × C4Comp31 ↦
      c4c4FlexSimple p.1 p.2.1 p.2.2 := by
  rintro ⟨sgn, y₀, c⟩ ⟨sgn', y₀', c'⟩ heq
  dsimp only at heq
  have hlevel : ∀ x : Fin 4, c4FlexHLevel sgn y₀ c x = c4FlexHLevel sgn' y₀' c' x := by
    intro x
    have hm : s((c4Vertex x, c4Vertex (c4FlexHLevel sgn y₀ c x)),
        (c4Vertex (x + 1), c4Vertex (c4FlexHLevel sgn y₀ c x))) ∈
        (c4c4FlexSimple sgn' y₀' c').edges := by
      rw [← heq, mem_edges_c4c4FlexSimple_iff]
      exact Or.inl ⟨x, rfl⟩
    rw [mem_edges_c4c4FlexSimple_iff] at hm
    rcases hm with ⟨x', he⟩ | ⟨x', _, _, he⟩
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hx : x = x' := c4Vertex.injective (Prod.ext_iff.mp ha).1
        have hy : c4FlexHLevel sgn y₀ c x = c4FlexHLevel sgn' y₀' c' x' :=
          c4Vertex.injective (Prod.ext_iff.mp ha).2
        exact hy.trans (congrArg _ hx.symm)
      · have h1 : x = x' + 1 := c4Vertex.injective (Prod.ext_iff.mp ha).1
        have h2 : x + 1 = x' := c4Vertex.injective (Prod.ext_iff.mp hb).1
        have h20 : (2 : Fin 4) = 0 := by
          calc (2 : Fin 4) = (x + 1) + 1 - x := by abel
            _ = x' + 1 - (x' + 1) := by rw [h2, h1]
            _ = 0 := by abel
        exact absurd h20 (by decide)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        · have hx1 : x = x' := c4Vertex.injective (Prod.ext_iff.mp ha).1
          have hx2 : x + 1 = x' := c4Vertex.injective (Prod.ext_iff.mp hb).1
          exact absurd (show (1 : Fin 4) = 0 by
            calc (1 : Fin 4) = (x + 1) - x := by abel
              _ = x' - x' := by rw [hx2, hx1]
              _ = 0 := sub_self x') (by decide)
  have hy0 : y₀ = y₀' := by
    simpa [c4FlexHLevel_three] using hlevel 3
  subst hy0
  have hbase : ∀ x : Fin 4, c4FlexBase sgn y₀ c x = c4FlexBase sgn' y₀ c' x := by
    intro x
    fin_cases x
    · rfl
    · exact hlevel 0
    · exact hlevel 1
    · exact hlevel 2
  have hsgn : sgn = sgn' := by
    by_contra hne
    have hex : ∃ x : Fin 4, 0 < c.1 x := by
      have hs := c4Comp31_sum_four c
      by_contra hno
      push Not at hno
      have h0 := hno 0
      have h1 := hno 1
      have h2 := hno 2
      have h3 := hno 3
      omega
    obtain ⟨x, hxpos⟩ := hex
    let b := c4FlexBase sgn y₀ c x
    have hm : s((c4Vertex x, c4Vertex b), (c4Vertex x, c4Vertex (b + c4Step sgn))) ∈
        (c4c4FlexSimple sgn' y₀ c').edges := by
      rw [← heq, mem_edges_c4c4FlexSimple_iff]
      exact Or.inr ⟨x, 0, hxpos, by simp [b]⟩
    rw [mem_edges_c4c4FlexSimple_iff] at hm
    rcases hm with ⟨x', he⟩ | ⟨x', t, ht, he⟩
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;>
        · have hx1 : x = x' := c4Vertex.injective (Prod.ext_iff.mp ha).1
          have hx2 : x = x' + 1 := c4Vertex.injective (Prod.ext_iff.mp hb).1
          exact absurd (show (1 : Fin 4) = 0 by
            calc (1 : Fin 4) = (x' + 1) - x' := by abel
              _ = x - x := by rw [← hx2, ← hx1]
              _ = 0 := sub_self x) (by decide)
    · rw [Sym2.eq_iff] at he
      have hx : x = x' := by
        rcases he with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact c4Vertex.injective (Prod.ext_iff.mp ha).1
        · exact c4Vertex.injective (Prod.ext_iff.mp ha).1
      subst hx
      have hb' : c4FlexBase sgn' y₀ c' x = b := (hbase x).symm
      rcases he with ⟨ha, hb_e⟩ | ⟨ha, hb_e⟩
      · have hyA : b = b + Fin.ofNat 4 t * c4Step sgn' := by
          simpa [hb'] using c4Vertex.injective (Prod.ext_iff.mp ha).2
        have hyB : b + c4Step sgn = b + Fin.ofNat 4 t * c4Step sgn' + c4Step sgn' := by
          simpa [hb'] using c4Vertex.injective (Prod.ext_iff.mp hb_e).2
        have hs_eq : c4Step sgn = c4Step sgn' := by
          calc c4Step sgn = (b + c4Step sgn) - b := by abel
            _ = (b + Fin.ofNat 4 t * c4Step sgn' + c4Step sgn') -
                  (b + Fin.ofNat 4 t * c4Step sgn') := by rw [hyB, ← hyA]
            _ = c4Step sgn' := by abel
        cases sgn <;> cases sgn' <;> simp [c4Step] at hne hs_eq
      · have hyA : b = b + Fin.ofNat 4 t * c4Step sgn' + c4Step sgn' := by
          simpa [hb'] using c4Vertex.injective (Prod.ext_iff.mp ha).2
        have hstep0 : Fin.ofNat 4 (t + 1) * c4Step sgn' = 0 := by
          rw [fin4_ofNat_succ, add_mul, one_mul]
          calc Fin.ofNat 4 t * c4Step sgn' + c4Step sgn'
              = (b + Fin.ofNat 4 t * c4Step sgn' + c4Step sgn') - b := by abel
            _ = b - b := by rw [← hyA]
            _ = 0 := sub_self b
        have ht4 : t + 1 < 4 := by have := c'.2.2 x; omega
        have h0_eq : Fin.ofNat 4 0 * c4Step sgn' = Fin.ofNat 4 (t + 1) * c4Step sgn' := by
          rw [hstep0, fin4_ofNat_zero, zero_mul]
        have ht0 := fin4_mul_c4Step_inj sgn' (by omega) ht4 h0_eq
        omega
  subst hsgn
  have hc0 : c.1 0 = c'.1 0 := by
    have hl := hlevel 0
    simp only [c4FlexHLevel_zero] at hl
    have hdiff : Fin.ofNat 4 (c.1 0) * c4Step sgn = Fin.ofNat 4 (c'.1 0) * c4Step sgn := by
      calc Fin.ofNat 4 (c.1 0) * c4Step sgn = (y₀ + Fin.ofNat 4 (c.1 0) * c4Step sgn) - y₀ := by
            abel
        _ = (y₀ + Fin.ofNat 4 (c'.1 0) * c4Step sgn) - y₀ := by rw [hl]
        _ = Fin.ofNat 4 (c'.1 0) * c4Step sgn := by abel
    exact fin4_mul_c4Step_inj sgn (c.2.2 0) (c'.2.2 0) hdiff
  have hc1 : c.1 1 = c'.1 1 := by
    have hl := hlevel 1
    rw [c4FlexHLevel_eq_add sgn y₀ c 1, c4FlexHLevel_eq_add sgn y₀ c' 1, hbase 1] at hl
    have hdiff : Fin.ofNat 4 (c.1 1) * c4Step sgn = Fin.ofNat 4 (c'.1 1) * c4Step sgn := by
      calc Fin.ofNat 4 (c.1 1) * c4Step sgn
          = (c4FlexBase sgn y₀ c' 1 + Fin.ofNat 4 (c.1 1) * c4Step sgn) -
              c4FlexBase sgn y₀ c' 1 := by abel
        _ = (c4FlexBase sgn y₀ c' 1 + Fin.ofNat 4 (c'.1 1) * c4Step sgn) -
              c4FlexBase sgn y₀ c' 1 := by rw [hl]
        _ = Fin.ofNat 4 (c'.1 1) * c4Step sgn := by abel
    exact fin4_mul_c4Step_inj sgn (c.2.2 1) (c'.2.2 1) hdiff
  have hc2 : c.1 2 = c'.1 2 := by
    have hl := hlevel 2
    rw [c4FlexHLevel_eq_add sgn y₀ c 2, c4FlexHLevel_eq_add sgn y₀ c' 2, hbase 2] at hl
    have hdiff : Fin.ofNat 4 (c.1 2) * c4Step sgn = Fin.ofNat 4 (c'.1 2) * c4Step sgn := by
      calc Fin.ofNat 4 (c.1 2) * c4Step sgn
          = (c4FlexBase sgn y₀ c' 2 + Fin.ofNat 4 (c.1 2) * c4Step sgn) -
              c4FlexBase sgn y₀ c' 2 := by abel
        _ = (c4FlexBase sgn y₀ c' 2 + Fin.ofNat 4 (c'.1 2) * c4Step sgn) -
              c4FlexBase sgn y₀ c' 2 := by rw [hl]
        _ = Fin.ofNat 4 (c'.1 2) * c4Step sgn := by abel
    exact fin4_mul_c4Step_inj sgn (c.2.2 2) (c'.2.2 2) hdiff
  have hc3 : c.1 3 = c'.1 3 := by
    have hs := c4Comp31_sum_four c
    have hs' := c4Comp31_sum_four c'
    omega
  have hceq : c = c' := by
    apply Subtype.ext
    funext i
    fin_cases i <;> assumption
  subst hceq
  rfl

/-- Exact cardinality `2 * 4 * 31 = 248` of the `c4c4FlexSimple` family in `C₄ □ C₄`. -/
theorem c4c4FlexSimple_card :
    (Finset.univ.image fun p : Bool × Fin 4 × C4Comp31 ↦
      c4c4FlexSimple p.1 p.2.1 p.2.2).card = 248 := by
  rw [Finset.card_image_of_injective _ c4c4FlexSimple_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, card_c4Comp31]

/-- For each orientation `sgn : Bool`, there are `4 * 31 = 124` distinct `c4c4FlexSimple`
8-cycles in `C₄ □ C₄`. -/
theorem c4c4FlexSimple_sign_card (sgn : Bool) :
    (Finset.univ.image fun p : Fin 4 × C4Comp31 ↦ c4c4FlexSimple sgn p.1 p.2).card = 124 := by
  have hinj : Function.Injective fun p : Fin 4 × C4Comp31 ↦ c4c4FlexSimple sgn p.1 p.2 := by
    intro p q hpq
    have h := c4c4FlexSimple_injective (a₁ := (sgn, p)) (a₂ := (sgn, q)) hpq
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, card_c4Comp31]

end C4FlexConstruction

end Papers.arxiv_2305_00137
