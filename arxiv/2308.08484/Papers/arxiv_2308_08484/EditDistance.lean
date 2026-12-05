module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wetzels, Markus Anders, Christoph
   Garth, "Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive
   Deformation-based Edit Distance", arXiv:2308.08484, https://arxiv.org/abs/2308.08484.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08484.ValidSubset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconstrained Deformation-based Edit Distance and Contraction Reachability

Formalizes deformation-based edit sequences `T₁ ⟶_S T₂`, sequence cost `c(S)`, and the
unconstrained deformation-based edit distance `δ_E(T₁, T₂)` from Section 1 of Wetzels, Anders,
and Garth (`arXiv:2308.08484`, `main.tex:449-473`), together with basic metric/persistence
properties and the Reachability Theorem showing every contraction-valid induced tree `T|_K` is
reachable from `T` by contractions of cost `delCost T K`.

## Main definitions

* `EditStep`: a single deformation-based edit step (isomorphism at cost `0`, edge relabel,
  edge contraction, or inverse edge contraction / insertion).
* `EditSeq`: a finite sequence of `EditStep`s transforming `T₁` into `T₂`, with total cost
  `EditSeq.cost`.
* `editDist`: the unconstrained deformation-based edit distance `δ_E(T₁, T₂)` (`main.tex:470`).

## Main results

* `editDist_nonneg`, `editDist_self`, `editDist_symm`, `editDist_triangle`,
  `editDist_eq_zero_of_iso`: pseudometric properties of `δ_E`.
* `abs_totalPersistence_sub_le_editDist`: `|‖T₁‖ - ‖T₂‖| ≤ δ_E(T₁, T₂)`.
* `exists_editSeq_restrict`: every contraction-valid subset `K ⊆ V(T)` yields an edit sequence
  `T ⟶ T|_K` of cost `delCost T K`.
* `exists_editSeq_relabel_all`: relabeling all edges of `T` to new positive weights `w'` has
  cost `∑ v ∈ T.verts.erase T.root, |T.weight v - w' v|`.
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree

variable {V : Type*} [DecidableEq V]

/-! ### Edit steps, edit sequences, and edit distance (`main.tex:449-470`) -/

/-- A single deformation-based edit operation transforming `T₁` into `T₂` at cost `cost`
(`main.tex:449-466`). Zero-cost rooted edge-labeled tree isomorphism (`iso`) identifies
unordered trees with different vertex labelings. -/
inductive EditStep :
    EdgeMergeTree V → EdgeMergeTree V → ℝ → Prop
  /-- Zero-cost isomorphism between edge-labeled rooted trees. -/
  | iso {T₁ T₂ : EdgeMergeTree V} (e : EdgeMergeTree.Iso T₁ T₂) : EditStep T₁ T₂ 0
  /-- Edge relabel of `(c, parent c)` to positive length `w`, costing `|ℓ(c) - w|`. -/
  | relabel (T : EdgeMergeTree V) (c : V) (hc : c ∈ T.verts) (hcr : c ≠ T.root)
      (w : ℝ) (hw : 0 < w) : EditStep T (T.relabel c w hw) |T.weight c - w|
  /-- Edge contraction of `(c, parent c)` with degree-1 pruning, costing `ℓ(c)`. -/
  | contract (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) :
      EditStep T (T.contract c hc) (T.weight c)
  /-- Inverse edge contraction (insertion), exact inverse of `contract`, costing `ℓ'(c)`. -/
  | insert {T T' : EdgeMergeTree V} (c : V) (hc : T'.CanContract c)
      (h : T = T'.contract c hc) : EditStep T T' (T'.weight c)

namespace EditStep

/-- Every edit step has nonnegative cost. -/
theorem cost_nonneg {T₁ T₂ : EdgeMergeTree V} {r : ℝ} (h : EditStep T₁ T₂ r) : 0 ≤ r := by
  cases h with
  | iso => exact le_refl 0
  | relabel => exact abs_nonneg _
  | contract c hc => exact le_of_lt (T₁.weight_pos c hc.1 hc.2.1)
  | insert c hc _ => exact le_of_lt (T₂.weight_pos c hc.1 hc.2.1)

/-- Every edit step is reversible with identical cost. -/
theorem symm {T₁ T₂ : EdgeMergeTree V} {r : ℝ} (h : EditStep T₁ T₂ r) : EditStep T₂ T₁ r := by
  cases h with
  | iso e => exact EditStep.iso e.symm
  | relabel c hc hcr w hw =>
    have hpos : 0 < T₁.weight c := T₁.weight_pos c hc hcr
    have hback := T₁.relabel_relabel_self c w hw hpos
    have hcost : |(T₁.relabel c w hw).weight c - T₁.weight c| = |T₁.weight c - w| := by
      rw [relabel_weight]; simp only [↓reduceIte]; exact abs_sub_comm _ _
    have hstep := EditStep.relabel (T₁.relabel c w hw) c
      (by rw [relabel_verts]; exact hc) (by rw [relabel_root]; exact hcr) (T₁.weight c) hpos
    rwa [hback, hcost] at hstep
  | contract c hc => exact EditStep.insert c hc rfl
  | insert c hc h => rw [h]; exact EditStep.contract T₂ c hc

/-- A single edit step changes total persistence by at most its cost. -/
theorem abs_totalPersistence_sub_le {T₁ T₂ : EdgeMergeTree V} {r : ℝ} (h : EditStep T₁ T₂ r) :
    |T₁.totalPersistence - T₂.totalPersistence| ≤ r := by
  cases h with
  | iso e => rw [e.totalPersistence_eq, sub_self, abs_zero]
  | relabel c hc hcr w hw =>
    have h1 := T₁.relabel_totalPersistence hc hcr w hw
    have hsub : T₁.totalPersistence - (T₁.relabel c w hw).totalPersistence = T₁.weight c - w := by
      linarith
    rw [hsub]
  | contract c hc =>
    have h1 := T₁.contract_totalPersistence c hc
    have hsub : T₁.totalPersistence - (T₁.contract c hc).totalPersistence = T₁.weight c := by
      linarith
    rw [hsub, abs_of_pos (T₁.weight_pos c hc.1 hc.2.1)]
  | insert c hc h =>
    subst h
    have h1 := T₂.contract_totalPersistence c hc
    have hsub : (T₂.contract c hc).totalPersistence - T₂.totalPersistence = -T₂.weight c := by
      linarith
    rw [hsub, abs_neg, abs_of_pos (T₂.weight_pos c hc.1 hc.2.1)]

end EditStep

/-- A finite sequence of deformation-based edit operations `T₁ ⟶_S T₂` with accumulated cost `r`
(`main.tex:462, 468`). -/
inductive EditReach :
    EdgeMergeTree V → EdgeMergeTree V → ℝ → Prop
  /-- Empty edit sequence of cost `0`. -/
  | refl (T : EdgeMergeTree V) : EditReach T T 0
  /-- Prepend a single edit step of cost `r₁` to a sequence of cost `r₂`. -/
  | step {T₁ T₂ T₃ : EdgeMergeTree V} {r₁ r₂ : ℝ}
      (h₁ : EditStep T₁ T₂ r₁) (h₂ : EditReach T₂ T₃ r₂) : EditReach T₁ T₃ (r₁ + r₂)

namespace EditReach

/-- Every edit sequence has nonnegative total cost. -/
theorem cost_nonneg {T₁ T₂ : EdgeMergeTree V} {r : ℝ} (h : EditReach T₁ T₂ r) : 0 ≤ r := by
  induction h with
  | refl => exact le_refl 0
  | step h₁ _ ih => exact add_nonneg h₁.cost_nonneg ih

/-- A single edit step gives a one-step edit sequence of the same cost. -/
theorem single {T₁ T₂ : EdgeMergeTree V} {r : ℝ} (h : EditStep T₁ T₂ r) : EditReach T₁ T₂ r := by
  simpa [add_zero] using EditReach.step h (EditReach.refl T₂)

/-- Concatenation of edit sequences adds their costs. -/
theorem trans {T₁ T₂ T₃ : EdgeMergeTree V} {r₁ r₂ : ℝ}
    (h₁ : EditReach T₁ T₂ r₁) (h₂ : EditReach T₂ T₃ r₂) : EditReach T₁ T₃ (r₁ + r₂) := by
  induction h₁ with
  | refl => simpa [zero_add] using h₂
  | step hs _ ih =>
    rw [add_assoc]
    exact EditReach.step hs (ih h₂)

/-- Reversing an edit sequence preserves its total cost. -/
theorem symm {T₁ T₂ : EdgeMergeTree V} {r : ℝ} (h : EditReach T₁ T₂ r) : EditReach T₂ T₁ r := by
  induction h with
  | refl T => exact EditReach.refl T
  | step hs _ ih =>
    rw [add_comm]
    exact ih.trans (EditReach.single hs.symm)

/-- Total persistence difference is bounded by the cost of any edit sequence. -/
theorem abs_totalPersistence_sub_le {T₁ T₂ : EdgeMergeTree V} {r : ℝ} (h : EditReach T₁ T₂ r) :
    |T₁.totalPersistence - T₂.totalPersistence| ≤ r := by
  induction h with
  | refl _ => simp
  | @step A B C r₁ r₂ hs _ ih =>
    calc |A.totalPersistence - C.totalPersistence|
        = |(A.totalPersistence - B.totalPersistence) +
            (B.totalPersistence - C.totalPersistence)| := by ring_nf
      _ ≤ |A.totalPersistence - B.totalPersistence| +
            |B.totalPersistence - C.totalPersistence| := abs_add_le _ _
      _ ≤ r₁ + r₂ := add_le_add hs.abs_totalPersistence_sub_le ih

end EditReach

/-! ### Contraction-to-`⊥` connectivity and `editDist` (`main.tex:470`) -/

/-- Every `EdgeMergeTree` can be contracted down to `⊥` at cost equal to its total persistence. -/
theorem exists_editReach_bot (T : EdgeMergeTree V) :
    EditReach T (EdgeMergeTree.bot T.root) T.totalPersistence := by
  suffices ∀ n : ℕ, ∀ S : EdgeMergeTree V, S.verts.card ≤ n →
      EditReach S (EdgeMergeTree.bot S.root) S.totalPersistence from
    this T.verts.card T le_rfl
  intro n
  induction n with
  | zero =>
    intro S hle
    have hpos : 0 < S.verts.card := Finset.card_pos.mpr ⟨S.root, S.root_mem⟩
    omega
  | succ n ih =>
    intro S hle
    by_cases h1 : S.verts.card = 1
    · have hverts : S.verts = {S.root} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have hxr : S.root = x := Finset.mem_singleton.mp (hx ▸ S.root_mem)
        exact hx.trans (by rw [hxr])
      have hpers : S.totalPersistence = 0 := by
        rw [totalPersistence_eq_sum, hverts, Finset.erase_singleton, Finset.sum_empty]
      rw [hpers]
      refine EditReach.single (EditStep.iso ?_)
      exact
        { toFun := id
          invFun := id
          map_mem := fun v hv ↦ by rw [hverts] at hv; exact hv
          inv_mem := fun v hv ↦ by rw [hverts]; exact hv
          left_inv := fun _ _ ↦ rfl
          right_inv := fun _ _ ↦ rfl
          map_root := rfl
          map_parent := fun v hv ↦ by
            rw [hverts, Finset.mem_singleton] at hv; subst hv; exact S.parent_root
          map_weight := fun v hv hne ↦ by
            rw [hverts, Finset.mem_singleton] at hv; exact absurd hv hne }
    · have hne_er : (S.verts.erase S.root).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsub : S.verts ⊆ {S.root} := by
          intro x hx
          by_contra hxr
          rw [Finset.mem_singleton] at hxr
          have : x ∈ S.verts.erase S.root := Finset.mem_erase.mpr ⟨hxr, hx⟩
          rw [hemp] at this; exact Finset.notMem_empty x this
        have hc : S.verts.card ≤ 1 := by
          calc S.verts.card ≤ ({S.root} : Finset V).card := Finset.card_le_card hsub
            _ = 1 := Finset.card_singleton _
        have hpos : 0 < S.verts.card := Finset.card_pos.mpr ⟨S.root, S.root_mem⟩
        omega
      obtain ⟨u, hu⟩ := hne_er
      have hum := Finset.mem_erase.mp hu
      obtain ⟨l, hl_leaf, _⟩ := S.exists_leaf_descendant hum.2 hum.1
      have hcan : S.CanContract l := ⟨hl_leaf.1, hl_leaf.2.1, fun _ ↦ hl_leaf⟩
      have hlt := S.contract_verts_card_lt l hcan
      have hrec := ih (S.contract l hcan) (by omega)
      rw [contract_root] at hrec
      have hpers := S.contract_totalPersistence l hcan
      rw [← hpers, add_comm]
      exact EditReach.step (EditStep.contract S l hcan) hrec

/-- Any two `EdgeMergeTree V`s are connected by an edit sequence of cost
`‖T₁‖ + ‖T₂‖` (contracting `T₁` to `⊥`, applying root isomorphism, and inserting `T₂`). -/
theorem exists_editReach (T₁ T₂ : EdgeMergeTree V) :
    EditReach T₁ T₂ (T₁.totalPersistence + T₂.totalPersistence) := by
  have h1 := exists_editReach_bot T₁
  have h2 := (exists_editReach_bot T₂).symm
  have hiso : EditStep (EdgeMergeTree.bot T₁.root) (EdgeMergeTree.bot T₂.root) 0 :=
    EditStep.iso
      { toFun := fun _ ↦ T₂.root
        invFun := fun _ ↦ T₁.root
        map_mem := fun _ _ ↦ Finset.mem_singleton_self T₂.root
        inv_mem := fun _ _ ↦ Finset.mem_singleton_self T₁.root
        left_inv := fun v hv ↦ (Finset.mem_singleton.mp hv).symm
        right_inv := fun w hw ↦ (Finset.mem_singleton.mp hw).symm
        map_root := rfl
        map_parent := fun _ _ ↦ rfl
        map_weight := fun v hv hne ↦ absurd (Finset.mem_singleton.mp hv) hne }
  have h02 : EditReach (EdgeMergeTree.bot T₁.root) T₂ T₂.totalPersistence := by
    simpa [zero_add] using EditReach.step hiso h2
  exact h1.trans h02

/-- The set of costs of all edit sequences transforming `T₁` into `T₂`. -/
def editCostSet (T₁ T₂ : EdgeMergeTree V) : Set ℝ :=
  { r : ℝ | EditReach T₁ T₂ r }

/-- `editCostSet T₁ T₂` is nonempty. -/
theorem editCostSet_nonempty (T₁ T₂ : EdgeMergeTree V) : (editCostSet T₁ T₂).Nonempty :=
  ⟨T₁.totalPersistence + T₂.totalPersistence, exists_editReach T₁ T₂⟩

/-- `editCostSet T₁ T₂` is bounded below by `0`. -/
theorem editCostSet_bddBelow (T₁ T₂ : EdgeMergeTree V) : BddBelow (editCostSet T₁ T₂) :=
  ⟨0, fun _ hr ↦ hr.cost_nonneg⟩

/-- The **unconstrained deformation-based edit distance** `δ_E(T₁, T₂)` (`main.tex:470`), defined
as the infimum (shown in `MappingEquiv.lean` to be an attained minimum) of edit sequence costs
transforming `T₁` into `T₂`. -/
noncomputable def editDist (T₁ T₂ : EdgeMergeTree V) : ℝ :=
  sInf (editCostSet T₁ T₂)

/-- `editDist T₁ T₂ ≤ r` whenever `EditReach T₁ T₂ r`. -/
theorem editDist_le_of_editReach {T₁ T₂ : EdgeMergeTree V} {r : ℝ} (h : EditReach T₁ T₂ r) :
    editDist T₁ T₂ ≤ r :=
  csInf_le (editCostSet_bddBelow T₁ T₂) h

/-- Lower bound characterization of `editDist`. -/
theorem le_editDist_of_forall {T₁ T₂ : EdgeMergeTree V} {b : ℝ}
    (hb : ∀ r, EditReach T₁ T₂ r → b ≤ r) : b ≤ editDist T₁ T₂ :=
  le_csInf (editCostSet_nonempty T₁ T₂) hb

/-- `editDist` is always nonnegative. -/
theorem editDist_nonneg (T₁ T₂ : EdgeMergeTree V) : 0 ≤ editDist T₁ T₂ :=
  le_editDist_of_forall fun _ h ↦ h.cost_nonneg

/-- `editDist T T = 0`. -/
@[simp]
theorem editDist_self (T : EdgeMergeTree V) : editDist T T = 0 :=
  le_antisymm (editDist_le_of_editReach (EditReach.refl T)) (editDist_nonneg T T)

/-- Isomorphic trees have edit distance `0`. -/
theorem editDist_eq_zero_of_iso {T₁ T₂ : EdgeMergeTree V} (e : EdgeMergeTree.Iso T₁ T₂) :
    editDist T₁ T₂ = 0 :=
  le_antisymm (editDist_le_of_editReach (EditReach.single (EditStep.iso e)))
    (editDist_nonneg T₁ T₂)

/-- Symmetry of `editDist`. -/
theorem editDist_symm (T₁ T₂ : EdgeMergeTree V) : editDist T₁ T₂ = editDist T₂ T₁ := by
  have hset : editCostSet T₁ T₂ = editCostSet T₂ T₁ := by
    ext r; exact ⟨EditReach.symm, EditReach.symm⟩
  unfold editDist; rw [hset]

/-- Triangle inequality for `editDist`. -/
theorem editDist_triangle (T₁ T₂ T₃ : EdgeMergeTree V) :
    editDist T₁ T₃ ≤ editDist T₁ T₂ + editDist T₂ T₃ := by
  by_contra hlt
  push Not at hlt
  set ε := (editDist T₁ T₃ - (editDist T₁ T₂ + editDist T₂ T₃)) / 2
  have hε2 : 2 * ε = editDist T₁ T₃ - (editDist T₁ T₂ + editDist T₂ T₃) := by ring
  have hε : 0 < ε := by linarith
  obtain ⟨r₁, hr₁, hlt₁⟩ := exists_lt_of_csInf_lt (editCostSet_nonempty T₁ T₂)
    (show editDist T₁ T₂ < editDist T₁ T₂ + ε by linarith)
  obtain ⟨r₂, hr₂, hlt₂⟩ := exists_lt_of_csInf_lt (editCostSet_nonempty T₂ T₃)
    (show editDist T₂ T₃ < editDist T₂ T₃ + ε by linarith)
  have h13 : editDist T₁ T₃ ≤ r₁ + r₂ := editDist_le_of_editReach (hr₁.trans hr₂)
  linarith

/-- Total persistence difference lower bound: `|‖T₁‖ - ‖T₂‖| ≤ δ_E(T₁, T₂)` (`main.tex:861`). -/
theorem abs_totalPersistence_sub_le_editDist (T₁ T₂ : EdgeMergeTree V) :
    |T₁.totalPersistence - T₂.totalPersistence| ≤ editDist T₁ T₂ :=
  le_editDist_of_forall fun _ h ↦ h.abs_totalPersistence_sub_le

/-- Invariance of `editDist` under left isomorphism. -/
theorem editDist_congr_left {T₁ T₁' T₂ : EdgeMergeTree V} (e : EdgeMergeTree.Iso T₁ T₁') :
    editDist T₁ T₂ = editDist T₁' T₂ :=
  le_antisymm
    (by calc editDist T₁ T₂ ≤ editDist T₁ T₁' + editDist T₁' T₂ := editDist_triangle T₁ T₁' T₂
          _ = editDist T₁' T₂ := by rw [editDist_eq_zero_of_iso e, zero_add])
    (by calc editDist T₁' T₂ ≤ editDist T₁' T₁ + editDist T₁ T₂ := editDist_triangle T₁' T₁ T₂
          _ = editDist T₁ T₂ := by rw [editDist_eq_zero_of_iso e.symm, zero_add])

/-- Invariance of `editDist` under right isomorphism. -/
theorem editDist_congr_right {T₁ T₂ T₂' : EdgeMergeTree V} (e : EdgeMergeTree.Iso T₂ T₂') :
    editDist T₁ T₂ = editDist T₁ T₂' := by
  rw [editDist_symm T₁ T₂, editDist_congr_left e, editDist_symm]

/-! ### Batch relabeling and the Contraction Reachability Theorem -/

/-- Relabeling a subset `S ⊆ T.verts.erase T.root` of edges of `T` to positive target weights `w'`
can be achieved by an edit sequence of cost `∑ v ∈ S, |T.weight v - w' v|`. -/
theorem exists_editReach_relabel_finset (T : EdgeMergeTree V) (w' : V → ℝ)
    (hw' : ∀ v ∈ T.verts.erase T.root, 0 < w' v) (S : Finset V)
    (hS : S ⊆ T.verts.erase T.root) :
    ∃ T' : EdgeMergeTree V,
      T'.toRootedTree = T.toRootedTree ∧
      (∀ v ∈ T.verts.erase T.root, T'.weight v = if v ∈ S then w' v else T.weight v) ∧
      EditReach T T' (∑ v ∈ S, |T.weight v - w' v|) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨T, rfl, fun v _ ↦ by simp, by simp [EditReach.refl]⟩
  | @insert a s ha ih =>
    have ha_er : a ∈ T.verts.erase T.root := hS (Finset.mem_insert_self a s)
    have hs_sub : s ⊆ T.verts.erase T.root :=
      (Finset.subset_insert a s).trans hS
    obtain ⟨T₁, hR₁, hw₁, hreach₁⟩ := ih hs_sub
    have ha_m := Finset.mem_erase.mp ha_er
    have ha_in₁ : a ∈ T₁.verts := hR₁ ▸ ha_m.2
    have ha_nr₁ : a ≠ T₁.root := hR₁ ▸ ha_m.1
    have hpos_a : 0 < w' a := hw' a ha_er
    have hwa : T₁.weight a = T.weight a := by
      rw [hw₁ a ha_er]; simp only [ha, ↓reduceIte]
    refine ⟨T₁.relabel a (w' a) hpos_a, by rw [relabel_toRootedTree, hR₁], fun v hv ↦ ?_, ?_⟩
    · rw [relabel_weight]
      by_cases hva : v = a
      · subst hva; simp
      · simp only [hva, ↓reduceIte, Finset.mem_insert, false_or]
        exact hw₁ v hv
    · rw [Finset.sum_insert ha, add_comm, ← hwa]
      exact hreach₁.trans (EditReach.single (EditStep.relabel T₁ a ha_in₁ ha_nr₁ (w' a) hpos_a))

/-- Relabeling every edge of `T` to positive target weights `w'` yields an edit sequence to any
tree `T₂` sharing an unweighted `TreeIso e : T ≃ T₂` of cost
`∑ v ∈ T.verts.erase T.root, |T.weight v - T₂.weight (e.toFun v)|`. -/
theorem exists_editReach_of_treeIso {T₁ T₂ : EdgeMergeTree V}
    (e : TreeIso T₁.toRootedTree T₂.toRootedTree) :
    EditReach T₁ T₂ (∑ v ∈ T₁.verts.erase T₁.root, |T₁.weight v - T₂.weight (e.toFun v)|) := by
  have hw' : ∀ v ∈ T₁.verts.erase T₁.root, 0 < T₂.weight (e.toFun v) := by
    intro v hv
    have hvm := Finset.mem_erase.mp hv
    refine T₂.weight_pos (e.toFun v) (e.map_mem v hvm.2) ?_
    intro hr; rw [← e.map_root] at hr
    exact hvm.1 (e.injOn hvm.2 T₁.root_mem hr)
  obtain ⟨T', hR', hw', hreach⟩ :=
    exists_editReach_relabel_finset T₁ (fun v ↦ T₂.weight (e.toFun v)) hw'
      (T₁.verts.erase T₁.root) Finset.Subset.rfl
  have hV' : T'.verts = T₁.verts := congrArg RootedTree.verts hR'
  have hr' : T'.root = T₁.root := congrArg RootedTree.root hR'
  have hp' : T'.parent = T₁.parent := congrArg RootedTree.parent hR'
  have hiso : EdgeMergeTree.Iso T' T₂ :=
    { toFun := e.toFun
      invFun := e.invFun
      map_mem := fun v hv ↦ e.map_mem v (hV' ▸ hv)
      inv_mem := fun w hw ↦ hV' ▸ e.inv_mem w hw
      left_inv := fun v hv ↦ e.left_inv v (hV' ▸ hv)
      right_inv := e.right_inv
      map_root := by rw [hr', e.map_root]
      map_parent := fun v hv ↦ by rw [hp']; exact e.map_parent v (hV' ▸ hv)
      map_weight := fun v hv hne ↦ by
        have hmem : v ∈ T₁.verts.erase T₁.root :=
          Finset.mem_erase.mpr ⟨hr' ▸ hne, hV' ▸ hv⟩
        rw [hw' v hmem]; simp only [hmem, ↓reduceIte] }
  simpa [add_zero] using hreach.trans (EditReach.single (EditStep.iso hiso))

/-- **Contraction Reachability Theorem**: for every contraction-valid subset `K ⊆ V(T)`, the
induced edge-labeled tree `T.restrict K hK` is reachable from `T` by a sequence of contractions
of total cost `T.delCost K`. -/
theorem exists_editReach_restrict (T : EdgeMergeTree V) (K : Finset V) (hK : T.ValidSubset K) :
    EditReach T (T.restrict K hK) (T.delCost K) := by
  suffices ∀ n : ℕ, ∀ S : EdgeMergeTree V, ∀ hKS : S.ValidSubset K,
      (S.verts \ K).card ≤ n → EditReach S (S.restrict K hKS) (S.delCost K) from
    this (T.verts \ K).card T hK le_rfl
  intro n
  induction n with
  | zero =>
    intro S hKS hle
    have hemp : S.verts \ K = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    have hsub : S.verts ⊆ K := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hKeq : K = S.verts := Finset.Subset.antisymm hKS.subset hsub
    subst hKeq
    rw [S.delCost_verts]
    exact EditReach.single (EditStep.iso S.restrictVertsIso.symm)
  | succ n ih =>
    intro S hKS hle
    by_cases hemp : S.verts \ K = ∅
    · exact ih S hKS (by rw [hemp, Finset.card_empty]; exact Nat.zero_le n)
    -- Step helper: once we pick `c` with `S.CanContract c`, `K ⊆ (S.contract c hc).verts`, and
    -- `c ∉ S.coveredEdges K`, `contract_inducedWeight_cases` gives the exact inductive step.
    have step_of : ∀ (c : V) (hc : S.CanContract c),
        K ⊆ (S.contract c hc).verts → c ∉ S.coveredEdges K →
        EditReach S (S.restrict K hKS) (S.delCost K) := by
      intro c hc hKsub hc_uncov
      have hKS' : (S.contract c hc).ValidSubset K :=
        (S.contract_validSubset_iff c hc hKsub).mpr hKS
      have hcard_lt : ((S.contract c hc).verts \ K).card < (S.verts \ K).card := by
        refine Finset.card_lt_card ⟨Finset.sdiff_subset_sdiff (S.contract_verts_subset c hc)
          Finset.Subset.rfl, ?_⟩
        intro hsub
        have hc_not_K : c ∉ K := fun h ↦ S.notMem_contract_verts c hc (hKsub h)
        have hc_in : c ∈ S.verts \ K := Finset.mem_sdiff.mpr ⟨hc.1, hc_not_K⟩
        exact S.notMem_contract_verts c hc (Finset.mem_sdiff.mp (hsub hc_in)).1
      have hrec := ih (S.contract c hc) hKS' (by omega)
      rcases S.contract_inducedWeight_cases c hc hKsub with
        ⟨hw_eq, hdel⟩ | ⟨v₀, hv₀, hc_in_v₀, _, _, _⟩
      · have hiso : EdgeMergeTree.Iso ((S.contract c hc).restrict K hKS') (S.restrict K hKS) :=
          { toTreeIso := S.contract_restrictTreeIso c hc hKsub hKS' hKS
            map_weight := fun v hv hne ↦ by
              rw [restrict_verts] at hv
              rw [restrict_root, contract_root] at hne
              rw [restrict_weight, restrict_weight, contract_restrictTreeIso_toFun]
              exact (hw_eq v (Finset.mem_erase.mpr ⟨hne, hv⟩)).symm }
        have hstep : EditReach S (S.restrict K hKS) (S.weight c + (S.contract c hc).delCost K) := by
          simpa [add_zero] using
            EditReach.step (EditStep.contract S c hc)
              (hrec.trans (EditReach.single (EditStep.iso hiso)))
        rwa [add_comm, hdel] at hstep
      · exact absurd (RootedTree.mem_coveredEdges.mpr ⟨v₀, hv₀, hc_in_v₀⟩) hc_uncov
    by_cases hcase1 : ∃ w ∈ S.verts \ K, 2 ≤ S.activeBranchCount K w
    · obtain ⟨w, hw_sdiff, hw_act⟩ := hcase1
      have hwS : w ∈ S.verts := (Finset.mem_sdiff.mp hw_sdiff).1
      have hwK : w ∉ K := (Finset.mem_sdiff.mp hw_sdiff).2
      have hwr : w ≠ S.root := fun h ↦ hwK (h ▸ hKS.root_mem)
      have hpw_ne : S.parent w ≠ S.root := by
        intro hpw
        have hlt_act : 1 < (S.activeChildren K w).card := by
          rw [← RootedTree.activeBranchCount_eq_card]; omega
        obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp hlt_act
        obtain ⟨hc₁_ch, y₁, hy₁⟩ := RootedTree.mem_activeChildren.mp hc₁
        obtain ⟨hc₂_ch, y₂, hy₂⟩ := RootedTree.mem_activeChildren.mp hc₂
        rw [Finset.mem_inter, RootedTree.mem_descendants] at hy₁ hy₂
        have hy₁_ne_r : y₁ ≠ S.root := by
          rintro rfl
          have h1 := hy₁.1.depth_le
          have hcm := RootedTree.mem_children.mp hc₁_ch
          have hdp := S.depth_eq_succ_parent hcm.1 hcm.2.1
          rw [S.depth_root] at h1; omega
        have hy₂_ne_r : y₂ ≠ S.root := by
          rintro rfl
          have h1 := hy₂.1.depth_le
          have hcm := RootedTree.mem_children.mp hc₂_ch
          have hdp := S.depth_eq_succ_parent hcm.1 hcm.2.1
          rw [S.depth_root] at h1; omega
        have hK_ne1 : K.card ≠ 1 := by
          intro h1
          have hsub : ({S.root, y₁} : Finset V) ⊆ K := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hKS.root_mem
            · exact hy₁.2
          have h2 : 2 ≤ K.card := by
            calc 2 = ({S.root, y₁} : Finset V).card := (Finset.card_pair hy₁_ne_r.symm).symm
              _ ≤ K.card := Finset.card_le_card hsub
          omega
        have hrdegK : ((S.restrictRooted K hKS.subset hKS.root_mem).children S.root).card = 1 := by
          rw [← RootedTree.deg_eq_card_children]; exact hKS.root_deg.resolve_left hK_ne1
        obtain ⟨rK, hrK_eq⟩ := Finset.card_eq_one.mp hrdegK
        have hrK_ch : rK ∈ (S.restrictRooted K hKS.subset hKS.root_mem).children S.root := by
          rw [hrK_eq]; exact Finset.mem_singleton_self rK
        have hrKm := RootedTree.mem_children.mp hrK_ch
        rw [restrictRooted_verts, restrictRooted_root] at hrKm
        have hrK_in : rK ∈ K := hrKm.1
        have hrK_ne_r : rK ≠ S.root := hrKm.2.1
        have hrK_anc : ∀ y ∈ K, y ≠ S.root → S.IsAncestor rK y := by
          intro y hyK hyr
          have hstrict : (S.restrictRooted K hKS.subset hKS.root_mem).IsStrictAncestor S.root y :=
            ⟨by rw [← S.restrictRooted_root K hKS.subset hKS.root_mem]
                exact (S.restrictRooted K hKS.subset hKS.root_mem).root_isAncestor
                  (by rw [restrictRooted_verts]; exact hyK),
              hyr.symm⟩
          obtain ⟨ch, hch, hchy, _⟩ :=
            (S.restrictRooted K hKS.subset hKS.root_mem).exists_unique_child_isAncestor hstrict
          rw [hrK_eq, Finset.mem_singleton] at hch
          rw [hch] at hchy
          exact (S.restrictRooted_isAncestor_iff hKS.subset hKS.root_mem hrK_in hyK).mp hchy
        have hS_ne1 : S.verts.card ≠ 1 := by
          intro h1
          have h2 : 2 ≤ S.verts.card := by
            calc 2 = ({S.root, w} : Finset V).card := (Finset.card_pair hwr.symm).symm
              _ ≤ S.verts.card := Finset.card_le_card (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact S.root_mem
                · exact hwS)
          omega
        have hrdegS : (S.children S.root).card = 1 := by
          rw [← RootedTree.deg_eq_card_children]; exact S.root_deg.resolve_left hS_ne1
        obtain ⟨ch_r, hch_r_ch, hch_r_anc, _⟩ :=
          S.exists_unique_child_isAncestor ⟨S.root_isAncestor (hKS.subset hrK_in), hrK_ne_r.symm⟩
        have hw_ch_r : w ∈ S.children S.root := RootedTree.mem_children.mpr ⟨hwS, hwr, hpw⟩
        have hch_r_eq_w : ch_r = w := by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrdegS
          rw [hz, Finset.mem_singleton] at hch_r_ch hw_ch_r
          exact hch_r_ch.trans hw_ch_r.symm
        rw [hch_r_eq_w] at hch_r_anc
        have hne_w_rK : w ≠ rK := fun h ↦ hwK (h ▸ hrK_in)
        obtain ⟨c₀, hc₀_ch, hc₀_anc, _⟩ := S.exists_unique_child_isAncestor ⟨hch_r_anc, hne_w_rK⟩
        have h1_anc : S.IsAncestor c₀ y₁ := hc₀_anc.trans (hrK_anc y₁ hy₁.2 hy₁_ne_r)
        have h2_anc : S.IsAncestor c₀ y₂ := hc₀_anc.trans (hrK_anc y₂ hy₂.2 hy₂_ne_r)
        have hwc₁ : S.IsAncestor w c₁ := by
          have hm := RootedTree.mem_children.mp hc₁_ch
          rw [← hm.2.2]; exact S.parent_isAncestor hm.1
        have hwc₂ : S.IsAncestor w c₂ := by
          have hm := RootedTree.mem_children.mp hc₂_ch
          rw [← hm.2.2]; exact S.parent_isAncestor hm.1
        have hw_y₁ : S.IsStrictAncestor w y₁ := ⟨hwc₁.trans hy₁.1, fun h ↦ hwK (h ▸ hy₁.2)⟩
        have hw_y₂ : S.IsStrictAncestor w y₂ := ⟨hwc₂.trans hy₂.1, fun h ↦ hwK (h ▸ hy₂.2)⟩
        obtain ⟨d₁, _, _, hd₁_u⟩ := S.exists_unique_child_isAncestor hw_y₁
        obtain ⟨d₂, _, _, hd₂_u⟩ := S.exists_unique_child_isAncestor hw_y₂
        have hc₁_eq : c₁ = c₀ := (hd₁_u c₁ hc₁_ch hy₁.1).trans (hd₁_u c₀ hc₀_ch h1_anc).symm
        have hc₂_eq : c₂ = c₀ := (hd₂_u c₂ hc₂_ch hy₂.1).trans (hd₂_u c₀ hc₀_ch h2_anc).symm
        exact hc12 (hc₁_eq.trans hc₂_eq.symm)
      have hcan : S.CanContract w := ⟨hwS, hwr, fun h ↦ absurd h hpw_ne⟩
      have hnleaf : ¬ S.IsLeaf w := by
        intro hl
        have h0 : (S.children w).card = 0 := by
          rw [← RootedTree.deg_eq_card_children]; exact hl.2.2
        have hle' : (S.activeChildren K w).card ≤ (S.children w).card :=
          Finset.card_le_card (S.activeChildren_subset K w)
        rw [RootedTree.activeBranchCount_eq_card] at hw_act
        omega
      have hnpr_c : ¬ S.IsPrunedByContract w := fun h ↦ hnleaf h.1
      have hKsub : K ⊆ (S.contract w hcan).verts := by
        rw [contract_verts]; simp only [hnpr_c, ↓reduceIte]
        intro x hx; exact Finset.mem_erase.mpr ⟨fun h ↦ hwK (h ▸ hx), hKS.subset hx⟩
      have hnpr_w : ¬ S.IsPruned K w := fun h ↦ by
        have := h.2.2; omega
      exact step_of w hcan hKsub (S.notMem_coveredEdges_of_not_pruned hwK hnpr_w)
    · -- Case 2: every `w ∈ S.verts \ K` has `activeBranchCount K w ≤ 1`.
      push Not at hcase1
      have hne_sdiff : (S.verts \ K).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_max_image (S.verts \ K) S.depth hne_sdiff
      have hzS : z ∈ S.verts := (Finset.mem_sdiff.mp hz_mem).1
      have hzK : z ∉ K := (Finset.mem_sdiff.mp hz_mem).2
      have hzr : z ≠ S.root := fun h ↦ hzK (h ▸ hKS.root_mem)
      have hz_leaf : S.IsLeaf z := by
        refine ⟨hzS, hzr, ?_⟩
        have hch_eq : S.activeChildren K z = S.children z := by
          apply Finset.Subset.antisymm (S.activeChildren_subset K z)
          intro ch hch
          have hcm := RootedTree.mem_children.mp hch
          have hchK : ch ∈ K := by
            by_contra hnot
            have hle' := hz_max ch (Finset.mem_sdiff.mpr ⟨hcm.1, hnot⟩)
            have hdp := S.depth_eq_succ_parent hcm.1 hcm.2.1
            rw [hcm.2.2] at hdp; omega
          exact RootedTree.mem_activeChildren.mpr
            ⟨hch, ch, Finset.mem_inter.mpr
              ⟨RootedTree.mem_descendants.mpr (S.isAncestor_refl hcm.1), hchK⟩⟩
        have hle1 : S.deg z ≤ 1 := by
          rw [RootedTree.deg_eq_card_children, ← hch_eq, ← RootedTree.activeBranchCount_eq_card]
          exact Nat.le_of_lt_succ (hcase1 z hz_mem)
        have hne1 := S.inner_deg z hzS hzr
        omega
      have hcan : S.CanContract z := ⟨hzS, hzr, fun _ ↦ hz_leaf⟩
      have hKsub : K ⊆ (S.contract z hcan).verts := by
        rw [contract_verts]
        by_cases hpr : S.IsPrunedByContract z
        · simp only [hpr, ↓reduceIte]
          have hp_not_K : S.parent z ∉ K := by
            intro hpK
            set p := S.parent z
            have hp_nleaf : ¬ S.IsLeaf p := by
              intro hl
              have h0 : (S.children p).card = 0 := by
                rw [← RootedTree.deg_eq_card_children]; exact hl.2.2
              have hz_ch : z ∈ S.children p := RootedTree.mem_children.mpr ⟨hzS, hzr, rfl⟩
              rw [Finset.card_eq_zero] at h0; rw [h0] at hz_ch
              exact Finset.notMem_empty z hz_ch
            have hp_nleafK : ¬ (S.restrictRooted K hKS.subset hKS.root_mem).IsLeaf p :=
              fun hl ↦ hp_nleaf (hKS.leaf_preserving p hpK hl)
            have hp_ne1 := hKS.inner_deg p hpK hpr.2.1
            have hp_degK_ge2 :
                2 ≤ ((S.restrictRooted K hKS.subset hKS.root_mem).children p).card := by
              rw [← RootedTree.deg_eq_card_children]
              have hne0 : (S.restrictRooted K hKS.subset hKS.root_mem).deg p ≠ 0 :=
                fun h0 ↦ hp_nleafK ⟨by rw [restrictRooted_verts]; exact hpK,
                  by rw [restrictRooted_root]; exact hpr.2.1, h0⟩
              omega
            obtain ⟨x₁, hx₁_ch, x₂, hx₂_ch, hx12⟩ := Finset.one_lt_card.mp
              (by omega : 1 < ((S.restrictRooted K hKS.subset hKS.root_mem).children p).card)
            have hx₁m := RootedTree.mem_children.mp hx₁_ch
            have hx₂m := RootedTree.mem_children.mp hx₂_ch
            rw [restrictRooted_verts, restrictRooted_root, restrictRooted_parent] at hx₁m hx₂m
            have hx₁K : x₁ ∈ K := hx₁m.1
            have hx₂K : x₂ ∈ K := hx₂m.1
            have hpx₁ : S.IsStrictAncestor p x₁ := by
              have := (S.parentIn_spec hKS.root_mem (hKS.subset hx₁K) hx₁m.2.1).2.1
              rwa [hx₁m.2.2] at this
            have hpx₂ : S.IsStrictAncestor p x₂ := by
              have := (S.parentIn_spec hKS.root_mem (hKS.subset hx₂K) hx₂m.2.1).2.1
              rwa [hx₂m.2.2] at this
            -- Both `x₁` and `x₂` must descend from the unique other child `c' ≠ z` of `p`.
            have hch2 : (S.children p).card = 2 := by
              rw [← RootedTree.deg_eq_card_children]; exact hpr.2.2
            have hz_ch : z ∈ S.children p := RootedTree.mem_children.mpr ⟨hzS, hzr, rfl⟩
            have her : ((S.children p).erase z).card = 1 := by
              rw [Finset.card_erase_of_mem hz_ch, hch2]
            obtain ⟨c', hc'_eq⟩ := Finset.card_eq_one.mp her
            have hc'_in_er : c' ∈ (S.children p).erase z := by
              rw [hc'_eq]; exact Finset.mem_singleton_self c'
            have hc'_ch : c' ∈ S.children p := (Finset.mem_erase.mp hc'_in_er).2
            have hc'm := RootedTree.mem_children.mp hc'_ch
            have hc'_anc : ∀ x ∈ K, S.IsStrictAncestor p x → S.IsAncestor c' x := by
              intro x hxK hpx
              obtain ⟨ch, hch, hchx, _⟩ := S.exists_unique_child_isAncestor hpx
              have hch_ne_z : ch ≠ z := fun hchz ↦
                not_isStrictAncestor_of_isLeaf hz_leaf ⟨hchz ▸ hchx, fun h ↦ hzK (h ▸ hxK)⟩
              have hcher : ch ∈ (S.children p).erase z := Finset.mem_erase.mpr ⟨hch_ne_z, hch⟩
              rw [hc'_eq, Finset.mem_singleton] at hcher
              rwa [← hcher]
            have hc'_anc₁ : S.IsAncestor c' x₁ := hc'_anc x₁ hx₁K hpx₁
            have hc'_anc₂ : S.IsAncestor c' x₂ := hc'_anc x₂ hx₂K hpx₂
            -- No vertex in `K` strictly below `p` can be an ancestor of both `x₁` and `x₂`.
            have hno_common_K : ∀ u ∈ K, S.IsStrictAncestor p u →
                S.IsAncestor u x₁ → S.IsAncestor u x₂ → False := by
              intro u huK hpu hux₁ hux₂
              by_cases hu1 : u = x₁
              · subst hu1
                have hne_12 : u ≠ x₂ := hx12
                have hle_par :=
                  (S.parentIn_spec hKS.root_mem (hKS.subset hx₂K) hx₂m.2.1).2.2 u huK
                    ⟨hux₂, hne_12⟩
                rw [hx₂m.2.2] at hle_par
                exact hpu.2 (hpu.1.antisymm hle_par)
              · have hle_par :=
                  (S.parentIn_spec hKS.root_mem (hKS.subset hx₁K) hx₁m.2.1).2.2 u huK ⟨hux₁, hu1⟩
                rw [hx₁m.2.2] at hle_par
                exact hpu.2 (hpu.1.antisymm hle_par)
            have hpc'_strict : S.IsStrictAncestor p c' :=
              S.isStrictAncestor_iff_parent.mpr
                ⟨hc'm.1, hc'm.2.1, by rw [hc'm.2.2]; exact S.isAncestor_refl (S.parent_mem z hzS)⟩
            have hc'_not_K : c' ∉ K := fun h ↦ hno_common_K c' h hpc'_strict hc'_anc₁ hc'_anc₂
            -- Take a maximum-depth vertex `w ∈ S.verts \ K` below `p` above both `x₁` and `x₂`.
            let C := (S.verts \ K).filter fun u ↦
              S.IsStrictAncestor p u ∧ S.IsAncestor u x₁ ∧ S.IsAncestor u x₂
            have hC_ne : C.Nonempty := ⟨c', Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hc'm.1, hc'_not_K⟩, hpc'_strict, hc'_anc₁, hc'_anc₂⟩⟩
            obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image C S.depth hC_ne
            have hwm := Finset.mem_filter.mp hw_mem
            have hw_not_K : w ∉ K := (Finset.mem_sdiff.mp hwm.1).2
            obtain ⟨d₁, hd₁_ch, hd₁_anc, _⟩ :=
              S.exists_unique_child_isAncestor ⟨hwm.2.2.1, fun h ↦ hw_not_K (h ▸ hx₁K)⟩
            obtain ⟨d₂, hd₂_ch, hd₂_anc, _⟩ :=
              S.exists_unique_child_isAncestor ⟨hwm.2.2.2, fun h ↦ hw_not_K (h ▸ hx₂K)⟩
            have hd12 : d₁ ≠ d₂ := by
              rintro rfl
              have hd₁m := RootedTree.mem_children.mp hd₁_ch
              have hpd₁ : S.IsStrictAncestor p d₁ :=
                ⟨hwm.2.1.1.trans (by rw [← hd₁m.2.2]; exact S.parent_isAncestor hd₁m.1), fun h ↦ by
                  have h1 := hwm.2.1.depth_lt
                  have h2 := S.depth_eq_succ_parent hd₁m.1 hd₁m.2.1
                  rw [hd₁m.2.2] at h2; rw [h] at h1; omega⟩
              have hd₁_not_K : d₁ ∉ K := fun h ↦ hno_common_K d₁ h hpd₁ hd₁_anc hd₂_anc
              have hd₁_in_C : d₁ ∈ C := Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hd₁m.1, hd₁_not_K⟩, hpd₁, hd₁_anc, hd₂_anc⟩
              have hle' := hw_max d₁ hd₁_in_C
              have h2 := S.depth_eq_succ_parent hd₁m.1 hd₁m.2.1
              rw [hd₁m.2.2] at h2; omega
            have hd₁_act : d₁ ∈ S.activeChildren K w :=
              RootedTree.mem_activeChildren.mpr
                ⟨hd₁_ch, x₁, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hd₁_anc, hx₁K⟩⟩
            have hd₂_act : d₂ ∈ S.activeChildren K w :=
              RootedTree.mem_activeChildren.mpr
                ⟨hd₂_ch, x₂, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hd₂_anc, hx₂K⟩⟩
            have h2 : 2 ≤ S.activeBranchCount K w := by
              rw [RootedTree.activeBranchCount_eq_card]
              calc 2 = ({d₁, d₂} : Finset V).card := (Finset.card_pair hd12).symm
                _ ≤ (S.activeChildren K w).card := Finset.card_le_card (by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact hd₁_act
                  · exact hd₂_act)
            have := hcase1 w hwm.1
            omega
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun h ↦ hp_not_K (h ▸ hx),
            Finset.mem_erase.mpr ⟨fun h ↦ hzK (h ▸ hx), hKS.subset hx⟩⟩
        · simp only [hpr, ↓reduceIte]
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun h ↦ hzK (h ▸ hx), hKS.subset hx⟩
      have hz_uncov : z ∉ S.coveredEdges K := by
        intro hmem
        obtain ⟨v, hv, hzv⟩ := RootedTree.mem_coveredEdges.mp hmem
        have hvK : v ∈ K := (Finset.mem_erase.mp hv).2
        exact not_isStrictAncestor_of_isLeaf hz_leaf
          ⟨(RootedTree.mem_canonicalPathSet.mp hzv).2.2.1, fun h ↦ hzK (h ▸ hvK)⟩
      exact step_of z hcan hKsub hz_uncov

end Papers.arxiv_2308_08484
