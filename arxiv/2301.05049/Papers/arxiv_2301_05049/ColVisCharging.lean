module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, Maria Saumell, "On Voronoi
   visibility maps of 1.5D terrains with multiple viewpoints", arXiv:2301.05049,
   https://arxiv.org/abs/2301.05049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05049.BisectorCand
public import Papers.arxiv_2301_05049.Complexity
public import CslibFrontier.DataStructure.AVLTree.Basic
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AVL Helpers, Slope Monotonicity, and Hurtado et al. Charging Bound

This module provides `TimeM ℕ` wrappers and dynamic-order transfer lemmas for
`Cslib.DataStructure.AVLTree`, establishes slope monotonicity and the Hurtado et al. (2014)
`k_c + m^2` charging bound on simultaneous rightward viewpoint re-appearances, and proves the
ray-shooting characterization of pending re-appearances used by `ColVisHalf`.

## Main definitions

* `avlInsertM`, `avlEraseM`, `avlMinM`, `avlMaxM`, `avlContainsM`, `avlToListM`: cost-accounted
  `TimeM ℕ` wrappers around `Cslib.DataStructure.AVLTree` operations.
* `Terrain.IsRightReappear`, `Terrain.IsRightDisappear`, `Terrain.PendingReappear`: exact
  rightward visibility transition predicates.

## Main results

* `avlTree_valid_transfer`: transferring `AVLTree.Valid` across dynamic linear orders that agree
  on the tree's stored elements.
* `Terrain.isRightReappear_finset_card_le`: under `NoThreeCollinear`, at most `k_c + m^2`
  rightward viewpoint re-appearance pairs `(q, i)` occur.
* `Terrain.ray_hit_pendingReappear`: exact correspondence between ray-shooting hits and pending
  rightward re-appearances.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### `AVLTree` `TimeM ℕ` Wrappers and Dynamic-Order Transfer -/

section AVLHelpers

variable {α : Type*}

/-- Greatest-element specification dual to `OrderedSet.LeastResult`. -/
@[expose] def GreatestResult [LinearOrder α] (s : Finset α) : Option α → Prop
  | none => s = ∅
  | some a => a ∈ s ∧ ∀ b ∈ s, b ≤ a

/-- Executable maximum query along the right spine of an `AVLTree`. -/
def avlMax : AVLTree α → Option α
  | .nil => none
  | .node a _ _ r => (avlMax r).or (some a)

/-- Number of internal nodes visited along the right spine by `avlMax`. -/
def avlMaxVisits : AVLTree α → ℕ
  | .nil => 0
  | .node _ _ _ r => 1 + avlMaxVisits r

theorem avlMaxVisits_le_cachedHeight {t : AVLTree α} (hc : AVLTree.HeightConsistent t) :
    avlMaxVisits t ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlMaxVisits]
  | node a h l r _ ihr =>
    obtain ⟨hh, _, hcr⟩ := hc
    simp only [avlMaxVisits, AVLTree.cachedHeight_node]
    have := ihr hcr
    omega

theorem avlMax_spec [LinearOrder α] {t : AVLTree α} (ho : AVLTree.Ordered t) :
    GreatestResult (AVLTree.elements t) (avlMax t) := by
  induction t with
  | nil => simp [avlMax, GreatestResult]
  | node a h l r _ ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ho
    simp only [avlMax]
    have hrec := ihr hor
    cases hm : avlMax r with
    | none =>
      rw [hm] at hrec
      have hr_emp : AVLTree.elements r = ∅ := hrec
      change GreatestResult (AVLTree.elements (.node a h l r)) (some a)
      simp only [GreatestResult, AVLTree.mem_elements_node, hr_emp, Finset.notMem_empty, or_false]
      refine ⟨Or.inl trivial, fun b hb ↦ ?_⟩
      rcases hb with rfl | hbl
      · exact le_rfl
      · exact le_of_lt (hl_a b hbl)
    | some m =>
      rw [hm] at hrec
      change GreatestResult (AVLTree.elements (.node a h l r)) (some m)
      simp only [GreatestResult, AVLTree.mem_elements_node]
      refine ⟨Or.inr (Or.inr hrec.1), fun b hb ↦ ?_⟩
      have ham : a < m := ha_r m hrec.1
      rcases hb with rfl | hbl | hbr
      · exact le_of_lt ham
      · exact le_of_lt (lt_trans (hl_a b hbl) ham)
      · exact hrec.2 b hbr

/-- In-order traversal of an `AVLTree` to a `List`. -/
def avlToList : AVLTree α → List α
  | .nil => []
  | .node a _ l r => avlToList l ++ a :: avlToList r

theorem avlToList_length (t : AVLTree α) : (avlToList t).length = t.numNodes := by
  induction t with
  | nil => simp [avlToList]
  | node a h l r ihl ihr =>
    simp only [avlToList, List.length_append, List.length_cons, AVLTree.numNodes_node, ihl, ihr]
    omega

theorem mem_avlToList [LinearOrder α] {t : AVLTree α} {x : α} :
    x ∈ avlToList t ↔ x ∈ AVLTree.elements t := by
  induction t with
  | nil => simp [avlToList]
  | node a h l r ihl ihr =>
    simp only [avlToList, List.mem_append, List.mem_cons, AVLTree.mem_elements_node, ihl, ihr]
    tauto

theorem avlToList_nodup [LinearOrder α] {t : AVLTree α} (ho : AVLTree.Ordered t) :
    (avlToList t).Nodup := by
  induction t with
  | nil => simp [avlToList]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ho
    rw [avlToList, List.nodup_append]
    refine ⟨ihl hol, List.nodup_cons.mpr ⟨fun ha ↦ lt_irrefl a (ha_r a (mem_avlToList.mp ha)),
      ihr hor⟩, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    have hxl : x < a := hl_a x (mem_avlToList.mp hx)
    rcases List.mem_cons.mp hy with rfl | hxr
    · exact lt_irrefl x hxl
    · exact lt_irrefl x (lt_trans hxl (ha_r x (mem_avlToList.mp hxr)))

/-- Cost-accounted `AVLTree.insert` wrapper in `TimeM ℕ`. -/
def avlInsertM [LinearOrder α] (x : α) (t : AVLTree α) : TimeM ℕ (AVLTree α) :=
  TimeM.tick (AVLTree.searchVisits x t + 1) >>= fun _ ↦ pure (AVLTree.insert x t)

/-- Cost-accounted `AVLTree.erase` wrapper in `TimeM ℕ`. -/
def avlEraseM [LinearOrder α] (x : α) (t : AVLTree α) : TimeM ℕ (AVLTree α) :=
  TimeM.tick (AVLTree.eraseVisits x t + 1) >>= fun _ ↦ pure (AVLTree.erase x t)

/-- Cost-accounted `AVLTree.minimum` wrapper in `TimeM ℕ`. -/
def avlMinM (t : AVLTree α) : TimeM ℕ (Option α) :=
  TimeM.tick (AVLTree.minimumVisits t + 1) >>= fun _ ↦ pure (AVLTree.minimum t)

/-- Cost-accounted `avlMax` wrapper in `TimeM ℕ`. -/
def avlMaxM (t : AVLTree α) : TimeM ℕ (Option α) :=
  TimeM.tick (avlMaxVisits t + 1) >>= fun _ ↦ pure (avlMax t)

/-- Cost-accounted `AVLTree.contains` wrapper in `TimeM ℕ`. -/
def avlContainsM [LinearOrder α] (x : α) (t : AVLTree α) : TimeM ℕ Bool :=
  TimeM.tick (AVLTree.searchVisits x t + 1) >>= fun _ ↦ pure (AVLTree.contains x t)

/-- Cost-accounted `avlToList` wrapper in `TimeM ℕ`. -/
def avlToListM (t : AVLTree α) : TimeM ℕ (List α) :=
  TimeM.tick (t.numNodes + 1) >>= fun _ ↦ pure (avlToList t)

theorem avlInsertM_spec [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t) (x : α) :
    (avlInsertM x t).time ≤ t.cachedHeight + 1 ∧
    (avlInsertM x t).ret = AVLTree.insert x t ∧
    AVLTree.Valid (avlInsertM x t).ret ∧
    AVLTree.elements (avlInsertM x t).ret = Insert.insert x (AVLTree.elements t) := by
  have h1 := AVLTree.searchVisits_le_cachedHeight hv.heightConsistent x
  simp only [avlInsertM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
    TimeM.ret_pure, AVLTree.elements_insert]
  exact ⟨by omega, trivial, AVLTree.valid_insert hv x, trivial⟩

theorem avlEraseM_spec [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t) (x : α) :
    (avlEraseM x t).time ≤ t.cachedHeight + 1 ∧
    (avlEraseM x t).ret = AVLTree.erase x t ∧
    AVLTree.Valid (avlEraseM x t).ret ∧
    AVLTree.elements (avlEraseM x t).ret = (AVLTree.elements t).erase x := by
  have h1 := AVLTree.eraseVisits_le_cachedHeight hv.heightConsistent x
  simp only [avlEraseM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
    TimeM.ret_pure]
  exact ⟨by omega, trivial, AVLTree.valid_erase hv x, AVLTree.elements_erase hv.ordered x⟩

theorem avlMinM_spec [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t) :
    (avlMinM t).time ≤ t.cachedHeight + 1 ∧
    (avlMinM t).ret = AVLTree.minimum t ∧
    OrderedSet.LeastResult (AVLTree.elements t) (avlMinM t).ret := by
  have h1 := AVLTree.minimumVisits_le_cachedHeight hv.heightConsistent
  simp only [avlMinM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
    TimeM.ret_pure]
  exact ⟨by omega, trivial, AVLTree.minimum_spec hv.ordered⟩

theorem avlMaxM_spec [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t) :
    (avlMaxM t).time ≤ t.cachedHeight + 1 ∧
    (avlMaxM t).ret = avlMax t ∧
    GreatestResult (AVLTree.elements t) (avlMaxM t).ret := by
  have h1 := avlMaxVisits_le_cachedHeight hv.heightConsistent
  simp only [avlMaxM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
    TimeM.ret_pure]
  exact ⟨by omega, trivial, avlMax_spec hv.ordered⟩

theorem avlContainsM_spec [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t) (x : α) :
    (avlContainsM x t).time ≤ t.cachedHeight + 1 ∧
    ((avlContainsM x t).ret = true ↔ x ∈ AVLTree.elements t) := by
  have h1 := AVLTree.searchVisits_le_cachedHeight hv.heightConsistent x
  simp only [avlContainsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
    TimeM.ret_pure]
  exact ⟨by omega, AVLTree.contains_eq_true hv.ordered x⟩

theorem avlToListM_spec [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t) :
    (avlToListM t).time ≤ (AVLTree.elements t).card + 1 ∧
    (avlToListM t).ret.Nodup ∧
    (avlToListM t).ret.length = (AVLTree.elements t).card ∧
    (∀ x, x ∈ (avlToListM t).ret ↔ x ∈ AVLTree.elements t) := by
  simp only [avlToListM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
    TimeM.ret_pure, avlToList_length, ← AVLTree.card_elements hv.ordered]
  exact ⟨le_rfl, avlToList_nodup hv.ordered, trivial, fun _ ↦ mem_avlToList⟩

/-- `AVLTree.elements` is independent of the `LinearOrder` instance on `α`. -/
theorem avlTree_elements_eq (lo1 lo2 : LinearOrder α) (t : AVLTree α) :
    @AVLTree.elements α lo1 t = @AVLTree.elements α lo2 t := by
  induction t with
  | nil => rfl
  | node a h l r ihl ihr =>
    ext x
    simp only [@AVLTree.mem_elements_node α lo1, @AVLTree.mem_elements_node α lo2, ihl, ihr]

/-- Strict BST ordering transfers between linear orders that agree on the stored keys. -/
theorem avlTree_ordered_transfer (lo1 lo2 : LinearOrder α) {t : AVLTree α}
    (ho : @AVLTree.Ordered α lo1 t)
    (hagree : ∀ x ∈ @AVLTree.elements α lo1 t, ∀ y ∈ @AVLTree.elements α lo1 t,
      lo1.lt x y → lo2.lt x y) :
    @AVLTree.Ordered α lo2 t := by
  induction t with
  | nil => trivial
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ho
    have hml : ∀ y ∈ @AVLTree.elements α lo1 l, y ∈ @AVLTree.elements α lo1 (.node a h l r) :=
      fun y hy ↦ (@AVLTree.mem_elements_node α lo1).mpr (Or.inr (Or.inl hy))
    have hmr : ∀ y ∈ @AVLTree.elements α lo1 r, y ∈ @AVLTree.elements α lo1 (.node a h l r) :=
      fun y hy ↦ (@AVLTree.mem_elements_node α lo1).mpr (Or.inr (Or.inr hy))
    have hma : a ∈ @AVLTree.elements α lo1 (.node a h l r) :=
      (@AVLTree.mem_elements_node α lo1).mpr (Or.inl rfl)
    refine ⟨ihl hol (fun x hx y hy ↦ hagree x (hml x hx) y (hml y hy)),
      ihr hor (fun x hx y hy ↦ hagree x (hmr x hx) y (hmr y hy)), ?_, ?_⟩
    · intro y hy
      change y ∈ @AVLTree.elements α lo2 l at hy
      rw [← avlTree_elements_eq lo1 lo2 l] at hy
      exact hagree y (hml y hy) a hma (hl_a y hy)
    · intro y hy
      change y ∈ @AVLTree.elements α lo2 r at hy
      rw [← avlTree_elements_eq lo1 lo2 r] at hy
      exact hagree a hma y (hmr y hy) (ha_r y hy)

/-- Full AVL validity transfers between linear orders that agree on the stored keys. -/
theorem avlTree_valid_transfer (lo1 lo2 : LinearOrder α) {t : AVLTree α}
    (hv : @AVLTree.Valid α lo1 t)
    (hagree : ∀ x ∈ @AVLTree.elements α lo1 t, ∀ y ∈ @AVLTree.elements α lo1 t,
      lo1.lt x y → lo2.lt x y) :
    @AVLTree.Valid α lo2 t :=
  ⟨avlTree_ordered_transfer lo1 lo2 (@AVLTree.Valid.ordered α lo1 t hv) hagree,
    @AVLTree.Valid.heightConsistent α lo1 t hv, @AVLTree.Valid.balanced α lo1 t hv⟩

/-- Height bound on any valid `AVLTree (Fin n)` in terms of `Nat.clog 2 n`. -/
theorem avlTree_fin_height_le {n : ℕ} [LinearOrder (Fin n)] {t : AVLTree (Fin n)}
    (hv : AVLTree.Valid t) :
    t.cachedHeight ≤ 2 * Nat.clog 2 n + 2 := by
  have h1 := hv.cachedHeight_le_two_mul_log
  have hcard : (AVLTree.elements t).card ≤ n := by
    have := Finset.card_le_univ (AVLTree.elements t)
    simpa [Fintype.card_fin] using this
  have hlt : Nat.log 2 ((AVLTree.elements t).card + 1) < Nat.clog 2 n + 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have hpow1 : 1 ≤ 2 ^ Nat.clog 2 n := Nat.one_le_two_pow
    rw [Nat.pow_add]
    omega
  omega

end AVLHelpers

namespace Terrain

variable {n : ℕ}

/-! ### Collinearity, Reflection Symmetry, Slope Monotonicity, and Hurtado Charging Bound -/

/-- Under `NoThreeCollinear`, no three distinct terrain vertices have vanishing cross product. -/
theorem noThreeCollinear_cross_ne_zero (T : Terrain n) (hntc : T.NoThreeCollinear)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (T.y j - T.y i) * (T.x k - T.x i) ≠ (T.y k - T.y i) * (T.x j - T.x i) := by
  rw [T.noThreeCollinear_iff] at hntc
  intro heq
  apply hntc i j k hij hjk hik
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  have hdx : T.x k - T.x i ≠ 0 := sub_ne_zero.mpr fun h ↦ hik (T.x_injective h.symm)
  refine ⟨T.vertices i, T.vertices k - T.vertices i, fun p hp ↦ ?_⟩
  rcases hp with rfl | rfl | rfl
  · refine ⟨0, ?_⟩
    rw [zero_smul, zero_vadd]
  · refine ⟨(T.x j - T.x i) / (T.x k - T.x i), ?_⟩
    rw [point2D_ext_iff]
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      T.vertex_zero_eq_x, T.vertex_one_eq_y]
    constructor
    · field_simp [hdx]; ring
    · field_simp [hdx]; linarith
  · refine ⟨1, ?_⟩
    rw [one_smul, vadd_eq_add, sub_add_cancel]

/-- Horizontal reflection preserves `NoThreeCollinear`. -/
theorem reflect_noThreeCollinear (T : Terrain n) (hntc : T.NoThreeCollinear) :
    T.reflect.NoThreeCollinear := by
  rw [T.noThreeCollinear_iff] at hntc
  rw [T.reflect.noThreeCollinear_iff]
  intro i j k hij hjk hik hcol
  apply hntc i.rev j.rev k.rev (fun h ↦ hij (Fin.rev_injective h))
    (fun h ↦ hjk (Fin.rev_injective h)) (fun h ↦ hik (Fin.rev_injective h))
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
  obtain ⟨p₀, v, hp⟩ := hcol
  refine ⟨reflectPoint p₀, reflectPoint v, fun q hq ↦ ?_⟩
  have hq' : reflectPoint q ∈ ({T.reflect.vertices i, T.reflect.vertices j,
      T.reflect.vertices k} : Set Point2D) := by
    rcases hq with rfl | rfl | rfl <;> simp
  obtain ⟨r, hr⟩ := hp (reflectPoint q) hq'
  refine ⟨r, ?_⟩
  have hq_inv : q = reflectPoint (reflectPoint q) := (reflectPoint_involutive q).symm
  rw [hq_inv, hr, point2D_ext_iff]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, reflectPoint_zero,
    reflectPoint_one]
  exact ⟨by ring, trivial⟩

/-- Full `colVisEvents` is invariant under horizontal reflection. -/
theorem mem_colVisEvents_iff_reflect (T : Terrain n) (P : Finset (Fin n)) (q : ℝ) :
    q ∈ T.colVisEvents P ↔ -q ∈ T.reflect.colVisEvents (P.image Fin.rev) := by
  have hV : ∀ t : ℝ, T.reflect.visibleFinset (P.image Fin.rev) (-t) =
      (T.visibleFinset P t).image Fin.rev := by
    intro t
    ext j
    simp only [mem_visibleFinset, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hv⟩
      rw [T.reflect_x, Fin.rev_rev, T.reflect_visible_iff, neg_neg, neg_neg] at hv
      exact ⟨a, ⟨ha, hv⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hv⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rw [T.reflect_x, Fin.rev_rev, T.reflect_visible_iff, neg_neg, neg_neg]
      exact hv
  rw [T.mem_colVisEvents_iff, T.reflect.mem_colVisEvents_iff,
    T.isMapEvent_iff, T.reflect.isMapEvent_iff, T.mem_reflect_openDomain_iff, neg_neg]
  constructor
  · rintro ⟨hq, hne⟩
    refine ⟨hq, fun ε hε ↦ ?_⟩
    obtain ⟨t₁, ht₁, t₂, ht₂, hd₁, hd₂, hdiff⟩ := hne ε hε
    refine ⟨-t₂, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩,
      -t₁, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩,
      T.mem_reflect_domain_iff.mpr (by simpa using hd₂),
      T.mem_reflect_domain_iff.mpr (by simpa using hd₁), ?_⟩
    rw [hV, hV]
    intro heq
    exact hdiff ((Finset.image_injective Fin.rev_injective heq).symm)
  · rintro ⟨hq, hne⟩
    refine ⟨hq, fun ε hε ↦ ?_⟩
    obtain ⟨t₁, ht₁, t₂, ht₂, hd₁, hd₂, hdiff⟩ := hne ε hε
    refine ⟨-t₂, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩,
      -t₁, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩,
      T.mem_reflect_domain_iff.mp (by simpa using hd₂),
      T.mem_reflect_domain_iff.mp (by simpa using hd₁), ?_⟩
    intro heq
    apply hdiff
    have h1 := hV (-t₁)
    have h2 := hV (-t₂)
    simp only [neg_neg] at h1 h2
    rw [h1, h2, heq]

/-- `colVisComplexity` is preserved by horizontal reflection. -/
theorem reflect_colVisComplexity (T : Terrain n) (P : Finset (Fin n)) :
    T.reflect.colVisComplexity (P.image Fin.rev) = T.colVisComplexity P := by
  rw [T.reflect.colVisComplexity_eq, T.colVisComplexity_eq]
  have hset : T.reflect.vertexXs ∪ T.reflect.colVisEvents (P.image Fin.rev) =
      Neg.neg '' (T.vertexXs ∪ T.colVisEvents P) := by
    ext q
    simp only [Set.mem_union, Set.mem_image, mem_vertexXs_iff, T.mem_colVisEvents_iff_reflect]
    constructor
    · rintro (⟨i, hi⟩ | hq)
      · exact ⟨T.x i.rev, Or.inl ⟨i.rev, rfl⟩, by rw [← hi, T.reflect_x]⟩
      · exact ⟨-q, Or.inr (by simpa using hq), neg_neg q⟩
    · rintro ⟨r, (⟨i, rfl⟩ | hr), rfl⟩
      · exact Or.inl ⟨i.rev, by rw [T.reflect_x, Fin.rev_rev]⟩
      · exact Or.inr hr
  rw [hset, Set.ncard_image_of_injective _ neg_injective]

/-- Slope monotonicity among visible viewpoints: if `j < i < u` and `p_j` sees `p_u`, then
`slope(j, u) ≤ slope(i, u)`. -/
theorem visible_slope_mono (T : Terrain n) {j i u : Fin n} (hji : j < i) (hiu : i < u)
    (hvis : T.Visible (T.x j) (T.x u)) :
    (T.y u - T.y j) / (T.x u - T.x j) ≤ (T.y u - T.y i) / (T.x u - T.x i) := by
  have hju : T.x j < T.x u := T.x_strictMono (lt_trans hji hiu)
  have hiu_x : T.x i < T.x u := T.x_strictMono hiu
  have hcross := ((T.visible_iff_cross_le hju).mp hvis).2.2 (T.x i)
    ⟨le_of_lt (T.x_strictMono hji), le_of_lt hiu_x⟩
  rw [T.height_vertex, T.height_vertex, T.height_vertex] at hcross
  rw [div_le_div_iff₀ (sub_pos.mpr hju) (sub_pos.mpr hiu_x)]
  nlinarith

/-- Every terrain vertex sees its incident right edge `[x_k, x_{k+1}]`. -/
theorem visible_self_edge_right (T : Terrain n) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (ht1 : T.x ⟨k, by omega⟩ ≤ t) (ht2 : t ≤ T.x ⟨k + 1, hk⟩) :
    T.Visible (T.x ⟨k, by omega⟩) t := by
  have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.xMin_le_x _) ht1, le_trans ht2 (T.x_le_xMax _)⟩
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · exact T.visible_self ht_dom
  · rw [T.visible_right_iff_vertices ht_dom hlt]
    intro j hj1 hj2
    have hj_ge : k + 1 ≤ j.1 := by change k < j.1 at hj1; omega
    have : T.x ⟨k + 1, hk⟩ ≤ T.x j := T.x_strictMono.monotone (show ⟨k + 1, hk⟩ ≤ j from hj_ge)
    linarith

/-- If `i < k`, `p_i` sees `p_k`, and `slope(i, k) ≤ edgeSlope k`, then `p_i` sees
`[x_k, x_{k+1}]`. -/
theorem visible_edge_of_slope_le (T : Terrain n) {i : Fin n} {k : ℕ} (hk : k + 1 < n)
    (hik : i.1 < k) (hvis : T.Visible (T.x i) (T.x ⟨k, by omega⟩))
    (hslope : (T.y ⟨k, by omega⟩ - T.y i) / (T.x ⟨k, by omega⟩ - T.x i) ≤ T.edgeSlope k hk)
    {t : ℝ} (ht1 : T.x ⟨k, by omega⟩ ≤ t) (ht2 : t ≤ T.x ⟨k + 1, hk⟩) :
    T.Visible (T.x i) t := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · exact hvis
  · have hxi_k : T.x i < T.x ⟨k, by omega⟩ := T.x_strictMono hik
    have hxi_t : T.x i < t := lt_trans hxi_k hlt
    have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
      ⟨le_trans (T.xMin_le_x _) (le_of_lt hlt), le_trans ht2 (T.x_le_xMax _)⟩
    have hht : T.height t = T.y ⟨k, by omega⟩ + T.edgeSlope k hk * (t - T.x ⟨k, by omega⟩) := by
      rw [T.height_eq_edgeLine hk (le_of_lt hlt) ht2, T.edgeLine_apply]
    have hslope_le_t : (T.y ⟨k, by omega⟩ - T.y i) / (T.x ⟨k, by omega⟩ - T.x i) ≤
        (T.height t - T.y i) / (t - T.x i) := by
      have hdx1 : 0 < T.x ⟨k, by omega⟩ - T.x i := sub_pos.mpr hxi_k
      have hdx2 : 0 < t - T.x i := sub_pos.mpr hxi_t
      rw [div_le_div_iff₀ hdx1 hdx2, hht]
      have h1 : T.y ⟨k, by omega⟩ - T.y i ≤ T.edgeSlope k hk * (T.x ⟨k, by omega⟩ - T.x i) :=
        (div_le_iff₀ hdx1).mp hslope
      nlinarith
    rw [T.visible_right_iff_vertices ht_dom hxi_t]
    intro j hij hjt
    have hjk : j.1 ≤ k := by
      by_contra hgt
      have : T.x ⟨k + 1, hk⟩ ≤ T.x j :=
        T.x_strictMono.monotone (show (⟨k + 1, hk⟩ : Fin n) ≤ j by change k + 1 ≤ j.1; omega)
      linarith
    have hdxj : 0 < T.x j - T.x i := sub_pos.mpr (T.x_strictMono hij)
    have hslope_j : (T.y j - T.y i) / (T.x j - T.x i) ≤
        (T.y ⟨k, by omega⟩ - T.y i) / (T.x ⟨k, by omega⟩ - T.x i) := by
      rcases eq_or_lt_of_le hjk with heq | hlt_j
      · have : j = ⟨k, by omega⟩ := by ext; exact heq
        rw [this]
      · have hc := ((T.visible_right_iff_vertices (T.x_mem_domain _) hxi_k).mp hvis)
          j hij (T.x_strictMono (show j < ⟨k, by omega⟩ from hlt_j))
        rw [T.height_vertex] at hc
        exact (div_le_div_iff₀ hdxj (sub_pos.mpr hxi_k)).mpr hc
    exact (div_le_div_iff₀ hdxj (sub_pos.mpr hxi_t)).mp (le_trans hslope_j hslope_le_t)

/-- If `i < k` and `edgeSlope k < slope(i, k)`, then `p_i` sees no point in `(x_k, x_{k+1}]`. -/
theorem not_visible_edge_of_edgeSlope_lt (T : Terrain n) {i : Fin n} {k : ℕ} (hk : k + 1 < n)
    (hik : i.1 < k)
    (hslope : T.edgeSlope k hk < (T.y ⟨k, by omega⟩ - T.y i) / (T.x ⟨k, by omega⟩ - T.x i))
    {t : ℝ} (ht1 : T.x ⟨k, by omega⟩ < t) (ht2 : t ≤ T.x ⟨k + 1, hk⟩) :
    ¬ T.Visible (T.x i) t := by
  intro hvis
  have hxi_k : T.x i < T.x ⟨k, by omega⟩ := T.x_strictMono hik
  have hxi_t : T.x i < t := lt_trans hxi_k ht1
  have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.xMin_le_x _) (le_of_lt ht1), le_trans ht2 (T.x_le_xMax _)⟩
  have hc := ((T.visible_right_iff_vertices ht_dom hxi_t).mp hvis) ⟨k, by omega⟩ hik ht1
  rw [T.height_eq_edgeLine hk (le_of_lt ht1) ht2, T.edgeLine_apply] at hc
  have hdx1 : 0 < T.x ⟨k, by omega⟩ - T.x i := sub_pos.mpr hxi_k
  have h1 : T.edgeSlope k hk * (T.x ⟨k, by omega⟩ - T.x i) < T.y ⟨k, by omega⟩ - T.y i :=
    (lt_div_iff₀ hdx1).mp hslope
  nlinarith

/-- Rightward re-appearance of viewpoint `i` strictly inside an open edge `(x_{b-1}, x_b)`
at coordinate `q`. -/
@[expose] def IsRightReappear (T : Terrain n) (i : Fin n) (q : ℝ) : Prop :=
  ∃ b : Fin n, i.1 + 1 < b.1 ∧
    T.x ⟨b.1 - 1, by omega⟩ < q ∧ q < T.x b ∧
    (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q, ¬ T.Visible (T.x i) t) ∧
    (∀ t ∈ Set.Icc q (T.x b), T.Visible (T.x i) t)

/-- Rightward disappearance of viewpoint `i` at vertex `k` (`i < k < n - 1`). -/
@[expose] def IsRightDisappear (T : Terrain n) (i : Fin n) (k : ℕ) (hk : k + 1 < n) : Prop :=
  i.1 < k ∧ T.Visible (T.x i) (T.x ⟨k, by omega⟩) ∧
    T.edgeSlope k hk < (T.y ⟨k, by omega⟩ - T.y i) / (T.x ⟨k, by omega⟩ - T.x i)

/-- Every rightward re-appearance of `i ∈ P` is a colored visibility event of `ColVis(T, P)`. -/
theorem isRightReappear_mem_colVisEvents (T : Terrain n) {P : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ P) {q : ℝ} (hr : T.IsRightReappear i q) :
    q ∈ T.colVisEvents P := by
  obtain ⟨b, hib, hq1, hq2, hinv, hvis⟩ := hr
  rw [T.mem_colVisEvents_iff, T.isMapEvent_iff, T.mem_openDomain_iff]
  refine ⟨⟨lt_of_le_of_lt (T.xMin_le_x _) hq1, lt_of_lt_of_le hq2 (T.x_le_xMax _)⟩, fun ε hε ↦ ?_⟩
  set m1 := min ε (q - T.x ⟨b.1 - 1, by omega⟩)
  set δ := min m1 (T.x b - q) / 2
  have h1 : 0 < q - T.x ⟨b.1 - 1, by omega⟩ := sub_pos.mpr hq1
  have h2 : 0 < T.x b - q := sub_pos.mpr hq2
  have hm1 : 0 < m1 := lt_min hε h1
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ_ε : δ < ε := by
    have ha := min_le_left m1 (T.x b - q)
    have hb := min_le_left ε (q - T.x ⟨b.1 - 1, by omega⟩)
    dsimp only [δ, m1] at ha ⊢; linarith
  have hδ_l : δ < q - T.x ⟨b.1 - 1, by omega⟩ := by
    have ha := min_le_left m1 (T.x b - q)
    have hb := min_le_right ε (q - T.x ⟨b.1 - 1, by omega⟩)
    dsimp only [δ, m1] at ha ⊢; linarith
  have hδ_r : δ < T.x b - q := by
    have ha := min_le_right m1 (T.x b - q)
    dsimp only [δ] at ha ⊢; linarith
  refine ⟨q - δ, ⟨by linarith, by linarith⟩, q + δ, ⟨by linarith, by linarith⟩,
    T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x ⟨b.1 - 1, by omega⟩) (by linarith),
      le_trans (by linarith) (T.x_le_xMax b)⟩,
    T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x ⟨b.1 - 1, by omega⟩) (by linarith),
      le_trans (by linarith) (T.x_le_xMax b)⟩, ?_⟩
  intro heq
  have hmem : i ∈ T.visibleFinset P (q + δ) :=
    T.mem_visibleFinset.mpr ⟨hi, hvis (q + δ) ⟨by linarith, by linarith⟩⟩
  rw [← heq, T.mem_visibleFinset] at hmem
  exact hinv (q - δ) ⟨by linarith, by linarith⟩ hmem.2

/-- Every rightward re-appearance at `q ∈ (x_{b-1}, x_b)` has an intermediate grazing vertex `u`
with `i < u < b` collinear with `(p_i, T.point q)`. -/
private theorem exists_blocker_of_isRightReappear (T : Terrain n) {i : Fin n} {q : ℝ}
    {b : Fin n} (hib : i.1 + 1 < b.1)
    (hq1 : T.x ⟨b.1 - 1, by omega⟩ < q) (hq2 : q < T.x b)
    (hinv : ∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q, ¬ T.Visible (T.x i) t)
    (hvis : ∀ t ∈ Set.Icc q (T.x b), T.Visible (T.x i) t) :
    ∃ u : Fin n, i < u ∧ u < b ∧
      (T.y u - T.y i) / (T.x u - T.x i) = (T.height q - T.y i) / (q - T.x i) := by
  have hq_dom : q ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.xMin_le_x _) (le_of_lt hq1), le_trans (le_of_lt hq2) (T.x_le_xMax _)⟩
  have hxi_q : T.x i < q := lt_of_le_of_lt
    (T.x_strictMono.monotone (show i ≤ ⟨b.1 - 1, by omega⟩ by change i.1 ≤ b.1 - 1; omega)) hq1
  set J := Finset.univ.filter fun u : Fin n ↦ i < u ∧ u < b
  have hJ_ne : J.Nonempty := ⟨⟨b.1 - 1, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by change i.1 < b.1 - 1; omega, by change b.1 - 1 < b.1; omega⟩⟩
  obtain ⟨u, huJ, huMax⟩ := J.exists_max_image (fun u ↦ (T.y u - T.y i) / (T.x u - T.x i)) hJ_ne
  obtain ⟨_, hiu, hub⟩ := Finset.mem_filter.mp huJ
  refine ⟨u, hiu, hub, le_antisymm ?_ ?_⟩
  · have hc := ((T.visible_right_iff_vertices hq_dom hxi_q).mp (hvis q ⟨le_rfl, le_of_lt hq2⟩))
      u hiu (lt_of_le_of_lt (T.x_strictMono.monotone
        (show u ≤ ⟨b.1 - 1, by omega⟩ by change u.1 ≤ b.1 - 1; omega)) hq1)
    exact (div_le_div_iff₀ (sub_pos.mpr (T.x_strictMono hiu)) (sub_pos.mpr hxi_q)).mpr hc
  · by_contra hlt
    have hlt' : (T.y u - T.y i) / (T.x u - T.x i) < (T.height q - T.y i) / (q - T.x i) :=
      lt_of_not_ge hlt
    have hcont : ContinuousAt (fun t ↦ (T.height t - T.y i) / (t - T.x i)) q :=
      (T.height_continuous.continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (ne_of_gt (sub_pos.mpr hxi_q))
    have hopen : ∀ᶠ t in nhds q,
        (T.y u - T.y i) / (T.x u - T.x i) < (T.height t - T.y i) / (t - T.x i) :=
      hcont.eventually (Ioi_mem_nhds hlt')
    rw [Metric.eventually_nhds_iff] at hopen
    obtain ⟨δ, hδ, hball⟩ := hopen
    set t := q - min (δ / 2) ((q - T.x ⟨b.1 - 1, by omega⟩) / 2)
    have ht_lt : t < q := by
      have : 0 < min (δ / 2) ((q - T.x ⟨b.1 - 1, by omega⟩) / 2) :=
        lt_min (by positivity) (by linarith)
      dsimp only [t]; linarith
    have ht_gt : T.x ⟨b.1 - 1, by omega⟩ < t := by
      dsimp only [t]; linarith [min_le_right (δ / 2) ((q - T.x ⟨b.1 - 1, by omega⟩) / 2)]
    have hdist : dist t q < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
      dsimp only [t]; linarith [min_le_left (δ / 2) ((q - T.x ⟨b.1 - 1, by omega⟩) / 2)]
    have hgt_t := hball hdist
    have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
      ⟨le_trans (T.xMin_le_x _) (le_of_lt ht_gt),
        le_trans (le_of_lt (lt_trans ht_lt hq2)) (T.x_le_xMax _)⟩
    have hxi_t : T.x i < t := lt_of_le_of_lt
      (T.x_strictMono.monotone (show i ≤ ⟨b.1 - 1, by omega⟩ by change i.1 ≤ b.1 - 1; omega)) ht_gt
    apply hinv t ⟨ht_gt, ht_lt⟩
    rw [T.visible_right_iff_vertices ht_dom hxi_t]
    intro w hiw hwt
    have hwb : w < b := T.x_strictMono.lt_iff_lt.mp (lt_trans hwt (lt_trans ht_lt hq2))
    have hwJ : w ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiw, hwb⟩
    have hle := le_trans (huMax w hwJ) (le_of_lt hgt_t)
    exact (div_le_div_iff₀ (sub_pos.mpr (T.x_strictMono hiw)) (sub_pos.mpr hxi_t)).mp hle

/-- Hurtado et al. pairwise uniqueness: under `NoThreeCollinear`, two distinct viewpoints `j < i`
can share at most one simultaneous rightward re-appearance point. -/
theorem isRightReappear_pair_unique (T : Terrain n) (hntc : T.NoThreeCollinear)
    {j i : Fin n} (hji : j < i) {q₁ q₂ : ℝ}
    (hj1 : T.IsRightReappear j q₁) (hi1 : T.IsRightReappear i q₁)
    (hj2 : T.IsRightReappear j q₂) (hi2 : T.IsRightReappear i q₂) :
    q₁ = q₂ := by
  suffices hlt_absurd : ∀ {a c : ℝ}, a < c →
      T.IsRightReappear j a → T.IsRightReappear i a →
      T.IsRightReappear j c → T.IsRightReappear i c → False by
    rcases lt_trichotomy q₁ q₂ with h | h | h
    · exact False.elim (hlt_absurd h hj1 hi1 hj2 hi2)
    · exact h
    · exact False.elim (hlt_absurd h hj2 hi2 hj1 hi1)
  intro a c hac hja hia hjc hic
  obtain ⟨b₁, hjb₁, ha1, ha2, hinv_ja, hvis_ja⟩ := hja
  obtain ⟨b₁', hib₁', ha1', ha2', _, _⟩ := hia
  obtain ⟨b₂, hjb₂, hc1, hc2, hinv_jc, hvis_jc⟩ := hjc
  obtain ⟨b₂', hib₂', hc1', hc2', hinv_ic, hvis_ic⟩ := hic
  have hb₁_eq : b₁ = b₁' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : T.x b₁ ≤ T.x ⟨b₁'.1 - 1, by omega⟩ :=
        T.x_strictMono.monotone (show b₁ ≤ ⟨b₁'.1 - 1, by omega⟩ by change b₁.1 ≤ b₁'.1 - 1; omega)
      linarith
    · have : T.x b₁' ≤ T.x ⟨b₁.1 - 1, by omega⟩ :=
        T.x_strictMono.monotone (show b₁' ≤ ⟨b₁.1 - 1, by omega⟩ by change b₁'.1 ≤ b₁.1 - 1; omega)
      linarith
  have hb₂_eq : b₂ = b₂' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : T.x b₂ ≤ T.x ⟨b₂'.1 - 1, by omega⟩ :=
        T.x_strictMono.monotone (show b₂ ≤ ⟨b₂'.1 - 1, by omega⟩ by change b₂.1 ≤ b₂'.1 - 1; omega)
      linarith
    · have : T.x b₂' ≤ T.x ⟨b₂.1 - 1, by omega⟩ :=
        T.x_strictMono.monotone (show b₂' ≤ ⟨b₂.1 - 1, by omega⟩ by change b₂'.1 ≤ b₂.1 - 1; omega)
      linarith
  subst hb₁_eq hb₂_eq
  have hb12 : b₁ < b₂ := by
    by_contra hge
    have hle : b₂ ≤ b₁ := le_of_not_gt hge
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hinv_jc ((a + c) / 2) ⟨by linarith, by linarith⟩
        (hvis_ja ((a + c) / 2) ⟨by linarith, by linarith⟩)
    · have : T.x b₂ ≤ T.x ⟨b₁.1 - 1, by omega⟩ :=
        T.x_strictMono.monotone (show b₂ ≤ ⟨b₁.1 - 1, by omega⟩ by change b₂.1 ≤ b₁.1 - 1; omega)
      linarith
  have hxb1_c : T.x b₁ < c := lt_of_le_of_lt
    (T.x_strictMono.monotone (show b₁ ≤ ⟨b₂.1 - 1, by omega⟩ by change b₁.1 ≤ b₂.1 - 1; omega)) hc1
  obtain ⟨u₁, hju1, hu1b1, hsu1⟩ :=
    T.exists_blocker_of_isRightReappear hjb₁ ha1 ha2 hinv_ja hvis_ja
  obtain ⟨u₂, hju2, hu2b2, hsu2⟩ :=
    T.exists_blocker_of_isRightReappear hjb₂ hc1 hc2 hinv_jc hvis_jc
  obtain ⟨w₂, hiw2, hw2b2, hsw2⟩ :=
    T.exists_blocker_of_isRightReappear hib₂' hc1 hc2 hinv_ic hvis_ic
  have hxj_a : T.x j < a := lt_of_le_of_lt
    (T.x_strictMono.monotone (show j ≤ ⟨b₁.1 - 1, by omega⟩ by change j.1 ≤ b₁.1 - 1; omega)) ha1
  have hxj_c : T.x j < c := lt_trans hxj_a hac
  have hxi_c : T.x i < c := lt_of_le_of_lt
    (T.x_strictMono.monotone (show i ≤ ⟨b₂.1 - 1, by omega⟩ by change i.1 ≤ b₂.1 - 1; omega)) hc1
  have hxj_b1 : T.x j < T.x b₁ := T.x_strictMono (lt_trans hju1 hu1b1)
  have hc_dom : c ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.xMin_le_x _) (le_of_lt hc1), le_trans (le_of_lt hc2) (T.x_le_xMax _)⟩
  have ha_dom : a ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.xMin_le_x _) (le_of_lt ha1), le_trans (le_of_lt ha2) (T.x_le_xMax _)⟩
  have hstep1 : (T.height a - T.y j) / (a - T.x j) < (T.y b₁ - T.y j) / (T.x b₁ - T.x j) := by
    rw [← hsu1]
    have hle : (T.y u₁ - T.y j) / (T.x u₁ - T.x j) ≤ (T.y b₁ - T.y j) / (T.x b₁ - T.x j) := by
      have hc' := ((T.visible_right_iff_vertices (T.x_mem_domain b₁) hxj_b1).mp
        (hvis_ja (T.x b₁) ⟨le_of_lt ha2, le_rfl⟩)) u₁ hju1 (T.x_strictMono hu1b1)
      rw [T.height_vertex] at hc'
      exact (div_le_div_iff₀ (sub_pos.mpr (T.x_strictMono hju1)) (sub_pos.mpr hxj_b1)).mpr hc'
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hcr := (div_eq_div_iff (ne_of_gt (sub_pos.mpr (T.x_strictMono hju1)))
      (ne_of_gt (sub_pos.mpr hxj_b1))).mp heq
    exact T.noThreeCollinear_cross_ne_zero hntc (ne_of_lt hju1) (ne_of_lt hu1b1)
      (ne_of_lt (lt_trans hju1 hu1b1)) hcr
  have hstep2 : (T.y b₁ - T.y j) / (T.x b₁ - T.x j) ≤ (T.height c - T.y j) / (c - T.x j) := by
    have hc' := ((T.visible_right_iff_vertices hc_dom hxj_c).mp
      (hvis_jc c ⟨le_rfl, le_of_lt hc2⟩)) b₁ (lt_trans hju1 hu1b1) hxb1_c
    exact (div_le_div_iff₀ (sub_pos.mpr hxj_b1) (sub_pos.mpr hxj_c)).mpr hc'
  have hu2_lt_i : u₂ < i := by
    by_contra hge
    rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hiu2
    · have h1 : (T.y i - T.y j) * (c - T.x j) = (T.height c - T.y j) * (T.x i - T.x j) :=
        (div_eq_div_iff (ne_of_gt (sub_pos.mpr (T.x_strictMono hji)))
          (ne_of_gt (sub_pos.mpr hxj_c))).mp hsu2
      have h2 : (T.y w₂ - T.y i) * (c - T.x i) = (T.height c - T.y i) * (T.x w₂ - T.x i) :=
        (div_eq_div_iff (ne_of_gt (sub_pos.mpr (T.x_strictMono hiw2)))
          (ne_of_gt (sub_pos.mpr hxi_c))).mp hsw2
      have h3 : (T.y i - T.y j) * (c - T.x i) = (T.height c - T.y i) * (T.x i - T.x j) := by
        linarith
      have hcr : ((T.y i - T.y j) * (T.x w₂ - T.x j) - (T.y w₂ - T.y j) * (T.x i - T.x j)) *
          (c - T.x i) = 0 := by
        have hid : ((T.y i - T.y j) * (T.x w₂ - T.x j) - (T.y w₂ - T.y j) * (T.x i - T.x j)) *
            (c - T.x i) =
            ((T.y i - T.y j) * (c - T.x i)) * (T.x w₂ - T.x i) -
            ((T.y w₂ - T.y i) * (c - T.x i)) * (T.x i - T.x j) := by ring
        rw [hid, h3, h2]; ring
      have hzero := (mul_eq_zero.mp hcr).resolve_right (ne_of_gt (sub_pos.mpr hxi_c))
      exact T.noThreeCollinear_cross_ne_zero hntc (ne_of_lt hji) (ne_of_lt hiw2)
        (ne_of_lt (lt_trans hji hiw2)) (by linarith)
    · have hdx_ji : 0 < T.x i - T.x j := sub_pos.mpr (T.x_strictMono hji)
      have hdx_ju : 0 < T.x u₂ - T.x j := sub_pos.mpr (T.x_strictMono hju2)
      have hdx_iu : 0 < T.x u₂ - T.x i := sub_pos.mpr (T.x_strictMono hiu2)
      have hdx_jc : 0 < c - T.x j := sub_pos.mpr hxj_c
      have hdx_ic : 0 < c - T.x i := sub_pos.mpr hxi_c
      have hdx_uc : 0 < c - T.x u₂ := sub_pos.mpr (lt_of_le_of_lt (T.x_strictMono.monotone
        (show u₂ ≤ ⟨b₂.1 - 1, by omega⟩ by change u₂.1 ≤ b₂.1 - 1; omega)) hc1)
      have hcol_u2 : (T.y u₂ - T.y j) * (c - T.x j) = (T.height c - T.y j) * (T.x u₂ - T.x j) :=
        (div_eq_div_iff (ne_of_gt hdx_ju) (ne_of_gt hdx_jc)).mp hsu2
      have hle_i : (T.y i - T.y j) * (c - T.x j) ≤ (T.height c - T.y j) * (T.x i - T.x j) :=
        ((T.visible_right_iff_vertices hc_dom hxj_c).mp (hvis_jc c ⟨le_rfl, le_of_lt hc2⟩))
          i hji hxi_c
      have hlt_i : (T.y i - T.y j) * (c - T.x j) < (T.height c - T.y j) * (T.x i - T.x j) := by
        refine lt_of_le_of_ne hle_i fun heq ↦ ?_
        have hcr : ((T.y i - T.y j) * (T.x u₂ - T.x j) - (T.y u₂ - T.y j) * (T.x i - T.x j)) *
            (c - T.x j) = 0 := by
          have hid : ((T.y i - T.y j) * (T.x u₂ - T.x j) - (T.y u₂ - T.y j) * (T.x i - T.x j)) *
              (c - T.x j) =
              ((T.y i - T.y j) * (c - T.x j)) * (T.x u₂ - T.x j) -
              ((T.y u₂ - T.y j) * (c - T.x j)) * (T.x i - T.x j) := by ring
          rw [hid, heq, hcol_u2]; ring
        have hzero := (mul_eq_zero.mp hcr).resolve_right (ne_of_gt hdx_jc)
        exact T.noThreeCollinear_cross_ne_zero hntc (ne_of_lt hji) (ne_of_lt hiu2)
          (ne_of_lt hju2) (by linarith)
      have hic_u2 := ((T.visible_right_iff_vertices hc_dom hxi_c).mp
        (hvis_ic c ⟨le_rfl, le_of_lt hc2⟩)) u₂ hiu2 (by linarith)
      have hident : ((T.y u₂ - T.y i) * (c - T.x i) - (T.height c - T.y i) * (T.x u₂ - T.x i)) *
          (c - T.x j) =
          ((T.height c - T.y j) * (T.x i - T.x j) - (T.y i - T.y j) * (c - T.x j)) *
            (c - T.x u₂) +
          ((T.y u₂ - T.y j) * (c - T.x j) - (T.height c - T.y j) * (T.x u₂ - T.x j)) *
            (c - T.x i) := by ring
      rw [hcol_u2, sub_self, zero_mul, add_zero] at hident
      nlinarith
  have hu2_a : T.x u₂ < a :=
    lt_trans (T.x_strictMono hu2_lt_i)
      (lt_of_le_of_lt (T.x_strictMono.monotone
        (show i ≤ ⟨b₁.1 - 1, by omega⟩ by change i.1 ≤ b₁.1 - 1; omega)) ha1)
  have hstep4 : (T.height c - T.y j) / (c - T.x j) ≤ (T.height a - T.y j) / (a - T.x j) := by
    rw [← hsu2]
    have hc' := ((T.visible_right_iff_vertices ha_dom hxj_a).mp
      (hvis_ja a ⟨le_rfl, le_of_lt ha2⟩)) u₂ hju2 hu2_a
    exact (div_le_div_iff₀ (sub_pos.mpr (T.x_strictMono hju2)) (sub_pos.mpr hxj_a)).mpr hc'
  linarith

/-- Hurtado et al. charging bound: any finite set `S` of rightward re-appearance pairs `(q, i)`
with `i ∈ P` has cardinality at most `(T.colVisEvents P).ncard + P.card ^ 2`. -/
theorem isRightReappear_finset_card_le (T : Terrain n) (hntc : T.NoThreeCollinear)
    (P : Finset (Fin n)) (S : Finset (ℝ × Fin n))
    (hS : ∀ p ∈ S, p.2 ∈ P ∧ T.IsRightReappear p.2 p.1) :
    S.card ≤ (T.colVisEvents P).ncard + P.card ^ 2 := by
  classical
  set S_max := S.filter fun p ↦ ∀ p' ∈ S, p'.1 = p.1 → p'.2 ≤ p.2
  set S_rest := S.filter fun p ↦ ¬ (∀ p' ∈ S, p'.1 = p.1 → p'.2 ≤ p.2)
  have hpart : S.card = S_max.card + S_rest.card := (Finset.card_filter_add_card_filter_not
    (s := S) (p := fun p ↦ ∀ p' ∈ S, p'.1 = p.1 → p'.2 ≤ p.2)).symm
  have hmax : S_max.card ≤ (T.colVisEvents P).ncard := by
    have hinj : Set.InjOn Prod.fst (S_max : Set (ℝ × Fin n)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      ext
      · exact heq
      · exact le_antisymm (h2.2 p₁ h1.1 heq) (h1.2 p₂ h2.1 heq.symm)
    have hsub : ((S_max.image Prod.fst : Finset ℝ) : Set ℝ) ⊆ T.colVisEvents P := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      have h1 := hS p (Finset.mem_filter.mp hp).1
      exact T.isRightReappear_mem_colVisEvents h1.1 h1.2
    calc S_max.card = (S_max.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ = ((S_max.image Prod.fst : Finset ℝ) : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (T.colVisEvents P).ncard := Set.ncard_le_ncard hsub (T.colVisEvents_finite P)
  have hrest : S_rest.card ≤ P.card ^ 2 := by
    have hex : ∀ p ∈ S_rest, ∃ i ∈ P, p.2 < i ∧ T.IsRightReappear i p.1 := by
      intro p hp
      obtain ⟨hpS, hnot⟩ := Finset.mem_filter.mp hp
      push Not at hnot
      obtain ⟨p', hp'S, hq_eq, hlt⟩ := hnot
      exact ⟨p'.2, (hS p' hp'S).1, hlt, hq_eq ▸ (hS p' hp'S).2⟩
    let f : ℝ × Fin n → Fin n × Fin n := fun p ↦
      if h : p ∈ S_rest then (p.2, (hex p h).choose) else (p.2, p.2)
    have hmaps : Set.MapsTo f (S_rest : Set (ℝ × Fin n)) ((P ×ˢ P : Finset (Fin n × Fin n)) :
        Set (Fin n × Fin n)) := by
      intro p hp
      have hp' : p ∈ S_rest := hp
      simp only [f, hp', ↓reduceDIte, Finset.mem_coe, Finset.mem_product]
      exact ⟨(hS p (Finset.mem_filter.mp hp').1).1, (hex p hp').choose_spec.1⟩
    have hinj : Set.InjOn f (S_rest : Set (ℝ × Fin n)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' : p₁ ∈ S_rest := hp₁
      have hp₂' : p₂ ∈ S_rest := hp₂
      simp only [f, hp₁', hp₂', ↓reduceDIte, Prod.mk.injEq] at heq
      obtain ⟨hvp, hi_eq⟩ := heq
      have hspec1 := (hex p₁ hp₁').choose_spec
      have hspec2 := (hex p₂ hp₂').choose_spec
      have hr_j1 := (hS p₁ (Finset.mem_filter.mp hp₁').1).2
      have hr_j2 : T.IsRightReappear p₁.2 p₂.1 := hvp ▸ (hS p₂ (Finset.mem_filter.mp hp₂').1).2
      have hr_i2 : T.IsRightReappear (hex p₁ hp₁').choose p₂.1 := hi_eq ▸ hspec2.2.2
      have hq_eq : p₁.1 = p₂.1 :=
        T.isRightReappear_pair_unique hntc hspec1.2.1 hr_j1 hspec1.2.2 hr_j2 hr_i2
      exact Prod.ext hq_eq hvp
    calc S_rest.card ≤ (P ×ˢ P).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = P.card ^ 2 := by rw [Finset.card_product, sq]
  omega

theorem colVisEvents_ncard_le_complexity (T : Terrain n) (P : Finset (Fin n)) :
    (T.colVisEvents P).ncard ≤ T.colVisComplexity P := by
  rw [T.colVisComplexity_eq]
  exact Set.ncard_le_ncard Set.subset_union_right
    ((T.vertexXs_finite).union (T.colVisEvents_finite P))

/-! ### Pending Re-Appearances and Ray-Shooting Characterization -/

/-- Exact specification of a pending rightward re-appearance of `i ∈ P` strictly inside open edge
`(x_{b-1}, x_b)` (`k ≤ b < n`), invisible throughout `(x_{k-1}, q)` and visible on `[q, x_b]`. -/
@[expose] def PendingReappear (T : Terrain n) (P : Finset (Fin n)) (k : ℕ) (hk : 0 < k)
    (hk_le : k ≤ n) (q : ℝ) (i : Fin n) (b : ℕ) (hb : b < n) : Prop :=
  i ∈ P ∧ i.1 < k ∧ k ≤ b ∧
    T.x ⟨b - 1, by omega⟩ < q ∧ q < T.x ⟨b, hb⟩ ∧
    (∀ t ∈ Set.Ioo (T.x ⟨k - 1, by omega⟩) q, ¬ T.Visible (T.x i) t) ∧
    (∀ t ∈ Set.Icc q (T.x ⟨b, hb⟩), T.Visible (T.x i) t)

theorem pendingReappear_to_isRightReappear (T : Terrain n) {P : Finset (Fin n)}
    {k : ℕ} {hk : 0 < k} {hk_le : k ≤ n} {q : ℝ} {i : Fin n} {b : ℕ} {hb : b < n}
    (hp : T.PendingReappear P k hk hk_le q i b hb) :
    i ∈ P ∧ T.IsRightReappear i q := by
  obtain ⟨hiP, hik, hkb, hq1, hq2, hinv, hvis⟩ := hp
  have hib : i.1 + 1 < b := by
    by_contra hge
    have hib_eq : b = i.1 + 1 := by omega
    have hk_eq : k = b := by omega
    have hkb_eq : (⟨b - 1, by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ := by ext; simp; omega
    have hbi_eq : (⟨b - 1, by omega⟩ : Fin n) = i := by ext; simp; omega
    have hq1_k : T.x ⟨k - 1, by omega⟩ < q := hkb_eq ▸ hq1
    have hmid : (T.x ⟨b - 1, by omega⟩ + q) / 2 ∈ Set.Ioo (T.x ⟨k - 1, by omega⟩) q := by
      rw [hkb_eq]; exact ⟨by linarith, by linarith⟩
    apply hinv _ hmid
    have h1 : T.x ⟨i.1, by omega⟩ ≤ (T.x ⟨b - 1, by omega⟩ + q) / 2 := by
      have hbi' : (⟨b - 1, by omega⟩ : Fin n) = ⟨i.1, by omega⟩ := by ext; simp; omega
      rw [hbi'] at hq1 ⊢; linarith
    have h2 : (T.x ⟨b - 1, by omega⟩ + q) / 2 ≤ T.x ⟨i.1 + 1, by omega⟩ := by
      have : (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨b, hb⟩ := by ext; simp; omega
      rw [this]; linarith
    simpa using T.visible_self_edge_right (k := i.1) (by omega) h1 h2
  refine ⟨hiP, ⟨⟨b, hb⟩, hib, hq1, hq2, fun t ht ↦ hinv t ⟨?_, ht.2⟩, hvis⟩⟩
  exact lt_of_le_of_lt (T.x_strictMono.monotone
    (show (⟨k - 1, by omega⟩ : Fin n) ≤ ⟨b - 1, by omega⟩ by change k - 1 ≤ b - 1; omega)) ht.1

theorem pendingReappear_unique_q (T : Terrain n) {P : Finset (Fin n)}
    {k : ℕ} {hk : 0 < k} {hk_le : k ≤ n} {i : Fin n} {b : ℕ} {hb : b < n} {q₁ q₂ : ℝ}
    (h1 : T.PendingReappear P k hk hk_le q₁ i b hb)
    (h2 : T.PendingReappear P k hk hk_le q₂ i b hb) :
    q₁ = q₂ := by
  have hkb : k ≤ b := h1.2.2.1
  have hxb : T.x ⟨k - 1, by omega⟩ ≤ T.x ⟨b - 1, by omega⟩ :=
    T.x_strictMono.monotone (show (⟨k - 1, by omega⟩ : Fin n) ≤ ⟨b - 1, by omega⟩ by
      change k - 1 ≤ b - 1; omega)
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · exact False.elim (h2.2.2.2.2.2.1 q₁ ⟨lt_of_le_of_lt hxb h1.2.2.2.1, hlt⟩
      (h1.2.2.2.2.2.2 q₁ ⟨le_rfl, le_of_lt h1.2.2.2.2.1⟩))
  · exact heq
  · exact False.elim (h1.2.2.2.2.2.1 q₂ ⟨lt_of_le_of_lt hxb h2.2.2.2.1, hgt⟩
      (h2.2.2.2.2.2.2 q₂ ⟨le_rfl, le_of_lt h2.2.2.2.2.1⟩))

private theorem height_lt_line_of_verts_lt' (T : Terrain n) {a b : ℝ} {lo hi : ℕ}
    (hle : lo ≤ hi) (hhi : hi < n)
    (hverts : ∀ u : Fin n, lo ≤ u.1 → u.1 ≤ hi → T.y u < a * T.x u + b)
    {q : ℝ} (hq1 : T.x ⟨lo, by omega⟩ ≤ q) (hq2 : q ≤ T.x ⟨hi, hhi⟩) :
    T.height q < a * q + b := by
  have hdom : q ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.xMin_le_x _) hq1, le_trans hq2 (T.x_le_xMax _)⟩
  obtain ⟨k, hk1, hk2⟩ := T.exists_edge_of_mem_domain hdom
  have hk_lt : k.1 + 1 < n := by have := T.hn; omega
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · rw [T.height_vertex]; exact hverts ⟨lo, by omega⟩ le_rfl hle
  · rcases eq_or_lt_of_le hq2 with rfl | hq2_lt
    · rw [T.height_vertex]; exact hverts ⟨hi, hhi⟩ hle le_rfl
    · have hk_lo : lo ≤ k.1 := by
        by_contra hlt
        have : T.x ⟨k.1 + 1, hk_lt⟩ ≤ T.x ⟨lo, by omega⟩ :=
          T.x_strictMono.monotone (show k.1 + 1 ≤ lo by omega)
        linarith
      have hk_hi : k.1 + 1 ≤ hi := by
        by_contra hgt
        have : T.x ⟨hi, hhi⟩ ≤ T.x ⟨k.1, by omega⟩ :=
          T.x_strictMono.monotone (show hi ≤ k.1 by omega)
        linarith
      have h1 := hverts ⟨k.1, by omega⟩ hk_lo (show k.1 ≤ hi by omega)
      have h2 := hverts ⟨k.1 + 1, hk_lt⟩ (show lo ≤ k.1 + 1 by omega) hk_hi
      rw [T.height_eq_edgeLine hk_lt hk1 hk2, T.edgeLine_apply]
      have hdx : 0 < T.x ⟨k.1 + 1, hk_lt⟩ - T.x ⟨k.1, by omega⟩ :=
        sub_pos.mpr (T.x_strictMono (show (⟨k.1, by omega⟩ : Fin n) < ⟨k.1 + 1, hk_lt⟩ by
          change k.1 < k.1 + 1; omega))
      have hident : (T.y ⟨k.1, by omega⟩ + T.edgeSlope k.1 hk_lt * (q - T.x ⟨k.1, by omega⟩) -
          (a * q + b)) * (T.x ⟨k.1 + 1, hk_lt⟩ - T.x ⟨k.1, by omega⟩) =
          (T.y ⟨k.1, by omega⟩ - (a * T.x ⟨k.1, by omega⟩ + b)) *
            (T.x ⟨k.1 + 1, hk_lt⟩ - q) +
          (T.y ⟨k.1 + 1, hk_lt⟩ - (a * T.x ⟨k.1 + 1, hk_lt⟩ + b)) *
            (q - T.x ⟨k.1, by omega⟩) := by
        rw [T.edgeSlope_eq]; field_simp [ne_of_gt hdx]; ring
      rcases eq_or_lt_of_le hk1 with hq_eq | hq_gt
      · rw [← hq_eq, sub_self, mul_zero, add_zero]; exact h1
      · have hm1 : (T.y ⟨k.1, by omega⟩ - (a * T.x ⟨k.1, by omega⟩ + b)) *
            (T.x ⟨k.1 + 1, hk_lt⟩ - q) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have hm2 : (T.y ⟨k.1 + 1, hk_lt⟩ - (a * T.x ⟨k.1 + 1, hk_lt⟩ + b)) *
            (q - T.x ⟨k.1, by omega⟩) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (by linarith)
        nlinarith

/-- Ray-shooting characterization of the next rightward re-appearance after a disappearance at
vertex `k` (`edgeSlope k < slope(i, k)`). -/
theorem ray_hit_pendingReappear (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs) {P : Finset (Fin n)}
    {k : ℕ} (hk : k + 1 < n) {i : Fin n} (hiP : i ∈ P) (hik : i.1 < k)
    (hvis_k : T.Visible (T.x i) (T.x ⟨k, by omega⟩))
    (hslope : T.edgeSlope k hk < (T.y ⟨k, by omega⟩ - T.y i) / (T.x ⟨k, by omega⟩ - T.x i)) :
    let s := (T.y ⟨k, by omega⟩ - T.y i) / (T.x ⟨k, by omega⟩ - T.x i)
    let b := T.y i - s * T.x i
    match (T.firstAboveFrom rs (k + 1) s b false).ret with
    | none =>
        ∀ b' (hb' : b' < n) q, ¬ T.PendingReappear P (k + 1) (by omega) (by omega) q i b' hb'
    | some v =>
        k + 2 ≤ v.1 ∧
        let m := v.1 - 1
        let hm : m + 1 < n := by omega
        let qR := T.x ⟨m, by omega⟩ +
          (s * T.x ⟨m, by omega⟩ + b - T.y ⟨m, by omega⟩) / (T.edgeSlope m hm - s)
        ∀ b' (hb' : b' < n) q,
          T.PendingReappear P (k + 1) (by omega) (by omega) q i b' hb' ↔ b' = v.1 ∧ q = qR := by
  intro s b
  have hdx_ik : 0 < T.x ⟨k, by omega⟩ - T.x i := sub_pos.mpr (T.x_strictMono hik)
  have hline_k : s * T.x ⟨k, by omega⟩ + b = T.y ⟨k, by omega⟩ := by
    dsimp only [s, b]; field_simp [ne_of_gt hdx_ik]; ring
  have hbelow_k1 : T.y ⟨k + 1, hk⟩ < s * T.x ⟨k + 1, hk⟩ + b := by
    have hdx_k : 0 < T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩ :=
      sub_pos.mpr (T.x_strictMono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by
        change k < k + 1; omega))
    have heq : T.y ⟨k + 1, hk⟩ - T.y ⟨k, by omega⟩ =
        T.edgeSlope k hk * (T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩) := by
      rw [T.edgeSlope_eq]; field_simp [ne_of_gt hdx_k]
    nlinarith
  have hq_spec := T.firstAboveFrom_spec hrs (k + 1) s b false
  dsimp only at hq_spec
  have hblock : ∀ t ∈ T.domain, T.x ⟨k, by omega⟩ < t → T.height t < s * t + b →
      ¬ T.Visible (T.x i) t := by
    intro t ht hkt hlt hvis_t
    have hc := ((T.visible_right_iff_vertices ht (lt_trans (T.x_strictMono hik) hkt)).mp hvis_t)
      ⟨k, by omega⟩ hik hkt
    have h1 : (T.height t - T.y i) * (T.x ⟨k, by omega⟩ - T.x i) <
        (T.y ⟨k, by omega⟩ - T.y i) * (t - T.x i) := by
      have hid : (s * t + b - T.y i) * (T.x ⟨k, by omega⟩ - T.x i) =
          (T.y ⟨k, by omega⟩ - T.y i) * (t - T.x i) := by
        dsimp only [s, b]; field_simp [ne_of_gt hdx_ik]; ring
      nlinarith
    linarith
  cases hres : (T.firstAboveFrom rs (k + 1) s b false).ret with
  | none =>
    rw [hres] at hq_spec
    intro b' hb' q hp
    have hq_dom : q ∈ T.domain := T.mem_domain_iff.mpr
      ⟨le_trans (T.xMin_le_x _) (le_of_lt hp.2.2.2.1),
        le_trans (le_of_lt hp.2.2.2.2.1) (T.x_le_xMax _)⟩
    have hq_gt_k : T.x ⟨k, by omega⟩ < q := lt_of_le_of_lt
      (T.x_strictMono.monotone (show (⟨k, by omega⟩ : Fin n) ≤ ⟨b' - 1, by omega⟩ by
        have := hp.2.2.1; change k ≤ b' - 1; omega)) hp.2.2.2.1
    have hq_lt : T.height q < s * q + b := by
      by_cases hqk1 : q ≤ T.x ⟨k + 1, hk⟩
      · exfalso
        exact T.not_visible_edge_of_edgeSlope_lt hk hik hslope hq_gt_k hqk1
          (hp.2.2.2.2.2.2 q ⟨le_rfl, le_of_lt hp.2.2.2.2.1⟩)
      · exact T.height_lt_line_of_verts_lt' (lo := k + 1) (hi := n - 1) (by omega)
          (by have := T.hn; omega) (fun u hu1 _ ↦ lt_of_not_ge (by
            simpa [aboveLine_false_iff] using hq_spec.2 u hu1)) (le_of_lt (lt_of_not_ge hqk1)) (by
          have hlast : (⟨n - 1, by have := T.hn; omega⟩ : Fin n) = T.lastIdx := by
            ext; simp [lastIdx_val]
          rw [hlast, ← T.xMax_eq]; exact (T.mem_domain_iff.mp hq_dom).2)
    exact hblock q hq_dom hq_gt_k hq_lt (hp.2.2.2.2.2.2 q ⟨le_rfl, le_of_lt hp.2.2.2.2.1⟩)
  | some v =>
    rw [hres] at hq_spec
    have hv_ge2 : k + 2 ≤ v.1 := by
      have hv1 := hq_spec.2.1
      by_contra hlt
      have hv_eq : v = ⟨k + 1, hk⟩ := by ext; change v.1 = k + 1; omega
      have hge : s * T.x v + b ≤ T.y v := by simpa [aboveLine_false_iff] using hq_spec.2.2.1
      rw [hv_eq] at hge; linarith
    refine ⟨hv_ge2, ?_⟩
    set m := v.1 - 1
    have hm : m + 1 < n := by omega
    have hvm : (⟨m + 1, hm⟩ : Fin n) = v := by ext; simp [m]; omega
    set xm := T.x ⟨m, by omega⟩
    set ym := T.y ⟨m, by omega⟩
    set sE := T.edgeSlope m hm
    set qR := xm + (s * xm + b - ym) / (sE - s)
    have hym_lt : ym < s * xm + b := by
      have := hq_spec.2.2.2 ⟨m, by omega⟩ (show k + 1 ≤ m by omega)
        (by change m < v.1; omega)
      simpa [aboveLine_false_iff, xm, ym] using this
    have hyv_gt : s * T.x v + b < T.y v := by
      have hge : s * T.x v + b ≤ T.y v := by simpa [aboveLine_false_iff] using hq_spec.2.2.1
      refine lt_of_le_of_ne hge fun heq ↦ ?_
      have hcr : (T.y ⟨k, by omega⟩ - T.y i) * (T.x v - T.x i) =
          (T.y v - T.y i) * (T.x ⟨k, by omega⟩ - T.x i) := by
        have hid : (s * T.x v + b - T.y i) * (T.x ⟨k, by omega⟩ - T.x i) =
            (T.y ⟨k, by omega⟩ - T.y i) * (T.x v - T.x i) := by
          dsimp only [s, b]; field_simp [ne_of_gt hdx_ik]; ring
        rw [heq] at hid; linarith
      exact T.noThreeCollinear_cross_ne_zero hntc (ne_of_lt hik)
        (ne_of_lt (show (⟨k, by omega⟩ : Fin n) < v by change k < v.1; omega))
        (ne_of_lt (show i < v by change i.1 < v.1; omega)) hcr
    have hdx_m : 0 < T.x v - xm :=
      sub_pos.mpr (T.x_strictMono (show (⟨m, by omega⟩ : Fin n) < v by change m < v.1; omega))
    have hsE_eq : sE = (T.y v - ym) / (T.x v - xm) := by
      dsimp only [sE, xm, ym]; rw [T.edgeSlope_eq, hvm]
    have hsE_gt : 0 < sE - s := by
      have h1 : (sE - s) * (T.x v - xm) = (T.y v - (s * T.x v + b)) + (s * xm + b - ym) := by
        rw [hsE_eq]; field_simp [ne_of_gt hdx_m]; ring
      nlinarith
    have hqR_gt : xm < qR := by
      dsimp only [qR]
      have : 0 < (s * xm + b - ym) / (sE - s) := div_pos (by linarith) hsE_gt
      linarith
    have hqR_lt : qR < T.x v := by
      have h1 : s * xm + b - ym < (T.x v - xm) * (sE - s) := by
        rw [hsE_eq]; field_simp [ne_of_gt hdx_m]; nlinarith
      have h2 : (s * xm + b - ym) / (sE - s) < T.x v - xm := (div_lt_iff₀ hsE_gt).mpr h1
      dsimp only [qR]; linarith
    have hqR_pending : T.PendingReappear P (k + 1) (by omega) (by omega) qR i v.1 v.2 := by
      refine ⟨hiP, by omega, by omega, hqR_gt, hqR_lt, ?_, ?_⟩
      · intro t ⟨ht1, ht2⟩
        have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
          ⟨le_trans (T.xMin_le_x _) (le_of_lt ht1),
            le_trans (le_of_lt (lt_trans ht2 hqR_lt)) (T.x_le_xMax _)⟩
        by_cases htk1 : t ≤ T.x ⟨k + 1, hk⟩
        · exact T.not_visible_edge_of_edgeSlope_lt hk hik hslope ht1 htk1
        · by_cases htm : t ≤ xm
          · apply hblock t ht_dom ht1
            exact T.height_lt_line_of_verts_lt' (lo := k + 1) (hi := m) (by omega) (by omega)
              (fun u hu1 hu2 ↦ lt_of_not_ge (by
                simpa [aboveLine_false_iff] using hq_spec.2.2.2 u hu1 (by change u.1 < v.1; omega)))
              (le_of_lt (lt_of_not_ge htk1)) htm
          · apply hblock t ht_dom ht1
            rw [T.height_eq_edgeLine hm (le_of_lt (lt_of_not_ge htm))
              (le_of_lt (by rw [hvm]; exact lt_trans ht2 hqR_lt)), T.edgeLine_apply]
            have hqR_eq : ym + sE * (qR - xm) = s * qR + b := by
              have hne : sE - s ≠ 0 := ne_of_gt hsE_gt
              dsimp only [qR]; field_simp [hne]; ring
            change ym + sE * (t - xm) < s * t + b
            nlinarith
      · intro t ⟨ht1, ht2⟩
        have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
          ⟨le_trans (T.xMin_le_x _) (le_trans (le_of_lt hqR_gt) ht1),
            le_trans ht2 (T.x_le_xMax _)⟩
        have hxi_t : T.x i < t := lt_of_lt_of_le
          (lt_trans (T.x_strictMono (show i < ⟨m, by omega⟩ by change i.1 < m; omega)) hqR_gt) ht1
        have hge_line : s * t + b ≤ T.height t := by
          rw [T.height_eq_edgeLine hm (le_trans (le_of_lt hqR_gt) ht1) (by rw [hvm]; exact ht2),
            T.edgeLine_apply]
          have hqR_eq : ym + sE * (qR - xm) = s * qR + b := by
            have hne : sE - s ≠ 0 := ne_of_gt hsE_gt
            dsimp only [qR]; field_simp [hne]; ring
          change s * t + b ≤ ym + sE * (t - xm)
          nlinarith
        have hslope_ge : s ≤ (T.height t - T.y i) / (t - T.x i) := by
          rw [le_div_iff₀ (sub_pos.mpr hxi_t)]
          dsimp only [b] at hge_line; linarith
        rw [T.visible_right_iff_vertices ht_dom hxi_t]
        intro w hiw hwt
        have hwm : w.1 ≤ m := by
          by_contra hgt
          have : T.x v ≤ T.x w := T.x_strictMono.monotone (show v ≤ w by change v.1 ≤ w.1; omega)
          linarith
        have hdx_iw : 0 < T.x w - T.x i := sub_pos.mpr (T.x_strictMono hiw)
        have hslope_w : (T.y w - T.y i) / (T.x w - T.x i) ≤ s := by
          by_cases hwk : w.1 ≤ k
          · rcases eq_or_lt_of_le hwk with heq | hlt_k
            · have : w = ⟨k, by omega⟩ := by ext; exact heq
              rw [this]
            · have hc' := ((T.visible_right_iff_vertices (T.x_mem_domain _)
                (T.x_strictMono hik)).mp hvis_k) w hiw
                (T.x_strictMono (show w < ⟨k, by omega⟩ from hlt_k))
              rw [T.height_vertex] at hc'
              exact (div_le_div_iff₀ hdx_iw hdx_ik).mpr hc'
          · have hlt_w : T.y w < s * T.x w + b := lt_of_not_ge (by
              simpa [aboveLine_false_iff] using
                hq_spec.2.2.2 w (by omega) (by change w.1 < v.1; omega))
            rw [div_le_iff₀ hdx_iw]
            dsimp only [b] at hlt_w; linarith
        exact (div_le_div_iff₀ hdx_iw (sub_pos.mpr hxi_t)).mp (le_trans hslope_w hslope_ge)
    dsimp only
    intro b' hb' q
    constructor
    · intro hp
      have hb_eq : b' = v.1 := by
        have hkb' := hp.2.2.1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hq_lt_qR : q < qR := lt_trans (lt_of_lt_of_le hp.2.2.2.2.1
            (T.x_strictMono.monotone (show (⟨b', hb'⟩ : Fin n) ≤ ⟨m, by omega⟩ by
              change b' ≤ m; omega))) hqR_gt
          have hq_gt_k : T.x ⟨k, by omega⟩ < q := lt_of_le_of_lt
            (T.x_strictMono.monotone (show (⟨k, by omega⟩ : Fin n) ≤ ⟨b' - 1, by omega⟩ by
              change k ≤ b' - 1; omega)) hp.2.2.2.1
          exact hqR_pending.2.2.2.2.2.1 q ⟨hq_gt_k, hq_lt_qR⟩
            (hp.2.2.2.2.2.2 q ⟨le_rfl, le_of_lt hp.2.2.2.2.1⟩)
        · have hqR_lt_q : qR < q := lt_trans hqR_lt (lt_of_le_of_lt
            (T.x_strictMono.monotone (show v ≤ ⟨b' - 1, by omega⟩ by change v.1 ≤ b' - 1; omega))
            hp.2.2.2.1)
          have hqR_gt_k : T.x ⟨k, by omega⟩ < qR := lt_of_le_of_lt
            (T.x_strictMono.monotone (show (⟨k, by omega⟩ : Fin n) ≤ ⟨m, by omega⟩ by
              change k ≤ m; omega)) hqR_gt
          exact hp.2.2.2.2.2.1 qR ⟨hqR_gt_k, hqR_lt_q⟩
            (hqR_pending.2.2.2.2.2.2 qR ⟨le_rfl, le_of_lt hqR_lt⟩)
      subst hb_eq
      exact ⟨rfl, T.pendingReappear_unique_q hp hqR_pending⟩
    · rintro ⟨rfl, rfl⟩
      exact hqR_pending

/-- Under `NoThreeCollinear`, if `i < k`, `p_i` sees `x_k`, and `¬ Visible i x_{k-1}`, then `p_i`
has a `PendingReappear` strictly inside `(x_{k-1}, x_k)`. -/
theorem exists_pendingReappear_of_visible_edge_right (T : Terrain n)
    (hntc : T.NoThreeCollinear) {P : Finset (Fin n)} {k : ℕ} (hk0 : 0 < k) (hk : k < n)
    {i : Fin n} (hiP : i ∈ P) (hik : i.1 < k) (hvis_k : T.Visible (T.x i) (T.x ⟨k, hk⟩))
    (hnot_prev : ¬ T.Visible (T.x i) (T.x ⟨k - 1, by omega⟩)) :
    ∃ q, T.PendingReappear P k hk0 (le_of_lt hk) q i k hk := by
  have hik1 : i.1 < k - 1 := by
    by_contra hge
    have hi_eq : i = ⟨k - 1, by omega⟩ := by ext; change i.1 = k - 1; omega
    rw [hi_eq] at hnot_prev
    exact hnot_prev (T.visible_self (T.x_mem_domain _))
  have hm : (k - 1) + 1 < n := by omega
  have hkm : (⟨(k - 1) + 1, hm⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
  have hcase := T.visible_on_open_edge_right hm hik1
  dsimp only at hcase
  rw [hkm] at hcase
  rcases hcase with hemp | hfull | ⟨a, ⟨ha1, ha2⟩, hico⟩
  · exfalso
    set J := Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.1 ≤ k - 1
    have hJ_ne : J.Nonempty := ⟨⟨k - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik1, le_rfl⟩⟩
    obtain ⟨u, huJ, huMax⟩ := J.exists_max_image (fun j ↦ (T.y j - T.y i) / (T.x j - T.x i)) hJ_ne
    obtain ⟨_, hiu, huk1⟩ := Finset.mem_filter.mp huJ
    have hxi_k : T.x i < T.x ⟨k, hk⟩ := T.x_strictMono hik
    have hlt_u : (T.y u - T.y i) / (T.x u - T.x i) <
        (T.y ⟨k, hk⟩ - T.y i) / (T.x ⟨k, hk⟩ - T.x i) := by
      have hle : (T.y u - T.y i) / (T.x u - T.x i) ≤
          (T.y ⟨k, hk⟩ - T.y i) / (T.x ⟨k, hk⟩ - T.x i) := by
        have hc := ((T.visible_right_iff_vertices (T.x_mem_domain _) hxi_k).mp hvis_k)
          u hiu (T.x_strictMono (show u < ⟨k, hk⟩ by change u.1 < k; omega))
        rw [T.height_vertex] at hc
        exact (div_le_div_iff₀ (sub_pos.mpr (T.x_strictMono hiu)) (sub_pos.mpr hxi_k)).mpr hc
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hcr := (div_eq_div_iff (ne_of_gt (sub_pos.mpr (T.x_strictMono hiu)))
        (ne_of_gt (sub_pos.mpr hxi_k))).mp heq
      exact T.noThreeCollinear_cross_ne_zero hntc (ne_of_lt hiu)
        (ne_of_lt (show u < ⟨k, hk⟩ by change u.1 < k; omega)) (ne_of_lt hik) hcr
    have hcont : ContinuousAt (fun t ↦ (T.height t - T.y i) / (t - T.x i)) (T.x ⟨k, hk⟩) :=
      (T.height_continuous.continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (ne_of_gt (sub_pos.mpr hxi_k))
    have hopen : ∀ᶠ t in nhds (T.x ⟨k, hk⟩),
        (T.y u - T.y i) / (T.x u - T.x i) < (T.height t - T.y i) / (t - T.x i) := by
      apply hcont.eventually (Ioi_mem_nhds _)
      simpa [T.height_vertex] using hlt_u
    rw [Metric.eventually_nhds_iff] at hopen
    obtain ⟨δ, hδ, hball⟩ := hopen
    have hdxk : 0 < T.x ⟨k, hk⟩ - T.x ⟨k - 1, by omega⟩ :=
      sub_pos.mpr (T.x_strictMono (show (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hk⟩ by
        change k - 1 < k; omega))
    set t := T.x ⟨k, hk⟩ - min (δ / 2) ((T.x ⟨k, hk⟩ - T.x ⟨k - 1, by omega⟩) / 2)
    have ht_lt : t < T.x ⟨k, hk⟩ := by
      have : 0 < min (δ / 2) ((T.x ⟨k, hk⟩ - T.x ⟨k - 1, by omega⟩) / 2) :=
        lt_min (by positivity) (by positivity)
      dsimp only [t]; linarith
    have ht_gt : T.x ⟨k - 1, by omega⟩ < t := by
      dsimp only [t]; linarith [min_le_right (δ / 2) ((T.x ⟨k, hk⟩ - T.x ⟨k - 1, by omega⟩) / 2)]
    have hgt_t : (T.y u - T.y i) / (T.x u - T.x i) < (T.height t - T.y i) / (t - T.x i) := by
      apply hball
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
      dsimp only [t]; linarith [min_le_left (δ / 2) ((T.x ⟨k, hk⟩ - T.x ⟨k - 1, by omega⟩) / 2)]
    have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
      ⟨le_trans (T.xMin_le_x _) (le_of_lt ht_gt), le_trans (le_of_lt ht_lt) (T.x_le_xMax _)⟩
    have hxi_t : T.x i < t := lt_trans (T.x_strictMono hik1) ht_gt
    have hvis_t : T.Visible (T.x i) t := by
      rw [T.visible_right_iff_vertices ht_dom hxi_t]
      intro w hiw hwt
      have hwk1 : w.1 ≤ k - 1 := by
        have : w < ⟨k, hk⟩ := T.x_strictMono.lt_iff_lt.mp (lt_trans hwt ht_lt)
        change w.1 < k at this; omega
      have hle := le_trans (huMax w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiw, hwk1⟩))
        (le_of_lt hgt_t)
      exact (div_le_div_iff₀ (sub_pos.mpr (T.x_strictMono hiw)) (sub_pos.mpr hxi_t)).mp hle
    have hmem : t ∈ {t ∈ Set.Ioo (T.x ⟨k - 1, by omega⟩) (T.x ⟨k, hk⟩) | T.Visible (T.x i) t} :=
      ⟨⟨ht_gt, ht_lt⟩, hvis_t⟩
    rw [hemp] at hmem; exact hmem
  · exfalso
    apply hnot_prev
    have hcl : T.x ⟨k - 1, by omega⟩ ∈ closure (T.viewshed i) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hdxk : 0 < T.x ⟨k, hk⟩ - T.x ⟨k - 1, by omega⟩ :=
        sub_pos.mpr (T.x_strictMono (show (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hk⟩ by
          change k - 1 < k; omega))
      set t := T.x ⟨k - 1, by omega⟩ + min (ε / 2) ((T.x ⟨k, hk⟩ - T.x ⟨k - 1, by omega⟩) / 2)
      have ht_mem : t ∈ Set.Ioo (T.x ⟨k - 1, by omega⟩) (T.x ⟨k, hk⟩) := by
        have hpos : 0 < min (ε / 2) ((T.x ⟨k, hk⟩ - T.x ⟨k - 1, by omega⟩) / 2) :=
          lt_min (by positivity) (by positivity)
        have hmr := min_le_right (ε / 2) ((T.x ⟨k, hk⟩ - T.x ⟨k - 1, by omega⟩) / 2)
        exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      rw [← hfull] at ht_mem
      refine ⟨t, T.mem_viewshed_iff.mpr ht_mem.2, ?_⟩
      rw [Real.dist_eq, abs_of_neg (by linarith [ht_mem.1.1])]
      dsimp only [t]; linarith [min_le_left (ε / 2) ((T.x ⟨k, hk⟩ - T.x ⟨k - 1, by omega⟩) / 2)]
    rw [(T.isClosed_viewshed i).closure_eq] at hcl
    exact T.mem_viewshed_iff.mp hcl
  · refine ⟨a, hiP, hik, le_rfl, ha1, ha2, ?_, ?_⟩
    · intro t ht hvis_t
      have hmem : t ∈ Set.Ico a (T.x ⟨k, hk⟩) := by
        rw [← hico]; exact ⟨⟨ht.1, lt_trans ht.2 ha2⟩, hvis_t⟩
      linarith [hmem.1, ht.2]
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hvis_k
      · have hmem : t ∈ Set.Ico a (T.x ⟨k, hk⟩) := ⟨ht.1, hlt⟩
        rw [← hico] at hmem
        exact hmem.2

/-- Any viewpoint `i` that is invisible on `(x_{b-1}, q)` and visible on `[q, x_b]` for
`q ∈ (x_{b-1}, x_b)` must lie strictly to the left of `b` (`i.1 < b.1`). -/
theorem idx_lt_of_right_reappear_on_edge (T : Terrain n) {b : Fin n} (hb0 : 0 < b.1)
    {i : Fin n} {q : ℝ} (hq1 : T.x ⟨b.1 - 1, by omega⟩ < q) (hq2 : q < T.x b)
    (hinv : ∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q, ¬ T.Visible (T.x i) t)
    (hvis : ∀ t ∈ Set.Icc q (T.x b), T.Visible (T.x i) t) :
    i.1 < b.1 := by
  by_contra hge
  rcases eq_or_lt_of_le (show b.1 ≤ i.1 by omega) with hbe | hblt
  · have hbeq : i = b := Fin.ext hbe.symm
    have hmid : (T.x ⟨b.1 - 1, by omega⟩ + q) / 2 ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q :=
      ⟨by linarith, by linarith⟩
    apply hinv _ hmid
    have hxi_eq : T.x i = T.x b := congrArg T.x hbeq
    rw [hxi_eq, T.visible_comm]
    have hdom : (T.x ⟨b.1 - 1, by omega⟩ + q) / 2 ∈ T.domain := T.mem_domain_iff.mpr
      ⟨le_trans (T.xMin_le_x _) (le_of_lt hmid.1),
        le_trans (le_of_lt (lt_trans hmid.2 hq2)) (T.x_le_xMax _)⟩
    rw [T.visible_iff_vertices_between (lt_trans hmid.2 hq2)]
    refine ⟨hdom, T.x_mem_domain _, fun w hw1 hw2 ↦ ?_⟩
    have h1 : b.1 - 1 < w.1 := T.x_strictMono.lt_iff_lt.mp (lt_trans hmid.1 hw1)
    have h2 : w.1 < b.1 := T.x_strictMono.lt_iff_lt.mp hw2
    omega
  · have hm : (b.1 - 1) + 1 < n := by omega
    have hbm : (⟨(b.1 - 1) + 1, hm⟩ : Fin n) = b := by ext; simp; omega
    have hcase := T.visible_on_open_edge_left hm (show (b.1 - 1) + 1 < i.1 by omega)
    dsimp only at hcase; rw [hbm] at hcase
    have hmid_r : (q + T.x b) / 2 ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) (T.x b) :=
      ⟨by linarith, by linarith⟩
    have hmid_l : (T.x ⟨b.1 - 1, by omega⟩ + q) / 2 ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q :=
      ⟨by linarith, by linarith⟩
    have hvis_r : T.Visible (T.x i) ((q + T.x b) / 2) := hvis _ ⟨by linarith, by linarith⟩
    rcases hcase with hemp | hfull | ⟨c, _, hioc⟩
    · have : (q + T.x b) / 2 ∈ (∅ : Set ℝ) := hemp ▸ ⟨hmid_r, hvis_r⟩; exact this
    · have hmem : (T.x ⟨b.1 - 1, by omega⟩ + q) / 2 ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) (T.x b) :=
        ⟨hmid_l.1, lt_trans hmid_l.2 hq2⟩
      rw [← hfull] at hmem; exact hinv _ hmid_l hmem.2
    · have hmem : (q + T.x b) / 2 ∈ Set.Ioc (T.x ⟨b.1 - 1, by omega⟩) c := by
        rw [← hioc]; exact ⟨hmid_r, hvis_r⟩
      have hmem2 : (T.x ⟨b.1 - 1, by omega⟩ + q) / 2 ∈ Set.Ioc (T.x ⟨b.1 - 1, by omega⟩) c :=
        ⟨hmid_l.1, by linarith [hmem.2]⟩
      rw [← hioc] at hmem2; exact hinv _ hmid_l hmem2.2

end Terrain

end Papers.arxiv_2301_05049
