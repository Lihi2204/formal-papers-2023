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

public import Papers.arxiv_2308_08484.MappingEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Ancestor Paths, Imaginary Parents, and Subtree / Outer-Tree Projections

Formalizes ancestor-path weights, imaginary parents (`main.tex:551-555`), off-path subtrees,
subtree and outer-tree projections (`EdgeMergeTree.subtreeTree`, `EdgeMergeTree.outerTree`), and
canonical-path / deletion-cost projection lemmas used in the reencoding lower bounds
(`main.tex:603-615`).
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-! ### Ancestor paths and imaginary parents (`main.tex:551-555`) -/

/-- Edge set (identified by lower endpoints) of the path from strict ancestor `u` to `v`. -/
def RootedTree.ancPathEdges (T : RootedTree V) (u v : V) : Finset V :=
  T.verts.filter fun w ↦ T.IsStrictAncestor u w ∧ T.IsAncestor w v

/-- Membership in `ancPathEdges`. -/
theorem RootedTree.mem_ancPathEdges {T : RootedTree V} {u v w : V} :
    w ∈ T.ancPathEdges u v ↔ w ∈ T.verts ∧ T.IsStrictAncestor u w ∧ T.IsAncestor w v := by
  simp [RootedTree.ancPathEdges]

/-- Total persistence (edge-length sum) of the path from `u` to `v`. -/
def EdgeMergeTree.ancPathWeight (T : EdgeMergeTree V) (u v : V) : ℝ :=
  ∑ w ∈ T.ancPathEdges u v, T.weight w

/-- Equation lemma for `ancPathWeight`. -/
theorem EdgeMergeTree.ancPathWeight_eq_sum (T : EdgeMergeTree V) (u v : V) :
    T.ancPathWeight u v = ∑ w ∈ T.ancPathEdges u v, T.weight w := by rfl

/-- `ancPathWeight` is nonnegative. -/
theorem EdgeMergeTree.ancPathWeight_nonneg (T : EdgeMergeTree V) (u v : V) :
    0 ≤ T.ancPathWeight u v := by
  rw [ancPathWeight_eq_sum]
  refine Finset.sum_nonneg fun w hw ↦ ?_
  have hwm := RootedTree.mem_ancPathEdges.mp hw
  have hwr : w ≠ T.root := by
    rintro rfl
    have h1 := hwm.2.1.depth_lt
    rw [T.depth_root] at h1; omega
  exact le_of_lt (T.weight_pos w hwm.1 hwr)

/-- Strict ancestors of `v` that are not pruned in `K`. -/
def RootedTree.nonPrunedStrictAncestors (T : RootedTree V) (K : Finset V) (v : V) : Finset V :=
  T.verts.filter fun u ↦ T.IsStrictAncestor u v ∧ ¬ T.IsPruned K u

/-- The imaginary parent of `v` in `K` (`main.tex:552`): the deepest (least) strict ancestor of `v`
that is not pruned in `K` (defaults to `T.root` at the root). -/
noncomputable def RootedTree.imaginaryParent (T : RootedTree V) (K : Finset V) (v : V) : V :=
  if h : (T.nonPrunedStrictAncestors K v).Nonempty then
    (Finset.exists_max_image (T.nonPrunedStrictAncestors K v) T.depth h).choose
  else T.root

/-- Characterization of `imaginaryParent` for non-root `v ∈ T.verts` when `T.root ∈ K`. -/
theorem RootedTree.imaginaryParent_spec (T : RootedTree V) {K : Finset V} (hr : T.root ∈ K)
    {v : V} (hv : v ∈ T.verts) (hvr : v ≠ T.root) :
    T.imaginaryParent K v ∈ T.verts ∧
    T.IsStrictAncestor (T.imaginaryParent K v) v ∧
    ¬ T.IsPruned K (T.imaginaryParent K v) ∧
    ∀ w ∈ T.verts, T.IsStrictAncestor (T.imaginaryParent K v) w →
      T.IsStrictAncestor w v → T.IsPruned K w := by
  have hr_in : T.root ∈ T.nonPrunedStrictAncestors K v :=
    Finset.mem_filter.mpr ⟨T.root_mem, ⟨T.root_isAncestor hv, hvr.symm⟩, fun h ↦ h.2.1 hr⟩
  have hne : (T.nonPrunedStrictAncestors K v).Nonempty := ⟨T.root, hr_in⟩
  have hdef : T.imaginaryParent K v =
      (Finset.exists_max_image (T.nonPrunedStrictAncestors K v) T.depth hne).choose := by
    unfold RootedTree.imaginaryParent; simp [hne]
  have hspec := (Finset.exists_max_image (T.nonPrunedStrictAncestors K v) T.depth hne).choose_spec
  rw [← hdef] at hspec
  have hm := Finset.mem_filter.mp hspec.1
  refine ⟨hm.1, hm.2.1, hm.2.2, fun w hwV huw hwv ↦ ?_⟩
  by_contra hnot
  have hw_in : w ∈ T.nonPrunedStrictAncestors K v := Finset.mem_filter.mpr ⟨hwV, hwv, hnot⟩
  have hle := hspec.2 w hw_in
  have hlt := huw.depth_lt
  omega

/-- Uniqueness of the imaginary parent (`main.tex:555`). -/
theorem RootedTree.imaginaryParent_eq_iff (T : RootedTree V) {K : Finset V} (hr : T.root ∈ K)
    {u v : V} (hv : v ∈ T.verts) (hvr : v ≠ T.root) :
    u = T.imaginaryParent K v ↔
      u ∈ T.verts ∧ T.IsStrictAncestor u v ∧ ¬ T.IsPruned K u ∧
      ∀ w ∈ T.verts, T.IsStrictAncestor u w → T.IsStrictAncestor w v → T.IsPruned K w := by
  have hsp := T.imaginaryParent_spec hr hv hvr
  constructor
  · rintro rfl; exact hsp
  · rintro ⟨huV, huv, hu_npr, hmid⟩
    rcases T.isAncestor_total_of_isAncestor huv.1 hsp.2.1.1 with h | h
    · by_contra hne
      exact hsp.2.2.1 (hmid _ hsp.1 ⟨h, hne⟩ hsp.2.1)
    · by_contra hne
      exact hu_npr (hsp.2.2.2 u huV ⟨h, Ne.symm hne⟩ huv)

/-- The canonical path of `v ∈ K \ {root}` equals `ancPathEdges (imaginaryParent K v) v`. -/
theorem RootedTree.ancPathEdges_imaginaryParent (T : RootedTree V) {K : Finset V}
    (hr : T.root ∈ K) {v : V} (hv : v ∈ T.verts) (hvr : v ≠ T.root) :
    T.ancPathEdges (T.imaginaryParent K v) v = T.canonicalPathSet K v := by
  have hsp := T.imaginaryParent_spec hr hv hvr
  ext w
  rw [RootedTree.mem_ancPathEdges, RootedTree.mem_canonicalPathSet]
  constructor
  · rintro ⟨hwV, huw, hwv⟩
    have hwr : w ≠ T.root := by
      rintro rfl; have h1 := huw.depth_lt; rw [T.depth_root] at h1; omega
    refine ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
    have hux : T.IsStrictAncestor (T.imaginaryParent K v) x :=
      ⟨huw.1.trans hwx, fun h ↦ by
        have h1 := huw.depth_lt; have h2 := hwx.depth_le; rw [h] at h1; omega⟩
    exact hsp.2.2.2 x hxV hux hxv
  · rintro ⟨hwV, _, hwv, hcan⟩
    refine ⟨hwV, ?_, hwv⟩
    rcases T.isAncestor_total_of_isAncestor hsp.2.1.1 hwv with h | h
    · refine ⟨h, fun heq ↦ ?_⟩
      have hwv_s : T.IsStrictAncestor w v := ⟨hwv, fun h2 ↦ hsp.2.1.2 (heq.trans h2)⟩
      exact hsp.2.2.1 (heq ▸ hcan w hwV (T.isAncestor_refl hwV) hwv_s)
    · exfalso
      exact hsp.2.2.1 (hcan _ hsp.1 h hsp.2.1)

/-- `ancPathWeight` from `imaginaryParent K v` to `v` equals `inducedWeight K v`. -/
theorem EdgeMergeTree.ancPathWeight_imaginaryParent (T : EdgeMergeTree V) {K : Finset V}
    (hr : T.root ∈ K) {v : V} (hv : v ∈ T.verts) (hvr : v ≠ T.root) :
    T.ancPathWeight (T.imaginaryParent K v) v = T.inducedWeight K v := by
  rw [ancPathWeight_eq_sum, inducedWeight_eq_sum, T.ancPathEdges_imaginaryParent hr hv hvr]

/-! ### Off-path edges, subset weights, and subtree / outer-tree projections -/

/-- Off-path edges hanging off vertices strictly between `s` and `e` (`main.tex:605`): edges
strictly below some interior vertex `x` (`s < x < e`) outside the branch leading to `e`. -/
def RootedTree.offPathEdges (T : RootedTree V) (s e : V) : Finset V :=
  T.verts.filter fun w ↦
    ∃ x ∈ T.verts, T.IsStrictAncestor s x ∧ T.IsStrictAncestor x e ∧
      T.IsStrictAncestor x w ∧ ∀ c ∈ T.children x, T.IsAncestor c e → ¬ T.IsAncestor c w

/-- Membership in `offPathEdges`. -/
theorem RootedTree.mem_offPathEdges {T : RootedTree V} {s e w : V} :
    w ∈ T.offPathEdges s e ↔
      w ∈ T.verts ∧ ∃ x ∈ T.verts, T.IsStrictAncestor s x ∧ T.IsStrictAncestor x e ∧
        T.IsStrictAncestor x w ∧ ∀ c ∈ T.children x, T.IsAncestor c e → ¬ T.IsAncestor c w := by
  simp [RootedTree.offPathEdges]

/-- Total persistence of a subset of edges `E ⊆ T.verts \ {T.root}`. -/
def EdgeMergeTree.edgeSetWeight (T : EdgeMergeTree V) (E : Finset V) : ℝ :=
  ∑ w ∈ E, T.weight w

/-- Equation lemma for `edgeSetWeight`. -/
theorem EdgeMergeTree.edgeSetWeight_eq_sum (T : EdgeMergeTree V) (E : Finset V) :
    T.edgeSetWeight E = ∑ w ∈ E, T.weight w := by rfl

/-- Persistence difference of any two `EdgeMergeTree`s is bounded above by `mapDist`. -/
theorem abs_totalPersistence_sub_le_mapDist (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) :
    |T₁.totalPersistence - T₂.totalPersistence| ≤ mapDist T₁ T₂ := by
  obtain ⟨M, hM⟩ := exists_min_deformationMapping T₁ T₂
  rw [← hM]
  have h1 := T₁.restrict_totalPersistence_add_delCost M.K₁ M.hK₁
  have h2 := T₂.restrict_totalPersistence_add_delCost M.K₂ M.hK₂
  have hrel_bound : |(T₁.restrict M.K₁ M.hK₁).totalPersistence -
      (T₂.restrict M.K₂ M.hK₂).totalPersistence| ≤ M.relabelCost := by
    rw [EdgeMergeTree.totalPersistence_eq_sum, EdgeMergeTree.totalPersistence_eq_sum,
      restrict_verts, restrict_root, restrict_verts, restrict_root]
    simp only [restrict_weight]
    rw [M.sum_inducedWeight_right, ← Finset.sum_sub_distrib, M.relabelCost_eq_sum]
    exact Finset.abs_sum_le_sum_abs _ _
  have hdel1_nn := T₁.delCost_nonneg M.K₁
  have hdel2_nn := T₂.delCost_nonneg M.K₂
  rw [DeformationMapping.cost_eq, abs_le]
  rw [abs_le] at hrel_bound
  constructor <;> linarith

private def subtreeRootedTree (T : EdgeMergeTree V) (e : V) (he : e ∈ T.verts)
    (her : e ≠ T.root) : RootedTree (Option V) where
  verts := insert none ((T.descendants e).image some)
  root := none
  root_mem := Finset.mem_insert_self _ _
  parent x := match x with
    | none => none
    | some v => if v = e then none else some (T.parent v)
  parent_root := rfl
  parent_mem x hx := by
    cases x with
    | none => exact Finset.mem_insert_self _ _
    | some v =>
      rcases Finset.mem_insert.mp hx with h | h
      · cases h
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp h
        injection hwe with hw_eq
        rw [hw_eq] at hw
        by_cases hve : v = e
        · simp [hve]
        · simp only [hve, ↓reduceIte]
          apply Finset.mem_insert_of_mem
          refine Finset.mem_image_of_mem some ?_
          rw [RootedTree.mem_descendants] at hw ⊢
          exact (T.isStrictAncestor_iff_parent.mp ⟨hw, Ne.symm hve⟩).2.2
  reaches_root x hx := by
    cases x with
    | none => exact ⟨0, rfl⟩
    | some v =>
      rcases Finset.mem_insert.mp hx with h | h
      · cases h
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp h
        injection hwe with hw_eq
        rw [hw_eq] at hw
        have hev : T.IsAncestor e v := RootedTree.mem_descendants.mp hw
        suffices ∀ n : ℕ, ∀ u : V, T.IsAncestor e u → T.depth u - T.depth e ≤ n →
            ∃ k : ℕ, (fun x : Option V ↦ match x with
              | none => none
              | some v => if v = e then none else some (T.parent v))^[k] (some u) = none by
          exact this (T.depth v - T.depth e) v hev le_rfl
        intro n
        induction n with
        | zero =>
          intro u heu _
          have hdep := heu.depth_le
          have hue : u = e := by
            by_contra hne
            have hlt := (show T.IsStrictAncestor e u from ⟨heu, Ne.symm hne⟩).depth_lt
            omega
          subst hue
          exact ⟨1, by simp⟩
        | succ n ih =>
          intro u heu _
          by_cases hue : u = e
          · subst hue; exact ⟨1, by simp⟩
          · have hsu : T.IsStrictAncestor e u := ⟨heu, Ne.symm hue⟩
            have hpu_anc : T.IsAncestor e (T.parent u) :=
              (T.isStrictAncestor_iff_parent.mp hsu).2.2
            have hur : u ≠ T.root := by
              rintro rfl; have hlt := hsu.depth_lt; rw [T.depth_root] at hlt; omega
            have huV : u ∈ T.verts := (RootedTree.isAncestor_iff.mp heu).2.1
            have hdu := T.depth_eq_succ_parent huV hur
            have hde := heu.depth_le
            obtain ⟨k, hk⟩ := ih (T.parent u) hpu_anc (by omega)
            exact ⟨k + 1, by rw [Function.iterate_succ_apply]; simpa [hue] using hk⟩

/-- Subtree rooted at `e ≠ T.root`, equipped with a unit dummy root edge `(some e, none)` so
that `deg(root) = 1` (`main.tex:607`). -/
def EdgeMergeTree.subtreeTree (T : EdgeMergeTree V) (e : V) (he : e ∈ T.verts)
    (her : e ≠ T.root) : EdgeMergeTree (Option V) where
  toRootedTree := subtreeRootedTree T e he her
  root_deg := by
    right
    rw [RootedTree.deg_eq_card_children]
    have hch : (subtreeRootedTree T e he her).children none = {some e} := by
      ext y
      rw [RootedTree.mem_children, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hyr, hyp⟩
        cases y with
        | none => exact absurd rfl hyr
        | some v =>
          by_cases hve : v = e
          · exact congrArg some hve
          · simp [subtreeRootedTree, hve] at hyp
      · intro hy_eq
        rw [hy_eq]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (RootedTree.mem_descendants.mpr (T.isAncestor_refl he))),
          by change some e ≠ none; simp, by simp [subtreeRootedTree]⟩
    change ((subtreeRootedTree T e he her).children none).card = 1
    rw [hch, Finset.card_singleton]
  inner_deg x hx hxr := by
    cases x with
    | none => exact absurd rfl hxr
    | some v =>
      rcases Finset.mem_insert.mp hx with h | h
      · cases h
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp h
        injection hwe with hw_eq
        rw [hw_eq] at hw
        have hev : T.IsAncestor e v := RootedTree.mem_descendants.mp hw
        have hvV : v ∈ T.verts := (RootedTree.isAncestor_iff.mp hev).2.1
        have hvr : v ≠ T.root := by
          intro hr; subst hr
          exact her (T.root_isAncestor he |>.antisymm hev).symm
        have hch : (subtreeRootedTree T e he her).children (some v) =
            (T.children v).image some := by
          ext y
          rw [RootedTree.mem_children, Finset.mem_image]
          constructor
          · rintro ⟨hyV, hyr, hyp⟩
            cases y with
            | none => exact absurd rfl hyr
            | some u =>
              rcases Finset.mem_insert.mp hyV with h1 | h1
              · cases h1
              · obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h1
                injection hze with hz_eq
                rw [hz_eq] at hz
                by_cases hue : u = e
                · simp [subtreeRootedTree, hue] at hyp
                · simp only [subtreeRootedTree, hue, ↓reduceIte] at hyp
                  have hpu : T.parent u = v := Option.some.inj hyp
                  have heu : T.IsAncestor e u := RootedTree.mem_descendants.mp hz
                  have huV : u ∈ T.verts := (RootedTree.isAncestor_iff.mp heu).2.1
                  have hur : u ≠ T.root := by
                    intro hr; subst hr
                    exact her (T.root_isAncestor he |>.antisymm heu).symm
                  exact ⟨u, RootedTree.mem_children.mpr ⟨huV, hur, hpu⟩, rfl⟩
          · rintro ⟨u, hu, rfl⟩
            have hum := RootedTree.mem_children.mp hu
            have heu : T.IsAncestor e u :=
              hev.trans (hum.2.2 ▸ T.parent_isAncestor hum.1)
            have hue : u ≠ e := by
              rintro rfl
              have h1 := T.depth_eq_succ_parent hum.1 hum.2.1
              have h2 := hev.depth_le
              rw [hum.2.2] at h1; omega
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
              (RootedTree.mem_descendants.mpr heu)), by change some u ≠ none; simp, ?_⟩
            simp [subtreeRootedTree, hue, hum.2.2]
        change (subtreeRootedTree T e he her).deg (some v) ≠ 1
        rw [RootedTree.deg_eq_card_children, hch,
          Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj h),
          ← RootedTree.deg_eq_card_children]
        exact T.inner_deg v hvV hvr
  weight x := match x with
    | none => 0
    | some v => if v = e then 1 else T.weight v
  weight_pos x hx hxr := by
    cases x with
    | none => exact absurd rfl hxr
    | some v =>
      by_cases hve : v = e
      · simp [hve]
      · simp only [hve, ↓reduceIte]
        rcases Finset.mem_insert.mp hx with h | h
        · cases h
        · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp h
          injection hwe with hw_eq
          rw [hw_eq] at hw
          have hev : T.IsAncestor e v := RootedTree.mem_descendants.mp hw
          have hvV : v ∈ T.verts := (RootedTree.isAncestor_iff.mp hev).2.1
          have hvr : v ≠ T.root := by
            intro hr; subst hr
            exact her (T.root_isAncestor he |>.antisymm hev).symm
          exact T.weight_pos v hvV hvr

/-- Root of `T.subtreeTree e` is `none`. -/
theorem EdgeMergeTree.subtreeTree_root (T : EdgeMergeTree V) {e : V}
    (he : e ∈ T.verts) (her : e ≠ T.root) :
    (T.subtreeTree e he her).root = none := by rfl

/-- Total persistence of `T.subtreeTree e` equals
`1 + edgeSetWeight ((T.descendants e).erase e)`. -/
theorem EdgeMergeTree.totalPersistence_subtreeTree (T : EdgeMergeTree V) {e : V}
    (he : e ∈ T.verts) (her : e ≠ T.root) :
    (T.subtreeTree e he her).totalPersistence =
      1 + T.edgeSetWeight ((T.descendants e).erase e) := by
  rw [EdgeMergeTree.totalPersistence_eq_sum]
  unfold EdgeMergeTree.edgeSetWeight
  have hvis : (T.subtreeTree e he her).verts.erase (T.subtreeTree e he her).root =
      insert (some e) (((T.descendants e).erase e).image some) := by
    ext x
    cases x with
    | none => simp [EdgeMergeTree.subtreeTree, subtreeRootedTree]
    | some v =>
      simp only [EdgeMergeTree.subtreeTree, subtreeRootedTree, Finset.mem_erase, ne_eq,
        reduceCtorEq, not_false_eq_true, Finset.mem_insert, false_or, Finset.mem_image,
        Option.some.injEq, true_and, exists_eq_right]
      constructor
      · intro hv
        by_cases hve : v = e
        · exact Or.inl hve
        · exact Or.inr ⟨hve, hv⟩
      · rintro (rfl | ⟨_, hv⟩)
        · exact RootedTree.mem_descendants.mpr (T.isAncestor_refl he)
        · exact hv
  rw [hvis, Finset.sum_insert (by simp)]
  have hwe : (T.subtreeTree e he her).weight (some e) = 1 := by
    simp [EdgeMergeTree.subtreeTree]
  rw [hwe, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  congr 1
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hve : v ≠ e := (Finset.mem_erase.mp hv).1
  simp [EdgeMergeTree.subtreeTree, hve]

private def outerRootedTree (T : EdgeMergeTree V) (s : V) (hs : s ∈ T.verts) : RootedTree V where
  verts := T.verts \ ((T.descendants s).erase s)
  root := T.root
  root_mem := Finset.mem_sdiff.mpr ⟨T.root_mem, fun h ↦ by
    have hm := Finset.mem_erase.mp h
    have hanc := RootedTree.mem_descendants.mp hm.2
    exact hm.1 (T.root_isAncestor hs |>.antisymm hanc)⟩
  parent := T.parent
  parent_root := T.parent_root
  parent_mem v hv := by
    have hvm := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨T.parent_mem v hvm.1, fun hp ↦ ?_⟩
    have hpm := Finset.mem_erase.mp hp
    have hsp := RootedTree.mem_descendants.mp hpm.2
    have hvr : v ≠ T.root := by
      rintro rfl; rw [T.parent_root] at hsp hpm
      exact hpm.1 (T.root_isAncestor hs |>.antisymm hsp)
    have hsv : T.IsAncestor s v := hsp.trans (T.parent_isAncestor hvm.1)
    have hsv_ne : v ≠ s := by
      rintro rfl
      have h1 := T.depth_eq_succ_parent hvm.1 hvr
      have h2 := hsp.depth_le
      omega
    exact hvm.2 (Finset.mem_erase.mpr ⟨hsv_ne, RootedTree.mem_descendants.mpr hsv⟩)
  reaches_root v hv := T.reaches_root v (Finset.mem_sdiff.mp hv).1

/-- Outer tree `T \ (desc(s) \ {s})` obtained by removing all strict descendants of `s`
(`main.tex:612`). -/
def EdgeMergeTree.outerTree (T : EdgeMergeTree V) (s : V) (hs : s ∈ T.verts) :
    EdgeMergeTree V where
  toRootedTree := outerRootedTree T s hs
  root_deg := by
    by_cases hsr : s = T.root
    · left
      subst hsr
      have heq : T.verts \ ((T.descendants T.root).erase T.root) = {T.root} := by
        ext x
        rw [Finset.mem_sdiff, Finset.mem_erase, RootedTree.mem_descendants, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hnot⟩
          by_contra hxr
          exact hnot ⟨hxr, T.root_isAncestor hx⟩
        · intro hx_eq
          rw [hx_eq]
          exact ⟨T.root_mem, fun h ↦ h.1 rfl⟩
      change (T.verts \ ((T.descendants T.root).erase T.root)).card = 1
      rw [heq, Finset.card_singleton]
    · right
      have hTcard : T.verts.card ≠ 1 := by
        intro h1
        rw [Finset.card_eq_one] at h1
        obtain ⟨r, hr⟩ := h1
        have hrm : T.root ∈ T.verts := T.root_mem
        rw [hr, Finset.mem_singleton] at hrm
        have hsm := hs
        rw [hr, Finset.mem_singleton] at hsm
        exact hsr (hsm.trans hrm.symm)
      have hTdeg := T.root_deg.resolve_left hTcard
      rw [RootedTree.deg_eq_card_children] at hTdeg ⊢
      have hch_eq : (outerRootedTree T s hs).children T.root = T.children T.root := by
        ext c
        rw [RootedTree.mem_children, RootedTree.mem_children]
        simp only [outerRootedTree, Finset.mem_sdiff]
        constructor
        · rintro ⟨hc, hcr, hpc⟩; exact ⟨hc.1, hcr, hpc⟩
        · rintro ⟨hcV, hcr, hpc⟩
          refine ⟨⟨hcV, fun h ↦ ?_⟩, hcr, hpc⟩
          have hm := Finset.mem_erase.mp h
          have hsc := RootedTree.mem_descendants.mp hm.2
          have h1 := T.depth_eq_succ_parent hcV hcr
          rw [hpc, T.depth_root] at h1
          have h2 := hsc.depth_le
          have h4 := T.depth_eq_succ_parent hs hsr
          have h5 : 1 ≤ T.depth s := by omega
          have hcs : c = s := by
            by_contra hne
            have hlt := (show T.IsStrictAncestor s c from ⟨hsc, Ne.symm hne⟩).depth_lt
            omega
          exact hm.1 hcs
      change ((outerRootedTree T s hs).children T.root).card = 1
      rw [hch_eq]; exact hTdeg
  inner_deg v hv hvr := by
    have hvm := Finset.mem_sdiff.mp hv
    change (outerRootedTree T s hs).deg v ≠ 1
    rw [RootedTree.deg_eq_card_children]
    by_cases hvs : v = s
    · have hch : (outerRootedTree T s hs).children v = ∅ := by
        ext c
        rw [RootedTree.mem_children]
        simp only [outerRootedTree, Finset.mem_sdiff, Finset.mem_erase, RootedTree.mem_descendants,
          Finset.notMem_empty, iff_false, not_and]
        intro hc hcr hpc
        have hvc : T.IsStrictAncestor v c :=
          T.isStrictAncestor_iff_parent.mpr ⟨hc.1, hcr, by rw [hpc]; exact T.isAncestor_refl hvm.1⟩
        rw [hvs] at hvc
        exact hc.2 hvc.2.symm hvc.1
      rw [hch, Finset.card_empty]; omega
    · have hnsv : ¬ T.IsAncestor s v := by
        intro h
        exact hvm.2 (Finset.mem_erase.mpr ⟨hvs, RootedTree.mem_descendants.mpr h⟩)
      have hch : (outerRootedTree T s hs).children v = T.children v := by
        ext c
        rw [RootedTree.mem_children, RootedTree.mem_children]
        simp only [outerRootedTree, Finset.mem_sdiff]
        constructor
        · rintro ⟨hc, hcr, hpc⟩; exact ⟨hc.1, hcr, hpc⟩
        · rintro ⟨hcV, hcr, hpc⟩
          refine ⟨⟨hcV, fun h ↦ ?_⟩, hcr, hpc⟩
          have hm := Finset.mem_erase.mp h
          have hsc := RootedTree.mem_descendants.mp hm.2
          have hvc : T.IsAncestor v c := hpc ▸ T.parent_isAncestor hcV
          rcases T.isAncestor_total_of_isAncestor hsc hvc with hsv | hvs_anc
          · exact hnsv hsv
          · have hsc_s : T.IsStrictAncestor s c := ⟨hsc, Ne.symm hm.1⟩
            have hsp := (T.isStrictAncestor_iff_parent.mp hsc_s).2.2
            rw [hpc] at hsp
            exact hvs (hvs_anc.antisymm hsp)
      rw [hch, ← RootedTree.deg_eq_card_children]
      exact T.inner_deg v hvm.1 hvr
  weight := T.weight
  weight_pos v hv hvr := T.weight_pos v (Finset.mem_sdiff.mp hv).1 hvr

/-- Root of `T.outerTree s` is `T.root`. -/
theorem EdgeMergeTree.outerTree_root (T : EdgeMergeTree V) {s : V} (hs : s ∈ T.verts) :
    (T.outerTree s hs).root = T.root := by rfl

/-- Total persistence of `T.outerTree s` equals
`edgeSetWeight ((T.verts.erase T.root) \ ((T.descendants s).erase s))`. -/
theorem EdgeMergeTree.totalPersistence_outerTree (T : EdgeMergeTree V) {s : V}
    (hs : s ∈ T.verts) :
    (T.outerTree s hs).totalPersistence =
      T.edgeSetWeight ((T.verts.erase T.root) \ ((T.descendants s).erase s)) := by
  rw [EdgeMergeTree.totalPersistence_eq_sum]
  unfold EdgeMergeTree.edgeSetWeight
  have hvis : (T.outerTree s hs).verts.erase (T.outerTree s hs).root =
      (T.verts.erase T.root) \ ((T.descendants s).erase s) := by
    ext x
    simp only [EdgeMergeTree.outerTree, outerRootedTree, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxr, hxV, hns⟩; exact ⟨⟨hxr, hxV⟩, hns⟩
    · rintro ⟨⟨hxr, hxV⟩, hns⟩; exact ⟨hxr, hxV, hns⟩
  rw [hvis]
  rfl

/-! ### Ancestor & projection lemmas for `subtreeTree` and `outerTree` -/

/-- Ancestor equivalence for `some u`, `some v` in `T.subtreeTree e`. -/
theorem EdgeMergeTree.subtreeTree_isAncestor_some_iff (T : EdgeMergeTree V) {e : V}
    (he : e ∈ T.verts) (her : e ≠ T.root) {u v : V}
    (hu : u ∈ T.descendants e) (hv : v ∈ T.descendants e) :
    (T.subtreeTree e he her).IsAncestor (some u) (some v) ↔ T.IsAncestor u v := by
  have huV : u ∈ T.verts := (RootedTree.isAncestor_iff.mp (RootedTree.mem_descendants.mp hu)).2.1
  have hvV : v ∈ T.verts := (RootedTree.isAncestor_iff.mp (RootedTree.mem_descendants.mp hv)).2.1
  have huS : some u ∈ (subtreeRootedTree T e he her).verts :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hu)
  have hvS : some v ∈ (subtreeRootedTree T e he her).verts :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hv)
  change (subtreeRootedTree T e he her).IsAncestor (some u) (some v) ↔ T.IsAncestor u v
  constructor
  · intro h
    obtain ⟨_, _, k, hk⟩ := RootedTree.isAncestor_iff.mp h
    suffices ∀ m : ℕ, ∀ w : V, w ∈ T.descendants e →
        (subtreeRootedTree T e he her).parent^[m] (some w) = some u → T.IsAncestor u w from
      this k v hv hk
    intro m
    induction m with
    | zero =>
      intro w _ hmw
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hmw
      rw [hmw]; exact T.isAncestor_refl huV
    | succ n ih =>
      intro w hw hmw
      rw [Function.iterate_succ_apply] at hmw
      by_cases hwe : w = e
      · have hp : (subtreeRootedTree T e he her).parent (some w) = none := by
          simp [subtreeRootedTree, hwe]
        rw [hp] at hmw
        have hnone : ∀ j : ℕ, (subtreeRootedTree T e he her).parent^[j] none = none := by
          intro j; induction j with
          | zero => rfl
          | succ j ihj =>
            rw [Function.iterate_succ_apply', ihj]
            exact (subtreeRootedTree T e he her).parent_root
        rw [hnone] at hmw
        cases hmw
      · have hp : (subtreeRootedTree T e he her).parent (some w) = some (T.parent w) := by
          simp [subtreeRootedTree, hwe]
        rw [hp] at hmw
        have hwV : w ∈ T.verts := (RootedTree.isAncestor_iff.mp
          (RootedTree.mem_descendants.mp hw)).2.1
        have hpw : T.parent w ∈ T.descendants e := by
          rw [RootedTree.mem_descendants] at hw ⊢
          exact (T.isStrictAncestor_iff_parent.mp ⟨hw, Ne.symm hwe⟩).2.2
        exact (ih (T.parent w) hpw hmw).trans (T.parent_isAncestor hwV)
  · intro huv
    have heu : T.IsAncestor e u := RootedTree.mem_descendants.mp hu
    suffices ∀ n : ℕ, ∀ w : V, T.IsAncestor e w → T.IsAncestor u w → T.depth w - T.depth u ≤ n →
        (subtreeRootedTree T e he her).IsAncestor (some u) (some w) from
      this (T.depth v - T.depth u) v (RootedTree.mem_descendants.mp hv) huv le_rfl
    intro n
    induction n with
    | zero =>
      intro w hew huw _
      have hdep := huw.depth_le
      have hwe : w = u := by
        by_contra hne
        have hlt := (show T.IsStrictAncestor u w from ⟨huw, Ne.symm hne⟩).depth_lt
        omega
      rw [hwe]
      exact (subtreeRootedTree T e he her).isAncestor_refl huS
    | succ m ih =>
      intro w hew huw _
      by_cases hwu : w = u
      · rw [hwu]; exact (subtreeRootedTree T e he her).isAncestor_refl huS
      · have hsuw : T.IsStrictAncestor u w := ⟨huw, Ne.symm hwu⟩
        have hwe : w ≠ e := by
          rintro rfl
          have h1 := heu.depth_le
          have h2 := hsuw.depth_lt
          omega
        have hwV : w ∈ T.verts := (RootedTree.isAncestor_iff.mp hew).2.1
        have hwr : w ≠ T.root := by
          rintro rfl; have h1 := hsuw.depth_lt; rw [T.depth_root] at h1; omega
        have hduw := T.depth_eq_succ_parent hwV hwr
        have hdeu := huw.depth_le
        have hupw : T.IsAncestor u (T.parent w) := (T.isStrictAncestor_iff_parent.mp hsuw).2.2
        have hepw : T.IsAncestor e (T.parent w) := heu.trans hupw
        have hih := ih (T.parent w) hepw hupw (by omega)
        have hpwS : some (T.parent w) ∈ (subtreeRootedTree T e he her).verts :=
          Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem some (RootedTree.mem_descendants.mpr hepw))
        have hwS : some w ∈ (subtreeRootedTree T e he her).verts :=
          Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem some (RootedTree.mem_descendants.mpr hew))
        have hp_eq : (subtreeRootedTree T e he her).parent (some w) = some (T.parent w) := by
          simp [subtreeRootedTree, hwe]
        exact hih.trans (hp_eq ▸ (subtreeRootedTree T e he her).parent_isAncestor hwS)

/-- Ancestor equivalence in `T.outerTree s`. -/
theorem EdgeMergeTree.outerTree_isAncestor_iff (T : EdgeMergeTree V) {s : V} (hs : s ∈ T.verts)
    {u v : V} (hu : u ∈ (T.outerTree s hs).verts) (hv : v ∈ (T.outerTree s hs).verts) :
    (T.outerTree s hs).IsAncestor u v ↔ T.IsAncestor u v := by
  rw [RootedTree.isAncestor_iff, RootedTree.isAncestor_iff]
  have huV : u ∈ T.verts := (Finset.mem_sdiff.mp hu).1
  have hvV : v ∈ T.verts := (Finset.mem_sdiff.mp hv).1
  change (u ∈ _ ∧ v ∈ _ ∧ ∃ k, T.parent^[k] v = u) ↔ _
  simp [hu, hv, huV, hvV]

/-- Subtree canonical-path and deletion-cost projection. -/
theorem EdgeMergeTree.subtree_proj_props (T : EdgeMergeTree V) {K : Finset V} (_ : T.root ∈ K)
    {e : V} (heK : e ∈ K) (heV : e ∈ T.verts) (her : e ≠ T.root) :
    let Ts := T.subtreeTree e heV her
    let K_below := (K.erase T.root).filter fun v ↦ T.IsStrictAncestor e v
    let K_sub : Finset (Option V) := insert none (insert (some e) (K_below.image some))
    ∃ (_ : K_sub ⊆ Ts.verts) (_ : Ts.root ∈ K_sub),
      (Ts.canonicalPathSet K_sub (some e) = {some e} ∧ Ts.inducedWeight K_sub (some e) = 1) ∧
      (∀ v ∈ K_below, Ts.canonicalPathSet K_sub (some v) = (T.canonicalPathSet K v).image some ∧
        Ts.inducedWeight K_sub (some v) = T.inducedWeight K v) ∧
      Ts.delCost K_sub = T.edgeSetWeight (((T.descendants e).erase e) \ T.coveredEdges K) := by
  intro Ts K_below K_sub
  have hsub : K_sub ⊆ Ts.verts := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Ts.root_mem
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (RootedTree.mem_descendants.mpr (T.isAncestor_refl heV)))
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx2
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (RootedTree.mem_descendants.mpr (Finset.mem_filter.mp hv).2.1))
  have hroot : Ts.root ∈ K_sub := Finset.mem_insert_self _ _
  have hse_in : some e ∈ K_sub := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hseV : some e ∈ Ts.verts := hsub hse_in
  have hse_par : Ts.parent (some e) = none := by
    change (subtreeRootedTree T e heV her).parent (some e) = none
    simp [subtreeRootedTree]
  have hcan_e : Ts.canonicalPathSet K_sub (some e) = {some e} := by
    ext y
    rw [RootedTree.mem_canonicalPathSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hyV, hyr, hyse, hpr⟩
      by_contra hne
      have hst : Ts.IsStrictAncestor y (some e) := ⟨hyse, hne⟩
      have hyp := (Ts.isStrictAncestor_iff_parent.mp hst).2.2
      rw [hse_par] at hyp
      exact hyr (Ts.root_isAncestor hyV |>.antisymm hyp).symm
    · rintro rfl
      refine ⟨hseV, by change some e ≠ none; simp, Ts.isAncestor_refl hseV, fun x _ hex hxe ↦ ?_⟩
      exact absurd (hex.antisymm hxe.1) (Ne.symm hxe.2)
  have hind_e : Ts.inducedWeight K_sub (some e) = 1 := by
    rw [EdgeMergeTree.inducedWeight_eq_sum, hcan_e, Finset.sum_singleton]
    change (if e = e then (1 : ℝ) else T.weight e) = 1
    simp
  have hact_eq : ∀ x ∈ T.verts, T.IsStrictAncestor e x →
      Ts.activeChildren K_sub (some x) = (T.activeChildren K x).image some := by
    intro x hxV hex
    ext y
    rw [RootedTree.mem_activeChildren, Finset.mem_image]
    constructor
    · rintro ⟨hy_ch, z, hz⟩
      rw [Finset.mem_inter, RootedTree.mem_descendants] at hz
      cases y with
      | none => exact absurd rfl (RootedTree.mem_children.mp hy_ch).2.1
      | some c =>
        have hy_ch' : some c ∈ (subtreeRootedTree T e heV her).children (some x) := hy_ch
        have hc_desc : c ∈ T.descendants e := by
          have hcV := (RootedTree.mem_children.mp hy_ch').1
          rcases Finset.mem_insert.mp hcV with h | h
          · cases h
          · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp h
            injection hwe with hw_eq; rwa [hw_eq] at hw
        have hce : c ≠ e := by
          intro hce_eq
          have hc_par := (RootedTree.mem_children.mp hy_ch').2.2
          rw [hce_eq] at hc_par
          change (subtreeRootedTree T e heV her).parent (some e) = some x at hc_par
          simp [subtreeRootedTree] at hc_par
        have hc_par : T.parent c = x := by
          have hp := (RootedTree.mem_children.mp hy_ch').2.2
          change (subtreeRootedTree T e heV her).parent (some c) = some x at hp
          simpa [subtreeRootedTree, hce] using hp
        have hcV : c ∈ T.verts := (RootedTree.isAncestor_iff.mp
          (RootedTree.mem_descendants.mp hc_desc)).2.1
        have hcr : c ≠ T.root := fun hcr_eq ↦ by
          have hc_anc := RootedTree.mem_descendants.mp hc_desc
          rw [hcr_eq] at hc_anc
          exact her (T.root_isAncestor heV |>.antisymm hc_anc).symm
        have hc_ch : c ∈ T.children x := RootedTree.mem_children.mpr ⟨hcV, hcr, hc_par⟩
        rcases hz with ⟨hz_anc, hzK⟩
        cases z with
        | none =>
          have hcr_sub : some c = Ts.root :=
            (Ts.root_isAncestor (RootedTree.mem_children.mp hy_ch).1 |>.antisymm hz_anc).symm
          exact absurd hcr_sub (RootedTree.mem_children.mp hy_ch).2.1
        | some u =>
          have hu_in : u ∈ K_below ∪ {e} := by
            rcases Finset.mem_insert.mp hzK with h | h
            · cases h
            · rcases Finset.mem_insert.mp h with hu_e | hu_b
              · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Option.some.inj hu_e))
              · obtain ⟨b, hb, hbu⟩ := Finset.mem_image.mp hu_b
                exact Finset.mem_union_left _ (Option.some.inj hbu ▸ hb)
          have hu_anc : T.IsAncestor c u := by
            have hu_desc : u ∈ T.descendants e := by
              rcases Finset.mem_union.mp hu_in with hb | he'
              · exact RootedTree.mem_descendants.mpr (Finset.mem_filter.mp hb).2.1
              · rw [Finset.mem_singleton.mp he']
                exact RootedTree.mem_descendants.mpr (T.isAncestor_refl heV)
            exact (T.subtreeTree_isAncestor_some_iff heV her hc_desc hu_desc).mp hz_anc
          have hu_ne_e : u ≠ e := by
            intro hue; rw [hue] at hu_anc
            exact hce ((RootedTree.mem_descendants.mp hc_desc).antisymm hu_anc).symm
          have huK : u ∈ K := by
            rcases Finset.mem_union.mp hu_in with hb | he'
            · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2
            · exact absurd (Finset.mem_singleton.mp he') hu_ne_e
          exact ⟨c, RootedTree.mem_activeChildren.mpr ⟨hc_ch, u,
            Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hu_anc, huK⟩⟩, rfl⟩
    · rintro ⟨c, hc_act, rfl⟩
      obtain ⟨hc_ch, u, hu⟩ := RootedTree.mem_activeChildren.mp hc_act
      rw [Finset.mem_inter, RootedTree.mem_descendants] at hu
      have hcm := RootedTree.mem_children.mp hc_ch
      have hxc : T.IsStrictAncestor x c := T.isStrictAncestor_iff_parent.mpr
        ⟨hcm.1, hcm.2.1, by rw [hcm.2.2]; exact T.isAncestor_refl hxV⟩
      have hec : T.IsStrictAncestor e c := ⟨hex.1.trans hxc.1, fun h ↦ by
        have h1 := hex.depth_lt; have h2 := hxc.depth_lt; rw [h] at h1; omega⟩
      have heu : T.IsStrictAncestor e u := ⟨hec.1.trans hu.1, fun h ↦ by
        have h1 := hec.depth_lt; have h2 := hu.1.depth_le; rw [h] at h1; omega⟩
      have hur : u ≠ T.root := by
        rintro rfl; have h1 := heu.depth_lt; rw [T.depth_root] at h1; omega
      have hu_below : u ∈ K_below :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hur, hu.2⟩, heu⟩
      have hc_sub_ch : some c ∈ Ts.children (some x) := by
        refine RootedTree.mem_children.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
            (RootedTree.mem_descendants.mpr hec.1)), by change some c ≠ none; simp, ?_⟩
        change (subtreeRootedTree T e heV her).parent (some c) = some x
        simp [subtreeRootedTree, hec.2.symm, hcm.2.2]
      refine ⟨hc_sub_ch, some u, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr ((T.subtreeTree_isAncestor_some_iff heV her
          (RootedTree.mem_descendants.mpr hec.1) (RootedTree.mem_descendants.mpr heu.1)).mpr
          hu.1), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem some hu_below))⟩⟩
  have hpr_eq : ∀ x ∈ T.verts, T.IsStrictAncestor e x →
      (Ts.IsPruned K_sub (some x) ↔ T.IsPruned K x) := by
    intro x hxV hex
    have hxr : x ≠ T.root := by
      rintro rfl; have h1 := hex.depth_lt; rw [T.depth_root] at h1; omega
    have hK_iff : some x ∈ K_sub ↔ x ∈ K := by
      simp only [K_sub, K_below, Finset.mem_insert, reduceCtorEq, false_or, Option.some.injEq,
        Finset.mem_image, Finset.mem_filter, Finset.mem_erase, exists_eq_right]
      constructor
      · intro hx_in
        rcases hx_in with hxe | ⟨⟨_, hxK⟩, _⟩
        · exact absurd hxe hex.2.symm
        · exact hxK
      · intro hxK
        exact Or.inr ⟨⟨hxr, hxK⟩, hex⟩
    have hx_sub : some x ∈ Ts.verts := Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem some (RootedTree.mem_descendants.mpr hex.1))
    rw [RootedTree.isPruned_iff, RootedTree.isPruned_iff]
    simp only [hx_sub, hxV, true_and, hK_iff, RootedTree.activeBranchCount_eq_card,
      hact_eq x hxV hex, Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj h)]
  have hcan_v : ∀ v ∈ K_below,
      Ts.canonicalPathSet K_sub (some v) = (T.canonicalPathSet K v).image some ∧
        Ts.inducedWeight K_sub (some v) = T.inducedWeight K v := by
    intro v hv
    have hvm := Finset.mem_filter.mp hv
    have hcan : Ts.canonicalPathSet K_sub (some v) = (T.canonicalPathSet K v).image some := by
      ext y
      rw [RootedTree.mem_canonicalPathSet, Finset.mem_image]
      constructor
      · rintro ⟨hyV, hyr, hyv, hpr⟩
        cases y with
        | none => exact absurd rfl hyr
        | some w =>
          have hw_desc : w ∈ T.descendants e := by
            rcases Finset.mem_insert.mp hyV with h | h
            · cases h
            · obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h
              injection hze with hz_eq; rwa [hz_eq] at hz
          have hwV : w ∈ T.verts := (RootedTree.isAncestor_iff.mp
            (RootedTree.mem_descendants.mp hw_desc)).2.1
          have hwv : T.IsAncestor w v :=
            (T.subtreeTree_isAncestor_some_iff heV her hw_desc
              (RootedTree.mem_descendants.mpr hvm.2.1)).mp hyv
          have hwe : w ≠ e := by
            intro hwe_eq
            have hwe_anc : Ts.IsAncestor (some w) (some e) := by
              rw [hwe_eq]; exact Ts.isAncestor_refl hseV
            have hex := hpr (some e) hseV hwe_anc
              ⟨(T.subtreeTree_isAncestor_some_iff heV her
                (RootedTree.mem_descendants.mpr (T.isAncestor_refl heV))
                (RootedTree.mem_descendants.mpr hvm.2.1)).mpr hvm.2.1,
                fun h ↦ hvm.2.2 (Option.some.inj h)⟩
            exact hex.2.1 hse_in
          have hew : T.IsStrictAncestor e w := ⟨RootedTree.mem_descendants.mp hw_desc, Ne.symm hwe⟩
          have hwr : w ≠ T.root := by
            rintro rfl; have h1 := hew.depth_lt; rw [T.depth_root] at h1; omega
          refine ⟨w, RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩,
            rfl⟩
          have hex : T.IsStrictAncestor e x := ⟨hew.1.trans hwx, fun h ↦ by
            have h1 := hew.depth_lt; have h2 := hwx.depth_le; rw [h] at h1; omega⟩
          have hxS : some x ∈ Ts.verts := Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem some (RootedTree.mem_descendants.mpr hex.1))
          have hwxS : Ts.IsAncestor (some w) (some x) :=
            (T.subtreeTree_isAncestor_some_iff heV her hw_desc
              (RootedTree.mem_descendants.mpr hex.1)).mpr hwx
          have hxvS : Ts.IsStrictAncestor (some x) (some v) :=
            ⟨(T.subtreeTree_isAncestor_some_iff heV her
              (RootedTree.mem_descendants.mpr hex.1)
              (RootedTree.mem_descendants.mpr hvm.2.1)).mpr hxv.1,
              fun h ↦ hxv.2 (Option.some.inj h)⟩
          exact (hpr_eq x hxV hex).mp (hpr (some x) hxS hwxS hxvS)
      · rintro ⟨w, hw, rfl⟩
        have hwm := RootedTree.mem_canonicalPathSet.mp hw
        have hew : T.IsStrictAncestor e w := by
          rcases T.isAncestor_total_of_isAncestor hwm.2.2.1 hvm.2.1 with h | h
          · exfalso; exact (hwm.2.2.2 e heV h hvm.2).2.1 heK
          · refine ⟨h, fun heq ↦ ?_⟩
            exact (hwm.2.2.2 w hwm.1 (T.isAncestor_refl hwm.1) (heq ▸ hvm.2)).2.1 (heq ▸ heK)
        have hwS : some w ∈ Ts.verts := Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (RootedTree.mem_descendants.mpr hew.1))
        refine ⟨hwS, by change some w ≠ none; simp,
          (T.subtreeTree_isAncestor_some_iff heV her
            (RootedTree.mem_descendants.mpr hew.1)
            (RootedTree.mem_descendants.mpr hvm.2.1)).mpr hwm.2.2.1,
          fun x hxS hwx hxv ↦ ?_⟩
        cases x with
        | none =>
          have hwr_eq : some w = Ts.root :=
            (Ts.root_isAncestor hwS |>.antisymm hwx).symm
          cases hwr_eq
        | some u =>
          have hu_desc : u ∈ T.descendants e := by
            rcases Finset.mem_insert.mp hxS with h | h
            · cases h
            · obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h
              injection hze with hz_eq; rwa [hz_eq] at hz
          have huV : u ∈ T.verts := (RootedTree.isAncestor_iff.mp
            (RootedTree.mem_descendants.mp hu_desc)).2.1
          have hwu : T.IsAncestor w u :=
            (T.subtreeTree_isAncestor_some_iff heV her
              (RootedTree.mem_descendants.mpr hew.1) hu_desc).mp hwx
          have huv : T.IsStrictAncestor u v :=
            ⟨(T.subtreeTree_isAncestor_some_iff heV her hu_desc
              (RootedTree.mem_descendants.mpr hvm.2.1)).mp hxv.1,
              fun h ↦ hxv.2 (congrArg some h)⟩
          have heu : T.IsStrictAncestor e u := ⟨hew.1.trans hwu, fun h ↦ by
            have h1 := hew.depth_lt; have h2 := hwu.depth_le; rw [h] at h1; omega⟩
          exact (hpr_eq u huV heu).mpr (hwm.2.2.2 u huV hwu huv)
    refine ⟨hcan, ?_⟩
    rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum, hcan,
      Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwm := RootedTree.mem_canonicalPathSet.mp hw
    have hwe : w ≠ e := fun hwe_eq ↦ by
      rw [hwe_eq] at hwm
      exact (hwm.2.2.2 e heV (T.isAncestor_refl heV) hvm.2).2.1 heK
    change (if w = e then 1 else T.weight w) = T.weight w
    simp [hwe]
  have hdel : Ts.delCost K_sub =
      T.edgeSetWeight (((T.descendants e).erase e) \ T.coveredEdges K) := by
    rw [Ts.delCost_eq_sum_uncovered K_sub]
    unfold EdgeMergeTree.edgeSetWeight
    have huncov_eq : (Ts.verts.erase Ts.root \ Ts.coveredEdges K_sub) =
        (((T.descendants e).erase e) \ T.coveredEdges K).image some := by
      ext y
      rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨⟨hyr, hyV⟩, hunc⟩
        cases y with
        | none => exact absurd rfl hyr
        | some w =>
          have hw_desc : w ∈ T.descendants e := by
            rcases Finset.mem_insert.mp hyV with h | h
            · cases h
            · obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h
              injection hze with hz_eq; rwa [hz_eq] at hz
          have hwe : w ≠ e := fun hwe_eq ↦ by
            rw [hwe_eq] at hunc
            exact hunc (RootedTree.mem_coveredEdges.mpr ⟨some e,
              Finset.mem_erase.mpr ⟨by change some e ≠ none; simp, hse_in⟩,
              hcan_e ▸ Finset.mem_singleton_self _⟩)
          refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwe, hw_desc⟩, fun hcov ↦ ?_⟩,
            rfl⟩
          obtain ⟨v, hv, hwv⟩ := RootedTree.mem_coveredEdges.mp hcov
          have hwm := RootedTree.mem_canonicalPathSet.mp hwv
          have hw_anc : T.IsStrictAncestor e w :=
            ⟨RootedTree.mem_descendants.mp hw_desc, Ne.symm hwe⟩
          have hev : T.IsStrictAncestor e v := ⟨hw_anc.1.trans hwm.2.2.1, fun h ↦ by
            have h1 := hw_anc.depth_lt; have h2 := hwm.2.2.1.depth_le; rw [h] at h1; omega⟩
          have hv_bel : v ∈ K_below := Finset.mem_filter.mpr ⟨hv, hev⟩
          have hv_sub_er : some v ∈ K_sub.erase Ts.root :=
            Finset.mem_erase.mpr ⟨by change some v ≠ none; simp,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem some hv_bel))⟩
          have hwvS : some w ∈ Ts.canonicalPathSet K_sub (some v) := by
            rw [(hcan_v v hv_bel).1]
            exact Finset.mem_image_of_mem some hwv
          exact hunc (RootedTree.mem_coveredEdges.mpr ⟨some v, hv_sub_er, hwvS⟩)
      · rintro ⟨w, hw, rfl⟩
        have hwm := Finset.mem_sdiff.mp hw
        have hwe := (Finset.mem_erase.mp hwm.1).1
        have hw_desc := (Finset.mem_erase.mp hwm.1).2
        refine ⟨⟨by change some w ≠ none; simp,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hw_desc)⟩, fun hcov ↦ ?_⟩
        obtain ⟨y, hy, hwy⟩ := RootedTree.mem_coveredEdges.mp hcov
        have hym := Finset.mem_erase.mp hy
        rcases Finset.mem_insert.mp hym.2 with rfl | hy1
        · exact hym.1 rfl
        · rcases Finset.mem_insert.mp hy1 with hye | hy2
          · rw [hye, hcan_e, Finset.mem_singleton, Option.some.injEq] at hwy
            exact hwe hwy
          · obtain ⟨v, hv_bel, rfl⟩ := Finset.mem_image.mp hy2
            rw [(hcan_v v hv_bel).1, Finset.mem_image] at hwy
            obtain ⟨w', hw', hw'_eq⟩ := hwy
            rw [Option.some.inj hw'_eq] at hw'
            exact hwm.2 (RootedTree.mem_coveredEdges.mpr ⟨v, (Finset.mem_filter.mp hv_bel).1, hw'⟩)
    rw [huncov_eq, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwe : w ≠ e := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
    change (if w = e then 1 else T.weight w) = T.weight w
    simp [hwe]
  exact ⟨hsub, hroot, ⟨hcan_e, hind_e⟩, hcan_v, hdel⟩

/-- Outer-tree canonical-path and deletion-cost projection. -/
theorem EdgeMergeTree.outer_proj_props (T : EdgeMergeTree V) {K : Finset V} (hK_sub : K ⊆ T.verts)
    (hr : T.root ∈ K) {s : V} (hsK : s ∈ K) (hsV : s ∈ T.verts) :
    let To := T.outerTree s hsV
    let K_out := (K.erase T.root).filter fun v ↦ ¬ T.IsStrictAncestor s v
    let K_out_full := K.filter fun v ↦ ¬ T.IsStrictAncestor s v
    ∃ (_ : K_out_full ⊆ To.verts) (_ : To.root ∈ K_out_full),
      K_out_full.erase To.root = K_out ∧
      (∀ v ∈ K_out, To.canonicalPathSet K_out_full v = T.canonicalPathSet K v ∧
        To.inducedWeight K_out_full v = T.inducedWeight K v) ∧
      To.delCost K_out_full =
        T.edgeSetWeight (((T.verts.erase T.root) \ ((T.descendants s).erase s)) \
          T.coveredEdges K) := by
  intro To K_out K_out_full
  have hsub : K_out_full ⊆ To.verts := fun v hv ↦ by
    have hvm := Finset.mem_filter.mp hv
    refine Finset.mem_sdiff.mpr ⟨hK_sub hvm.1, fun h ↦ ?_⟩
    have hm := Finset.mem_erase.mp h
    exact hvm.2 ⟨RootedTree.mem_descendants.mp hm.2, hm.1.symm⟩
  have hroot : To.root ∈ K_out_full := by
    change T.root ∈ K_out_full
    refine Finset.mem_filter.mpr ⟨hr, fun h ↦ ?_⟩
    have h1 := h.depth_lt; rw [T.depth_root] at h1; omega
  have her : K_out_full.erase To.root = K_out := by
    ext v
    change v ∈ K_out_full.erase T.root ↔ v ∈ K_out
    simp only [K_out_full, K_out, Finset.mem_erase, Finset.mem_filter]
    tauto
  have hact_eq : ∀ x ∈ To.verts, ¬ T.IsAncestor s x →
      To.activeChildren K_out_full x = T.activeChildren K x := by
    intro x hxV hnsx
    ext ch
    rw [RootedTree.mem_activeChildren, RootedTree.mem_activeChildren]
    constructor
    · rintro ⟨hch_m, z, hz⟩
      rw [Finset.mem_inter, RootedTree.mem_descendants] at hz
      have hch_cm := RootedTree.mem_children.mp hch_m
      have hch_T : ch ∈ T.children x :=
        RootedTree.mem_children.mpr ⟨(Finset.mem_sdiff.mp hch_cm.1).1, hch_cm.2.1, hch_cm.2.2⟩
      have hzK : z ∈ K := (Finset.mem_filter.mp hz.2).1
      have hcz : T.IsAncestor ch z :=
        (T.outerTree_isAncestor_iff hsV hch_cm.1 (hsub hz.2)).mp hz.1
      exact ⟨hch_T, z, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hcz, hzK⟩⟩
    · rintro ⟨hch_T, z, hz⟩
      rw [Finset.mem_inter, RootedTree.mem_descendants] at hz
      have hch_cm := RootedTree.mem_children.mp hch_T
      have hsch_n : ¬ T.IsStrictAncestor s ch := by
        intro hsc
        have hs_p : T.IsAncestor s (T.parent ch) := (T.isStrictAncestor_iff_parent.mp hsc).2.2
        rw [hch_cm.2.2] at hs_p
        exact hnsx hs_p
      have hch_V : ch ∈ To.verts := Finset.mem_sdiff.mpr ⟨hch_cm.1, fun h ↦ by
        have hm := Finset.mem_erase.mp h
        exact hsch_n ⟨RootedTree.mem_descendants.mp hm.2, hm.1.symm⟩⟩
      have hch_O : ch ∈ To.children x :=
        RootedTree.mem_children.mpr ⟨hch_V, hch_cm.2.1, hch_cm.2.2⟩
      by_cases hsz : T.IsStrictAncestor s z
      · have hch_s : T.IsAncestor ch s := by
          rcases T.isAncestor_total_of_isAncestor hsz.1 hz.1 with h | h
          · by_cases heq : s = ch
            · rw [heq]; exact T.isAncestor_refl hch_cm.1
            · exact absurd ⟨h, heq⟩ hsch_n
          · exact h
        have hs_out : s ∈ K_out_full := Finset.mem_filter.mpr ⟨hsK, fun h ↦ h.2 rfl⟩
        exact ⟨hch_O, s, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr
          ((T.outerTree_isAncestor_iff hsV hch_V (hsub hs_out)).mpr hch_s), hs_out⟩⟩
      · have hz_out : z ∈ K_out_full := Finset.mem_filter.mpr ⟨hz.2, hsz⟩
        exact ⟨hch_O, z, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr
          ((T.outerTree_isAncestor_iff hsV hch_V (hsub hz_out)).mpr hz.1), hz_out⟩⟩
  have hpr_eq : ∀ x ∈ To.verts, ¬ T.IsAncestor s x →
      (To.IsPruned K_out_full x ↔ T.IsPruned K x) := by
    intro x hxV hnsx
    have hxT : x ∈ T.verts := (Finset.mem_sdiff.mp hxV).1
    have hnsx_st : ¬ T.IsStrictAncestor s x := fun h ↦ hnsx h.1
    have hK_iff : x ∈ K_out_full ↔ x ∈ K := by
      simp [K_out_full, hnsx_st]
    rw [RootedTree.isPruned_iff, RootedTree.isPruned_iff]
    simp only [hxV, hxT, true_and, hK_iff, RootedTree.activeBranchCount_eq_card, hact_eq x hxV hnsx]
  have hcan_v : ∀ v ∈ K_out, To.canonicalPathSet K_out_full v = T.canonicalPathSet K v ∧
      To.inducedWeight K_out_full v = T.inducedWeight K v := by
    intro v hv
    have hvm := Finset.mem_filter.mp hv
    have hvK : v ∈ K := (Finset.mem_erase.mp hvm.1).2
    have hvk_full : v ∈ K_out_full := Finset.mem_filter.mpr ⟨hvK, hvm.2⟩
    have hvO : v ∈ To.verts := hsub hvk_full
    have hcan : To.canonicalPathSet K_out_full v = T.canonicalPathSet K v := by
      ext w
      rw [RootedTree.mem_canonicalPathSet, RootedTree.mem_canonicalPathSet]
      constructor
      · rintro ⟨hwO, hwr, hwvO, hpr⟩
        have hwT : w ∈ T.verts := (Finset.mem_sdiff.mp hwO).1
        have hwvT : T.IsAncestor w v := (T.outerTree_isAncestor_iff hsV hwO hvO).mp hwvO
        refine ⟨hwT, hwr, hwvT, fun x hxT hwx hxv ↦ ?_⟩
        have hnsx_st : ¬ T.IsStrictAncestor s x := fun hsx ↦
          hvm.2 ⟨hsx.1.trans hxv.1, fun h ↦ by
            have h1 := hsx.depth_lt; have h2 := hxv.depth_lt; rw [h] at h1; omega⟩
        have hxO : x ∈ To.verts := Finset.mem_sdiff.mpr ⟨hxT, fun h ↦ by
          have hm := Finset.mem_erase.mp h
          exact hnsx_st ⟨RootedTree.mem_descendants.mp hm.2, hm.1.symm⟩⟩
        have hnsx : ¬ T.IsAncestor s x := by
          intro hsx
          rcases eq_or_ne s x with rfl | hne
          · have h1 := hpr s hxO ((T.outerTree_isAncestor_iff hsV hwO hxO).mpr hwx)
              ⟨(T.outerTree_isAncestor_iff hsV hxO hvO).mpr hxv.1, hxv.2⟩
            have hs_full : s ∈ K_out_full := Finset.mem_filter.mpr ⟨hsK, fun h ↦ h.2 rfl⟩
            exact h1.2.1 hs_full
          · exact hnsx_st ⟨hsx, hne⟩
        exact (hpr_eq x hxO hnsx).mp (hpr x hxO
          ((T.outerTree_isAncestor_iff hsV hwO hxO).mpr hwx)
          ⟨(T.outerTree_isAncestor_iff hsV hxO hvO).mpr hxv.1, hxv.2⟩)
      · rintro ⟨hwT, hwr, hwvT, hpr⟩
        have hnsw_st : ¬ T.IsStrictAncestor s w := fun hsw ↦
          hvm.2 ⟨hsw.1.trans hwvT, fun h ↦ by
            have h1 := hsw.depth_lt; have h2 := hwvT.depth_le; rw [h] at h1; omega⟩
        have hwO : w ∈ To.verts := Finset.mem_sdiff.mpr ⟨hwT, fun h ↦ by
          have hm := Finset.mem_erase.mp h
          exact hnsw_st ⟨RootedTree.mem_descendants.mp hm.2, hm.1.symm⟩⟩
        refine ⟨hwO, hwr, (T.outerTree_isAncestor_iff hsV hwO hvO).mpr hwvT,
          fun x hxO hwxO hxvO ↦ ?_⟩
        have hxT : x ∈ T.verts := (Finset.mem_sdiff.mp hxO).1
        have hwxT : T.IsAncestor w x := (T.outerTree_isAncestor_iff hsV hwO hxO).mp hwxO
        have hxvT : T.IsStrictAncestor x v :=
          ⟨(T.outerTree_isAncestor_iff hsV hxO hvO).mp hxvO.1, hxvO.2⟩
        have hprx := hpr x hxT hwxT hxvT
        have hnsx : ¬ T.IsAncestor s x := fun hsx ↦ by
          rcases eq_or_ne s x with rfl | hne
          · exact hprx.2.1 hsK
          · exact hvm.2 ⟨hsx.trans hxvT.1, fun h ↦ by
              have h1 := (show T.IsStrictAncestor s x from ⟨hsx, hne⟩).depth_lt
              have h2 := hxvT.depth_lt; rw [h] at h1; omega⟩
        exact (hpr_eq x hxO hnsx).mpr hprx
    refine ⟨hcan, ?_⟩
    rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum, hcan]
    rfl
  have hdel : To.delCost K_out_full =
      T.edgeSetWeight (((T.verts.erase T.root) \ ((T.descendants s).erase s)) \
        T.coveredEdges K) := by
    rw [To.delCost_eq_sum_uncovered K_out_full]
    unfold EdgeMergeTree.edgeSetWeight
    have heq : (To.verts.erase To.root \ To.coveredEdges K_out_full) =
        ((T.verts.erase T.root) \ ((T.descendants s).erase s)) \ T.coveredEdges K := by
      ext w
      rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_erase]
      have hroot_eq : To.root = T.root := rfl
      have hverts_eq : To.verts = T.verts \ ((T.descendants s).erase s) := rfl
      constructor
      · rintro ⟨⟨hwr, hwO⟩, hunc⟩
        rw [hverts_eq, Finset.mem_sdiff] at hwO
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwr, hwO.1⟩, hwO.2⟩, fun hcov ↦ hunc ?_⟩
        obtain ⟨v, hv, hwv⟩ := RootedTree.mem_coveredEdges.mp hcov
        have hwm := RootedTree.mem_canonicalPathSet.mp hwv
        have hv_out : v ∈ K_out := by
          refine Finset.mem_filter.mpr ⟨hv, fun hsv ↦ ?_⟩
          rcases T.isAncestor_total_of_isAncestor hsv.1 hwm.2.2.1 with hsw | hws
          · by_cases hsw_eq : s = w
            · subst hsw_eq
              exact (hwm.2.2.2 s hsV (T.isAncestor_refl hsV) hsv).2.1 hsK
            · exact hwO.2 (Finset.mem_erase.mpr
                ⟨Ne.symm hsw_eq, RootedTree.mem_descendants.mpr hsw⟩)
          · exact (hwm.2.2.2 s hsV hws hsv).2.1 hsK
        exact RootedTree.mem_coveredEdges.mpr
          ⟨v, her ▸ hv_out, (hcan_v v hv_out).1.symm ▸ hwv⟩
      · rintro ⟨hwE, hunc⟩
        have hwm := Finset.mem_sdiff.mp hwE
        have hwer := Finset.mem_erase.mp hwm.1
        refine ⟨⟨hwer.1, hverts_eq ▸ Finset.mem_sdiff.mpr ⟨hwer.2, hwm.2⟩⟩, fun hcov ↦ hunc ?_⟩
        obtain ⟨v, hv, hwv⟩ := RootedTree.mem_coveredEdges.mp hcov
        have hv_out : v ∈ K_out := her ▸ hv
        exact RootedTree.mem_coveredEdges.mpr
          ⟨v, (Finset.mem_filter.mp hv_out).1, (hcan_v v hv_out).1 ▸ hwv⟩
    rw [heq]
    rfl
  exact ⟨hsub, hroot, her, hcan_v, hdel⟩

/-- Ancestor equivalence along a `DeformationMapping` isomorphism. -/
theorem DeformationMapping.map_isAncestor_iff {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {u v : V} (hu : u ∈ M.K₁) (hv : v ∈ M.K₁) :
    T₂.IsAncestor (M.iso.toFun u) (M.iso.toFun v) ↔ T₁.IsAncestor u v := by
  have h1 := M.iso.map_isAncestor_iff (by rw [restrict_verts]; exact hu)
    (by rw [restrict_verts]; exact hv)
  have hl : ∀ a b, a ∈ M.K₂ → b ∈ M.K₂ →
      ((T₂.restrict M.K₂ M.hK₂).toRootedTree.IsAncestor a b ↔ T₂.IsAncestor a b) :=
    fun a b ha hb ↦ by
      rw [T₂.restrict_toRootedTree]
      exact T₂.restrictRooted_isAncestor_iff M.hK₂.subset M.hK₂.root_mem ha hb
  have hr' : (T₁.restrict M.K₁ M.hK₁).toRootedTree.IsAncestor u v ↔ T₁.IsAncestor u v := by
    rw [T₁.restrict_toRootedTree]
    exact T₁.restrictRooted_isAncestor_iff M.hK₁.subset M.hK₁.root_mem hu hv
  have hfu : M.iso.toFun u ∈ M.K₂ := by
    simpa [restrict_verts] using M.iso.map_mem u (by rw [restrict_verts]; exact hu)
  have hfv : M.iso.toFun v ∈ M.K₂ := by
    simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv)
  exact (hl _ _ hfu hfv).symm.trans (h1.trans hr')

/-- Membership transfer to `M.K₂`. -/
theorem DeformationMapping.map_mem_right {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {v : V} (hv : v ∈ M.K₁) :
    M.iso.toFun v ∈ M.K₂ := by
  simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv)

/-- Non-root transfer to `T₂.root`. -/
theorem DeformationMapping.map_ne_root_right {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {v : V} (hv : v ∈ M.K₁) (hvr : v ≠ T₁.root) :
    M.iso.toFun v ≠ T₂.root := by
  intro hr
  have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
  rw [← hmr] at hr
  exact hvr (M.iso.injOn (by rw [restrict_verts]; exact hv)
    (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)

end Papers.arxiv_2308_08484
