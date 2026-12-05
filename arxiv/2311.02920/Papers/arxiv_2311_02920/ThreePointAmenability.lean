module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Cúth, Tomáš Raunig, "Canonical
   embedding of Lipschitz-free $p$-spaces", arXiv:2311.02920, https://arxiv.org/abs/2311.02920,
   DOI: https://doi.org/10.1007/s43037-024-00339-9. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02920.AddTooManyPoints

import Papers.arxiv_2311_02920.TreeApplications

/-!
# Isometric `p`-Amenability for Three-Point Spaces (Subsection 3.1)

Formalization of Subsection 3.1 (`lem:technical`, `prop:optimalAddPoint`, `thm:isomAmen`) of
Marek Cúth and Tomáš Raunig, "Canonical embedding of Lipschitz-free $p$-spaces",
`arXiv:2311.02920v1` (`pNorm_arxiv.tex`), over standard Lean
axioms. In `thm:isomAmen`, `[Nontrivial N]` excludes the singleton `N = {o}` (`absAmenSpace = 0`).
-/

public section

universe u

namespace Papers.arxiv_2311_02920

open PaperLib
open Filter Finset Function Set NormedSpace

/-! ### 1. Technical Three-Point Bound (`lem:technical`) -/

section TechnicalLemma

/-- Auxiliary three-point bound `C` from `lem:technical`. -/
noncomputable def threePointAuxBound (p dxo dyo dxy ax ay : ℝ) : ℝ :=
  |ax + ay| ^ p * ((dxo ^ p + dyo ^ p - dxy ^ p) / 2) +
    |ax| ^ p * ((dxy ^ p + dxo ^ p - dyo ^ p) / 2) +
    |ay| ^ p * ((dxy ^ p + dyo ^ p - dxo ^ p) / 2)

theorem threePointAuxBound_def (p dxo dyo dxy ax ay : ℝ) :
    threePointAuxBound p dxo dyo dxy ax ay = |ax + ay| ^ p * ((dxo ^ p + dyo ^ p - dxy ^ p) / 2) +
      |ax| ^ p * ((dxy ^ p + dxo ^ p - dyo ^ p) / 2) +
      |ay| ^ p * ((dxy ^ p + dyo ^ p - dxo ^ p) / 2) := by rfl

/-- Symmetric rearrangement of `threePointAuxBound` grouping by distance `p`-th powers. -/
theorem threePointAuxBound_eq_symm (p dxo dyo dxy ax ay : ℝ) :
    threePointAuxBound p dxo dyo dxy ax ay = dxo ^ p * ((|ax + ay| ^ p + |ax| ^ p - |ay| ^ p) / 2) +
      dyo ^ p * ((|ax + ay| ^ p + |ay| ^ p - |ax| ^ p) / 2) +
      dxy ^ p * ((|ax| ^ p + |ay| ^ p - |ax + ay| ^ p) / 2) := by
  rw [threePointAuxBound_def]; ring

theorem threePointAuxBound_sub_star (p dxo dyo dxy ax ay : ℝ) :
    threePointAuxBound p dxo dyo dxy ax ay - (|ax| ^ p * dxo ^ p + |ay| ^ p * dyo ^ p) =
      (dxo ^ p + dyo ^ p - dxy ^ p) * ((|ax + ay| ^ p - |ax| ^ p - |ay| ^ p) / 2) := by
  rw [threePointAuxBound_def]; ring

theorem threePointAuxBound_sub_branch_left (p dxo dyo dxy ax ay : ℝ) :
    threePointAuxBound p dxo dyo dxy ax ay - (|ax + ay| ^ p * dxo ^ p + |ay| ^ p * dxy ^ p) =
      (dxo ^ p + dxy ^ p - dyo ^ p) * ((|ax| ^ p - |ay| ^ p - |ax + ay| ^ p) / 2) := by
  rw [threePointAuxBound_def]; ring

theorem threePointAuxBound_sub_branch_right (p dxo dyo dxy ax ay : ℝ) :
    threePointAuxBound p dxo dyo dxy ax ay - (|ax + ay| ^ p * dyo ^ p + |ax| ^ p * dxy ^ p) =
      (dyo ^ p + dxy ^ p - dxo ^ p) * ((|ay| ^ p - |ax + ay| ^ p - |ax| ^ p) / 2) := by
  rw [threePointAuxBound_def]; ring

private lemma rpow_inv_rpow {p x : ℝ} (hp0 : p ≠ 0) (hx : 0 ≤ x) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp0, Real.rpow_one]

private lemma finite_of_four_eq {M : Type u} (o x y z : M)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) : Finite M :=
  Finite.of_surjective ![o, x, y, z] fun w ↦ by
    rcases hM w with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private lemma deltaSum_eq_add_of_support_pair {p : ℝ} {M : Type u} [Finite M]
    (d : M → M → ℝ) {o x y : M} (hx : x ≠ o) (hy : y ≠ o) (hxy : x ≠ y)
    {a : M → ℝ} (ha : ∀ w : M, w ≠ o → w ≠ x → w ≠ y → a w = 0) :
    deltaSum p d o a = a x • (LipschitzFreeP.delta x : LipschitzFreeP p d o) +
      a y • (LipschitzFreeP.delta y : LipschitzFreeP p d o) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M; let _ : DecidableEq M := Classical.decEq M
  rw [deltaSum_eq_sum_erase, ← Finset.sum_subset (s₁ := {x, y}) (fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw
      exacts [Finset.mem_erase.mpr ⟨hx, mem_univ _⟩,
        Finset.mem_erase.mpr ⟨Finset.mem_singleton.mp hw ▸ hy, mem_univ _⟩])
    (fun w hw hwn ↦ by
      simp only [Finset.mem_erase, ne_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
        at hw hwn
      simp [ha w hw.1 hwn.1 hwn.2]), Finset.sum_pair hxy]

private lemma norm_deltaSum_equiv_pair {p : ℝ} {N M' : Type u} [Finite N]
    {d : N → N → ℝ} {dM' : M' → M' → ℝ} (hd : Metric.IsPMetric p d)
    (hdM' : Metric.IsPMetric p dM') (e : N ≃ M') (he : ∀ u v, dM' (e u) (e v) = d u v)
    (o x y : N) (hx : x ≠ o) (hy : y ≠ o) (hxy : x ≠ y) (o₂ : M') (heo : e o = o₂) (a b : ℝ)
    {f : M' → ℝ} (hfx : f (e x) = a) (hfy : f (e y) = b)
    (hf0 : ∀ w : M', w ≠ o₂ → w ≠ e x → w ≠ e y → f w = 0) :
    ‖deltaSum p dM' o₂ f‖ = ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p d o) +
      b • (LipschitzFreeP.delta y : LipschitzFreeP p d o)‖ := by
  have hiso := norm_deltaSum_eq_of_isometry hd hdM' e he o (a := fun u ↦ f (e u)) (Set.toFinite _)
  have hc : deltaSum p dM' (e o) (fun w ↦ f (e (e.symm w))) = deltaSum p dM' (e o) f :=
    deltaSum_congr_of_ne fun w _ ↦ congrArg f (e.apply_symm_apply w)
  rw [hc, heo] at hiso
  rw [hiso, deltaSum_eq_add_of_support_pair d hx hy hxy fun w hwo hwx hwy ↦
    hf0 (e w) (fun h ↦ hwo (e.injective (h.trans heo.symm)))
      (fun h ↦ hwx (e.injective h)) (fun h ↦ hwy (e.injective h)), hfx, hfy]

private lemma treePred_of_parentMap {V : Type u} {o : V} {p : V → V}
    (hp0 : p o = o) (hp : ∀ v : V, ∃ k, p^[k] v = o) (v : V) :
    treePred (SimpleGraph.isTree_graphOfParentMap hp0 hp) o v = p v := by
  let hT := SimpleGraph.isTree_graphOfParentMap hp0 hp
  rcases eq_or_ne v o with rfl | hv
  · rw [treePred_root, hp0]
  · have hr : hT.rootParent o v = p v := congrFun
      (congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap o).right_inv ⟨p, hp0, hp⟩)) v
    refine (treePred_eq_iff hT hv).mpr ((hT.isChild_iff_adj_and_dist_eq).mpr
      ⟨by simpa [hr] using (hT.adj_rootParent_of_ne hv).symm, by
        have hd := hT.dist_rootParent_add_one hv
        rw [hr, SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v) (v := o)] at hd
        exact hd.symm⟩)

private lemma threePointParentMap_iter_aux {M : Type u} {o x y z : M} (p : M → M)
    (hpx : p x = z) (hpy : p y = z) (hpz : p z = o)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) (w : M) : ∃ k, p^[k] w = o := by
  rcases hM w with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨2, by simp [hpx, hpz]⟩, ⟨2, by simp [hpy, hpz]⟩, ⟨1, by simp [hpz]⟩]

/-- The unique rooted Steiner tree on `{o, x, y, z}` with edges `(o, z)`, `(z, x)`, `(z, y)`. -/
noncomputable def threePointSteinerTree {M : Type u} (o x y z : M)
    (hx : x ≠ o) (hy : y ≠ o) (hxz : x ≠ z) (hyz : y ≠ z)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) : RootedTree M o := by
  classical
  exact ⟨SimpleGraph.graphOfParentMap (fun w ↦ if w = x ∨ w = y then z else o),
    SimpleGraph.isTree_graphOfParentMap (by simp [hx.symm, hy.symm])
      (threePointParentMap_iter_aux _ (by simp) (by simp) (by simp [hxz.symm, hyz.symm]) hM)⟩

theorem threePointSteinerTree_def {M : Type u} (o x y z : M)
    (hx : x ≠ o) (hy : y ≠ o) (hxz : x ≠ z) (hyz : y ≠ z)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) :
    (threePointSteinerTree o x y z hx hy hxz hyz hM).1 = SimpleGraph.graphOfParentMap
      (fun w ↦ by classical exact if w = x ∨ w = y then z else o) := by
  classical
  dsimp only [threePointSteinerTree]

theorem threePointSteinerTree_treePred {M : Type u} (o x y z : M)
    (hx : x ≠ o) (hy : y ≠ o) (hxz : x ≠ z) (hyz : y ≠ z)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) :
    treePred (threePointSteinerTree o x y z hx hy hxz hyz hM).2 o z = o ∧
      treePred (threePointSteinerTree o x y z hx hy hxz hyz hM).2 o x = z ∧
      treePred (threePointSteinerTree o x y z hx hy hxz hyz hM).2 o y = z := by
  classical
  have h (w : M) : treePred (threePointSteinerTree o x y z hx hy hxz hyz hM).2 o w =
      if w = x ∨ w = y then z else o :=
    treePred_of_parentMap (by simp [hx.symm, hy.symm])
      (threePointParentMap_iter_aux _ (by simp) (by simp) (by simp [hxz.symm, hyz.symm]) hM) w
  exact ⟨by simpa [hxz.symm, hyz.symm] using h z, by simpa using h x, by simpa using h y⟩

private lemma subtreeVertices_leaf_threePoint {M : Type u} {o u v z : M}
    {T : RootedTree M o} (hM : ∀ w : M, w = o ∨ w = u ∨ w = v ∨ w = z)
    (hu : u ≠ o) (hv : v ≠ o) (hz : z ≠ o) (huv : u ≠ v) (huz : u ≠ z)
    (hpv : treePred T.2 o v = z) (hpz : treePred T.2 o z = o) :
    subtreeVertices T.2 o u = {u} := by
  ext w; simp only [mem_subtreeVertices_iff, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ T.2.isAncestor_refl o u⟩
  rcases hM w with rfl | rfl | rfl | rfl
  exacts [absurd (T.2.isAncestor_root_iff.mp hw) hu, rfl,
    by rw [T.2.isAncestor_iff_eq_or_isAncestor_treeParent hv, ← treePred_def, hpv,
         T.2.isAncestor_iff_eq_or_isAncestor_treeParent hz, ← treePred_def, hpz,
         T.2.isAncestor_root_iff] at hw
       rcases hw with h | h | h; exacts [absurd h huv, absurd h huz, absurd h hu],
    by rw [T.2.isAncestor_iff_eq_or_isAncestor_treeParent hz, ← treePred_def, hpz,
         T.2.isAncestor_root_iff] at hw
       exact absurd hw (by rintro (h | h); exacts [huz h, hu h])]

/-- Exact value of `treeFunctionalRpow` on the 4-point Steiner tree `o - z - {x, y}` (`a z = 0`).
-/
theorem treeFunctionalRpow_threePointSteiner {p : ℝ} {M : Type u} (d : M → M → ℝ)
    (hd_nn : ∀ u v : M, 0 ≤ d u v) {o x y z : M}
    (hx : x ≠ o) (hy : y ≠ o) (hz : z ≠ o) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) {a : M → ℝ} (haz : a z = 0)
    (T : RootedTree M o) (hpz : treePred T.2 o z = o) (hpx : treePred T.2 o x = z)
    (hpy : treePred T.2 o y = z) :
    treeFunctionalRpow p d o T.2 a =
      |a x + a y| ^ p * d o z ^ p + |a x| ^ p * d z x ^ p + |a y| ^ p * d z y ^ p := by
  classical
  have _ : Finite M := finite_of_four_eq o x y z hM
  let _ : Fintype M := Fintype.ofFinite M; let _ : DecidableEq M := Classical.decEq M
  have herase : Finset.univ.erase o = {z, x, y} := by
    ext w; simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun hw ↦ by rcases hM w with rfl | rfl | rfl | rfl <;> tauto,
      by rintro (rfl | rfl | rfl) <;> assumption⟩
  have hsub_x := subtreeVertices_leaf_threePoint hM hx hy hz hxy hxz hpy hpz
  have hsub_y := subtreeVertices_leaf_threePoint
    (fun w ↦ by rcases hM w with h | h | h | h <;> tauto) hy hx hz hxy.symm hyz hpx hpz
  have hsub_z : subtreeVertices T.2 o z = ({z, x, y} : Finset M) := by
    ext w; simp only [mem_subtreeVertices_iff, coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · rcases hM w with h | h | h | h
      exacts [absurd (h ▸ T.2.isAncestor_root_iff.mp (h ▸ hw)) hz,
        Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]
    · rcases hw with h | h | h
      exacts [h ▸ T.2.isAncestor_refl o z,
        by rw [h, ← hpx, treePred_def]; exact T.2.treeParent_isAncestor hx,
        by rw [h, ← hpy, treePred_def]; exact T.2.treeParent_isAncestor hy]
  rw [treeFunctionalRpow_eq_sum_erase, herase,
    Finset.sum_insert (by simp [hxz.symm, hyz.symm]), Finset.sum_pair hxy, hpz, hpx, hpy,
    subtreeCoeff_def, hsub_z, finsum_mem_coe_finset,
    Finset.sum_insert (by simp [hxz.symm, hyz.symm]), Finset.sum_pair hxy, subtreeCoeff_def,
    hsub_x, finsum_mem_singleton, subtreeCoeff_def, hsub_y, finsum_mem_singleton, haz, zero_add]
  simp only [abs_mul, abs_of_nonneg (hd_nn _ _), Real.mul_rpow (abs_nonneg _) (hd_nn _ _),
    add_assoc]

private lemma rpow_abs_add_le_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : ℝ) :
    |u + v| ^ p ≤ |u| ^ p + |v| ^ p :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le u v) hp0).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg u) (abs_nonneg v) hp0 hp1)

private lemma rpow_abs_sub_add_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : ℝ) :
    0 ≤ (|u + v| ^ p + |u| ^ p - |v| ^ p) / 2 := by
  have h : |v| ^ p ≤ |u + v| ^ p + |u| ^ p := by
    simpa [abs_neg, add_comm] using rpow_abs_add_le_add hp0 hp1 (u + v) (-u)
  linarith

/-- First inequality of `lem:technical`: `C ≤ T(a)^p` for the 4-point Steiner tree `o - z - {x, y}`
(valid for all `0 < p ≤ 1`). -/
theorem threePointAuxBound_le_treeFunctional_rpow {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y z : M}
    (hx : x ≠ o) (hy : y ≠ o) (hz : z ≠ o) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) {a : M → ℝ} (haz : a z = 0)
    (T : RootedTree M o) (hpz : treePred T.2 o z = o) (hpx : treePred T.2 o x = z)
    (hpy : treePred T.2 o y = z) :
    threePointAuxBound p (d x o) (d y o) (d x y) (a x) (a y) ≤
      treeFunctional p d o T.2 a ^ p := by
  rw [treeFunctional_rpow hd.pos, treeFunctionalRpow_threePointSteiner d hd.nonneg hx hy hz hxy hxz
    hyz hM haz T hpz hpx hpy, threePointAuxBound_eq_symm]
  have hc1 := rpow_abs_sub_add_nonneg hd.pos.le hd.le_one (a x) (a y)
  have hc2 : 0 ≤ (|a x + a y| ^ p + |a y| ^ p - |a x| ^ p) / 2 := by
    simpa [add_comm] using rpow_abs_sub_add_nonneg hd.pos.le hd.le_one (a y) (a x)
  have hc3 : 0 ≤ (|a x| ^ p + |a y| ^ p - |a x + a y| ^ p) / 2 := by
    linarith [rpow_abs_add_le_add hd.pos.le hd.le_one (a x) (a y)]
  have h1 : d x o ^ p ≤ d z x ^ p + d o z ^ p := by
    have h := hd.rpow_triangle x z o; rwa [hd.symm x z, hd.symm z o] at h
  have h2 : d y o ^ p ≤ d z y ^ p + d o z ^ p := by
    have h := hd.rpow_triangle y z o; rwa [hd.symm y z, hd.symm z o] at h
  have h3 : d x y ^ p ≤ d z x ^ p + d z y ^ p := by
    have h := hd.rpow_triangle x z y; rwa [hd.symm x z] at h
  rw [show |a x + a y| ^ p * d o z ^ p + |a x| ^ p * d z x ^ p + |a y| ^ p * d z y ^ p =
      (d z x ^ p + d o z ^ p) * ((|a x + a y| ^ p + |a x| ^ p - |a y| ^ p) / 2) +
      (d z y ^ p + d o z ^ p) * ((|a x + a y| ^ p + |a y| ^ p - |a x| ^ p) / 2) +
      (d z x ^ p + d z y ^ p) * ((|a x| ^ p + |a y| ^ p - |a x + a y| ^ p) / 2) by ring]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 hc1)
    (mul_le_mul_of_nonneg_right h2 hc2)) (mul_le_mul_of_nonneg_right h3 hc3)

private lemma threePointAuxBound_le_terms {p dxo dyo dxy ax ay : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h12 : dxy ^ p ≤ dxo ^ p + dyo ^ p) (h13 : dyo ^ p ≤ dxo ^ p + dxy ^ p)
    (h23 : dxo ^ p ≤ dyo ^ p + dxy ^ p) :
    threePointAuxBound p dxo dyo dxy ax ay ≤ |ax| ^ p * dxo ^ p + |ay| ^ p * dyo ^ p ∧
      threePointAuxBound p dxo dyo dxy ax ay ≤ |ax + ay| ^ p * dxo ^ p + |ay| ^ p * dxy ^ p ∧
      threePointAuxBound p dxo dyo dxy ax ay ≤ |ax + ay| ^ p * dyo ^ p + |ax| ^ p * dxy ^ p := by
  refine ⟨?_, ?_, ?_⟩
  · linarith [threePointAuxBound_sub_star p dxo dyo dxy ax ay,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h12)
        (show (|ax + ay| ^ p - |ax| ^ p - |ay| ^ p) / 2 ≤ 0 by
          linarith [rpow_abs_add_le_add hp0 hp1 ax ay])]
  · have h := rpow_abs_sub_add_nonneg hp0 hp1 ay ax; rw [add_comm ay ax] at h
    linarith [threePointAuxBound_sub_branch_left p dxo dyo dxy ax ay,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h13)
        (show (|ax| ^ p - |ay| ^ p - |ax + ay| ^ p) / 2 ≤ 0 by linarith)]
  · linarith [threePointAuxBound_sub_branch_right p dxo dyo dxy ax ay,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h23)
        (show (|ay| ^ p - |ax + ay| ^ p - |ax| ^ p) / 2 ≤ 0 by
          linarith [rpow_abs_sub_add_nonneg hp0 hp1 ax ay])]

private lemma isPMetric_three_rpow_triangles {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) (o x y : M) :
    d x y ^ p ≤ d x o ^ p + d y o ^ p ∧
      d y o ^ p ≤ d x o ^ p + d x y ^ p ∧ d x o ^ p ≤ d y o ^ p + d x y ^ p :=
  ⟨by have h := hd.rpow_triangle x o y; rwa [hd.symm o y] at h,
   by have h := hd.rpow_triangle y x o; rwa [hd.symm y x, add_comm] at h,
   by have h := hd.rpow_triangle x y o; rwa [add_comm] at h⟩

/-- Second inequality of `lem:technical`: `C ≤ ‖ax • δ(x) + ay • δ(y)‖_{F_p({o,x,y})}^p`. -/
theorem threePointAuxBound_le_norm_rpow {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) (o x y : M) (ax ay : ℝ) :
    threePointAuxBound p (d x o) (d y o) (d x y) ax ay ≤
      ‖ax • (LipschitzFreeP.delta ⟨x, mem_insert_of_mem o (mem_insert x {y})⟩ :
          LipschitzFreeP p (subDist d ({o, x, y} : Set M)) ⟨o, mem_insert o {x, y}⟩) +
        ay • (LipschitzFreeP.delta
          ⟨y, mem_insert_of_mem o (mem_insert_of_mem x (mem_singleton y))⟩ :
          LipschitzFreeP p (subDist d ({o, x, y} : Set M)) ⟨o, mem_insert o {x, y}⟩)‖ ^ p := by
  obtain ⟨h12, h13, h23⟩ := isPMetric_three_rpow_triangles hd o x y
  obtain ⟨hle1, hle2, hle3⟩ := threePointAuxBound_le_terms hd.pos.le hd.le_one h12 h13 h23
  rw [twoPointsFormula_finset_mul hd o x y ax ay]; exact le_min hle1 (le_min hle2 hle3)

/-- Strict `p`-subadditivity for `0 < p < 1`: `(u + v)^p = u^p + v^p ↔ u = 0 ∨ v = 0`. -/
theorem rpow_add_eq_add_rpow_iff {p u v : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : (u + v) ^ p = u ^ p + v ^ p ↔ u = 0 ∨ v = 0 := by
  refine ⟨fun heq ↦ ?_, by rintro (rfl | rfl) <;> simp [Real.zero_rpow hp0.ne']⟩
  by_contra hne; rw [not_or] at hne
  have hu' := lt_of_le_of_ne hu (Ne.symm hne.1); have hv' := lt_of_le_of_ne hv (Ne.symm hne.2)
  have huv := add_pos hu' hv'
  have hs1 : u / (u + v) < (u / (u + v)) ^ p := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (div_pos hu' huv)
      ((div_lt_one huv).mpr (lt_add_of_pos_right u hv')) hp1
  have hs2 : v / (u + v) < (v / (u + v)) ^ p := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (div_pos hv' huv)
      ((div_lt_one huv).mpr (lt_add_of_pos_left v hu')) hp1
  have hsum : u / (u + v) + v / (u + v) = 1 := by field_simp
  have hdiv : 1 < (u ^ p + v ^ p) / (u + v) ^ p := by
    rw [add_div, ← Real.div_rpow hu huv.le, ← Real.div_rpow hv huv.le]; linarith
  linarith [(one_lt_div (Real.rpow_pos_of_pos huv p)).mp hdiv]

private lemma abs_add_rpow_eq_add_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (u v : ℝ) :
    |u + v| ^ p = |u| ^ p + |v| ^ p ↔ u = 0 ∨ v = 0 := by
  refine ⟨fun heq ↦ ?_, by rintro (rfl | rfl) <;> simp [Real.zero_rpow hp0.ne']⟩
  have heq' : (|u| + |v|) ^ p = |u| ^ p + |v| ^ p := le_antisymm
    (Real.rpow_add_le_add_rpow (abs_nonneg u) (abs_nonneg v) hp0.le hp1.le)
    (heq ▸ Real.rpow_le_rpow (abs_nonneg _) (abs_add_le u v) hp0.le)
  rwa [rpow_add_eq_add_rpow_iff hp0 hp1 (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero, abs_eq_zero] at heq'

private lemma min3_eq_iff {c a₁ a₂ a₃ : ℝ} (h1 : c ≤ a₁) (h2 : c ≤ a₂) (h3 : c ≤ a₃) :
    c = min a₁ (min a₂ a₃) ↔ c = a₁ ∨ c = a₂ ∨ c = a₃ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases min_choice a₁ (min a₂ a₃) with ha | hbc
    · exact Or.inl (h.trans ha)
    · rcases min_choice a₂ a₃ with hb | hc
      exacts [Or.inr (Or.inl (h.trans (hbc.trans hb))), Or.inr (Or.inr (h.trans (hbc.trans hc)))]
  · rintro (rfl | rfl | rfl)
    exacts [le_antisymm (le_min le_rfl (le_min h2 h3)) (min_le_left _ _),
      le_antisymm (le_min h1 (le_min le_rfl h3)) ((min_le_right _ _).trans (min_le_left _ _)),
      le_antisymm (le_min h1 (le_min h2 le_rfl)) ((min_le_right _ _).trans (min_le_right _ _))]

private lemma aux_sub_eq_iff {p D C R u v : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h : C - R = D * ((|u + v| ^ p - |u| ^ p - |v| ^ p) / 2)) :
    C = R ↔ D = 0 ∨ u = 0 ∨ v = 0 := by
  rw [← sub_eq_zero, h, mul_eq_zero, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    sub_sub, sub_eq_zero, abs_add_rpow_eq_add_iff hp0 hp1]

/-- Equality characterization of `lem:technical` (`0 < p < 1`). -/
theorem threePointAuxBound_eq_norm_rpow_iff {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) (hp1 : p < 1) (o x y : M) (ax ay : ℝ) :
    threePointAuxBound p (d x o) (d y o) (d x y) ax ay =
      ‖ax • (LipschitzFreeP.delta ⟨x, mem_insert_of_mem o (mem_insert x {y})⟩ :
          LipschitzFreeP p (subDist d ({o, x, y} : Set M)) ⟨o, mem_insert o {x, y}⟩) +
        ay • (LipschitzFreeP.delta
          ⟨y, mem_insert_of_mem o (mem_insert_of_mem x (mem_singleton y))⟩ :
          LipschitzFreeP p (subDist d ({o, x, y} : Set M)) ⟨o, mem_insert o {x, y}⟩)‖ ^ p ↔
      d x o ^ p + d y o ^ p = d x y ^ p ∨ d x o ^ p + d x y ^ p = d y o ^ p ∨
        d y o ^ p + d x y ^ p = d x o ^ p ∨ ax * ay = 0 ∨ ax = -ay := by
  obtain ⟨h12, h13, h23⟩ := isPMetric_three_rpow_triangles hd o x y
  obtain ⟨hle1, hle2, hle3⟩ := threePointAuxBound_le_terms hd.pos.le hd.le_one h12 h13 h23
  rw [twoPointsFormula_finset_mul hd o x y ax ay, min3_eq_iff hle1 hle2 hle3]
  have heq1 := aux_sub_eq_iff hd.pos hp1
    (C := threePointAuxBound p (d x o) (d y o) (d x y) ax ay)
    (R := |ax| ^ p * d x o ^ p + |ay| ^ p * d y o ^ p)
    (D := d x o ^ p + d y o ^ p - d x y ^ p)
    (u := ax) (v := ay)
    (threePointAuxBound_sub_star p (d x o) (d y o) (d x y) ax ay)
  have heq2 := aux_sub_eq_iff hd.pos hp1
    (C := threePointAuxBound p (d x o) (d y o) (d x y) ax ay)
    (R := |ax + ay| ^ p * d x o ^ p + |ay| ^ p * d x y ^ p)
    (D := d x o ^ p + d x y ^ p - d y o ^ p)
    (u := -ay) (v := ax + ay) (by
      rw [threePointAuxBound_sub_branch_left p (d x o) (d y o) (d x y) ax ay,
        show -ay + (ax + ay) = ax by ring, abs_neg])
  have heq3 := aux_sub_eq_iff hd.pos hp1
    (C := threePointAuxBound p (d x o) (d y o) (d x y) ax ay)
    (R := |ax + ay| ^ p * d y o ^ p + |ax| ^ p * d x y ^ p)
    (D := d y o ^ p + d x y ^ p - d x o ^ p)
    (u := ax + ay) (v := -ax) (by
      rw [threePointAuxBound_sub_branch_right p (d x o) (d y o) (d x y) ax ay,
        show ax + ay + -ax = ay by ring, abs_neg])
  simp only [sub_eq_zero, neg_eq_zero] at heq1 heq2 heq3
  rw [heq1, heq2, heq3, mul_eq_zero]
  constructor
  · rintro ((h | h | h) | (h | h | h) | (h | h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
  · rintro (h | h | h | (h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (add_eq_zero_iff_eq_neg.mpr h))))

end TechnicalLemma

/-! ### 2. Optimal One-Point Extension (`prop:optimalAddPoint`) -/

section OptimalAddPoint

/-- Strict `p`-triangle inequalities on three points `{o, x, y}` (`prop:optimalAddPoint`). -/
def StrictTrianglePMetric3 (p : ℝ) {M : Type u} (d : M → M → ℝ) (o x y : M) : Prop :=
  d x y ^ p < d x o ^ p + d y o ^ p ∧
    d y o ^ p < d x o ^ p + d x y ^ p ∧ d x o ^ p < d y o ^ p + d x y ^ p

theorem strictTrianglePMetric3_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (o x y : M) :
    StrictTrianglePMetric3 p d o x y = (d x y ^ p < d x o ^ p + d y o ^ p ∧
      d y o ^ p < d x o ^ p + d x y ^ p ∧ d x o ^ p < d y o ^ p + d x y ^ p) := by rfl

@[simp]
theorem strictTrianglePMetric3_iff (p : ℝ) {M : Type u} (d : M → M → ℝ) (o x y : M) :
    StrictTrianglePMetric3 p d o x y ↔ d x y ^ p < d x o ^ p + d y o ^ p ∧
      d y o ^ p < d x o ^ p + d x y ^ p ∧ d x o ^ p < d y o ^ p + d x y ^ p := by exact Iff.rfl

theorem strictTrianglePMetric3_iff_ne {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) (o x y : M) :
    StrictTrianglePMetric3 p d o x y ↔ d x o ^ p + d y o ^ p ≠ d x y ^ p ∧
      d x o ^ p + d x y ^ p ≠ d y o ^ p ∧ d y o ^ p + d x y ^ p ≠ d x o ^ p := by
  obtain ⟨h12, h13, h23⟩ := isPMetric_three_rpow_triangles hd o x y
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a.ne', b.ne', c.ne'⟩,
    fun ⟨a, b, c⟩ ↦ ⟨lt_of_le_of_ne h12 a.symm, lt_of_le_of_ne h13 b.symm,
      lt_of_le_of_ne h23 c.symm⟩⟩

private lemma strictTriangle_ne_of_ax {p : ℝ} {M : Type u} {d : M → M → ℝ} {o x y : M}
    (hp0 : p ≠ 0) (hso : d o o = 0) (hsy : d y y = 0) (hsoy : d o y = d y o)
    (hsxo : d x o = d o x) (hstrict : StrictTrianglePMetric3 p d o x y) :
    x ≠ o ∧ y ≠ o ∧ x ≠ y :=
  ⟨fun h ↦ by have h1 := hstrict.1; rw [h, hso, hsoy, Real.zero_rpow hp0] at h1; linarith,
   fun h ↦ by have h1 := hstrict.1; rw [h, hso, hsxo, Real.zero_rpow hp0] at h1; linarith,
   fun h ↦ by have h2 := hstrict.2.1; rw [h, hsy, Real.zero_rpow hp0] at h2; linarith⟩

theorem StrictTrianglePMetric3.ne {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : M} (h : StrictTrianglePMetric3 p d o x y) :
    x ≠ o ∧ y ≠ o ∧ x ≠ y :=
  strictTriangle_ne_of_ax hd.pos.ne' (hd.self o) (hd.self y) (hd.symm o y) (hd.symm x o) h

/-- Optimal extension metric `d'` on `{o, x, y, z}` agreeing with `d` on `{o, x, y}` and placing
`z` at the `p`-metric Fermat-Torricelli point (`prop:optimalAddPoint`). -/
noncomputable def optimalAddDist (p : ℝ) {M : Type u} (d : M → M → ℝ) (o x y z u v : M) : ℝ := by
  classical
  exact if u = z ∧ v = z then 0
    else if u = z then if v = o then ((d x o ^ p + d y o ^ p - d x y ^ p) / 2) ^ (1 / p)
      else if v = x then ((d x o ^ p + d x y ^ p - d y o ^ p) / 2) ^ (1 / p)
      else ((d y o ^ p + d x y ^ p - d x o ^ p) / 2) ^ (1 / p)
    else if v = z then if u = o then ((d x o ^ p + d y o ^ p - d x y ^ p) / 2) ^ (1 / p)
      else if u = x then ((d x o ^ p + d x y ^ p - d y o ^ p) / 2) ^ (1 / p)
      else ((d y o ^ p + d x y ^ p - d x o ^ p) / 2) ^ (1 / p)
    else d u v

theorem optimalAddDist_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (o x y z u v : M) :
    optimalAddDist p d o x y z u v = by
      classical
      exact if u = z ∧ v = z then 0
        else if u = z then if v = o then ((d x o ^ p + d y o ^ p - d x y ^ p) / 2) ^ (1 / p)
          else if v = x then ((d x o ^ p + d x y ^ p - d y o ^ p) / 2) ^ (1 / p)
          else ((d y o ^ p + d x y ^ p - d x o ^ p) / 2) ^ (1 / p)
        else if v = z then if u = o then ((d x o ^ p + d y o ^ p - d x y ^ p) / 2) ^ (1 / p)
          else if u = x then ((d x o ^ p + d x y ^ p - d y o ^ p) / 2) ^ (1 / p)
          else ((d y o ^ p + d x y ^ p - d x o ^ p) / 2) ^ (1 / p)
        else d u v := by rfl

@[simp] theorem optimalAddDist_self_z (p : ℝ) {M : Type u} (d : M → M → ℝ) (o x y z : M) :
    optimalAddDist p d o x y z z z = 0 := by classical simp [optimalAddDist_def]

theorem optimalAddDist_eq_on (p : ℝ) {M : Type u} (d : M → M → ℝ) {o x y z u v : M}
    (hu : u ≠ z) (hv : v ≠ z) : optimalAddDist p d o x y z u v = d u v := by
  classical simp [optimalAddDist_def, hu, hv]

theorem optimalAddDist_o_z (p : ℝ) {M : Type u} (d : M → M → ℝ) {o x y z : M} (hzo : z ≠ o) :
    optimalAddDist p d o x y z o z = ((d x o ^ p + d y o ^ p - d x y ^ p) / 2) ^ (1 / p) := by
  classical simp [optimalAddDist_def, hzo.symm]

theorem optimalAddDist_x_z (p : ℝ) {M : Type u} (d : M → M → ℝ) {o x y z : M}
    (hzx : z ≠ x) (hxo : x ≠ o) :
    optimalAddDist p d o x y z x z = ((d x o ^ p + d x y ^ p - d y o ^ p) / 2) ^ (1 / p) := by
  classical simp [optimalAddDist_def, hzx.symm, hxo]

theorem optimalAddDist_y_z (p : ℝ) {M : Type u} (d : M → M → ℝ) {o x y z : M}
    (hzy : z ≠ y) (hyo : y ≠ o) (hyx : y ≠ x) :
    optimalAddDist p d o x y z y z = ((d y o ^ p + d x y ^ p - d x o ^ p) / 2) ^ (1 / p) := by
  classical simp [optimalAddDist_def, hzy.symm, hyo, hyx]

private lemma isPMetric_optimalAddDist_aux {p : ℝ} {M : Type u} {d : M → M → ℝ} {o x y z : M}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hnn : ∀ u v : M, u ≠ z → v ≠ z → 0 ≤ d u v)
    (heq0 : ∀ u v : M, u ≠ z → v ≠ z → (d u v = 0 ↔ u = v))
    (hsymm : ∀ u v : M, u ≠ z → v ≠ z → d u v = d v u)
    (htri : ∀ u v w : M, u ≠ z → v ≠ z → w ≠ z → d u w ^ p ≤ d u v ^ p + d v w ^ p)
    (hstrict : StrictTrianglePMetric3 p d o x y) (hz : z ≠ o ∧ z ≠ x ∧ z ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) :
    Metric.IsPMetric p (optimalAddDist p d o x y z) := by
  classical
  have hne := strictTriangle_ne_of_ax hp0.ne' ((heq0 o o hz.1.symm hz.1.symm).mpr rfl)
    ((heq0 y y hz.2.2.symm hz.2.2.symm).mpr rfl) (hsymm o y hz.1.symm hz.2.2.symm)
    (hsymm x o hz.2.1.symm hz.1.symm) hstrict
  have hduv : ∀ {u v : M}, u ≠ z → v ≠ z → optimalAddDist p d o x y z u v = d u v :=
    fun hu hv ↦ optimalAddDist_eq_on p d hu hv
  have hduz : ∀ {u : M}, u ≠ z → optimalAddDist p d o x y z u z = optimalAddDist p d o x y z z u :=
    fun hu ↦ by simp [optimalAddDist_def, hu]
  have hray_pos : ∀ {w : M}, w ≠ z → 0 < optimalAddDist p d o x y z w z := fun {w} hwz ↦ by
    rcases hM w with hw | hw | hw | hw
    · have h : 0 < (d x o ^ p + d y o ^ p - d x y ^ p) / 2 := by linarith [hstrict.1]
      rw [hw, optimalAddDist_o_z p d hz.1]; positivity
    · have h : 0 < (d x o ^ p + d x y ^ p - d y o ^ p) / 2 := by linarith [hstrict.2.1]
      rw [hw, optimalAddDist_x_z p d hz.2.1 hne.1]; positivity
    · have h : 0 < (d y o ^ p + d x y ^ p - d x o ^ p) / 2 := by linarith [hstrict.2.2]
      rw [hw, optimalAddDist_y_z p d hz.2.2 hne.2.1 hne.2.2.symm]; positivity
    · exact absurd hw hwz
  have hoz : optimalAddDist p d o x y z o z ^ p = (d x o ^ p + d y o ^ p - d x y ^ p) / 2 := by
    rw [optimalAddDist_o_z p d hz.1]; exact rpow_inv_rpow hp0.ne' (by linarith [hstrict.1])
  have hxz' : optimalAddDist p d o x y z x z ^ p = (d x o ^ p + d x y ^ p - d y o ^ p) / 2 := by
    rw [optimalAddDist_x_z p d hz.2.1 hne.1]
    exact rpow_inv_rpow hp0.ne' (by linarith [hstrict.2.1])
  have hyz' : optimalAddDist p d o x y z y z ^ p = (d y o ^ p + d x y ^ p - d x o ^ p) / 2 := by
    rw [optimalAddDist_y_z p d hz.2.2 hne.2.1 hne.2.2.symm]
    exact rpow_inv_rpow hp0.ne' (by linarith [hstrict.2.2])
  have hray_sum : ∀ {u v : M}, u ≠ z → v ≠ z →
      d u v ^ p ≤ optimalAddDist p d o x y z u z ^ p + optimalAddDist p d o x y z v z ^ p ∧
      optimalAddDist p d o x y z u z ^ p ≤ optimalAddDist p d o x y z v z ^ p + d u v ^ p := by
    intro u v huz hvz
    have hnn_v := Real.rpow_nonneg (hray_pos hvz).le p
    have hcases : d u v ^ p = optimalAddDist p d o x y z u z ^ p +
        optimalAddDist p d o x y z v z ^ p ∨ u = v := by
      rcases hM u with hu | hu | hu | hu <;> rcases hM v with hv | hv | hv | hv <;>
        try exact Or.inr (hu.trans hv.symm)
      all_goals first | exact absurd hu huz | exact absurd hv hvz |
        (left; simp only [hu, hv, hoz, hxz', hyz', hsymm o x hz.1.symm hz.2.1.symm,
          hsymm o y hz.1.symm hz.2.2.symm, hsymm y x hz.2.2.symm hz.2.1.symm]; ring)
    rcases hcases with heq | rfl
    · rw [heq]; exact ⟨le_rfl, by linarith⟩
    · rw [(heq0 u u huz huz).mpr rfl, Real.zero_rpow hp0.ne', add_zero]
      exact ⟨by linarith, le_rfl⟩
  refine Metric.isPMetric_iff.mpr
    ⟨hp0, hp1, fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u v w ↦ ?_⟩
  · by_cases hu : u = z <;> by_cases hv : v = z
    exacts [by simp [hu, hv], by rw [hu, ← hduz hv]; exact (hray_pos hv).le,
      by rw [hv]; exact (hray_pos hu).le, by rw [hduv hu hv]; exact hnn u v hu hv]
  · by_cases hu : u = z <;> by_cases hv : v = z
    exacts [by simp [hu, hv],
      by rw [hu, ← hduz hv]; exact ⟨fun h ↦ absurd h (hray_pos hv).ne', fun h ↦ absurd h.symm hv⟩,
      by rw [hv]; exact ⟨fun h ↦ absurd h (hray_pos hu).ne', fun h ↦ absurd h hu⟩,
      by rw [hduv hu hv]; exact heq0 u v hu hv]
  · by_cases hu : u = z <;> by_cases hv : v = z
    exacts [by rw [hu, hv], by rw [hu, hduz hv], by rw [hv, hduz hu],
      by rw [hduv hu hv, hduv hv hu]; exact hsymm u v hu hv]
  · rcases eq_or_ne u z with hu | hu <;> rcases eq_or_ne v z with hv | hv <;>
      rcases eq_or_ne w z with hw | hw
    exacts [by simp [hu, hv, hw, Real.zero_rpow hp0.ne'], by simp [hu, hv, Real.zero_rpow hp0.ne'],
      by rw [hu, hw, optimalAddDist_self_z, Real.zero_rpow hp0.ne', ← hduz hv]
         linarith [Real.rpow_nonneg (hray_pos hv).le p],
      by rw [hu, ← hduz hw, ← hduz hv, hduv hv hw, hsymm v w hv hw]; exact (hray_sum hw hv).2,
      by simp [hv, hw, Real.zero_rpow hp0.ne'],
      by rw [hv, hduv hu hw, ← hduz hw]; exact (hray_sum hu hw).1,
      by rw [hw, hduv hu hv, add_comm]; exact (hray_sum hu hv).2,
      by rw [hduv hu hw, hduv hu hv, hduv hv hw]; exact htri u v w hu hv hw]

/-- `optimalAddDist` defines a `p`-metric on `{o, x, y, z}` under `StrictTrianglePMetric3`
(`prop:optimalAddPoint`). -/
theorem isPMetric_optimalAddDist {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y z : M}
    (hstrict : StrictTrianglePMetric3 p d o x y) (hz : z ≠ o ∧ z ≠ x ∧ z ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) :
    Metric.IsPMetric p (optimalAddDist p d o x y z) :=
  isPMetric_optimalAddDist_aux hd.pos hd.le_one (fun _ _ _ _ ↦ hd.nonneg _ _)
    (fun _ _ _ _ ↦ hd.eq_zero_iff) (fun _ _ _ _ ↦ hd.symm _ _)
    (fun _ _ _ _ _ _ ↦ hd.rpow_triangle _ _ _) hstrict hz hM

private lemma eq_threePointSteiner_of_mem_binarySteinerTrees {M : Type u} {o x y z : M}
    (hx : x ≠ o) (hy : y ≠ o) (hz : z ≠ o) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) {T : RootedTree M o}
    (hT : T ∈ binarySteinerTrees ({o, x, y} : Set M) o) :
    treePred T.2 o z = o ∧ treePred T.2 o x = z ∧ treePred T.2 o y = z := by
  have _ : Finite M := finite_of_four_eq o x y z hM
  have heq : treeDesc T.2 o z = {x, y} := Set.eq_of_subset_of_ncard_le (fun w hw ↦ by
      have hm := (mem_treeDesc_iff T.2).mp hw
      rcases hM w with rfl | rfl | rfl | rfl
      exacts [absurd rfl hm.ne_root, mem_insert _ _, mem_insert_of_mem _ (Set.mem_singleton _),
        absurd rfl hm.ne])
    (by rw [Set.ncard_pair hxy]
        exact ((mem_binarySteinerTrees_iff.mp hT).2.2 z (by simp [hz, hxz.symm, hyz.symm])).ge)
    (Set.toFinite _)
  have hpx := treePred_eq_of_mem_treeDesc T.2 (heq ▸ mem_insert x {y})
  have hpy := treePred_eq_of_mem_treeDesc T.2 (heq ▸ mem_insert_of_mem x (Set.mem_singleton y))
  have hpz : treePred T.2 o z = o := by
    rcases hM (treePred T.2 o z) with h | h | h | h
    · exact h
    · have rx := treeRank_treePred_add_one T.2 hx
      have rz := treeRank_treePred_add_one T.2 hz; rw [hpx] at rx; rw [h] at rz; omega
    · have ry := treeRank_treePred_add_one T.2 hy
      have rz := treeRank_treePred_add_one T.2 hz; rw [hpy] at ry; rw [h] at rz; omega
    · exact absurd h (treePred_ne_self T.2 hz)
  exact ⟨hpz, hpx, hpy⟩

private lemma binarySteiner_fourPoint_lb {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y z : M}
    (hx : x ≠ o) (hy : y ≠ o) (hz : z ≠ o) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) (a b : ℝ) :
    threePointAuxBound p (d x o) (d y o) (d x y) a b ≤
      ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p d o) +
        b • (LipschitzFreeP.delta y : LipschitzFreeP p d o)‖ ^ p := by
  classical
  have _ : Finite M := finite_of_four_eq o x y z hM
  let N : Set M := {o, x, y}; have _ : Finite N := Set.toFinite N
  let coeff : M → ℝ := fun w ↦ if w = x then a else if w = y then b else 0
  have hNc : (Nᶜ : Set M) = {z} := by
    ext w; simp only [N, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun hw ↦ by rcases hM w with rfl | rfl | rfl | rfl <;> tauto,
      fun h ↦ by simp [h, hz, hxz.symm, hyz.symm]⟩
  have hN3 : N.ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hx.symm, hy.symm]), ncard_pair hxy]
  have heq : (Nᶜ : Set M).ncard = N.ncard - 2 := by rw [hNc, ncard_singleton, hN3]
  have hbin := addTooManyPoints_binarySteinerTrees hd (mem_insert o {x, y})
    (by omega : 3 ≤ N.ncard) heq (a := coeff) fun w hw ↦ by
      have hwz : w = z := Set.mem_singleton_iff.mp (hNc ▸ (hw : w ∈ (Nᶜ : Set M)))
      simp [coeff, hwz, hxz.symm, hyz.symm]
  have hds : deltaSum p d o coeff = a • (LipschitzFreeP.delta x : LipschitzFreeP p d o) +
      b • (LipschitzFreeP.delta y : LipschitzFreeP p d o) := by
    rw [deltaSum_eq_add_of_support_pair d hx hy hxy fun w _ hwx hwy ↦ by simp [coeff, hwx, hwy]]
    simp [coeff, hxy.symm]
  rw [hds] at hbin
  have hC : 0 ≤ threePointAuxBound p (d x o) (d y o) (d x y) a b := by
    obtain ⟨h12, h13, h23⟩ := isPMetric_three_rpow_triangles hd o x y
    rw [threePointAuxBound_def]
    have ha : 0 ≤ (d x o ^ p + d y o ^ p - d x y ^ p) / 2 := by linarith
    have hb : 0 ≤ (d x y ^ p + d x o ^ p - d y o ^ p) / 2 := by linarith
    have hc : 0 ≤ (d x y ^ p + d y o ^ p - d x o ^ p) / 2 := by linarith
    positivity
  have hrpow : threePointAuxBound p (d x o) (d y o) (d x y) a b ^ (1 / p) ≤
      ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p d o) +
        b • (LipschitzFreeP.delta y : LipschitzFreeP p d o)‖ := by
    rw [hbin]; refine le_min ?_ ?_
    · refine le_csInf ⟨_, z, hNc ▸ Set.mem_singleton z, rfl⟩ ?_
      rintro r ⟨w, hw, rfl⟩; have hwz : w = z := Set.mem_singleton_iff.mp (hNc ▸ hw)
      have hzc : N = ({w}ᶜ : Set M) := by rw [hwz, ← hNc, compl_compl]
      let oN : N := ⟨o, mem_insert o {x, y}⟩
      let xN : N := ⟨x, mem_insert_of_mem o (mem_insert x {y})⟩
      let yN : N := ⟨y, mem_insert_of_mem o (mem_insert_of_mem x (Set.mem_singleton y))⟩
      let e : N ≃ ({w}ᶜ : Set M) := ⟨fun v ↦ ⟨v.1, hzc ▸ v.2⟩, fun u ↦ ⟨u.1, hzc.symm ▸ u.2⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
      rw [norm_deltaSum_equiv_pair (hd.restrict N) (hd.restrict ({w}ᶜ : Set M)) e (fun _ _ ↦ rfl)
        oN xN yN (fun h ↦ hx (congrArg Subtype.val h)) (fun h ↦ hy (congrArg Subtype.val h))
        (fun h ↦ hxy (congrArg Subtype.val h)) ⟨o, fun h ↦ hw (h ▸ mem_insert o {x, y})⟩
        (Subtype.ext rfl) a b (by simp [e, xN, coeff]) (by simp [e, yN, coeff, hxy.symm])
        fun u huo hux huy ↦ by
          have hu : u.1 ∈ N := hzc.symm ▸ u.2
          simp only [N, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with h | h | h
          exacts [absurd (Subtype.ext h) huo, absurd (Subtype.ext h) hux,
            absurd (Subtype.ext h) huy]]
      refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg hC (1 / p))
        ((LipschitzFreeP.isPBanachSpace (o := oN) (hd.restrict N)).norm_nonneg _)
        hd.pos).mp ?_
      rw [rpow_inv_rpow hd.pos.ne' hC]; exact threePointAuxBound_le_norm_rpow hd o x y a b
    · obtain ⟨T₀, hT₀⟩ := binarySteinerTrees_nonempty (mem_insert o {x, y})
        (by omega : 3 ≤ N.ncard) heq
      refine le_csInf ⟨_, T₀, hT₀, rfl⟩ ?_
      rintro r ⟨T, hT, rfl⟩
      obtain ⟨hpz, hpx, hpy⟩ :=
        eq_threePointSteiner_of_mem_binarySteinerTrees hx hy hz hxy hxz hyz hM hT
      have hle : threePointAuxBound p (d x o) (d y o) (d x y) a b ≤
          treeFunctional p d o T.2 coeff ^ p := by
        simpa [coeff, hxy.symm] using threePointAuxBound_le_treeFunctional_rpow hd hx hy hz hxy hxz
          hyz hM (a := coeff) (by simp [coeff, hxz.symm, hyz.symm]) T hpz hpx hpy
      refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg hC (1 / p))
        (treeFunctional_nonneg p d o T.2 coeff) hd.pos).mp ?_
      rwa [rpow_inv_rpow hd.pos.ne' hC]
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC (1 / p)) hrpow hd.pos.le
  rwa [rpow_inv_rpow hd.pos.ne' hC] at hpow

private lemma norm_optimalAddDist_rpow_eq_aux {p : ℝ} {M : Type u} {d' : M → M → ℝ}
    (hd' : Metric.IsPMetric p d') {o x y z : M}
    (hx : x ≠ o) (hy : y ≠ o) (hz : z ≠ o) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z)
    (hd'_oz : d' o z ^ p = (d' x o ^ p + d' y o ^ p - d' x y ^ p) / 2)
    (hd'_xz : d' x z ^ p = (d' x o ^ p + d' x y ^ p - d' y o ^ p) / 2)
    (hd'_yz : d' y z ^ p = (d' y o ^ p + d' x y ^ p - d' x o ^ p) / 2) (a b : ℝ) :
    ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p d' o) +
        b • (LipschitzFreeP.delta y : LipschitzFreeP p d' o)‖ ^ p =
      threePointAuxBound p (d' x o) (d' y o) (d' x y) a b := by
  classical
  have _ : Finite M := finite_of_four_eq o x y z hM
  refine le_antisymm ?_ (binarySteiner_fourPoint_lb hd' hx hy hz hxy hxz hyz hM a b)
  let coeff : M → ℝ := fun w ↦ if w = x then a else if w = y then b else 0
  have hds : deltaSum p d' o coeff = a • (LipschitzFreeP.delta x : LipschitzFreeP p d' o) +
      b • (LipschitzFreeP.delta y : LipschitzFreeP p d' o) := by
    rw [deltaSum_eq_add_of_support_pair d' hx hy hxy fun w _ hwx hwy ↦ by simp [coeff, hwx, hwy]]
    simp [coeff, hxy.symm]
  let T₀ := threePointSteinerTree o x y z hx hy hxz hyz hM
  obtain ⟨hpz, hpx, hpy⟩ := threePointSteinerTree_treePred o x y z hx hy hxz hyz hM
  calc ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p d' o) +
          b • (LipschitzFreeP.delta y : LipschitzFreeP p d' o)‖ ^ p
      = ‖deltaSum p d' o coeff‖ ^ p := by rw [hds]
    _ ≤ treeFunctionalRpow p d' o T₀.2 coeff := norm_rpow_le_treeFunctionalRpow hd' T₀.2 coeff
    _ = threePointAuxBound p (d' x o) (d' y o) (d' x y) a b := by
        rw [treeFunctionalRpow_threePointSteiner d' hd'.nonneg hx hy hz hxy hxz hyz hM
          (by simp [coeff, hxz.symm, hyz.symm]) T₀ hpz hpx hpy]
        simp only [coeff, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy.symm, hd'.symm z x, hd'.symm z y,
          hd'_oz, hd'_xz, hd'_yz, threePointAuxBound_def]; ring

/-- Exact norm formula in `(M, optimalAddDist p d o x y z)` (`prop:optimalAddPoint`). -/
theorem norm_optimalAddDist_rpow_eq {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y z : M}
    (hstrict : StrictTrianglePMetric3 p d o x y) (hz : z ≠ o ∧ z ≠ x ∧ z ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) (a b : ℝ) :
    ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p (optimalAddDist p d o x y z) o) +
        b • (LipschitzFreeP.delta y : LipschitzFreeP p (optimalAddDist p d o x y z) o)‖ ^ p =
      threePointAuxBound p (d x o) (d y o) (d x y) a b := by
  have hd' := isPMetric_optimalAddDist hd hstrict hz hM
  obtain ⟨hx, hy, hxy⟩ := hstrict.ne hd
  have hox : optimalAddDist p d o x y z x o = d x o :=
    optimalAddDist_eq_on p d hz.2.1.symm hz.1.symm
  have hoy : optimalAddDist p d o x y z y o = d y o :=
    optimalAddDist_eq_on p d hz.2.2.symm hz.1.symm
  have hxy' : optimalAddDist p d o x y z x y = d x y :=
    optimalAddDist_eq_on p d hz.2.1.symm hz.2.2.symm
  have heq := norm_optimalAddDist_rpow_eq_aux hd' hx hy hz.1 hxy hz.2.1.symm hz.2.2.symm hM
    (by rw [optimalAddDist_o_z p d hz.1, rpow_inv_rpow hd.pos.ne' (by linarith [hstrict.1]),
      hox, hoy, hxy'])
    (by rw [optimalAddDist_x_z p d hz.2.1 hx, rpow_inv_rpow hd.pos.ne' (by linarith [hstrict.2.1]),
      hox, hoy, hxy'])
    (by rw [optimalAddDist_y_z p d hz.2.2 hy hxy.symm,
      rpow_inv_rpow hd.pos.ne' (by linarith [hstrict.2.2]), hox, hoy, hxy']) a b
  rwa [hox, hoy, hxy'] at heq

/-- Symmetric form of `norm_optimalAddDist_rpow_eq` matching `eq:valueOfFreeNorm`. -/
theorem norm_optimalAddDist_rpow_eq_symm {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y z : M}
    (hstrict : StrictTrianglePMetric3 p d o x y) (hz : z ≠ o ∧ z ≠ x ∧ z ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) (a b : ℝ) :
    ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p (optimalAddDist p d o x y z) o) +
        b • (LipschitzFreeP.delta y : LipschitzFreeP p (optimalAddDist p d o x y z) o)‖ ^ p =
      d x o ^ p * ((|a + b| ^ p + |a| ^ p - |b| ^ p) / 2) +
        d y o ^ p * ((|a + b| ^ p + |b| ^ p - |a| ^ p) / 2) +
        d x y ^ p * ((|a| ^ p + |b| ^ p - |a + b| ^ p) / 2) := by
  rw [norm_optimalAddDist_rpow_eq hd hstrict hz hM, threePointAuxBound_eq_symm]

/-- Minimality of `optimalAddDist`: no other `p`-metric on `{o, x, y, z}` extending `d|_{o, x, y}`
yields a smaller norm on `a δ(x) + b δ(y)` (`prop:optimalAddPoint`). -/
theorem norm_optimalAddDist_le {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y z : M}
    (hstrict : StrictTrianglePMetric3 p d o x y) (hz : z ≠ o ∧ z ≠ x ∧ z ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) (a b : ℝ) :
    ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p (optimalAddDist p d o x y z) o) +
        b • (LipschitzFreeP.delta y : LipschitzFreeP p (optimalAddDist p d o x y z) o)‖ ≤
      ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p d o) +
        b • (LipschitzFreeP.delta y : LipschitzFreeP p d o)‖ := by
  have hd' := isPMetric_optimalAddDist hd hstrict hz hM
  obtain ⟨hx, hy, hxy⟩ := hstrict.ne hd
  have hrpow := binarySteiner_fourPoint_lb hd hx hy hz.1 hxy hz.2.1.symm hz.2.2.symm hM a b
  rw [← norm_optimalAddDist_rpow_eq hd hstrict hz hM a b] at hrpow
  exact (Real.rpow_le_rpow_iff ((LipschitzFreeP.isPBanachSpace (o := o) hd').norm_nonneg _)
    ((LipschitzFreeP.isPBanachSpace (o := o) hd).norm_nonneg _) hd.pos).mp hrpow

/-- Subspace-norm equality characterization for `optimalAddDist` (`prop:optimalAddPoint`,
`0 < p < 1`). -/
theorem norm_optimalAddDist_eq_subspace_iff {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) (hp1 : p < 1) {o x y z : M}
    (hstrict : StrictTrianglePMetric3 p d o x y) (hz : z ≠ o ∧ z ≠ x ∧ z ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y ∨ w = z) (a b : ℝ) :
    ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p (optimalAddDist p d o x y z) o) +
        b • (LipschitzFreeP.delta y : LipschitzFreeP p (optimalAddDist p d o x y z) o)‖ ^ p =
      ‖a • (LipschitzFreeP.delta ⟨x, mem_insert_of_mem o (mem_insert x {y})⟩ :
          LipschitzFreeP p (subDist d ({o, x, y} : Set M)) ⟨o, mem_insert o {x, y}⟩) +
        b • (LipschitzFreeP.delta
          ⟨y, mem_insert_of_mem o (mem_insert_of_mem x (mem_singleton y))⟩ :
          LipschitzFreeP p (subDist d ({o, x, y} : Set M)) ⟨o, mem_insert o {x, y}⟩)‖ ^ p ↔
      a * b = 0 ∨ a = -b := by
  rw [norm_optimalAddDist_rpow_eq hd hstrict hz hM a b,
    threePointAuxBound_eq_norm_rpow_iff hd hp1 o x y a b]
  have hne := (strictTrianglePMetric3_iff_ne hd o x y).mp hstrict
  simp only [hne.1, hne.2.1, hne.2.2, false_or]

end OptimalAddPoint

/-! ### 3. Isometric `p`-Amenability Characterization (`thm:isomAmen`) -/

section IsometricAmenability

/-- Canonical optimal one-point extension `d'` on `Option N` (`N ∪ {none}`) extending `d` on
`Set.range Option.some` (`thm:isomAmen`). -/
noncomputable def optimalOptionDist (p : ℝ) {N : Type u} (d : N → N → ℝ) (o x y : N)
    (u v : Option N) : ℝ :=
  optimalAddDist p (fun a b : Option N ↦ match a, b with
    | some a', some b' => d a' b' | _, _ => 0) (some o) (some x) (some y) none u v

theorem optimalOptionDist_def (p : ℝ) {N : Type u} (d : N → N → ℝ) (o x y : N)
    (u v : Option N) :
    optimalOptionDist p d o x y u v = optimalAddDist p (fun a b : Option N ↦ match a, b with
      | some a', some b' => d a' b' | _, _ => 0) (some o) (some x) (some y) none u v := by rfl

@[simp]
theorem optimalOptionDist_some_some (p : ℝ) {N : Type u} (d : N → N → ℝ) (o x y u v : N) :
    optimalOptionDist p d o x y (some u) (some v) = d u v :=
  optimalAddDist_eq_on p _ (Option.some_ne_none u) (Option.some_ne_none v)

private lemma option_cases_four {N : Type u} {o x y : N}
    (hN : ∀ w : N, w = o ∨ w = x ∨ w = y) (w : Option N) :
    w = some o ∨ w = some x ∨ w = some y ∨ w = none := by
  cases w with
  | none => exact Or.inr (Or.inr (Or.inr rfl))
  | some w' => rcases hN w' with rfl | rfl | rfl
               exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]

/-- `optimalOptionDist p d o x y` is a `p`-metric on `Option N` under `StrictTrianglePMetric3`
(`prop:optimalAddPoint`, `thm:isomAmen`). -/
theorem isPMetric_optimalOptionDist {p : ℝ} {N : Type u} {d : N → N → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : N} (hstrict : StrictTrianglePMetric3 p d o x y)
    (hN : ∀ w : N, w = o ∨ w = x ∨ w = y) :
    Metric.IsPMetric p (optimalOptionDist p d o x y) := by
  let dOpt : Option N → Option N → ℝ := fun a b ↦ match a, b with
    | some a', some b' => d a' b' | _, _ => 0
  have hstrict' : StrictTrianglePMetric3 p dOpt (some o) (some x) (some y) :=
    (strictTrianglePMetric3_iff p dOpt _ _ _).mpr hstrict
  change Metric.IsPMetric p (optimalAddDist p dOpt (some o) (some x) (some y) none)
  refine isPMetric_optimalAddDist_aux hd.pos hd.le_one
    (fun u v _ _ ↦ by cases u <;> cases v <;> simp_all [dOpt, hd.nonneg])
    (fun u v _ _ ↦ by cases u <;> cases v <;> simp_all [dOpt, hd.eq_zero_iff])
    (fun u v _ _ ↦ by cases u <;> cases v <;> simp_all [dOpt, hd.symm])
    (fun u v w _ _ _ ↦ by cases u <;> cases v <;> cases w <;> simp_all [dOpt, hd.rpow_triangle])
    hstrict' ⟨(Option.some_ne_none o).symm, (Option.some_ne_none x).symm,
      (Option.some_ne_none y).symm⟩ (option_cases_four hN)

/-- Exact norm formula on `(Option N, optimalOptionDist p d o x y)`. -/
theorem norm_optimalOptionDist_rpow_eq {p : ℝ} {N : Type u} {d : N → N → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : N} (hstrict : StrictTrianglePMetric3 p d o x y)
    (hN : ∀ w : N, w = o ∨ w = x ∨ w = y) (a b : ℝ) :
    ‖a • (LipschitzFreeP.delta (some x) :
          LipschitzFreeP p (optimalOptionDist p d o x y) (some o)) +
        b • (LipschitzFreeP.delta (some y) :
          LipschitzFreeP p (optimalOptionDist p d o x y) (some o))‖ ^ p =
      threePointAuxBound p (d x o) (d y o) (d x y) a b := by
  have hd' := isPMetric_optimalOptionDist hd hstrict hN
  obtain ⟨hx0, hy0, hxy0⟩ := hstrict.ne hd
  have hx : some x ≠ (some o : Option N) := fun h ↦ hx0 (Option.some.inj h)
  have hy : some y ≠ (some o : Option N) := fun h ↦ hy0 (Option.some.inj h)
  have hxy : some x ≠ (some y : Option N) := fun h ↦ hxy0 (Option.some.inj h)
  simpa using norm_optimalAddDist_rpow_eq_aux hd' hx hy (Option.some_ne_none o).symm hxy
    (Option.some_ne_none x) (Option.some_ne_none y) (option_cases_four hN)
    (by rw [optimalOptionDist_def, optimalAddDist_o_z p _ (Option.some_ne_none o).symm,
          rpow_inv_rpow hd.pos.ne' (by linarith [hstrict.1])]; simp)
    (by rw [optimalOptionDist_def, optimalAddDist_x_z p _ (Option.some_ne_none x).symm hx,
          rpow_inv_rpow hd.pos.ne' (by linarith [hstrict.2.1])]; simp)
    (by rw [optimalOptionDist_def, optimalAddDist_y_z p _ (Option.some_ne_none y).symm hy hxy.symm,
          rpow_inv_rpow hd.pos.ne' (by linarith [hstrict.2.2])]; simp) a b

private lemma norm_threePoint_eq_finset {p : ℝ} {N : Type u} {d : N → N → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : N} (hN : ∀ w : N, w = o ∨ w = x ∨ w = y) (a b : ℝ) :
    ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p d o) +
        b • (LipschitzFreeP.delta y : LipschitzFreeP p d o)‖ =
      ‖a • (LipschitzFreeP.delta ⟨x, mem_insert_of_mem o (mem_insert x {y})⟩ :
          LipschitzFreeP p (subDist d ({o, x, y} : Set N)) ⟨o, mem_insert o {x, y}⟩) +
        b • (LipschitzFreeP.delta
          ⟨y, mem_insert_of_mem o (mem_insert_of_mem x (mem_singleton y))⟩ :
          LipschitzFreeP p (subDist d ({o, x, y} : Set N)) ⟨o, mem_insert o {x, y}⟩)‖ := by
  have hpow := congrArg (· ^ (1 / p))
    ((twoPointsFormula_of_eq_mul hd hN a b).trans (twoPointsFormula_finset_mul hd o x y a b).symm)
  simpa [← Real.rpow_mul ((LipschitzFreeP.isPBanachSpace (o := o) hd).norm_nonneg _),
    ← Real.rpow_mul ((LipschitzFreeP.isPBanachSpace
      (o := (⟨o, mem_insert o {x, y}⟩ : ({o, x, y} : Set N))) (hd.restrict _)).norm_nonneg _),
    hd.pos.ne'] using hpow

private lemma amenConst_univ_eq_one {p : ℝ} {N : Type u} [Nontrivial N] {d : N → N → ℝ}
    (hd : Metric.IsPMetric p d) (hNfin : Finite N) : amenConst p d Set.univ = 1 := by
  obtain ⟨o⟩ := (inferInstance : Nonempty N)
  have ham : IsPAmenableWith p d Set.univ 1 :=
    (isPAmenableWith_iff_forall_deltaSum_of_finite hd (mem_univ o)).mpr ⟨zero_le_one, fun a _ ↦ by
      let e : N ≃ (Set.univ : Set N) :=
        ⟨fun w ↦ ⟨w, trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
      have heq := norm_deltaSum_eq_of_isometry hd (hd.restrict Set.univ) e (fun _ _ ↦ rfl) o
        (a := a) (Set.toFinite _)
      rw [one_mul, ← heq]; exact le_of_eq (congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl))⟩
  have hnt : (Set.univ : Set N).Nontrivial :=
    let ⟨u, v, huv⟩ := exists_pair_ne N; ⟨u, mem_univ u, v, mem_univ v, huv⟩
  exact le_antisymm (amenConst_le_of_isPAmenableWith ham) (one_le_amenConst hnt ⟨1, ham⟩)

private lemma absAmenSpace_eq_of_le {p : ℝ} {N : Type u} {d : N → N → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hle : ∀ (M' : Type u) (dM' : M' → M' → ℝ) (ι : N → M'),
      Metric.IsPMetric p dM' → Function.Injective ι → (∀ u v, dM' (ι u) (ι v) = d u v) →
      amenConst p dM' (Set.range ι) ≤ C)
    (hmem : ∃ (M' : Type u) (dM' : M' → M' → ℝ) (ι : N → M'),
      Metric.IsPMetric p dM' ∧ Function.Injective ι ∧ (∀ u v, dM' (ι u) (ι v) = d u v) ∧
        amenConst p dM' (Set.range ι) = C) :
    absAmenSpace p p d = C := by
  rw [absAmenSpace_def]
  exact le_antisymm
    (Real.sSup_le (by rintro r ⟨M', dM', ι, hdM', hι, hdι, rfl⟩; exact hle M' dM' ι hdM' hι hdι)
      hC0)
    (le_csSup ⟨C, by rintro r ⟨M', dM', ι, hdM', hι, hdι, rfl⟩; exact hle M' dM' ι hdM' hι hdι⟩
      (by rcases hmem with ⟨M', dM', ι, hdM', hι, hdι, heq⟩
          exact ⟨M', dM', ι, hdM', hι, hdι, heq.symm⟩))

private lemma amenConst_le_of_fourPoint_le {p C : ℝ} {N : Type u}
    {d : N → N → ℝ} (hd : Metric.IsPMetric p d) {o x y : N} (hx : x ≠ o) (hy : y ≠ o)
    (hxy : x ≠ y) (hN : ∀ w : N, w = o ∨ w = x ∨ w = y) (h1C : 1 ≤ C)
    (h4 : ∀ (F : Type u) (dF : F → F → ℝ) (_ : Metric.IsPMetric p dF)
      {oF xF yF zF : F} (_ : xF ≠ oF) (_ : yF ≠ oF) (_ : zF ≠ oF)
      (_ : xF ≠ yF) (_ : zF ≠ xF) (_ : zF ≠ yF)
      (_ : ∀ w : F, w = oF ∨ w = xF ∨ w = yF ∨ w = zF)
      (_ : dF xF oF = d x o) (_ : dF yF oF = d y o) (_ : dF xF yF = d x y) (a b : ℝ),
      ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p d o) +
          b • (LipschitzFreeP.delta y : LipschitzFreeP p d o)‖ ≤
        C * ‖a • (LipschitzFreeP.delta xF : LipschitzFreeP p dF oF) +
          b • (LipschitzFreeP.delta yF : LipschitzFreeP p dF oF)‖) :
    ∀ (M' : Type u) (dM' : M' → M' → ℝ) (ι : N → M'),
      Metric.IsPMetric p dM' → Function.Injective ι →
      (∀ u v : N, dM' (ι u) (ι v) = d u v) → amenConst p dM' (Set.range ι) ≤ C := by
  intro M' dM' ι hdM' hι hdι
  have _ : Finite N := finite_of_four_eq o x y y fun w ↦ (hN w).imp_right (Or.imp_right Or.inl)
  let N' : Set M' := Set.range ι; let o' := ι o; let x' := ι x; let y' := ι y
  have ho' : o' ∈ N' := ⟨o, rfl⟩; have hN'fin : N'.Finite := Set.finite_range ι
  have _ : Finite N' := hN'fin
  have hx' : x' ≠ o' := fun h ↦ hx (hι h)
  have hy' : y' ≠ o' := fun h ↦ hy (hι h)
  have hxy' : x' ≠ y' := fun h ↦ hxy (hι h)
  have hN'_eq : N' = {o', x', y'} := by
    ext w; simp only [N', Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ by rcases hN u with rfl | rfl | rfl <;> simp [← hu, o', x', y'],
      by rintro (rfl | rfl | rfl); exacts [⟨o, rfl⟩, ⟨x, rfl⟩, ⟨y, rfl⟩]⟩
  have hN'3 : N'.ncard = 3 := by
    rw [hN'_eq, ncard_insert_of_notMem (by simp [hx'.symm, hy'.symm]), ncard_pair hxy']
  rcases Set.eq_empty_or_nonempty (N'ᶜ : Set M') with hemp | hne
  · have hNu : N' = Set.univ := compl_empty_iff.mp hemp
    have _ : Finite M' := finite_univ_iff.mp (hNu ▸ hN'fin)
    have _ : Nontrivial M' := ⟨⟨x', o', hx'⟩⟩
    change amenConst p dM' N' ≤ C; rw [hNu, amenConst_univ_eq_one hdM' inferInstance]; exact h1C
  · refine amenConst_le_of_isPAmenableWith
      ((isPAmenableWith_iff_forall_deltaSum_of_finite hdM' ho').mpr ⟨by linarith, fun a ha ↦ ?_⟩)
    have ha_pair : ∀ w : M', w ≠ o' → w ≠ x' → w ≠ y' → a w = 0 := fun w _ _ _ ↦
      ha w fun hw ↦ by rw [hN'_eq] at hw; rcases hw with rfl | rfl | rfl <;> tauto
    have hN'_norm := norm_deltaSum_equiv_pair hd (hdM'.restrict N') (Equiv.ofInjective ι hι) hdι
      o x y hx hy hxy ⟨o', ho'⟩ (Subtype.ext rfl) (a x') (a y') rfl rfl
      (f := fun u : N' ↦ a u.1) fun w hwo hwx hwy ↦ ha_pair w.1 (fun h ↦ hwo (Subtype.ext h))
        (fun h ↦ hwx (Subtype.ext h)) (fun h ↦ hwy (Subtype.ext h))
    have hfour : ∀ (F : Set M'), F.Finite → ∀ (hNF : N' ⊆ F), (F \ N').ncard = 1 →
        ‖deltaSum p (subDist dM' N') ⟨o', ho'⟩ (fun u ↦ a u.1)‖ ≤
          C * ‖deltaSum p (subDist dM' F) ⟨o', hNF ho'⟩ (fun u ↦ a u.1)‖ := by
      intro F hFfin hNF hF1; have _ : Finite F := hFfin
      obtain ⟨z, hz_eq⟩ := ncard_eq_one.mp hF1
      have hzFN : z ∈ F \ N' := hz_eq ▸ Set.mem_singleton z
      let oF : F := ⟨o', hNF ho'⟩; let xF : F := ⟨x', hNF ⟨x, rfl⟩⟩
      let yF : F := ⟨y', hNF ⟨y, rfl⟩⟩; let zF : F := ⟨z, hzFN.1⟩
      have hxFo : xF ≠ oF := fun h ↦ hx' (congrArg Subtype.val h)
      have hyFo : yF ≠ oF := fun h ↦ hy' (congrArg Subtype.val h)
      have hxyF : xF ≠ yF := fun h ↦ hxy' (congrArg Subtype.val h)
      have hdsF := deltaSum_eq_add_of_support_pair (p := p) (subDist dM' F) (o := oF) (x := xF)
        (y := yF) hxFo hyFo hxyF (a := fun u ↦ a u.1) fun u huo hux huy ↦
          ha_pair u.1 (fun h ↦ huo (Subtype.ext h)) (fun h ↦ hux (Subtype.ext h))
            (fun h ↦ huy (Subtype.ext h))
      rw [hN'_norm, hdsF]
      exact h4 F (subDist dM' F) (hdM'.restrict F) (zF := zF) hxFo hyFo
        (fun h ↦ hzFN.2 ((show z = o' from congrArg Subtype.val h) ▸ ho')) hxyF
        (fun h ↦ hzFN.2 ((show z = x' from congrArg Subtype.val h) ▸ ⟨x, rfl⟩))
        (fun h ↦ hzFN.2 ((show z = y' from congrArg Subtype.val h) ▸ ⟨y, rfl⟩))
        (fun ⟨w, hwF⟩ ↦ by
          by_cases hwN : w ∈ N'
          · rw [hN'_eq] at hwN; rcases hwN with rfl | rfl | rfl
            exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
          · have hwFN : w ∈ F \ N' := ⟨hwF, hwN⟩
            exact Or.inr (Or.inr (Or.inr (Subtype.ext (Set.mem_singleton_iff.mp (hz_eq ▸ hwFN))))))
        (hdι x o) (hdι y o) (hdι x y) (a x') (a y')
    by_cases hsmall : (N'ᶜ : Set M').encard ≤ ((N'.ncard - 2 : ℕ) : ℕ∞)
    · have hNc_fin : (N'ᶜ : Set M').Finite := finite_of_encard_le_coe hsmall
      have hNc1 : (N'ᶜ : Set M').ncard = 1 := le_antisymm
        (by have hs := hsmall; rw [hNc_fin.encard_eq_coe, hN'3] at hs; exact_mod_cast hs)
        (Nat.succ_le_of_lt ((ncard_pos hNc_fin).mpr hne))
      have hU_fin : (Set.univ : Set M').Finite := (union_compl_self N') ▸ hN'fin.union hNc_fin
      have _ : Finite M' := finite_univ_iff.mp hU_fin
      let eU : ↥(Set.univ : Set M') ≃ M' :=
        ⟨Subtype.val, fun w ↦ ⟨w, trivial⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
      have hiso := norm_deltaSum_eq_of_isometry (hdM'.restrict Set.univ) hdM' eU (fun _ _ ↦ rfl)
        ⟨o', trivial⟩ (a := fun u ↦ a u.1) (Set.toFinite _)
      have hc : deltaSum p dM' (eU ⟨o', trivial⟩) (fun y ↦ a (eU.symm y).1) =
          deltaSum p dM' o' a := deltaSum_congr_of_ne fun _ _ ↦ rfl
      rw [hc] at hiso
      exact (hfour Set.univ hU_fin (subset_univ N') (by rwa [← Set.compl_eq_univ_sdiff])).trans_eq
        (congrArg (C * ·) hiso.symm)
    · push Not at hsmall
      rw [addTooManyPoints_norm hdM' hN'fin ho' hsmall ha]
      have hS_ne : {r : ℝ | ∃ (F : Set M') (_ : F.Finite) (hNF : N' ⊆ F),
          (F \ N').ncard = N'.ncard - 2 ∧
          r = ‖deltaSum p (subDist dM' F) ⟨o', hNF ho'⟩ (fun u ↦ a u.1)‖}.Nonempty := by
        obtain ⟨T, hTM, hTenc⟩ := exists_subset_encard_eq hsmall.le
        have hs : (N' ∪ T) \ N' = T := by
          ext w; simp only [Set.mem_sdiff, Set.mem_union]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hw ↦ ⟨Or.inr hw, hTM hw⟩⟩
        exact ⟨_, N' ∪ T, hN'fin.union (finite_of_encard_eq_coe hTenc), subset_union_left,
          by rw [hs, ncard_def, hTenc, ENat.toNat_natCast], rfl⟩
      have hC_pos : 0 < C := by linarith
      rw [mul_comm]; refine (div_le_iff₀ hC_pos).mp (le_csInf hS_ne ?_)
      rintro r ⟨F, hFfin, hNF, hFcard, rfl⟩
      exact (div_le_iff₀ hC_pos).mpr ((hfour F hFfin hNF (by omega)).trans_eq (mul_comm C _))

/-- If one of the `p`-triangle inequalities among `{o, x, y}` is an equality (on a nontrivial
three-point space), then `absAmenSpace p p d = 1` (`thm:isomAmen`, `(a) → (b)`). -/
theorem absAmenSpace_eq_one_of_eq {p : ℝ} {N : Type u} [Nontrivial N] {d : N → N → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : N} (hN : ∀ w : N, w = o ∨ w = x ∨ w = y)
    (heq : d x o ^ p + d y o ^ p = d x y ^ p ∨
      d x o ^ p + d x y ^ p = d y o ^ p ∨ d y o ^ p + d x y ^ p = d x o ^ p) :
    absAmenSpace p p d = 1 := by
  have _ : Finite N := finite_of_four_eq o x y y fun w ↦ (hN w).imp_right (Or.imp_right Or.inl)
  refine absAmenSpace_eq_of_le zero_le_one ?_ ⟨N, d, id, hd, Function.injective_id,
    fun _ _ ↦ rfl, by rw [range_id, amenConst_univ_eq_one hd inferInstance]⟩
  by_cases hdist : x ≠ o ∧ y ≠ o ∧ x ≠ y
  · refine amenConst_le_of_fourPoint_le hd hdist.1 hdist.2.1 hdist.2.2 hN le_rfl
      fun F dF hdF oF xF yF zF hxF hyF hzo hxyF hzx hzy hF hdo hdy hdxy a b ↦ ?_
    rw [one_mul]
    have hC_eq : threePointAuxBound p (d x o) (d y o) (d x y) a b =
        ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p d o) +
          b • (LipschitzFreeP.delta y : LipschitzFreeP p d o)‖ ^ p := by
      rw [norm_threePoint_eq_finset hd hN]
      refine le_antisymm (threePointAuxBound_le_norm_rpow hd o x y a b) ?_
      rw [twoPointsFormula_finset_mul hd o x y a b]
      rcases heq with h | h | h
      · have hs := threePointAuxBound_sub_star p (d x o) (d y o) (d x y) a b
        rw [h, sub_self, zero_mul, sub_eq_zero] at hs; exact (min_le_left _ _).trans_eq hs.symm
      · have hs := threePointAuxBound_sub_branch_left p (d x o) (d y o) (d x y) a b
        rw [h, sub_self, zero_mul, sub_eq_zero] at hs
        exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq hs.symm
      · have hs := threePointAuxBound_sub_branch_right p (d x o) (d y o) (d x y) a b
        rw [h, sub_self, zero_mul, sub_eq_zero] at hs
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq hs.symm
    have h4 := binarySteiner_fourPoint_lb hdF hxF hyF hzo hxyF hzx.symm hzy.symm hF a b
    rw [hdo, hdy, hdxy, hC_eq] at h4
    exact (Real.rpow_le_rpow_iff ((LipschitzFreeP.isPBanachSpace (o := o) hd).norm_nonneg _)
      ((LipschitzFreeP.isPBanachSpace (o := oF) hdF).norm_nonneg _) hd.pos).mp h4
  · intro M' dM' ι hdM' _ _
    have hpair : ∃ u v : M', Set.range ι ⊆ {u, v} := by
      by_cases hxo : x = o
      · exact ⟨ι o, ι y, by rintro _ ⟨w, rfl⟩; rcases hN w with rfl | rfl | rfl <;> simp [hxo]⟩
      · by_cases hyo : y = o
        · exact ⟨ι o, ι x, by rintro _ ⟨w, rfl⟩; rcases hN w with rfl | rfl | rfl <;> simp [hyo]⟩
        · have hxy : x = y := by tauto
          exact ⟨ι o, ι y, by rintro _ ⟨w, rfl⟩; rcases hN w with rfl | rfl | rfl <;> simp [hxy]⟩
    obtain ⟨u, v, huv⟩ := hpair
    exact amenConst_le_of_isPAmenableWith (isPAmenableWith_of_ncard_le_two hdM' (finite_range ι)
      ((ncard_le_ncard huv (Set.toFinite _)).trans ((ncard_insert_le u {v}).trans (by simp))))

private lemma option_pair_witness {p : ℝ} {N : Type u} [Finite N] {d : N → N → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : N} (hx : x ≠ o) (hy : y ≠ o) (hxy : x ≠ y)
    {d' : Option N → Option N → ℝ} (hd' : Metric.IsPMetric p d')
    (hd'_some : ∀ u v : N, d' (some u) (some v) = d u v) (a b : ℝ) :
    ∃ f : Option N → ℝ, (∀ w ∉ Set.range (Option.some : N → Option N), f w = 0) ∧
      ‖deltaSum p (subDist d' (Set.range Option.some)) ⟨some o, ⟨o, rfl⟩⟩ (fun u ↦ f u.1)‖ =
        ‖a • (LipschitzFreeP.delta x : LipschitzFreeP p d o) +
          b • (LipschitzFreeP.delta y : LipschitzFreeP p d o)‖ ∧
      deltaSum p d' (some o) f =
        a • (LipschitzFreeP.delta (some x) : LipschitzFreeP p d' (some o)) +
          b • (LipschitzFreeP.delta (some y) : LipschitzFreeP p d' (some o)) := by
  classical
  let f : Option N → ℝ := fun w ↦ match w with
    | some w' => if w' = x then a else if w' = y then b else 0 | none => 0
  have hfx : f (some x) = a := by dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hfy : f (some y) = b := by
    dsimp only [f]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy.symm, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hf0 : ∀ w : Option N, w ≠ some o → w ≠ some x → w ≠ some y → f w = 0 := fun w _ hwx hwy ↦ by
    cases w with | none => rfl | some w' =>
      dsimp only [f]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg some h) hwx,
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg some h) hwy]
  refine ⟨f, by rintro (_ | w') hw; exacts [rfl, absurd ⟨w', rfl⟩ hw],
    norm_deltaSum_equiv_pair hd (hd'.restrict (Set.range Option.some))
      (Equiv.ofInjective Option.some (Option.some_injective N)) hd'_some o x y hx hy hxy
      ⟨some o, ⟨o, rfl⟩⟩ (Subtype.ext rfl) a b hfx hfy (fun w hwo hwx hwy ↦
        hf0 w.1 (fun h ↦ hwo (Subtype.ext h)) (fun h ↦ hwx (Subtype.ext h))
          (fun h ↦ hwy (Subtype.ext h))), ?_⟩
  rw [deltaSum_eq_add_of_support_pair d' (fun h ↦ hx (Option.some.inj h))
    (fun h ↦ hy (Option.some.inj h)) (fun h ↦ hxy (Option.some.inj h)) hf0, hfx, hfy]

/-- Under `StrictTrianglePMetric3`, `absAmenSpace p p d` is attained by
`(Option N, optimalOptionDist)` (`thm:isomAmen`, moreover part). -/
theorem absAmenSpace_eq_amenConst_optimalOptionDist_of_strict {p : ℝ} {N : Type u}
    {d : N → N → ℝ} (hd : Metric.IsPMetric p d) {o x y : N}
    (hN : ∀ w : N, w = o ∨ w = x ∨ w = y) (hstrict : StrictTrianglePMetric3 p d o x y) :
    absAmenSpace p p d = amenConst p (optimalOptionDist p d o x y) (Set.range Option.some) := by
  obtain ⟨hx, hy, hxy⟩ := hstrict.ne hd
  have _ : Nontrivial N := ⟨⟨x, o, hx⟩⟩
  have _ : Finite N := finite_of_four_eq o x y y fun w ↦ (hN w).imp_right (Or.imp_right Or.inl)
  let d' := optimalOptionDist p d o x y; have hd' := isPMetric_optimalOptionDist hd hstrict hN
  have h1C : 1 ≤ amenConst p d' (Set.range Option.some) := one_le_amenConst
    ⟨some x, ⟨x, rfl⟩, some o, ⟨o, rfl⟩, fun h ↦ hx (Option.some.inj h)⟩
    (exists_isPAmenableWith_of_finite hd' _)
  refine absAmenSpace_eq_of_le (by linarith) ?_ ⟨Option N, d', Option.some, hd',
    Option.some_injective N, optimalOptionDist_some_some p d o x y, rfl⟩
  refine amenConst_le_of_fourPoint_le hd hx hy hxy hN h1C
    fun F dF hdF oF xF yF zF hxF hyF hzo hxyF hzx hzy hF hdo hdy hdxy a b ↦ ?_
  obtain ⟨f, hfsupp, hdsN, hdsOpt⟩ := option_pair_witness hd hx hy hxy hd'
    (optimalOptionDist_some_some p d o x y) a b
  have hbd := norm_deltaSum_le_amenConst_mul hd' (N := Set.range Option.some)
    (mem_range_self o) (exists_isPAmenableWith_of_finite hd' _) hfsupp (Set.toFinite _)
  rw [hdsN, hdsOpt] at hbd
  have h4F := binarySteiner_fourPoint_lb hdF hxF hyF hzo hxyF hzx.symm hzy.symm hF a b
  rw [hdo, hdy, hdxy] at h4F
  have hpow := (Real.rpow_le_rpow_iff
    ((LipschitzFreeP.isPBanachSpace (o := some o) hd').norm_nonneg _)
    ((LipschitzFreeP.isPBanachSpace (o := oF) hdF).norm_nonneg _) hd.pos).mp
    (h4F.trans_eq' (norm_optimalOptionDist_rpow_eq hd hstrict hN a b).symm)
  exact hbd.trans (mul_le_mul_of_nonneg_left hpow (by linarith))

/-- Equivalence characterization of isometric `p`-amenability for three-point spaces
(`thm:isomAmen`, `(a) ↔ (b)`). -/
theorem isomAmen_iff {p : ℝ} {N : Type u} [Nontrivial N] {d : N → N → ℝ}
    (hd : Metric.IsPMetric p d) (hp1 : p < 1) {o x y : N}
    (hN : ∀ w : N, w = o ∨ w = x ∨ w = y) :
    absAmenSpace p p d = 1 ↔
      d x o ^ p + d y o ^ p = d x y ^ p ∨
        d x o ^ p + d x y ^ p = d y o ^ p ∨ d y o ^ p + d x y ^ p = d x o ^ p := by
  refine ⟨fun h1 ↦ ?_, absAmenSpace_eq_one_of_eq hd hN⟩
  by_contra hne
  have hstrict : StrictTrianglePMetric3 p d o x y := by
    rw [strictTrianglePMetric3_iff_ne hd o x y]; tauto
  obtain ⟨hx, hy, hxy⟩ := hstrict.ne hd
  have _ : Finite N := finite_of_four_eq o x y y fun w ↦ (hN w).imp_right (Or.imp_right Or.inl)
  let d' := optimalOptionDist p d o x y; have hd' := isPMetric_optimalOptionDist hd hstrict hN
  let vOpt : LipschitzFreeP p d' (some o) :=
    (1 : ℝ) • LipschitzFreeP.delta (some x) + (1 : ℝ) • LipschitzFreeP.delta (some y)
  let vN : LipschitzFreeP p d o :=
    (1 : ℝ) • LipschitzFreeP.delta x + (1 : ℝ) • LipschitzFreeP.delta y
  have hlt_rpow : ‖vOpt‖ ^ p < ‖vN‖ ^ p := by
    dsimp only [vOpt, vN]
    rw [norm_optimalOptionDist_rpow_eq hd hstrict hN 1 1, norm_threePoint_eq_finset hd hN 1 1]
    refine lt_of_le_of_ne (threePointAuxBound_le_norm_rpow hd o x y 1 1) ?_
    rw [ne_eq, threePointAuxBound_eq_norm_rpow_iff hd hp1 o x y 1 1]
    have hneq := (strictTrianglePMetric3_iff_ne hd o x y).mp hstrict
    simp [hneq.1, hneq.2.1, hneq.2.2]; norm_num
  have hpos_rpow : 0 < ‖vOpt‖ ^ p := by
    dsimp only [vOpt]; rw [norm_optimalOptionDist_rpow_eq hd hstrict hN 1 1, threePointAuxBound_def]
    have ha : 0 < (d x o ^ p + d y o ^ p - d x y ^ p) / 2 := by linarith [hstrict.1]
    have hb : 0 < (d x y ^ p + d x o ^ p - d y o ^ p) / 2 := by linarith [hstrict.2.1]
    have hc : 0 < (d x y ^ p + d y o ^ p - d x o ^ p) / 2 := by linarith [hstrict.2.2]
    positivity
  have hpb' := LipschitzFreeP.isPBanachSpace (o := some o) hd'
  have hpos_norm : 0 < ‖vOpt‖ := by
    by_contra h0
    rw [le_antisymm (not_lt.mp h0) (hpb'.norm_nonneg _), Real.zero_rpow hd.pos.ne'] at hpos_rpow
    exact lt_irrefl 0 hpos_rpow
  obtain ⟨f, hfsupp, hdsN, hdsOpt⟩ := option_pair_witness hd hx hy hxy hd'
    (optimalOptionDist_some_some p d o x y) 1 1
  have hle_am := le_amenConst_of_deltaSum hd' (N := Set.range Option.some) (mem_range_self o)
    (exists_isPAmenableWith_of_finite hd' _) hfsupp (Set.toFinite _)
    (by rw [hdsOpt]; exact hpos_norm)
  rw [hdsN, hdsOpt] at hle_am
  have hlt_norm := (Real.rpow_lt_rpow_iff (hpb'.norm_nonneg _)
    ((LipschitzFreeP.isPBanachSpace (o := o) hd).norm_nonneg _) hd.pos).mp hlt_rpow
  have h1_lt : 1 < amenConst p d' (Set.range Option.some) :=
    ((one_lt_div hpos_norm).mpr hlt_norm).trans_le hle_am
  rw [← absAmenSpace_eq_amenConst_optimalOptionDist_of_strict hd hN hstrict, h1] at h1_lt
  exact lt_irrefl 1 h1_lt

/-- Moreover part of `thm:isomAmen`: when `absAmenSpace p p d ≠ 1`, `absAmenSpace p p d` is
attained on `(Option N, optimalOptionDist p d o x y)`. -/
theorem absAmenSpace_eq_amenConst_optimalOptionDist {p : ℝ} {N : Type u} [Nontrivial N]
    {d : N → N → ℝ} (hd : Metric.IsPMetric p d) {o x y : N}
    (hN : ∀ w : N, w = o ∨ w = x ∨ w = y) (hne : absAmenSpace p p d ≠ 1) :
    absAmenSpace p p d = amenConst p (optimalOptionDist p d o x y) (Set.range Option.some) := by
  have hnot : ¬ (d x o ^ p + d y o ^ p = d x y ^ p ∨
      d x o ^ p + d x y ^ p = d y o ^ p ∨ d y o ^ p + d x y ^ p = d x o ^ p) :=
    fun heq ↦ hne (absAmenSpace_eq_one_of_eq hd hN heq)
  have hstrict : StrictTrianglePMetric3 p d o x y := by
    rw [strictTrianglePMetric3_iff_ne hd o x y]; tauto
  exact absAmenSpace_eq_amenConst_optimalOptionDist_of_strict hd hN hstrict

/-- Full statement of `thm:isomAmen`: equivalence for `absAmenSpace p p d = 1` (`0 < p < 1`)
and attainment on `(Option N, optimalOptionDist p d o x y)` when `absAmenSpace p p d ≠ 1`. -/
theorem isomAmen {p : ℝ} {N : Type u} [Nontrivial N] {d : N → N → ℝ}
    (hd : Metric.IsPMetric p d) (hp1 : p < 1) {o x y : N}
    (hN : ∀ w : N, w = o ∨ w = x ∨ w = y) :
    (absAmenSpace p p d = 1 ↔ d x o ^ p + d y o ^ p = d x y ^ p ∨
        d x o ^ p + d x y ^ p = d y o ^ p ∨ d y o ^ p + d x y ^ p = d x o ^ p) ∧
    (absAmenSpace p p d ≠ 1 →
      absAmenSpace p p d = amenConst p (optimalOptionDist p d o x y) (Set.range Option.some)) :=
  ⟨isomAmen_iff hd hp1 hN, absAmenSpace_eq_amenConst_optimalOptionDist hd hN⟩

end IsometricAmenability

end Papers.arxiv_2311_02920
