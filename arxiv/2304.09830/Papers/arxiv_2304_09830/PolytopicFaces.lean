module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksander J. Cianciara, Zachary Coleman,
   S. James Gates, Youngik Tom Lee, Ziyang Zhang, "$\cal N$=2 SUSY and the
   Hexipentisteriruncicantitruncated 7-Simplex", arXiv:2304.09830 (v2),
   https://arxiv.org/abs/2304.09830v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2304_09830.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Polytopic Faces of Permutahedra and $k$-Face Classification

This module formalizes Section 5 of `arXiv:2304.09830v2` under standard Lean axioms:
1. Euclidean permutahedron `permutahedronPoint`, `permutahedronPolytope`, exposed faces,
   factorial-product vertex cardinality, and face-partition injectivity.
2. Induced-subgraph isomorphisms for 2-block facets (`twoBlockFaceInduceIso`), order-4 hexagon
   pairs and square faces (`Fig 10–11`), and order-5 omnitruncated 5-cell facets (`Fig 12`).
3. Universal 2-face spectrum (`{4, 6}`), composition multinomial formula, and verification of the
   2-, 3-, 4-, 5-, and repaired 6-face tables (`main.tex:2117-2186`).
-/

public section

namespace Papers.arxiv_2304_09830

/-! ### 1. Geometric Permutahedron Polytope, Exposed Faces, Vertex Counts, and Injectivity -/

/-- Standard Euclidean vertex embedding of the order-$d$ permutahedron sending `σ` to its
1-based inverse position vector `x ↦ (σ⁻¹ x).val + 1`. -/
def permutahedronPoint {d : ℕ} (σ : Equiv.Perm (Fin d)) : Fin d → ℝ :=
  fun x ↦ ((σ⁻¹ x).val + 1 : ℝ)
lemma permutahedronPoint_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permutahedronPoint σ = fun x ↦ ((σ⁻¹ x).val + 1 : ℝ) := (rfl)
@[simp] lemma permutahedronPoint_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d) :
    permutahedronPoint σ x = ((σ⁻¹ x).val + 1 : ℝ) := (rfl)

/-- The vertex embedding `permutahedronPoint` is injective on `Equiv.Perm (Fin d)`. -/
theorem permutahedronPoint_injective (d : ℕ) :
    Function.Injective (permutahedronPoint (d := d)) := fun _ _ h ↦
  inv_injective <| Equiv.ext fun x ↦ Fin.ext <| by
    have hx := congrFun h x; simp only [permutahedronPoint_apply] at hx
    exact_mod_cast add_right_cancel hx

/-- The Euclidean order-$d$ permutahedron polytope as the convex hull of its $d!$ vertices. -/
def permutahedronPolytope (d : ℕ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range (permutahedronPoint (d := d)))
lemma permutahedronPolytope_def (d : ℕ) :
    permutahedronPolytope d = convexHull ℝ (Set.range (permutahedronPoint (d := d))) := (rfl)

/-- Computable decidability of `IsOrderedFinPartition` on `List (Finset (Fin d))`. -/
scoped instance instDecidablePredIsOrderedFinPartition (d : ℕ) :
    DecidablePred (IsOrderedFinPartition (d := d)) :=
  fun L ↦ decidable_of_iff _ (isOrderedFinPartition_iff L).symm

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] (L : List (Finset α)) (x : α) :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ p : Fin L.length, x ∈ L.get p := by
  induction L with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.length_cons]
    exact ⟨by rintro (h | ⟨p, hp⟩); exacts [⟨0, h⟩, ⟨p.succ, hp⟩], fun ⟨p, hp⟩ ↦ by
      cases p using Fin.cases with | zero => exact Or.inl hp | succ q => exact Or.inr ⟨q, hp⟩⟩

private noncomputable def blockIdx {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) (x : Fin d) : Fin L.length :=
  ((mem_foldr_union_iff L x).mp
    (((isOrderedFinPartition_iff L).mp hL).2.2.symm ▸ Finset.mem_univ x)).choose

private lemma mem_get_blockIdx {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) (x : Fin d) : x ∈ L.get (blockIdx hL x) :=
  ((mem_foldr_union_iff L x).mp
    (((isOrderedFinPartition_iff L).mp hL).2.2.symm ▸ Finset.mem_univ x)).choose_spec

private lemma blockIdx_eq_of_mem {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) {p : Fin L.length} {x : Fin d} (hx : x ∈ L.get p) :
    blockIdx hL x = p := by
  by_contra hne
  have hp := List.pairwise_iff_get.mp ((isOrderedFinPartition_iff L).mp hL).2.1
  exact Finset.disjoint_left.mp ((lt_or_gt_of_ne hne).elim (hp (blockIdx hL x) p)
    fun h ↦ (hp p (blockIdx hL x) h).symm) (mem_get_blockIdx hL x) hx

private lemma filter_blockIdx_eq {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) (p : Fin L.length) :
    (Finset.univ.filter fun x : Fin d ↦ blockIdx hL x = p) = L.get p :=
  Finset.ext fun _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h ▸ mem_get_blockIdx hL _, blockIdx_eq_of_mem hL⟩

private lemma mem_face_iff_blockIdx {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) (σ : Equiv.Perm (Fin d)) :
    σ ∈ permutahedronFaceVertices L ↔
      ∀ x y : Fin d, blockIdx hL x < blockIdx hL y → σ⁻¹ x < σ⁻¹ y := by
  rw [mem_permutahedronFaceVertices_iff]
  exact ⟨fun h x y hxy ↦ h _ _ hxy x (mem_get_blockIdx hL x) y (mem_get_blockIdx hL y),
    fun h _ _ _ x hx y hy ↦ h x y (by rwa [blockIdx_eq_of_mem hL hx, blockIdx_eq_of_mem hL hy])⟩

private lemma monotone_fin_eq_of_card_fiber {n : ℕ} {f g : Fin n → ℕ}
    (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ m : ℕ, (Finset.univ.filter fun k ↦ f k = m).card =
      (Finset.univ.filter fun k ↦ g k = m).card) : f = g := by
  have heq := List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
    (List.pairwise_ofFn.mpr fun _ _ h ↦ hf h.le) (List.pairwise_ofFn.mpr fun _ _ h ↦ hg h.le)
    (List.perm_iff_count.mpr fun m ↦ by simpa [List.count_ofFn] using hcard m)
  funext k; simpa using congrArg (·[k.val]?) heq

private lemma blockIdx_comp_eq_of_mem_face {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) {σ τ : Equiv.Perm (Fin d)}
    (hσ : σ ∈ permutahedronFaceVertices L) (hτ : τ ∈ permutahedronFaceVertices L) :
    ∀ k : Fin d, blockIdx hL (σ k) = blockIdx hL (τ k) := fun k ↦ Fin.ext <| congrFun (
  have hmono {π} (hπ : π ∈ permutahedronFaceVertices L) :
      Monotone (fun j : Fin d ↦ (blockIdx hL (π j)).val) := fun i j hij ↦ by
    by_contra hgt
    have h1 := (mem_face_iff_blockIdx hL π).mp hπ (π j) (π i) (Nat.lt_of_not_ge hgt)
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1; exact not_lt_of_ge hij h1
  monotone_fin_eq_of_card_fiber (hmono hσ) (hmono hτ) fun m ↦ by
    have hbij (π : Equiv.Perm (Fin d)) : (Finset.univ.filter fun j ↦
        (blockIdx hL (π j)).val = m).card =
          (Finset.univ.filter fun x ↦ (blockIdx hL x).val = m).card :=
      Finset.card_bij (fun j _ ↦ π j) (fun _ hj ↦ by simpa using hj)
        (fun _ _ _ _ h ↦ π.injective h) fun x hx ↦ ⟨π⁻¹ x, by simpa using hx, by simp⟩
    rw [hbij σ, hbij τ]) k

private noncomputable def faceSupport {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) : StrongDual ℝ (Fin d → ℝ) :=
  ∑ x : Fin d, ((blockIdx hL x).val : ℝ) • ContinuousLinearMap.proj (R := ℝ) x

private lemma exists_lt_faceSupport_of_notMem {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) {τ : Equiv.Perm (Fin d)}
    (hτ : τ ∉ permutahedronFaceVertices L) :
    ∃ τ' : Equiv.Perm (Fin d), faceSupport hL (permutahedronPoint τ) <
      faceSupport hL (permutahedronPoint τ') := by
  rw [mem_face_iff_blockIdx hL] at hτ; push Not at hτ; obtain ⟨x, y, hxy, hyx⟩ := hτ
  have hne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hxy
  have hpyx : τ⁻¹ y < τ⁻¹ x := lt_of_le_of_ne hyx fun h ↦ hne (τ⁻¹.injective h.symm)
  let τ' : Equiv.Perm (Fin d) := Equiv.swap x y * τ; refine ⟨τ', ?_⟩
  let term (z : Fin d) : ℝ := ((blockIdx hL z).val : ℝ) * permutahedronPoint τ' z -
    ((blockIdx hL z).val : ℝ) * permutahedronPoint τ z
  have hdiff : faceSupport hL (permutahedronPoint τ') - faceSupport hL (permutahedronPoint τ) =
      ∑ z : Fin d, term z := by
    simp only [faceSupport, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousLinearMap.proj_apply, ← Finset.sum_sub_distrib]; rfl
  have hrest : ∑ z ∈ (Finset.univ.erase y).erase x, term z = 0 := Finset.sum_eq_zero fun z hz ↦ by
    have hzx := (Finset.mem_erase.mp hz).1
    have hzy := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    dsimp [term]; simp [τ', mul_inv_rev, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hsum := Finset.add_sum_erase (Finset.univ.erase y) term
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
  have hsum2 := Finset.add_sum_erase Finset.univ term (Finset.mem_univ y)
  rw [hrest, add_zero] at hsum; rw [← hsum] at hsum2
  have hpos : (0 : ℝ) < (((blockIdx hL y).val : ℝ) - ((blockIdx hL x).val : ℝ)) *
      (((τ⁻¹ x).val : ℝ) - ((τ⁻¹ y).val : ℝ)) :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hxy)) (sub_pos.mpr (by exact_mod_cast hpyx))
  have halg : term y + term x = (((blockIdx hL y).val : ℝ) - ((blockIdx hL x).val : ℝ)) *
      (((τ⁻¹ x).val : ℝ) - ((τ⁻¹ y).val : ℝ)) := by
    simp only [term, permutahedronPoint_apply, τ', mul_inv_rev, Equiv.Perm.mul_apply,
      Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  linarith

/-- Every ordered partition `L` of `Fin d` indexes a nonempty vertex set
`permutahedronFaceVertices L`. -/
theorem permutahedronFaceVertices_nonempty {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) : (permutahedronFaceVertices L).Nonempty := by
  obtain ⟨σ₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Equiv.Perm (Fin d) ↦ faceSupport hL (permutahedronPoint σ)) Finset.univ_nonempty
  refine ⟨σ₀, ?_⟩; by_contra hnot
  obtain ⟨τ', hlt⟩ := exists_lt_faceSupport_of_notMem hL hnot
  exact not_lt_of_ge (hmax τ' (Finset.mem_univ τ')) hlt

private lemma exposed_convexHull_of_strict_max {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : ι → E} {F : Finset ι} {l : StrongDual ℝ E} {M : ℝ} {i₀ : ι}
    (hi₀ : i₀ ∈ F) (hF_eq : ∀ i ∈ F, l (f i) = M) (hF_lt : ∀ i ∉ F, l (f i) < M) :
    convexHull ℝ (f '' (F : Set ι)) =
      {x ∈ convexHull ℝ (Set.range f) | ∀ y ∈ convexHull ℝ (Set.range f), l y ≤ l x} := by
  classical
  have hle_all (i : ι) : l (f i) ≤ M := if hi : i ∈ F then (hF_eq i hi).le else (hF_lt i hi).le
  have hle_hull : ∀ y ∈ convexHull ℝ (Set.range f), l y ≤ M := fun y hy ↦
    convexHull_min (t := {z : E | l z ≤ M}) (by rintro _ ⟨i, rfl⟩; exact hle_all i)
      (fun a ha b hb u v hu hv huv ↦ by
        change l a ≤ M at ha; change l b ≤ M at hb; change l (u • a + v • b) ≤ M
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc u * l a + v * l b ≤ u * M + v * M :=
              add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
          _ = M := by linear_combination M * huv) hy
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x ⟨hx, hmax⟩ ↦ ?_
  · have hlx : l x = M := convexHull_min (t := {z : E | l z = M})
      (by rintro _ ⟨i, hi, rfl⟩; exact hF_eq i hi) (fun a ha b hb u v _ _ huv ↦ by
        change l a = M at ha; change l b = M at hb; change l (u • a + v • b) = M
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linear_combination u * ha + v * hb + M * huv) hx
    exact ⟨convexHull_mono (Set.image_subset_range f _) hx, fun y hy ↦ hlx ▸ hle_hull y hy⟩
  · have hM_le : M ≤ l x :=
      (hF_eq i₀ hi₀).symm ▸ hmax (f i₀) (subset_convexHull ℝ (Set.range f) ⟨i₀, rfl⟩)
    obtain ⟨κ, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose idx hidx using hz
    have hsum_eq : ∑ k : κ, w k * l (z k) = ∑ k : κ, w k * M := le_antisymm
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hidx k ▸ hle_all (idx k)) (hw0 k))
      (calc ∑ k : κ, w k * M = (∑ k : κ, w k) * M := (Finset.sum_mul _ _ M).symm
        _ = M := by rw [hw1, one_mul]
        _ ≤ l (∑ k : κ, w k • z k) := hM_le
        _ = ∑ k : κ, w k * l (z k) := by simp [map_sum])
    have hterm := (Finset.sum_eq_sum_iff_of_le fun k _ ↦
      mul_le_mul_of_nonneg_left (hidx k ▸ hle_all (idx k)) (hw0 k)).mp hsum_eq
    refine mem_convexHull_of_exists_fintype w (fun k ↦ if w k = 0 then f i₀ else z k) hw0 hw1
      (fun k ↦ ?_) (Finset.sum_congr rfl fun k _ ↦ by split_ifs with hwk <;> simp [hwk])
    split_ifs with hwk
    · exact ⟨i₀, hi₀, rfl⟩
    · have hlk : l (z k) = M := mul_left_cancel₀ hwk (hterm k (Finset.mem_univ k))
      rw [← hidx k] at hlk ⊢
      exact ⟨idx k, by by_contra hnot; exact (hF_lt (idx k) hnot).ne hlk, rfl⟩

/-- For every ordered partition `L` of `Fin d`, the convex hull of its vertex set
`permutahedronFaceVertices L` is an exposed face of `permutahedronPolytope d`. -/
theorem isExposed_convexHull_permutahedronFaceVertices {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) :
    IsExposed ℝ (permutahedronPolytope d)
      (convexHull ℝ
        (permutahedronPoint '' (permutahedronFaceVertices L : Set (Equiv.Perm (Fin d))))) := by
  intro _; obtain ⟨σ₀, hσ₀⟩ := permutahedronFaceVertices_nonempty hL
  have heq_mem {σ τ} (hσ : σ ∈ permutahedronFaceVertices L)
      (hτ : τ ∈ permutahedronFaceVertices L) :
      faceSupport hL (permutahedronPoint σ) = faceSupport hL (permutahedronPoint τ) := by
    simp only [faceSupport, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousLinearMap.proj_apply]
    conv_lhs => rw [← Equiv.sum_comp σ]
    conv_rhs => rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [permutahedronPoint_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [blockIdx_comp_eq_of_mem_face hL hσ hτ k]
  refine ⟨faceSupport hL, ?_⟩; rw [permutahedronPolytope_def]
  refine exposed_convexHull_of_strict_max hσ₀ (fun σ hσ ↦ heq_mem hσ hσ₀) fun σ hσ ↦ ?_
  obtain ⟨τ', hlt⟩ := exists_lt_faceSupport_of_notMem hL hσ
  obtain ⟨μ, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun π : Equiv.Perm (Fin d) ↦ faceSupport hL (permutahedronPoint π)) Finset.univ_nonempty
  have hμ : μ ∈ permutahedronFaceVertices L := by
    by_contra hnot; obtain ⟨ν, hν⟩ := exists_lt_faceSupport_of_notMem hL hnot
    exact not_lt_of_ge (hmax ν (Finset.mem_univ ν)) hν
  calc faceSupport hL (permutahedronPoint σ) < faceSupport hL (permutahedronPoint τ') := hlt
    _ ≤ faceSupport hL (permutahedronPoint μ) := hmax τ' (Finset.mem_univ τ')
    _ = faceSupport hL (permutahedronPoint σ₀) := heq_mem hμ hσ₀

private lemma mul_mem_face_iff_blockIdx_eq {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) {σ₀ : Equiv.Perm (Fin d)}
    (hσ₀ : σ₀ ∈ permutahedronFaceVertices L) (τ : Equiv.Perm (Fin d)) :
    τ * σ₀ ∈ permutahedronFaceVertices L ↔ ∀ x : Fin d, blockIdx hL (τ x) = blockIdx hL x := by
  refine ⟨fun h x ↦ by simpa [Equiv.Perm.mul_apply] using
      blockIdx_comp_eq_of_mem_face hL h hσ₀ (σ₀⁻¹ x), fun h ↦ (mem_face_iff_blockIdx hL _).mpr ?_⟩
  intro x y hxy; rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hx : blockIdx hL (τ⁻¹ x) = blockIdx hL x := by simpa using (h (τ⁻¹ x)).symm
  have hy : blockIdx hL (τ⁻¹ y) = blockIdx hL y := by simpa using (h (τ⁻¹ y)).symm
  exact (mem_face_iff_blockIdx hL σ₀).mp hσ₀ _ _ (by rwa [hx, hy])

/-- Vertex-cardinality formula: for every ordered partition `L` of `Fin d`,
`(permutahedronFaceVertices L).card` equals the product of `B.card.factorial` over `B ∈ L`. -/
theorem card_permutahedronFaceVertices {d : ℕ} {L : List (Finset (Fin d))}
    (hL : IsOrderedFinPartition L) :
    (permutahedronFaceVertices L).card = (L.map fun B ↦ B.card.factorial).prod := by
  obtain ⟨σ₀, hσ₀⟩ := permutahedronFaceVertices_nonempty hL
  have hmem_get {τ : Equiv.Perm (Fin d)} (hτ : ∀ x, blockIdx hL (τ x) = blockIdx hL x)
      {p : Fin L.length} {x : Fin d} (hx : x ∈ L.get p) : τ x ∈ L.get p :=
    ((blockIdx_eq_of_mem hL hx).symm.trans (hτ x).symm) ▸ mem_get_blockIdx hL (τ x)
  have hcancel (g : ∀ p : Fin L.length, Equiv.Perm (L.get p)) (x y : Fin d) (p : Fin L.length)
      (hx : x ∈ L.get p) (hy : (g p ⟨x, hx⟩).1 = y) :
      ((g (blockIdx hL y)).symm ⟨y, mem_get_blockIdx hL y⟩).1 = x := by
    have hpy : blockIdx hL y = p := hy ▸ blockIdx_eq_of_mem hL (g p ⟨x, hx⟩).2
    subst hpy; rw [show (⟨y, mem_get_blockIdx hL y⟩ : L.get (blockIdx hL y)) =
      g (blockIdx hL y) ⟨x, hx⟩ from Subtype.ext hy.symm]; simp
  let stab : (∀ p : Fin L.length, Equiv.Perm (L.get p)) ≃
      {τ : Equiv.Perm (Fin d) // ∀ x : Fin d, blockIdx hL (τ x) = blockIdx hL x} :=
    { toFun := fun g ↦ ⟨{
        toFun := fun x ↦ (g (blockIdx hL x) ⟨x, mem_get_blockIdx hL x⟩).1
        invFun := fun x ↦ ((g (blockIdx hL x)).symm ⟨x, mem_get_blockIdx hL x⟩).1
        left_inv := fun x ↦ hcancel g x _ (blockIdx hL x) (mem_get_blockIdx hL x) rfl
        right_inv := fun x ↦
          hcancel (fun p ↦ (g p).symm) x _ (blockIdx hL x) (mem_get_blockIdx hL x) rfl },
        fun x ↦ blockIdx_eq_of_mem hL (g (blockIdx hL x) ⟨x, mem_get_blockIdx hL x⟩).2⟩
      invFun := fun τ p ↦
        { toFun := fun x ↦ ⟨τ.1 x.1, hmem_get τ.2 x.2⟩
          invFun := fun x ↦
            ⟨τ.1⁻¹ x.1, hmem_get (fun z ↦ by simpa using (τ.2 (τ.1⁻¹ z)).symm) x.2⟩
          left_inv := fun _ ↦ Subtype.ext (by simp)
          right_inv := fun _ ↦ Subtype.ext (by simp) }
      left_inv := fun g ↦ funext fun p ↦ Equiv.ext fun ⟨x, hx⟩ ↦ by
        have hb := blockIdx_eq_of_mem hL hx; subst hb; rfl
      right_inv := fun _ ↦ Subtype.ext <| Equiv.ext fun _ ↦ rfl }
  let e : {τ : Equiv.Perm (Fin d) // ∀ x : Fin d, blockIdx hL (τ x) = blockIdx hL x} ≃
      permutahedronFaceVertices L :=
    { toFun := fun τ ↦ ⟨τ.1 * σ₀, (mul_mem_face_iff_blockIdx_eq hL hσ₀ τ.1).mpr τ.2⟩
      invFun := fun σ ↦
        ⟨σ.1 * σ₀⁻¹, (mul_mem_face_iff_blockIdx_eq hL hσ₀ (σ.1 * σ₀⁻¹)).mp (by simp)⟩
      left_inv := fun _ ↦ Subtype.ext (by group), right_inv := fun _ ↦ Subtype.ext (by group) }
  have hcard := Fintype.card_congr (stab.trans e).symm
  rw [Fintype.card_coe, Fintype.card_pi] at hcard
  simp only [Fintype.card_perm, Fintype.card_coe] at hcard
  rw [hcard]; conv_rhs => rw [← List.ofFn_get L, List.map_ofFn]
  exact List.prod_ofFn.symm

/-- Injectivity of `permutahedronFaceVertices` on ordered partitions of `Fin d`: distinct ordered
partitions determine distinct permutahedron face vertex sets. -/
theorem permutahedronFaceVertices_injective {d : ℕ} {L₁ L₂ : List (Finset (Fin d))}
    (hL₁ : IsOrderedFinPartition L₁) (hL₂ : IsOrderedFinPartition L₂)
    (heq : permutahedronFaceVertices L₁ = permutahedronFaceVertices L₂) : L₁ = L₂ := by
  have hlt_face {L : List (Finset (Fin d))} (hL : IsOrderedFinPartition L) (x y : Fin d) :
      blockIdx hL x < blockIdx hL y ↔ ∀ σ ∈ permutahedronFaceVertices L, σ⁻¹ x < σ⁻¹ y := by
    refine ⟨fun hlt σ hσ ↦ (mem_face_iff_blockIdx hL σ).mp hσ x y hlt, fun hall ↦ ?_⟩
    obtain ⟨σ₀, hσ₀⟩ := permutahedronFaceVertices_nonempty hL
    by_cases hxy : x = y
    · subst hxy; exact absurd (hall σ₀ hσ₀) (lt_irrefl _)
    · rcases lt_trichotomy (blockIdx hL x) (blockIdx hL y) with hlt | heq' | hgt
      · exact hlt
      · have hswap : Equiv.swap x y * σ₀ ∈ permutahedronFaceVertices L := by
          rw [mul_mem_face_iff_blockIdx_eq hL hσ₀]; intro z
          by_cases hzx : z = x
          · subst hzx; simpa using heq'.symm
          · by_cases hzy : z = y
            · subst hzy; simpa using heq'
            · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]
        have h2 := hall (Equiv.swap x y * σ₀) hswap
        simp only [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_left,
          Equiv.swap_apply_right] at h2; exact absurd ((hall σ₀ hσ₀).trans h2) (lt_irrefl _)
      · exact absurd ((hall σ₀ hσ₀).trans ((mem_face_iff_blockIdx hL σ₀).mp hσ₀ y x hgt))
          (lt_irrefl _)
  have hlt_iff (x y : Fin d) : blockIdx hL₁ x < blockIdx hL₁ y ↔
      blockIdx hL₂ x < blockIdx hL₂ y := by rw [hlt_face hL₁, hlt_face hL₂, heq]
  have heq_iff (x y : Fin d) : blockIdx hL₁ x = blockIdx hL₁ y ↔
      blockIdx hL₂ x = blockIdx hL₂ y := by
    constructor <;> intro h <;> apply le_antisymm <;> rw [← not_lt] <;> [rw [← hlt_iff, h];
      rw [← hlt_iff, h]; rw [hlt_iff, h]; rw [hlt_iff, h]] <;> exact lt_irrefl _
  have hsurj {L : List (Finset (Fin d))} (hL : IsOrderedFinPartition L) :
      Function.Surjective (blockIdx hL) := fun p ↦
    let ⟨x, hx⟩ := ((isOrderedFinPartition_iff L).mp hL).1 (L.get p) (L.get_mem p)
    ⟨x, blockIdx_eq_of_mem hL hx⟩
  have hlen : L₁.length = L₂.length := by
    let f : Fin L₁.length → Fin L₂.length := fun p ↦ blockIdx hL₂ (hsurj hL₁ p).choose
    let g : Fin L₂.length → Fin L₁.length := fun q ↦ blockIdx hL₁ (hsurj hL₂ q).choose
    simpa [Fintype.card_fin] using Fintype.card_congr ⟨f, g,
      fun p ↦ ((heq_iff _ _).mpr (hsurj hL₂ (f p)).choose_spec).trans (hsurj hL₁ p).choose_spec,
      fun q ↦ ((heq_iff _ _).mp (hsurj hL₁ (g q)).choose_spec).trans (hsurj hL₂ q).choose_spec⟩
  have hb_val (x : Fin d) : (blockIdx hL₁ x).val = (blockIdx hL₂ x).val := by
    rw [← Fin.card_Iio (blockIdx hL₁ x), ← Fin.card_Iio (blockIdx hL₂ x)]
    refine Finset.card_bij (fun p _ ↦ blockIdx hL₂ (hsurj hL₁ p).choose)
      (fun p hp ↦ Finset.mem_Iio.mpr ((hlt_iff _ x).mp
        ((hsurj hL₁ p).choose_spec.symm ▸ Finset.mem_Iio.mp hp)))
      (fun p₁ _ p₂ _ h ↦ (hsurj hL₁ p₁).choose_spec.symm.trans
        (((heq_iff _ _).mpr h).trans (hsurj hL₁ p₂).choose_spec))
      fun q hq ↦ ⟨blockIdx hL₁ (hsurj hL₂ q).choose, Finset.mem_Iio.mpr ((hlt_iff _ x).mpr
        ((hsurj hL₂ q).choose_spec.symm ▸ Finset.mem_Iio.mp hq)),
        ((heq_iff _ _).mp (hsurj hL₁ _).choose_spec).trans (hsurj hL₂ q).choose_spec⟩
  refine List.ext_get hlen fun i hi₁ hi₂ ↦ ?_
  rw [← filter_blockIdx_eq hL₁ ⟨i, hi₁⟩, ← filter_blockIdx_eq hL₂ ⟨i, hi₂⟩]
  ext x; simp [Fin.ext_iff, hb_val]

/-! ### 2. Induced Subgraphs of 2-Block Facets, Order-4 Hexagons/Squares, and Order-5 Facets -/

/-- Every proper nonempty subset `A ⊂ Fin d` defines a 2-block ordered partition `[A, Aᶜ]`. -/
theorem isOrderedFinPartition_pair_compl {d : ℕ} {A : Finset (Fin d)}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) : IsOrderedFinPartition [A, Aᶜ] := by
  rw [isOrderedFinPartition_iff]
  refine ⟨fun B hB ↦ ?_, by simp [disjoint_compl_right], by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl <;> assumption

private lemma twoBlock_mem_iff_map_first {d m : ℕ} {A : Finset (Fin d)}
    (hA : A.card = m) (hm_le : m ≤ d) (σ : Equiv.Perm (Fin d)) :
    σ ∈ permutahedronFaceVertices [A, Aᶜ] ↔ ∀ j : Fin d, j.val < m → σ j ∈ A := by
  have hcf : (Finset.univ.filter fun j : Fin d ↦ j.val < m).card = m := by
    conv_rhs => rw [← Finset.card_range m]
    exact Finset.card_bij (fun j _ ↦ j.val)
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans_le hm_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  rw [mem_permutahedronFaceVertices_iff]; refine ⟨fun h j hj ↦ ?_, fun h p q hpq x hx y hy ↦ ?_⟩
  · by_contra hnot
    have hc := Finset.card_le_card (s := A.map σ.symm.toEmbedding)
      (t := Finset.Iio j) fun _ hk ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hk
        simpa using h ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp) x hx (σ j) (Finset.mem_compl.mpr hnot)
    rw [Finset.card_map, hA, Fin.card_Iio] at hc; omega
  · have hp0 : p = ⟨0, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
    have hq1 : q = ⟨1, by simp⟩ := Fin.ext (by have := p.isLt; have := q.isLt; simp at *; omega)
    subst hp0; subst hq1; change x ∈ A at hx; change y ∈ Aᶜ at hy
    have himg : (Finset.univ.filter fun j : Fin d ↦ j.val < m).map σ.toEmbedding = A :=
      Finset.eq_of_subset_of_card_le (fun _ hz ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hz; exact h j (Finset.mem_filter.mp hj).2)
        (by rw [Finset.card_map, hcf, hA])
    have hkx : (σ⁻¹ x).val < m := by
      rw [← himg] at hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
      simpa using (Finset.mem_filter.mp hj).2
    have hky : m ≤ (σ⁻¹ y).val := le_of_not_gt fun hlt ↦
      Finset.mem_compl.mp hy (by simpa using h (σ⁻¹ y) hlt)
    exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le hkx hky)

private def sumRestrict {α β : Type*} (π : Equiv.Perm (α ⊕ β))
    (hL : ∀ a, (π (Sum.inl a)).isLeft) (hR : ∀ b, (π (Sum.inr b)).isRight) :
    { p : Equiv.Perm α × Equiv.Perm β // p.1.sumCongr p.2 = π } :=
  let gL (a : α) : α := match π (Sum.inl a) with | Sum.inl c => c | Sum.inr _ => a
  let gR (b : β) : β := match π (Sum.inr b) with | Sum.inr d => d | Sum.inl _ => b
  let iL (c : α) : α := match π.symm (Sum.inl c) with | Sum.inl a => a | Sum.inr _ => c
  let iR (d : β) : β := match π.symm (Sum.inr d) with | Sum.inr b => b | Sum.inl _ => d
  have h1 (a) : Sum.inl (gL a) = π (Sum.inl a) := by
    cases ha : π (Sum.inl a) with
    | inl _ => simp [gL, ha] | inr _ => have := hL a; rw [ha] at this; cases this
  have h2 (b) : Sum.inr (gR b) = π (Sum.inr b) := by
    cases hb : π (Sum.inr b) with
    | inr _ => simp [gR, hb] | inl _ => have := hR b; rw [hb] at this; cases this
  have hiL (c) : Sum.inl (iL c) = π.symm (Sum.inl c) := by
    cases hc : π.symm (Sum.inl c) with
    | inl _ => simp [iL, hc] | inr b => have := h2 b; rw [← hc] at this; simp at this
  have hiR (d) : Sum.inr (iR d) = π.symm (Sum.inr d) := by
    cases hd : π.symm (Sum.inr d) with
    | inr _ => simp [iR, hd] | inl a => have := h1 a; rw [← hd] at this; simp at this
  ⟨({ toFun := gL, invFun := iL
      left_inv := fun a ↦ Sum.inl.inj (by rw [hiL, h1]; exact π.symm_apply_apply _)
      right_inv := fun c ↦ Sum.inl.inj (by rw [h1, hiL]; exact π.apply_symm_apply _) },
    { toFun := gR, invFun := iR
      left_inv := fun b ↦ Sum.inr.inj (by rw [hiR, h2]; exact π.symm_apply_apply _)
      right_inv := fun d ↦ Sum.inr.inj (by rw [h2, hiR]; exact π.apply_symm_apply _) }),
   by ext s; cases s with | inl a => exact h1 a | inr b => exact h2 b⟩

/-- Induced-subgraph isomorphism of any 2-block facet `[A, Aᶜ]` (`A.card = m`, `Aᶜ.card = n`,
`m + n = d`) of `permutahedronGraph d` with the Cartesian box product
`permutahedronGraph m □ permutahedronGraph n`. -/
def twoBlockFaceInduceIso {d m n : ℕ} (hd : m + n = d) {A : Finset (Fin d)} (hA : A.card = m) :
    (permutahedronGraph d).induce
      (permutahedronFaceVertices [A, Aᶜ] : Set (Equiv.Perm (Fin d))) ≃g
      (permutahedronGraph m □ permutahedronGraph n) := by
  have hAc : Aᶜ.card = n := by
    have h := Finset.card_add_card_compl A; rw [Fintype.card_fin, hA] at h; omega
  let eA : Fin m ≃ (A : Set (Fin d)) := (A.orderIsoOfFin hA).toEquiv
  let eB : Fin n ≃ ((A : Set (Fin d))ᶜ : Set (Fin d)) :=
    (Aᶜ.orderIsoOfFin hAc).toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ by simp)
  let eIdx : Fin m ⊕ Fin n ≃ Fin d := finSumFinEquiv.trans (finCongr hd)
  let eBlk : Fin m ⊕ Fin n ≃ Fin d :=
    (eA.sumCongr eB).trans (Equiv.Set.sumCompl (A : Set (Fin d)))
  have he1 (i : Fin m) : eIdx (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext rfl
  have he2 (j : Fin n) : eIdx (Sum.inr j) = ⟨m + j.val, by omega⟩ := Fin.ext rfl
  have hbi1 (i : Fin m) : eBlk (Sum.inl i) = (eA i).1 := rfl
  have hbi2 (j : Fin n) : eBlk (Sum.inr j) = (eB j).1 := rfl
  have hmemR {σ : Equiv.Perm (Fin d)} (hσ : ∀ j : Fin d, j.val < m → σ j ∈ A) :
      ∀ j : Fin n, σ (eIdx (Sum.inr j)) ∉ A := by
    let fL : Fin m ↪ Fin d := ⟨fun i ↦ σ (eIdx (Sum.inl i)),
      σ.injective.comp (eIdx.injective.comp Sum.inl_injective)⟩
    have himg : Finset.univ.map fL = A :=
      Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz; exact hσ _ i.isLt)
        (by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hA])
    intro j hm; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (himg.symm ▸ hm)
    exact absurd (eIdx.injective (σ.injective hi)) (by simp)
  let toP (σ : Equiv.Perm (Fin d)) (hσ : σ ∈ permutahedronFaceVertices [A, Aᶜ]) :=
    have hL' := (twoBlock_mem_iff_map_first hA (by omega) σ).mp hσ
    sumRestrict ((eIdx.trans σ).trans eBlk.symm)
      (fun i ↦ by
        change (eBlk.symm (σ (eIdx (Sum.inl i)))).isLeft
        have : eBlk (Sum.inl (eA.symm ⟨σ (eIdx (Sum.inl i)), hL' _ i.isLt⟩)) =
            σ (eIdx (Sum.inl i)) := by rw [hbi1, eA.apply_symm_apply]
        rw [← this, eBlk.symm_apply_apply]; rfl)
      (fun j ↦ by
        change (eBlk.symm (σ (eIdx (Sum.inr j)))).isRight
        have : eBlk (Sum.inr (eB.symm ⟨σ (eIdx (Sum.inr j)), by simpa using hmemR hL' j⟩)) =
            σ (eIdx (Sum.inr j)) := by rw [hbi2, eB.apply_symm_apply]
        rw [← this, eBlk.symm_apply_apply]; rfl)
  let F : Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →
      (permutahedronFaceVertices [A, Aᶜ] : Set (Equiv.Perm (Fin d))) := fun p ↦
    ⟨(eIdx.symm.trans (p.1.sumCongr p.2)).trans eBlk, Finset.mem_coe.mpr <|
      (twoBlock_mem_iff_map_first hA (by omega) _).mpr fun j hj ↦ by
        rw [show j = eIdx (Sum.inl ⟨j.val, hj⟩) from Fin.ext rfl]
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply,
          Sum.map_inl, hbi1]; exact (eA _).2⟩
  have hsc : Function.Injective fun x : Equiv.Perm (Fin m) × Equiv.Perm (Fin n) ↦
      x.1.sumCongr x.2 := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext
    (Equiv.ext fun x ↦ by simpa using congrArg (· (Sum.inl x)) h)
    (Equiv.ext fun x ↦ by simpa using congrArg (· (Sum.inr x)) h)
  let φ : (permutahedronFaceVertices [A, Aᶜ] : Set (Equiv.Perm (Fin d))) ≃
      Equiv.Perm (Fin m) × Equiv.Perm (Fin n) :=
    { toFun := fun σ ↦ (toP σ.1 (Finset.mem_coe.mp σ.2)).1, invFun := F
      left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        simpa [F] using congrArg (fun π ↦ eBlk (π (eIdx.symm x)))
          (toP σ (Finset.mem_coe.mp hσ)).2
      right_inv := fun p ↦ hsc <|
        ((toP (F p).1 (Finset.mem_coe.mp (F p).2)).2).trans (by ext s; simp [F]) }
  refine ⟨φ, fun {u v} ↦ ?_⟩
  obtain ⟨p, rfl⟩ := φ.symm.surjective u; obtain ⟨q, rfl⟩ := φ.symm.surjective v
  have hφs (x : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) : (φ.symm x).1 = (F x).1 := rfl
  have hmul : (F p).1⁻¹ * (F q).1 = eIdx.permCongr ((p.1⁻¹ * q.1).sumCongr (p.2⁻¹ * q.2)) := by
    ext k; simp [F, Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.Perm.inv_def]
  have hpc (a b : Fin d) :
      eIdx.symm.permCongr (Equiv.swap a b) = Equiv.swap (eIdx.symm a) (eIdx.symm b) := by
    ext x; simp only [Equiv.permCongr_apply, Equiv.swap_apply_def, Equiv.symm_apply_eq]
    split_ifs <;> simp
  have hstep (r : Fin (d - 1)) : (F q).1 = (F p).1 * adjacentSwap r ↔
      (p.1⁻¹ * q.1).sumCongr (p.2⁻¹ * q.2) = eIdx.symm.permCongr (adjacentSwap r) := by
    rw [← inv_mul_eq_iff_eq_mul, hmul]
    exact ⟨fun h ↦ by
        have h' := congrArg eIdx.symm.permCongr h
        rwa [← Equiv.permCongr_symm, Equiv.symm_apply_apply] at h',
      fun h ↦ by
        have h' := congrArg eIdx.permCongr h
        rwa [← Equiv.permCongr_symm, Equiv.apply_symm_apply] at h'⟩
  simp only [Equiv.apply_symm_apply, SimpleGraph.boxProd_adj, SimpleGraph.induce_adj,
    permutahedronGraph_adj, hφs]; simp_rw [hstep]
  have he1s (k : ℕ) (hk : k < m) : eIdx.symm ⟨k, by omega⟩ = Sum.inl ⟨k, hk⟩ :=
    eIdx.symm_apply_eq.mpr (he1 ⟨k, hk⟩).symm
  have he2s (k : ℕ) (hk : k < n) : eIdx.symm ⟨m + k, by omega⟩ = Sum.inr ⟨k, hk⟩ :=
    eIdx.symm_apply_eq.mpr (he2 ⟨k, hk⟩).symm
  constructor
  · rintro (⟨⟨i, hq1⟩, h2⟩ | ⟨⟨j, hq2⟩, h1⟩)
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      rw [adjacentSwap_def, hpc, he1s i.val (by omega), he1s (i.val + 1) (by omega),
        hq1, ← h2, inv_mul_cancel, inv_mul_cancel_left, adjacentSwap_def]
      ext x; cases x <;> simp [Equiv.swap_apply_def]
    · refine ⟨⟨m + j.val, by omega⟩, ?_⟩
      have he_r : eIdx.symm ⟨↑(⟨m + j.val, by omega⟩ : Fin (d - 1)) + 1, by omega⟩ =
          Sum.inr ⟨j.val + 1, by omega⟩ := by
        simpa [Nat.add_assoc] using he2s (j.val + 1) (by omega)
      rw [adjacentSwap_def, hpc,
        show eIdx.symm ⟨↑(⟨m + j.val, by omega⟩ : Fin (d - 1)), by omega⟩ =
          Sum.inr ⟨j.val, by omega⟩ from he2s j.val (by omega),
        he_r, hq2, ← h1, inv_mul_cancel, inv_mul_cancel_left, adjacentSwap_def]
      ext x; cases x <;> simp [Equiv.swap_apply_def]
  · rintro ⟨r, hr⟩; rw [adjacentSwap_def, hpc] at hr
    by_cases hr1 : r.val + 1 < m
    · rw [he1s r.val (by omega), he1s (r.val + 1) hr1, show Equiv.swap (Sum.inl ⟨r.val, by omega⟩)
          (Sum.inl ⟨r.val + 1, hr1⟩) =
        (adjacentSwap (d := m) ⟨r.val, by omega⟩).sumCongr (1 : Equiv.Perm (Fin n)) from by
          ext x; cases x <;> simp [adjacentSwap_def, Equiv.swap_apply_def]] at hr
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hsc hr)
      exact Or.inl ⟨⟨⟨r.val, by omega⟩, inv_mul_eq_iff_eq_mul.mp h1⟩, inv_mul_eq_one.mp h2⟩
    · by_cases hreq : r.val + 1 = m
      · have hinr : eIdx.symm ⟨r.val + 1, by omega⟩ = Sum.inr ⟨0, by omega⟩ :=
          eIdx.symm_apply_eq.mpr ((he2 ⟨0, by omega⟩).trans (Fin.ext (by dsimp; omega))).symm
        have hc := congrArg (· (Sum.inr ⟨0, by omega⟩)) hr
        rw [he1s r.val (by omega), hinr, Equiv.swap_apply_right] at hc; cases hc
      · have hinr0 : eIdx.symm ⟨r.val, by omega⟩ = Sum.inr ⟨r.val - m, by omega⟩ :=
          eIdx.symm_apply_eq.mpr ((he2 _).trans (Fin.ext (by dsimp; omega))).symm
        have hinr1 : eIdx.symm ⟨r.val + 1, by omega⟩ = Sum.inr ⟨r.val - m + 1, by omega⟩ :=
          eIdx.symm_apply_eq.mpr ((he2 _).trans (Fin.ext (by dsimp; omega))).symm
        rw [hinr0, hinr1, show Equiv.swap (Sum.inr ⟨r.val - m, by omega⟩)
            (Sum.inr ⟨r.val - m + 1, by omega⟩) =
          (1 : Equiv.Perm (Fin m)).sumCongr (adjacentSwap (d := n) ⟨r.val - m, by omega⟩) from by
            ext x; cases x <;> simp [adjacentSwap_def, Equiv.swap_apply_def]] at hr
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hsc hr)
        exact Or.inr ⟨⟨⟨r.val - m, by have := r.isLt; omega⟩, inv_mul_eq_iff_eq_mul.mp h2⟩,
          inv_mul_eq_one.mp h1⟩

/-- Left box-product unit isomorphism `(permutahedronGraph 1 □ G) ≃g G`. -/
def permutahedronGraph1BoxProdIso {V : Type*} (G : SimpleGraph V) :
    (permutahedronGraph 1 □ G) ≃g G where
  toFun := Prod.snd; invFun v := (1, v)
  left_inv p := Prod.ext (Subsingleton.elim _ _) rfl; right_inv _ := rfl
  map_rel_iff' := by intro ⟨σ, _⟩ ⟨τ, _⟩; simp [SimpleGraph.boxProd_adj, Subsingleton.elim σ τ]

/-- Right box-product unit isomorphism `(G □ permutahedronGraph 1) ≃g G`. -/
def boxProdPermutahedronGraph1Iso {V : Type*} (G : SimpleGraph V) :
    (G □ permutahedronGraph 1) ≃g G :=
  (permutahedronGraph1BoxProdIso G).comp (SimpleGraph.boxProdComm G (permutahedronGraph 1))

private def perm3Tab : Fin 6 → Fin 3 → Fin 3 :=
  ![ ![0, 1, 2], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0], ![2, 0, 1], ![0, 2, 1] ]

private def perm3IsoFin6Fun : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => Equiv.swap 0 1
  | 2 => ⟨![1, 2, 0], ![2, 0, 1], fun k ↦ by fin_cases k <;> rfl, fun k ↦ by fin_cases k <;> rfl⟩
  | 3 => Equiv.swap 0 2
  | 4 => ⟨![2, 0, 1], ![1, 2, 0], fun k ↦ by fin_cases k <;> rfl, fun k ↦ by fin_cases k <;> rfl⟩
  | 5 => Equiv.swap 1 2

private def perm3IsoFin6Inv (σ : Equiv.Perm (Fin 3)) : Fin 6 :=
  if σ 0 = 0 then (if σ 1 = 1 then 0 else 5)
  else if σ 0 = 1 then (if σ 1 = 0 then 1 else 2) else (if σ 1 = 1 then 3 else 4)

private lemma perm3IsoFin6Fun_inv (σ : Equiv.Perm (Fin 3)) :
    perm3IsoFin6Fun (perm3IsoFin6Inv σ) = σ := by
  have htab : ∀ m : Fin 6, ∀ k : Fin 3, perm3IsoFin6Fun m k = perm3Tab m k := fun m k ↦ by
    fin_cases m <;> fin_cases k <;> rfl
  have hdec : ∀ a b c k : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      perm3Tab (if a = 0 then (if b = 1 then 0 else 5)
        else if a = 1 then (if b = 0 then 1 else 2) else (if b = 1 then 3 else 4)) k =
      ![a, b, c] k := by decide
  refine Equiv.ext fun k ↦ ?_
  rw [htab, perm3IsoFin6Inv, hdec (σ 0) (σ 1) (σ 2) k (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))]
  fin_cases k <;> rfl

/-- The order-3 permutahedron graph `permutahedronGraph 3` is isomorphic to the 6-cycle hexagon
`SimpleGraph.cycleGraph 6`. -/
def permutahedronGraph3IsoCycle6 : permutahedronGraph 3 ≃g SimpleGraph.cycleGraph 6 where
  toFun := perm3IsoFin6Inv; invFun := perm3IsoFin6Fun
  left_inv := perm3IsoFin6Fun_inv; right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    intro σ τ
    have htab : ∀ a b : Fin 6, (∃ r : Fin 2, ∀ k : Fin 3, perm3Tab b k = perm3Tab a
        (if k = ⟨r.val, by omega⟩ then ⟨r.val + 1, by omega⟩
         else if k = ⟨r.val + 1, by omega⟩ then ⟨r.val, by omega⟩ else k)) ↔
        (SimpleGraph.cycleGraph 6).Adj a b := by decide
    have hperm : ∀ m : Fin 6, ∀ k : Fin 3, perm3IsoFin6Fun m k = perm3Tab m k := fun m k ↦ by
      fin_cases m <;> fin_cases k <;> rfl
    have hadj : ∀ a b : Fin 6,
        (permutahedronGraph 3).Adj (perm3IsoFin6Fun a) (perm3IsoFin6Fun b) ↔
          (SimpleGraph.cycleGraph 6).Adj a b := fun a b ↦ by
      rw [permutahedronGraph_adj, ← htab a b]; refine exists_congr fun r ↦ ?_
      simp only [Equiv.ext_iff, Equiv.Perm.mul_apply, adjacentSwap_def, Equiv.swap_apply_def,
        hperm]
    exact (hadj (perm3IsoFin6Inv σ) (perm3IsoFin6Inv τ)).symm.trans
      (by rw [perm3IsoFin6Fun_inv, perm3IsoFin6Fun_inv])

/-- The Cartesian box product `permutahedronGraph 2 □ permutahedronGraph 2` is isomorphic to the
4-cycle `SimpleGraph.cycleGraph 4`. -/
def permutahedronGraph2BoxIsoCycle4 :
    (permutahedronGraph 2 □ permutahedronGraph 2) ≃g SimpleGraph.cycleGraph 4 := by
  have hadj2 (a b : Equiv.Perm (Fin 2)) : (permutahedronGraph 2).Adj a b ↔ a 0 ≠ b 0 := by
    rw [permutahedronGraph_adj]; constructor
    · rintro ⟨i, rfl⟩ h; have hi : i = 0 := Fin.ext (by omega); subst hi
      apply a.injective.ne (by decide : (0 : Fin 2) ≠ 1); simpa [adjacentSwap_def] using h.symm
    · intro hne; refine ⟨0, Equiv.ext fun k ↦ ?_⟩
      have h01 : ∀ x y z w k : Fin 2, x ≠ y → z ≠ w → x ≠ z →
          ![z, w] k = ![x, y] (Equiv.swap 0 1 k) := by decide
      have hfin := h01 (a 0) (a 1) (b 0) (b 1) k
        (a.injective.ne (by decide)) (b.injective.ne (by decide)) hne
      have hba : ![b 0, b 1] k = b k := by fin_cases k <;> rfl
      have haa : ∀ j : Fin 2, ![a 0, a 1] j = a j := fun j ↦ by fin_cases j <;> rfl
      simpa [adjacentSwap_def] using hba.symm.trans (hfin.trans (haa _))
  have hperm2 (p : Equiv.Perm (Fin 2)) (k : Fin 2) :
      (if p 0 = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) k = p k := by
    have hdec : ∀ x y j : Fin 2, x ≠ y →
        (if x = 0 then ![0, 1] else ![1, 0]) j = ![x, y] j := by decide
    have h1 := hdec (p 0) (p 1) k (p.injective.ne (by decide : (0 : Fin 2) ≠ 1))
    have h2 : ![p 0, p 1] k = p k := by fin_cases k <;> rfl
    rw [← h2, ← h1]; by_cases h0 : p 0 = 0 <;> simp only [h0, ↓reduceIte] <;> fin_cases k <;> rfl
  have hcyc : ∀ a b c d : Fin 2, ((a ≠ c ∧ b = d) ∨ (b ≠ d ∧ a = c)) ↔
      (SimpleGraph.cycleGraph 4).Adj
        (if a = 0 then (if b = 0 then 0 else 3) else (if b = 0 then 1 else 2))
        (if c = 0 then (if d = 0 then 0 else 3) else (if d = 0 then 1 else 2)) := by decide
  refine
    { toFun := fun p ↦ if p.1 0 = 0 then (if p.2 0 = 0 then 0 else 3)
        else (if p.2 0 = 0 then 1 else 2)
      invFun :=
        ![(1, 1), (Equiv.swap 0 1, 1), (Equiv.swap 0 1, Equiv.swap 0 1), (1, Equiv.swap 0 1)]
      left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext
        (Equiv.ext fun k ↦ by rw [← hperm2 p₁ k]; dsimp only; split_ifs <;> rfl)
        (Equiv.ext fun k ↦ by rw [← hperm2 p₂ k]; dsimp only; split_ifs <;> rfl)
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {p q} ↦ ?_ }
  have hpeq (a b : Equiv.Perm (Fin 2)) : a = b ↔ a 0 = b 0 := by
    refine ⟨fun h ↦ congrArg (· 0) h, fun h ↦ Equiv.ext fun k ↦ ?_⟩
    have hd : ∀ x y z w k : Fin 2, x ≠ y → z ≠ w → x = z → ![x, y] k = ![z, w] k := by decide
    have hk := hd (a 0) (a 1) (b 0) (b 1) k
      (a.injective.ne (by decide)) (b.injective.ne (by decide)) h
    have haa : ![a 0, a 1] k = a k := by fin_cases k <;> rfl
    have hbb : ![b 0, b 1] k = b k := by fin_cases k <;> rfl
    exact haa.symm.trans (hk.trans hbb)
  simp only [SimpleGraph.boxProd_adj, hadj2, hpeq]
  exact (hcyc (p.1 0) (p.2 0) (q.1 0) (q.2 0)).symm

/-- Order-4 left and right hexagons equal the 2-block ordered-partition faces `[{a}, {a}ᶜ]` and
`[{a}ᶜ, {a}]`, each have cardinality `6`, and are disjoint. -/
theorem leftHexagon4_and_rightHexagon4_faces (a : Fin 4) :
    IsOrderedFinPartition [{a}, {a}ᶜ] ∧ leftHexagon4 a = permutahedronFaceVertices [{a}, {a}ᶜ] ∧
    IsOrderedFinPartition [{a}ᶜ, {a}] ∧ rightHexagon4 a = permutahedronFaceVertices [{a}ᶜ, {a}] ∧
    (leftHexagon4 a).card = 6 ∧ (rightHexagon4 a).card = 6 ∧
    Disjoint (leftHexagon4 a) (rightHexagon4 a) := by
  have hc1 : ({a} : Finset (Fin 4)).card = 1 := Finset.card_singleton a
  have hc3 : ({a}ᶜ : Finset (Fin 4)).card = 3 := by
    have h := Finset.card_add_card_compl ({a} : Finset (Fin 4))
    rw [Fintype.card_fin, hc1] at h; omega
  have hL : IsOrderedFinPartition [{a}, {a}ᶜ] := isOrderedFinPartition_pair_compl
    ⟨a, Finset.mem_singleton_self a⟩ (Finset.card_pos.mp (by omega))
  have hR : IsOrderedFinPartition [{a}ᶜ, {a}] := by
    simpa [compl_compl] using isOrderedFinPartition_pair_compl (A := {a}ᶜ)
      (Finset.card_pos.mp (by omega)) (by simp)
  have heqL : leftHexagon4 a = permutahedronFaceVertices [{a}, {a}ᶜ] := by
    ext σ; rw [mem_leftHexagon4_iff, twoBlock_mem_iff_map_first hc1 (by omega)]
    exact ⟨fun h j hj ↦ by have : j = 0 := Fin.ext (by omega); subst this; simp [h],
      fun h ↦ Finset.mem_singleton.mp (h 0 (by decide))⟩
  have heqR : rightHexagon4 a = permutahedronFaceVertices [{a}ᶜ, {a}] := by
    ext σ; rw [mem_rightHexagon4_iff, show [({a}ᶜ : Finset (Fin 4)), {a}] =
      [{a}ᶜ, ({a}ᶜ)ᶜ] from by simp, twoBlock_mem_iff_map_first hc3 (by omega)]
    refine ⟨fun h j hj ↦ Finset.mem_compl.mpr <| Finset.notMem_singleton.mpr fun hja ↦ ?_,
      fun h ↦ ?_⟩
    · have : j = 3 := σ.injective (hja.trans h.symm); omega
    · by_contra hne
      have hall : ∀ j : Fin 4, σ j ≠ a := fun j ↦ by
        by_cases hj : j.val < 3
        · exact Finset.notMem_singleton.mp (Finset.mem_compl.mp (h j hj))
        · have : j = 3 := Fin.ext (by omega); subst this; exact hne
      exact hall (σ⁻¹ a) (by simp)
  refine ⟨hL, heqL, hR, heqR, ?_, ?_, Finset.disjoint_left.mpr fun σ h1 h2 ↦ ?_⟩
  · rw [heqL, card_permutahedronFaceVertices hL]; simp only [List.map_cons, List.map_nil,
      hc1, hc3, List.prod_cons, List.prod_nil, mul_one]; decide
  · rw [heqR, card_permutahedronFaceVertices hR]; simp only [List.map_cons, List.map_nil,
      hc3, hc1, List.prod_cons, List.prod_nil, mul_one]; decide
  · exact absurd (σ.injective (((mem_leftHexagon4_iff a σ).mp h1).trans
      ((mem_rightHexagon4_iff a σ).mp h2).symm)) (by decide)

/-- The induced subgraph of `permutahedronGraph 4` on `leftHexagon4 a` is isomorphic to
`permutahedronGraph 3` (a 6-cycle hexagon). -/
def leftHexagon4InduceIso (a : Fin 4) :
    (permutahedronGraph 4).induce (leftHexagon4 a : Set (Equiv.Perm (Fin 4))) ≃g
      permutahedronGraph 3 :=
  (permutahedronGraph1BoxProdIso (permutahedronGraph 3)).comp
    ((twoBlockFaceInduceIso (m := 1) (n := 3) rfl (Finset.card_singleton a)).comp
      (SimpleGraph.Iso.induce SimpleGraph.Iso.refl
        (by rw [(leftHexagon4_and_rightHexagon4_faces a).2.1]; exact Set.bijOn_id _)))

/-- The induced subgraph of `permutahedronGraph 4` on `rightHexagon4 a` is isomorphic to
`permutahedronGraph 3` (a 6-cycle hexagon). -/
def rightHexagon4InduceIso (a : Fin 4) :
    (permutahedronGraph 4).induce (rightHexagon4 a : Set (Equiv.Perm (Fin 4))) ≃g
      permutahedronGraph 3 :=
  have hc3 : ({a}ᶜ : Finset (Fin 4)).card = 3 := by
    have h := Finset.card_add_card_compl ({a} : Finset (Fin 4))
    rw [Fintype.card_fin, Finset.card_singleton] at h; omega
  have heq : rightHexagon4 a = permutahedronFaceVertices [{a}ᶜ, ({a}ᶜ)ᶜ] := by
    simpa [compl_compl] using (leftHexagon4_and_rightHexagon4_faces a).2.2.2.1
  (boxProdPermutahedronGraph1Iso (permutahedronGraph 3)).comp
    ((twoBlockFaceInduceIso (m := 3) (n := 1) rfl hc3).comp
      (SimpleGraph.Iso.induce SimpleGraph.Iso.refl (by rw [heq]; exact Set.bijOn_id _)))

/-- Both the four left hexagons and the four right hexagons partition `Equiv.Perm (Fin 4)`. -/
theorem biUnion_leftHexagon4_and_rightHexagon4 :
    (Pairwise fun a b : Fin 4 ↦ Disjoint (leftHexagon4 a) (leftHexagon4 b)) ∧
    Finset.univ.biUnion leftHexagon4 = Finset.univ ∧
    (Pairwise fun a b : Fin 4 ↦ Disjoint (rightHexagon4 a) (rightHexagon4 b)) ∧
    Finset.univ.biUnion rightHexagon4 = Finset.univ := by
  refine ⟨fun a b hab ↦ Finset.disjoint_left.mpr fun σ h1 h2 ↦
      hab (((mem_leftHexagon4_iff a σ).mp h1).symm.trans ((mem_leftHexagon4_iff b σ).mp h2)),
    by ext σ; simp [mem_leftHexagon4_iff],
    fun a b hab ↦ Finset.disjoint_left.mpr fun σ h1 h2 ↦
      hab (((mem_rightHexagon4_iff a σ).mp h1).symm.trans ((mem_rightHexagon4_iff b σ).mp h2)),
    by ext σ; simp [mem_rightHexagon4_iff]⟩

/-- Each `squareFace4 S` (`S.card = 2`) equals the ordered-partition face `[S, Sᶜ]`, has `4`
vertices, induces a 4-cycle in `permutahedronGraph 4`, and shares each of its edges with one of
the 8 hexagonal facets. -/
theorem squareFace4_face_cycle_and_shared_edges {S : Finset (Fin 4)} (hS : S.card = 2) :
    IsOrderedFinPartition [S, Sᶜ] ∧ squareFace4 S = permutahedronFaceVertices [S, Sᶜ] ∧
    (squareFace4 S).card = 4 ∧
    Nonempty ((permutahedronGraph 4).induce (squareFace4 S : Set (Equiv.Perm (Fin 4))) ≃g
      SimpleGraph.cycleGraph 4) ∧
    ∀ ⦃σ τ : Equiv.Perm (Fin 4)⦄, σ ∈ squareFace4 S → τ ∈ squareFace4 S →
      (permutahedronGraph 4).Adj σ τ →
        (∃ a : Fin 4, σ ∈ leftHexagon4 a ∧ τ ∈ leftHexagon4 a) ∨
        (∃ b : Fin 4, σ ∈ rightHexagon4 b ∧ τ ∈ rightHexagon4 b) := by
  have hSc : Sᶜ.card = 2 := by
    have h := Finset.card_add_card_compl S; rw [Fintype.card_fin, hS] at h; omega
  have hpart : IsOrderedFinPartition [S, Sᶜ] := isOrderedFinPartition_pair_compl
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  have heq : squareFace4 S = permutahedronFaceVertices [S, Sᶜ] := by
    ext σ; rw [mem_squareFace4_iff, twoBlock_mem_iff_map_first hS (by omega)]
    refine ⟨fun h j hj ↦ ?_, fun h ↦ Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
    · rw [← h]; rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj1
      · have : j = 0 := Fin.ext hj0; rw [this]; simp
      · have : j = 1 := Fin.ext hj1; rw [this]; simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact h 0 (by decide); exact h 1 (by decide)]
    · rw [hS, Finset.card_pair (fun h01 ↦ absurd (σ.injective h01) (by decide))]
  refine ⟨hpart, heq, ?_, ?_, fun σ τ hσ hτ hadj ↦ ?_⟩
  · rw [heq, card_permutahedronFaceVertices hpart]; simp [hS, hSc]
  · exact ⟨permutahedronGraph2BoxIsoCycle4.comp
      ((twoBlockFaceInduceIso (m := 2) (n := 2) rfl hS).comp
        (SimpleGraph.Iso.induce SimpleGraph.Iso.refl (by rw [heq]; exact Set.bijOn_id _)))⟩
  · obtain ⟨i, rfl⟩ := (permutahedronGraph_adj σ τ).mp hadj
    fin_cases i
    · refine Or.inr ⟨σ 3, (mem_rightHexagon4_iff _ _).mpr rfl, (mem_rightHexagon4_iff _ _).mpr ?_⟩
      simp only [Equiv.Perm.mul_apply, adjacentSwap_def]
      exact congrArg σ (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
    · exfalso
      have hmem : σ 2 ∈ ({σ 0, σ 1} : Finset (Fin 4)) := by
        rw [(mem_squareFace4_iff S σ).mp hσ, ← (mem_squareFace4_iff S _).mp hτ]
        simp [adjacentSwap_def]
      rcases Finset.mem_insert.mp hmem with h20 | h21
      · exact absurd (σ.injective h20) (by decide)
      · exact absurd (σ.injective (Finset.mem_singleton.mp h21)) (by decide)
    · refine Or.inl ⟨σ 0, (mem_leftHexagon4_iff _ _).mpr rfl, (mem_leftHexagon4_iff _ _).mpr ?_⟩
      simp only [Equiv.Perm.mul_apply, adjacentSwap_def]
      exact congrArg σ (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))

/-! ### 3. $k$-Face Partitions, Universal 2-Face Spectrum, Multinomial Formula, and Tables -/

/-- Ordered set partitions of `Fin N` into `m` nonempty blocks. -/
def orderedPartitionsWithLengths (N m : ℕ) : Finset (List (Finset (Fin N))) :=
  ((Finset.univ : Finset (Fin m → Finset (Fin N))).map
    ⟨List.ofFn, List.ofFn_injective⟩).filter IsOrderedFinPartition
lemma orderedPartitionsWithLengths_def (N m : ℕ) :
    orderedPartitionsWithLengths N m = ((Finset.univ : Finset (Fin m → Finset (Fin N))).map
      ⟨List.ofFn, List.ofFn_injective⟩).filter IsOrderedFinPartition := (rfl)
@[simp] lemma mem_orderedPartitionsWithLengths_iff (N m : ℕ) (L : List (Finset (Fin N))) :
    L ∈ orderedPartitionsWithLengths N m ↔ IsOrderedFinPartition L ∧ L.length = m := by
  simp only [orderedPartitionsWithLengths_def, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨⟨f, hf⟩, hL⟩ ↦ ⟨hL, hf ▸ List.length_ofFn⟩, fun ⟨hL, hlen⟩ ↦
    ⟨⟨fun i ↦ L.get (i.cast hlen.symm), List.ext_get (by simp [hlen]) fun _ _ _ ↦ by simp⟩, hL⟩⟩

/-- Ordered set partitions indexing the $k$-faces of `permutahedronPolytope N` (`N - k` blocks).
-/
def kFacePartitions (N k : ℕ) : Finset (List (Finset (Fin N))) :=
  orderedPartitionsWithLengths N (N - k)
lemma kFacePartitions_def (N k : ℕ) :
    kFacePartitions N k = orderedPartitionsWithLengths N (N - k) := (rfl)
@[simp] lemma mem_kFacePartitions_iff {N k : ℕ} (hk : k ≤ N) (L : List (Finset (Fin N))) :
    L ∈ kFacePartitions N k ↔ IsOrderedFinPartition L ∧ L.length + k = N := by
  rw [kFacePartitions_def, mem_orderedPartitionsWithLengths_iff]
  exact ⟨fun ⟨hL, h⟩ ↦ ⟨hL, by omega⟩, fun ⟨hL, h⟩ ↦ ⟨hL, by omega⟩⟩

private lemma card_foldr_union_of_pairwise {α : Type*} [DecidableEq α] :
    ∀ {M : List (Finset α)},
      M.Pairwise Disjoint → (M.foldr (· ∪ ·) (∅ : Finset α)).card = (M.map Finset.card).sum
  | [], _ => by simp
  | B :: M', hpw => by
    obtain ⟨hd, hpw'⟩ := List.pairwise_cons.mp hpw
    have hdisj : Disjoint B (M'.foldr (· ∪ ·) (∅ : Finset α)) :=
      Finset.disjoint_left.mpr fun x hxB hxu ↦ by
        obtain ⟨p, hp⟩ := (mem_foldr_union_iff M' x).mp hxu
        exact Finset.disjoint_left.mp (hd (M'.get p) (M'.get_mem p)) hxB hp
    rw [List.foldr_cons, Finset.card_union_of_disjoint hdisj,
      card_foldr_union_of_pairwise hpw', List.map_cons, List.sum_cons]

private lemma sum_map_card_of_part {N : ℕ} {L : List (Finset (Fin N))}
    (hL : IsOrderedFinPartition L) :
    (∀ x ∈ L.map Finset.card, 0 < x) ∧ (L.map Finset.card).sum = N := by
  obtain ⟨hne, hpw, hunion⟩ := (isOrderedFinPartition_iff L).mp hL
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx; exact Finset.card_pos.mpr (hne B hB)
  · have hc := card_foldr_union_of_pairwise hpw
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm

private def slicePerm {N : ℕ} (c : Composition N) (σ : Equiv.Perm (Fin N)) :
    List (Finset (Fin N)) :=
  List.ofFn fun i : Fin c.length ↦ (Finset.univ.map (c.embedding i).toEmbedding).map σ.toEmbedding

private lemma mem_slicePerm_get {N : ℕ} (c : Composition N) (σ : Equiv.Perm (Fin N))
    (k : Fin (slicePerm c σ).length) (z : Fin N) :
    z ∈ (slicePerm c σ).get k ↔
      ∃ a : Fin (c.blocksFun ⟨k.val, by simpa [slicePerm] using k.isLt⟩),
        σ (c.embedding ⟨k.val, by simpa [slicePerm] using k.isLt⟩ a) = z := by
  have hk' : k.val < c.length := by simpa [slicePerm] using k.isLt
  have hget : (slicePerm c σ).get k =
      (Finset.univ.map (c.embedding ⟨k.val, hk'⟩).toEmbedding).map σ.toEmbedding := by
    change (List.ofFn _)[k.val] = _; rw [List.getElem_ofFn]
  rw [hget, Finset.mem_map]; refine ⟨?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu; exact ⟨a, rfl⟩
  · exact ⟨c.embedding ⟨k.val, hk'⟩ a, Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩, ha⟩

private lemma embedding_lt_of_lt {N : ℕ} (c : Composition N) {i j : Fin c.length} (hij : i < j)
    (a : Fin (c.blocksFun i)) (b : Fin (c.blocksFun j)) : c.embedding i a < c.embedding j b := by
  rw [Fin.lt_def, c.coe_embedding, c.coe_embedding]
  have h1 : c.sizeUpTo i + a.val < c.sizeUpTo (i.val + 1) := by rw [c.sizeUpTo_succ' i]; omega
  have h2 : c.sizeUpTo (i.val + 1) ≤ c.sizeUpTo j := c.monotone_sizeUpTo (Nat.succ_le_of_lt hij)
  omega

private lemma slicePerm_isOrdered_and_cards {N : ℕ} (c : Composition N)
    (σ : Equiv.Perm (Fin N)) :
    IsOrderedFinPartition (slicePerm c σ) ∧ (slicePerm c σ).map Finset.card = c.blocks := by
  refine ⟨(isOrderedFinPartition_iff _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro B hB; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
    exact ⟨σ (c.embedding i ⟨0, c.one_le_blocksFun i⟩), Finset.mem_map.mpr
      ⟨_, Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩, rfl⟩⟩
  · rw [slicePerm, List.pairwise_ofFn]; intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hxi
    obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp hxj; cases σ.injective heq
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hu; obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hv
    exact Set.disjoint_left.mp (c.disjoint_range hij.ne) ⟨a, ha⟩ ⟨b, hb⟩
  · ext x; simp only [mem_foldr_union_iff, Finset.mem_univ, iff_true]
    refine ⟨(c.index (σ⁻¹ x)).cast (by simp [slicePerm]),
      (mem_slicePerm_get c σ _ x).mpr ⟨c.invEmbedding (σ⁻¹ x), ?_⟩⟩
    change σ (c.embedding (c.index (σ⁻¹ x)) (c.invEmbedding (σ⁻¹ x))) = x
    rw [c.embedding_comp_inv]; simp
  · rw [slicePerm, List.map_ofFn, ← c.ofFn_blocksFun]; congr 1; funext i; simp

private lemma slicePerm_eq_iff_mem_face {N : ℕ} (c : Composition N) {L : List (Finset (Fin N))}
    (hL : IsOrderedFinPartition L) (hc : L.map Finset.card = c.blocks) (σ : Equiv.Perm (Fin N)) :
    slicePerm c σ = L ↔ σ ∈ permutahedronFaceVertices L := by
  have hlen : L.length = c.length := by
    have := congrArg List.length hc; rwa [List.length_map, c.blocks_length] at this
  constructor
  · rintro rfl; rw [mem_permutahedronFaceVertices_iff]; intro p q hpq x hx y hy
    obtain ⟨a, rfl⟩ := (mem_slicePerm_get c σ p x).mp hx
    obtain ⟨b, rfl⟩ := (mem_slicePerm_get c σ q y).mp hy
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact embedding_lt_of_lt c (Fin.lt_def.mp hpq) a b
  · intro hσ
    have hmono_c : Monotone (fun k : Fin N ↦ (c.index k).val) := fun k₁ k₂ hk ↦ by
      by_contra hgt
      have hlt := embedding_lt_of_lt c (Nat.lt_of_not_ge hgt)
        (c.invEmbedding k₂) (c.invEmbedding k₁)
      rw [c.embedding_comp_inv, c.embedding_comp_inv] at hlt; exact not_lt_of_ge hk hlt
    have hmono_b : Monotone (fun k : Fin N ↦ (blockIdx hL (σ k)).val) := fun i j hij ↦ by
      by_contra hgt
      have h1 := (mem_face_iff_blockIdx hL σ).mp hσ (σ j) (σ i) (Nat.lt_of_not_ge hgt)
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1; exact not_lt_of_ge hij h1
    have hval := monotone_fin_eq_of_card_fiber hmono_b hmono_c fun m ↦ by
      by_cases hm : m < c.length
      · have h1 : (Finset.univ.filter fun k : Fin N ↦ (blockIdx hL (σ k)).val = m).card =
            (L.get ⟨m, hlen ▸ hm⟩).card := by
          rw [← filter_blockIdx_eq hL ⟨m, hlen ▸ hm⟩]
          exact Finset.card_bij (fun k _ ↦ σ k)
            (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.ext (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ _ _ h ↦ σ.injective h) fun x hx ↦ ⟨σ⁻¹ x, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [Fin.ext_iff] using (Finset.mem_filter.mp hx).2⟩,
              by simp⟩
        have h2 : (Finset.univ.filter fun k : Fin N ↦ (c.index k).val = m).card =
            c.blocksFun ⟨m, hm⟩ := by
          have heq : (Finset.univ.filter fun k : Fin N ↦ (c.index k).val = m) =
              Finset.univ.map (c.embedding ⟨m, hm⟩).toEmbedding := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              RelEmbedding.coe_toEmbedding]
            exact ⟨fun hkm ↦ ⟨(c.invEmbedding k).cast (congrArg c.blocksFun (Fin.ext hkm)), by
              have hidx : c.index k = ⟨m, hm⟩ := Fin.ext hkm
              calc c.embedding ⟨m, hm⟩ ((c.invEmbedding k).cast (congrArg c.blocksFun hidx))
                _ = c.embedding (c.index k) (c.invEmbedding k) := by cases hidx; rfl
                _ = k := c.embedding_comp_inv k⟩, fun ⟨a, ha⟩ ↦ by
                  subst ha; simp [c.index_embedding]⟩
          rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have h3 : (L.get ⟨m, hlen ▸ hm⟩).card = c.blocksFun ⟨m, hm⟩ := by
          have hget := congrArg (fun l : List ℕ ↦ l[m]?) hc
          simp only [List.getElem?_map, List.getElem?_eq_getElem (hlen ▸ hm),
            List.getElem?_eq_getElem (c.blocks_length ▸ hm)] at hget
          simpa [Composition.blocksFun] using Option.some.inj hget
        rw [h1, h2, h3]
      · have he1 : (Finset.univ.filter fun k : Fin N ↦ (blockIdx hL (σ k)).val = m) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun k _ h ↦ hm (hlen ▸ h ▸ (blockIdx hL (σ k)).isLt)
        have he2 : (Finset.univ.filter fun k : Fin N ↦ (c.index k).val = m) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun k _ h ↦ hm (h ▸ (c.index k).isLt)
        rw [he1, he2]
    refine List.ext_get (by simp [slicePerm, hlen.symm]) fun i hi₁ hi₂ ↦ ?_
    have hi_c : i < c.length := by simpa [slicePerm] using hi₁
    rw [← filter_blockIdx_eq hL ⟨i, hi₂⟩]; ext x
    rw [mem_slicePerm_get, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hbx ↦ ?_⟩
    · subst ha; exact Fin.ext (by
        have hk := congrFun hval (c.embedding ⟨i, hi_c⟩ a)
        change (blockIdx hL (σ (c.embedding ⟨i, hi_c⟩ a))).val =
          (c.index (c.embedding ⟨i, hi_c⟩ a)).val at hk
        rw [c.index_embedding] at hk; exact hk)
    · have hidx : c.index (σ⁻¹ x) = ⟨i, hi_c⟩ := Fin.ext <| by
        have hk := congrFun hval (σ⁻¹ x)
        simp only [Equiv.apply_symm_apply, Equiv.Perm.inv_def] at hk
        exact hk.symm.trans (congrArg Fin.val hbx)
      refine ⟨(c.invEmbedding (σ⁻¹ x)).cast (congrArg c.blocksFun hidx), ?_⟩
      calc σ (c.embedding ⟨i, hi_c⟩ ((c.invEmbedding (σ⁻¹ x)).cast (congrArg c.blocksFun hidx)))
        _ = σ (c.embedding (c.index (σ⁻¹ x)) (c.invEmbedding (σ⁻¹ x))) := by cases hidx; rfl
        _ = x := by rw [c.embedding_comp_inv]; simp

/-- General Composition Multinomial Formula: for any `s : List ℕ` of positive block sizes summing
to `N`, `(s.map Nat.factorial).prod` divides `N.factorial` and the number of ordered partitions
`L` of `Fin N` with `L.map Finset.card = s` equals `N.factorial / (s.map Nat.factorial).prod`. -/
theorem card_orderedPartitions_with_blockCards {N : ℕ} {s : List ℕ}
    (hs_pos : ∀ x ∈ s, 0 < x) (hs_sum : s.sum = N) :
    (s.map Nat.factorial).prod ∣ N.factorial ∧
      ((orderedPartitionsWithLengths N s.length).filter fun L ↦ L.map Finset.card = s).card =
        N.factorial / (s.map Nat.factorial).prod := by
  let c : Composition N := ⟨s, fun hx ↦ hs_pos _ hx, hs_sum⟩
  let T := (orderedPartitionsWithLengths N s.length).filter fun L ↦ L.map Finset.card = s
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), slicePerm c σ ∈ T :=
    fun σ _ ↦ by
      obtain ⟨hord, hcards⟩ := slicePerm_isOrdered_and_cards c σ
      exact Finset.mem_filter.mpr ⟨(mem_orderedPartitionsWithLengths_iff N s.length _).mpr
        ⟨hord, by simpa using congrArg List.length hcards⟩, hcards⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hfib
  have hsum : ∑ L ∈ T, (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ slicePerm c σ = L).card =
      T.card * (s.map Nat.factorial).prod := by
    rw [Finset.sum_congr rfl fun L hLT ↦ ?_, Finset.sum_const, smul_eq_mul]
    obtain ⟨hLm, hcards⟩ := Finset.mem_filter.mp hLT
    have hord := ((mem_orderedPartitionsWithLengths_iff N s.length L).mp hLm).1
    have hfeq : (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ slicePerm c σ = L) =
        permutahedronFaceVertices L := by ext σ; simp [slicePerm_eq_iff_mem_face c hord hcards σ]
    rw [hfeq, card_permutahedronFaceVertices hord,
      show (L.map fun B ↦ B.card.factorial) = (L.map Finset.card).map Nat.factorial from
        List.map_map.symm, hcards]
  rw [hsum] at hfib
  have hprod_pos : 0 < (s.map Nat.factorial).prod := List.prod_pos fun x hx ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact Nat.factorial_pos _
  exact ⟨⟨T.card, hfib.trans (Nat.mul_comm _ _)⟩,
    Nat.eq_div_of_mul_eq_left hprod_pos.ne' hfib.symm⟩

/-- Recursive enumeration of all positive integer compositions of `N` into `m` parts. -/
def compositionsOfLength : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | _ + 1, 0 => []
  | N, m + 1 =>
    (List.range N).flatMap fun a ↦
      (compositionsOfLength (N - (a + 1)) m).map fun s ↦ (a + 1) :: s

private lemma nodup_and_mem_compositionsOfLength (N m : ℕ) :
    (compositionsOfLength N m).Nodup ∧
      ∀ s : List ℕ, s ∈ compositionsOfLength N m ↔
        (∀ x ∈ s, 0 < x) ∧ s.sum = N ∧ s.length = m := by
  induction m generalizing N with
  | zero =>
    cases N <;> exact ⟨by simp [compositionsOfLength], fun s ↦ by
      cases s <;> simp [compositionsOfLength]⟩
  | succ m ih =>
    refine ⟨?_, fun s ↦ ?_⟩
    · simp only [compositionsOfLength, List.nodup_flatMap]
      refine ⟨fun a _ ↦ ((ih (N - (a + 1))).1).map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab ↦ ?_
      change List.Disjoint _ _; rw [List.disjoint_left]; rintro _ ha hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; obtain ⟨_, _, heq⟩ := List.mem_map.mp hb
      exact hab (by have := (List.cons.inj heq).1; omega)
    · cases s with
      | nil => simp [compositionsOfLength]
      | cons b s' =>
        simp only [compositionsOfLength, List.mem_flatMap, List.mem_range, List.mem_map,
          List.cons.injEq, List.mem_cons, forall_eq_or_imp, List.sum_cons, List.length_cons,
          Nat.succ.injEq]
        exact ⟨fun ⟨a, _, t, ht, hab, heqs⟩ ↦ by
            subst heqs
            obtain ⟨hp, hs, hl⟩ := (ih (N - (a + 1))).2 t |>.mp ht
            exact ⟨⟨by omega, hp⟩, by omega, hl⟩,
          fun ⟨⟨hb, hp⟩, hs, hl⟩ ↦ ⟨b - 1, by omega, s', (ih (N - (b - 1 + 1))).2 s' |>.mpr
            ⟨hp, by omega, hl⟩, by omega, rfl⟩⟩

/-- Computable count of `k`-faces of `permutahedronPolytope N` having `v` vertices, evaluated as
the multinomial sum over positive integer compositions of `N` of length `N - k`. -/
def countKFacesByVertexCard (N k v : ℕ) : ℕ :=
  (((compositionsOfLength N (N - k)).filter fun s ↦ (s.map Nat.factorial).prod = v).map
    fun s ↦ N.factorial / (s.map Nat.factorial).prod).sum
lemma countKFacesByVertexCard_def (N k v : ℕ) :
    countKFacesByVertexCard N k v =
      (((compositionsOfLength N (N - k)).filter fun s ↦ (s.map Nat.factorial).prod = v).map
        fun s ↦ N.factorial / (s.map Nat.factorial).prod).sum := (rfl)

private lemma sum_toFinset_eq {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ f : α → ℕ, ∑ x ∈ l.toFinset, f x = (l.map f).sum
  | [], _, _ => by simp
  | a :: l', hl, f => by
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp ha), sum_toFinset_eq hl',
      List.map_cons, List.sum_cons]

/-- For all `N, k, v : ℕ`, the cardinality of `k`-faces of `permutahedronPolytope N` with `v`
vertices equals `countKFacesByVertexCard N k v`. -/
theorem card_filter_kFacePartitions_eq_countKFacesByVertexCard (N k v : ℕ) :
    ((kFacePartitions N k).filter fun L ↦ (permutahedronFaceVertices L).card = v).card =
      countKFacesByVertexCard N k v := by
  let L₀ := (compositionsOfLength N (N - k)).filter fun s ↦ (s.map Nat.factorial).prod = v
  let C := L₀.toFinset
  have hmaps : ∀ L ∈ (kFacePartitions N k).filter
      (fun L ↦ (permutahedronFaceVertices L).card = v), L.map Finset.card ∈ C := fun L hL ↦ by
    obtain ⟨hLk, hv⟩ := Finset.mem_filter.mp hL
    obtain ⟨hord, hlen⟩ := (mem_orderedPartitionsWithLengths_iff N (N - k) L).mp hLk
    obtain ⟨hpos, hsum⟩ := sum_map_card_of_part hord
    rw [card_permutahedronFaceVertices hord,
      show (L.map fun B ↦ B.card.factorial) = (L.map Finset.card).map Nat.factorial from
        List.map_map.symm] at hv
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(nodup_and_mem_compositionsOfLength N (N - k)).2 _ |>.mpr ⟨hpos, hsum, by simp [hlen]⟩,
        decide_eq_true hv⟩)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib (s : List ℕ) (hs : s ∈ C) :
      (((kFacePartitions N k).filter fun L ↦ (permutahedronFaceVertices L).card = v).filter
        fun L ↦ L.map Finset.card = s).card = N.factorial / (s.map Nat.factorial).prod := by
    obtain ⟨hsmem, hsv⟩ := List.mem_filter.mp (List.mem_toFinset.mp hs)
    obtain ⟨hpos, hsum, hlen⟩ := (nodup_and_mem_compositionsOfLength N (N - k)).2 s |>.mp hsmem
    have heq_set : (((kFacePartitions N k).filter fun L ↦ (permutahedronFaceVertices L).card = v)
        |>.filter fun L ↦ L.map Finset.card = s) =
          (orderedPartitionsWithLengths N s.length).filter fun L ↦ L.map Finset.card = s := by
      ext L; simp only [kFacePartitions_def, Finset.mem_filter, hlen]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ?_⟩, h2⟩⟩
      rw [card_permutahedronFaceVertices ((mem_orderedPartitionsWithLengths_iff _ _ L).mp h1).1,
        show (L.map fun B ↦ B.card.factorial) = (L.map Finset.card).map Nat.factorial from
          List.map_map.symm, h2]
      exact of_decide_eq_true hsv
    rw [heq_set, (card_orderedPartitions_with_blockCards hpos hsum).2]
  rw [Finset.sum_congr rfl hfib, countKFacesByVertexCard_def]
  exact sum_toFinset_eq ((nodup_and_mem_compositionsOfLength N (N - k)).1.filter _) _

private lemma kFacePartitions_vertexCard_mem {N k : ℕ} {V : Finset ℕ}
    (hV : ∀ s ∈ compositionsOfLength N (N - k), (s.map Nat.factorial).prod ∈ V) :
    ∀ L ∈ kFacePartitions N k, (permutahedronFaceVertices L).card ∈ V := by
  intro L hL
  obtain ⟨hord, hlen⟩ := (mem_orderedPartitionsWithLengths_iff N (N - k) L).mp hL
  obtain ⟨hpos, hsum⟩ := sum_map_card_of_part hord
  rw [card_permutahedronFaceVertices hord,
    show (L.map fun B ↦ B.card.factorial) = (L.map Finset.card).map Nat.factorial from
      List.map_map.symm]
  exact hV _ ((nodup_and_mem_compositionsOfLength N (N - k)).2 _ |>.mpr
    ⟨hpos, hsum, by simp [hlen]⟩)

/-- Characterization of 2-block ordered partitions of `Fin d` as `[A, Aᶜ]` (`∅ ⊂ A ⊂ univ`). -/
theorem mem_orderedPartitionsWithLengths_two_iff {d : ℕ} (L : List (Finset (Fin d))) :
    L ∈ orderedPartitionsWithLengths d 2 ↔
      ∃ A : Finset (Fin d), A.Nonempty ∧ Aᶜ.Nonempty ∧ L = [A, Aᶜ] := by
  rw [mem_orderedPartitionsWithLengths_iff]; constructor
  · rintro ⟨hord, hlen⟩; rcases L with _ | ⟨A, _ | ⟨B, _ | _⟩⟩ <;> simp at hlen
    obtain ⟨hne, hpw, hunion⟩ := (isOrderedFinPartition_iff [A, B]).mp hord
    have hdisj : Disjoint A B := (List.pairwise_cons.mp hpw).1 B List.mem_cons_self
    have hB : B = Aᶜ := by
      ext x; simp only [Finset.mem_compl]
      refine ⟨fun hxB hxA ↦ Finset.disjoint_left.mp hdisj hxA hxB, fun hxA ↦ ?_⟩
      have hmem : x ∈ A ∪ B := by
        have hfold : [A, B].foldr (· ∪ ·) ∅ = A ∪ B := by simp
        rw [← hfold, hunion]; exact Finset.mem_univ x
      exact (Finset.mem_union.mp hmem).resolve_left hxA
    subst hB; exact ⟨A, hne A List.mem_cons_self, hne Aᶜ (by simp), rfl⟩
  · rintro ⟨A, hA, hAc, rfl⟩; exact ⟨isOrderedFinPartition_pair_compl hA hAc, rfl⟩

private lemma card_pair_split {α : Type*} (s : Finset α) (a b : α → Prop)
    [DecidablePred a] [DecidablePred b]
    (hc : ∀ x ∈ s, a x ∨ b x) (hd : ∀ x ∈ s, ¬ (a x ∧ b x)) :
    s.card = (s.filter a).card + (s.filter b).card := by
  have heq : (s.filter fun x ↦ ¬ a x) = s.filter b := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, ha⟩ ↦ ⟨hx, (hc x hx).resolve_left ha⟩,
      fun ⟨hx, hb⟩ ↦ ⟨hx, fun ha ↦ hd x hx ⟨ha, hb⟩⟩⟩
  rw [← heq, Finset.card_filter_add_card_filter_not]

/-- Order-5 Omnitruncated 5-Cell Facets (`Fig 12`, `main.tex:2106-2115`): the `30` facets
(`3`-faces) of `permutahedronPolytope 5` consist of exact `10` truncated octahedra
(`|A| ∈ {1, 4}`, `24` vertices, induced subgraph isomorphic to `permutahedronGraph 4`) and exact
`20` hexagonal prisms (`|A| ∈ {2, 3}`, `12` vertices, induced subgraph isomorphic to
`permutahedronGraph 2 □ permutahedronGraph 3`). -/
theorem omnitruncated5Cell_facets :
    (kFacePartitions 5 3).card = 30 ∧
    ((kFacePartitions 5 3).filter fun L ↦ (permutahedronFaceVertices L).card = 24).card = 10 ∧
    ((kFacePartitions 5 3).filter fun L ↦ (permutahedronFaceVertices L).card = 12).card = 20 ∧
    ∀ L ∈ kFacePartitions 5 3,
      ((∃ A : Finset (Fin 5), (A.card = 1 ∨ A.card = 4) ∧ L = [A, Aᶜ]) ∧
        (permutahedronFaceVertices L).card = 24 ∧
        Nonempty ((permutahedronGraph 5).induce
          (permutahedronFaceVertices L : Set (Equiv.Perm (Fin 5))) ≃g permutahedronGraph 4)) ∨
      ((∃ A : Finset (Fin 5), (A.card = 2 ∨ A.card = 3) ∧ L = [A, Aᶜ]) ∧
        (permutahedronFaceVertices L).card = 12 ∧
        Nonempty ((permutahedronGraph 5).induce
          (permutahedronFaceVertices L : Set (Equiv.Perm (Fin 5))) ≃g
            (permutahedronGraph 2 □ permutahedronGraph 3))) := by
  have hc24 : ((kFacePartitions 5 3).filter
      fun L ↦ (permutahedronFaceVertices L).card = 24).card = 10 := by
    rw [card_filter_kFacePartitions_eq_countKFacesByVertexCard]; decide
  have hc12 : ((kFacePartitions 5 3).filter
      fun L ↦ (permutahedronFaceVertices L).card = 12).card = 20 := by
    rw [card_filter_kFacePartitions_eq_countKFacesByVertexCard]; decide
  have hspec := kFacePartitions_vertexCard_mem (N := 5) (k := 3) (V := {12, 24}) (by decide)
  have htot : (kFacePartitions 5 3).card = 30 := by
    rw [card_pair_split (kFacePartitions 5 3)
      (fun L ↦ (permutahedronFaceVertices L).card = 12)
      (fun L ↦ (permutahedronFaceVertices L).card = 24)
      (fun L hL ↦ by simpa using hspec L hL) (fun _ _ ⟨h1, h2⟩ ↦ by omega), hc12, hc24]
  refine ⟨htot, hc24, hc12, fun L hL ↦ ?_⟩
  obtain ⟨A, hA, hAc, rfl⟩ := (mem_orderedPartitionsWithLengths_two_iff L).mp hL
  have hord := isOrderedFinPartition_pair_compl hA hAc
  have hsum := Finset.card_add_card_compl A; rw [Fintype.card_fin] at hsum
  have ha_pos := Finset.card_pos.mpr hA; have hac_pos := Finset.card_pos.mpr hAc
  have ha_le : A.card ≤ 4 := by omega
  interval_cases hcard : A.card
  · refine Or.inl ⟨⟨A, Or.inl hcard, rfl⟩,
      by rw [card_permutahedronFaceVertices hord]; simp only [List.map_cons, List.map_nil,
        hcard, show Aᶜ.card = 4 by omega, List.prod_cons, List.prod_nil, mul_one]; decide,
      ⟨(permutahedronGraph1BoxProdIso (permutahedronGraph 4)).comp
        (twoBlockFaceInduceIso (m := 1) (n := 4) rfl hcard)⟩⟩
  · refine Or.inr ⟨⟨A, Or.inl hcard, rfl⟩,
      by rw [card_permutahedronFaceVertices hord]; simp only [List.map_cons, List.map_nil,
        hcard, show Aᶜ.card = 3 by omega, List.prod_cons, List.prod_nil, mul_one]; decide,
      ⟨twoBlockFaceInduceIso (m := 2) (n := 3) rfl hcard⟩⟩
  · refine Or.inr ⟨⟨A, Or.inr hcard, rfl⟩,
      by rw [card_permutahedronFaceVertices hord]; simp only [List.map_cons, List.map_nil,
        hcard, show Aᶜ.card = 2 by omega, List.prod_cons, List.prod_nil, mul_one]; decide,
      ⟨(SimpleGraph.boxProdComm (permutahedronGraph 3) (permutahedronGraph 2)).comp
        (twoBlockFaceInduceIso (m := 3) (n := 2) rfl hcard)⟩⟩
  · refine Or.inl ⟨⟨A, Or.inr hcard, rfl⟩,
      by rw [card_permutahedronFaceVertices hord]; simp only [List.map_cons, List.map_nil,
        hcard, show Aᶜ.card = 1 by omega, List.prod_cons, List.prod_nil, mul_one]; decide,
      ⟨(boxProdPermutahedronGraph1Iso (permutahedronGraph 4)).comp
        (twoBlockFaceInduceIso (m := 4) (n := 1) rfl hcard)⟩⟩

private lemma factorial_prod_of_excess {s : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) :
    s.sum = s.length + (s.map (· - 1)).sum ∧
      (((s.map (· - 1)).sum = 0 → (s.map Nat.factorial).prod = 1) ∧
       ((s.map (· - 1)).sum = 1 → (s.map Nat.factorial).prod = 2) ∧
       ((s.map (· - 1)).sum = 2 →
         (s.map Nat.factorial).prod = 4 ∨ (s.map Nat.factorial).prod = 6)) := by
  induction s with
  | nil => simp
  | cons a s' ih =>
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    obtain ⟨hsum, h0, h1, h2⟩ := ih fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons, List.length_cons, List.map_cons, List.prod_cons]
    refine ⟨by omega, fun he0 ↦ by rw [show a = 1 by omega, h0 (by omega)]; rfl, fun he1 ↦ ?_,
      fun he2 ↦ ?_⟩
    · rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl
      · rw [h1 (by omega)]; rfl
      · rw [h0 (by omega)]; rfl
    · rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl
      · simpa using h2 (by omega)
      · left; rw [h1 (by omega)]; rfl
      · right; rw [h0 (by omega)]; rfl

/-- Universal 2-Face Spectrum Theorem (`main.tex:2117`): for every `N ≥ 3` and every 2-face
`L ∈ kFacePartitions N 2` of the order-$N$ permutahedron, `(permutahedronFaceVertices L).card` is
either `4` (a square) or `6` (a hexagon). -/
theorem universal_twoFace_spectrum {N : ℕ} (hN : 3 ≤ N) {L : List (Finset (Fin N))}
    (hL : L ∈ kFacePartitions N 2) :
    (permutahedronFaceVertices L).card = 4 ∨ (permutahedronFaceVertices L).card = 6 := by
  obtain ⟨hord, hlen⟩ := (mem_kFacePartitions_iff (by omega) L).mp hL
  obtain ⟨hpos, hsum⟩ := sum_map_card_of_part hord
  obtain ⟨hex, _, _, h2⟩ := factorial_prod_of_excess (s := L.map Finset.card)
    fun x hx ↦ Nat.succ_le_of_lt (hpos x hx)
  rw [card_permutahedronFaceVertices hord,
    show (L.map fun B ↦ B.card.factorial) = (L.map Finset.card).map Nat.factorial from
      List.map_map.symm]
  exact h2 (by rw [List.length_map] at hex; omega)

/-- Complete verification of the **Types of 2-faces** table (`main.tex:2121-2134`) for
`N = 3..8` and `v ∈ {4, 6}`, together with `(kFacePartitions 8 2).card = 191520`
(`main.tex:1075`). -/
theorem twoFaces_table :
    ([3, 4, 5, 6, 7, 8].map fun N ↦
      (countKFacesByVertexCard N 2 4, countKFacesByVertexCard N 2 6)) =
      [(0, 1), (6, 8), (90, 60), (1080, 480), (12600, 4200), (151200, 40320)] ∧
    (kFacePartitions 8 2).card = 191520 := by
  refine ⟨by decide, ?_⟩
  have h4 : ((kFacePartitions 8 2).filter
      fun L ↦ (permutahedronFaceVertices L).card = 4).card = 151200 := by
    rw [card_filter_kFacePartitions_eq_countKFacesByVertexCard]; decide
  have h6 : ((kFacePartitions 8 2).filter
      fun L ↦ (permutahedronFaceVertices L).card = 6).card = 40320 := by
    rw [card_filter_kFacePartitions_eq_countKFacesByVertexCard]; decide
  have hsplit := card_pair_split (kFacePartitions 8 2)
    (fun L ↦ (permutahedronFaceVertices L).card = 4)
    (fun L ↦ (permutahedronFaceVertices L).card = 6)
    (@universal_twoFace_spectrum 8 (by decide))
    (fun _ _ ⟨h1, h2⟩ ↦ by cases h1.symm.trans h2)
  exact hsplit.trans (congrArg₂ (· + ·) h4 h6)

/-- Complete verification of the **Types of 3-faces** table (`main.tex:2136-2148`) for
`N = 4..8` and `v ∈ {8, 12, 24}`, including exhaustion of vertex cardinalities. -/
theorem threeFaces_table :
    (∀ N ∈ ({4, 5, 6, 7, 8} : Finset ℕ), ∀ L ∈ kFacePartitions N 3,
      (permutahedronFaceVertices L).card ∈ ({8, 12, 24} : Finset ℕ)) ∧
    ([4, 5, 6, 7, 8].map fun N ↦
      (countKFacesByVertexCard N 3 8, countKFacesByVertexCard N 3 12,
       countKFacesByVertexCard N 3 24)) =
      [(0, 0, 1), (0, 20, 10), (90, 360, 90), (2520, 5040, 840), (50400, 67200, 8400)] := by
  refine ⟨fun N hN ↦ kFacePartitions_vertexCard_mem ?_, by decide⟩
  exact (by decide : ∀ N ∈ ({4, 5, 6, 7, 8} : Finset ℕ),
    ∀ s ∈ compositionsOfLength N (N - 3), (s.map Nat.factorial).prod ∈ ({8, 12, 24} : Finset ℕ))
    N hN

/-- Complete verification of the **Types of 4-faces** table (`main.tex:2150-2162`) for
`N = 5..8` and `v ∈ {16, 24, 36, 48, 120}`, including exhaustion of vertex cardinalities. -/
theorem fourFaces_table :
    (∀ N ∈ ({5, 6, 7, 8} : Finset ℕ), ∀ L ∈ kFacePartitions N 4,
      (permutahedronFaceVertices L).card ∈ ({16, 24, 36, 48, 120} : Finset ℕ)) ∧
    ([5, 6, 7, 8].map fun N ↦
      (countKFacesByVertexCard N 4 16, countKFacesByVertexCard N 4 24,
       countKFacesByVertexCard N 4 36, countKFacesByVertexCard N 4 48,
       countKFacesByVertexCard N 4 120)) =
      [(0, 0, 0, 0, 1), (0, 0, 20, 30, 12), (0, 630, 420, 630, 126),
       (2520, 20160, 6720, 10080, 1344)] := by
  refine ⟨fun N hN ↦ kFacePartitions_vertexCard_mem ?_, by decide⟩
  exact (by decide : ∀ N ∈ ({5, 6, 7, 8} : Finset ℕ),
    ∀ s ∈ compositionsOfLength N (N - 4),
      (s.map Nat.factorial).prod ∈ ({16, 24, 36, 48, 120} : Finset ℕ)) N hN

/-- Complete verification of the **Types of 5-faces** table (`main.tex:2164-2174`) for
`N = 6..8` and `v ∈ {72, 96, 144, 240, 720}`, proving that no other vertex cardinalities occur
for 5-faces at `N ∈ {6, 7, 8}`. -/
theorem fiveFaces_table :
    (∀ N ∈ ({6, 7, 8} : Finset ℕ), ∀ L ∈ kFacePartitions N 5,
      (permutahedronFaceVertices L).card ∈ ({72, 96, 144, 240, 720} : Finset ℕ)) ∧
    ([6, 7, 8].map fun N ↦
      (countKFacesByVertexCard N 5 72, countKFacesByVertexCard N 5 96,
       countKFacesByVertexCard N 5 144, countKFacesByVertexCard N 5 240,
       countKFacesByVertexCard N 5 720)) =
      [(0, 0, 0, 0, 1), (0, 0, 70, 42, 14), (1680, 1260, 1680, 1008, 168)] := by
  refine ⟨fun N hN ↦ kFacePartitions_vertexCard_mem ?_, by decide⟩
  exact (by decide : ∀ N ∈ ({6, 7, 8} : Finset ℕ),
    ∀ s ∈ compositionsOfLength N (N - 5),
      (s.map Nat.factorial).prod ∈ ({72, 96, 144, 240, 720} : Finset ℕ)) N hN

/-- Counterexample for the printed **Types of 6-faces** column headers `{72, 96, 144, 240}`
(`main.tex:2177-2186`): at `N = 7`, `kFacePartitions 7 6 = {[Finset.univ]}` has unique 6-face
vertex count `7! = 5040 ∉ {72, 96, 144, 240}`, so `countKFacesByVertexCard 7 6 240 = 0 ≠ 1`. -/
theorem sixFaces_table_erratum_counterexample :
    kFacePartitions 7 6 = {[Finset.univ]} ∧
    (permutahedronFaceVertices ([Finset.univ] : List (Finset (Fin 7)))).card = 5040 ∧
    (5040 : ℕ) ∉ ({72, 96, 144, 240} : Finset ℕ) ∧
    ((kFacePartitions 7 6).filter fun L ↦ (permutahedronFaceVertices L).card = 240).card = 0 ∧
    countKFacesByVertexCard 7 6 240 = 0 ∧
    ∀ N ∈ ({7, 8} : Finset ℕ), ∀ L ∈ kFacePartitions N 6,
      (permutahedronFaceVertices L).card ∉ ({72, 96, 144, 240} : Finset ℕ) := by
  have huniv : kFacePartitions 7 6 = {[Finset.univ]} := by
    ext L; rw [mem_kFacePartitions_iff (by decide)]
    refine ⟨fun ⟨hord, hlen⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases L with _ | ⟨B, _ | _⟩ <;> simp at hlen
      obtain ⟨_, _, hun⟩ := (isOrderedFinPartition_iff [B]).mp hord
      simp [show B = Finset.univ by simpa using hun]
    · rw [Finset.mem_singleton.mp h]
      exact ⟨(isOrderedFinPartition_iff _).mpr
        ⟨fun B hB ↦ (List.mem_singleton.mp hB) ▸ Finset.univ_nonempty, by simp, by simp⟩, rfl⟩
  have hord : IsOrderedFinPartition ([Finset.univ] : List (Finset (Fin 7))) :=
    (isOrderedFinPartition_iff _).mpr
      ⟨fun B hB ↦ (List.mem_singleton.mp hB) ▸ Finset.univ_nonempty, by simp, by simp⟩
  have hcard :
      (permutahedronFaceVertices ([Finset.univ] : List (Finset (Fin 7)))).card = 5040 := by
    rw [card_permutahedronFaceVertices hord]
    simp only [List.map_cons, Finset.card_univ, Fintype.card_fin, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]; decide
  have hc0 : ((kFacePartitions 7 6).filter
      fun L ↦ (permutahedronFaceVertices L).card = 240).card = 0 := by
    rw [card_filter_kFacePartitions_eq_countKFacesByVertexCard]; decide
  refine ⟨huniv, hcard, by decide, hc0, by decide, fun N hN L hL hmem ↦ ?_⟩
  have hspec : (permutahedronFaceVertices L).card ∈ ({576, 720, 1440, 5040} : Finset ℕ) :=
    kFacePartitions_vertexCard_mem ((by decide : ∀ N ∈ ({7, 8} : Finset ℕ),
      ∀ s ∈ compositionsOfLength N (N - 6),
        (s.map Nat.factorial).prod ∈ ({576, 720, 1440, 5040} : Finset ℕ)) N hN) L hL
  exact Finset.disjoint_left.mp (by decide :
    Disjoint ({576, 720, 1440, 5040} : Finset ℕ) {72, 96, 144, 240}) hspec hmem

/-- Sharp repaired **Types of 6-faces** classification (`main.tex:2177-2186`): for `N ∈ {7, 8}`,
every 6-face vertex cardinality lies in `{576, 720, 1440, 5040}` with exact counts `(0, 0, 0, 1)`
at `N = 7` and `(70, 112, 56, 16)` at `N = 8`. -/
theorem sixFaces_table_repaired :
    (∀ N ∈ ({7, 8} : Finset ℕ), ∀ L ∈ kFacePartitions N 6,
      (permutahedronFaceVertices L).card ∈ ({576, 720, 1440, 5040} : Finset ℕ)) ∧
    ([7, 8].map fun N ↦
      (countKFacesByVertexCard N 6 576, countKFacesByVertexCard N 6 720,
       countKFacesByVertexCard N 6 1440, countKFacesByVertexCard N 6 5040)) =
      [(0, 0, 0, 1), (70, 112, 56, 16)] := by
  refine ⟨fun N hN ↦ kFacePartitions_vertexCard_mem ?_, by decide⟩
  exact (by decide : ∀ N ∈ ({7, 8} : Finset ℕ),
    ∀ s ∈ compositionsOfLength N (N - 6),
      (s.map Nat.factorial).prod ∈ ({576, 720, 1440, 5040} : Finset ℕ)) N hN

end Papers.arxiv_2304_09830
