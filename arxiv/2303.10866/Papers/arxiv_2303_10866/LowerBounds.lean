module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan E S, Soumen Maity, Abhishek
   Sahu, Saket Saurabh, "An Improved Exact Algorithm for Knot-Free Vertex Deletion",
   arXiv:2303.10866, https://arxiv.org/abs/2303.10866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10866.UpperBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# Running-Time and Enumeration Lower Bounds (`arXiv:2303.10866`)

This module formalizes the disjoint-triangles worst-case digraph family from Sections 6 and 7 of
`arXiv:2303.10866` (`main.tex`, Figure 1) and proves:

* `disjointTriangles k`: the disjoint union of `k` directed 3-cycles on `3 * k` vertices.
* `card_minimalKFVD_disjointTriangles`: exact enumeration `3 ^ k` of all inclusion-wise minimal
  knot-free vertex deletion sets of `disjointTriangles k`.
* `theorem6_minimal_kfvd_lower_bound` (`Theorem 6`): infinite family of loopless digraphs on
  `n = 3 * k` vertices with `3 ^ k ≥ 1.4422 ^ n` inclusion-wise minimal KFVDs.
* `theorem4_algorithm_lower_bound` (`Theorem 4`): `Algorithm 2` (`kfvdAlgo`) explores at least
  `3 ^ k ≥ 1.4422 ^ n` leaves, search-tree nodes, and work steps on `disjointTriangles k`.
-/

public section

namespace Papers.arxiv_2303_10866

/-! ### Lower-bound base `1.4422` and disjoint-triangles digraph family -/

/-- Published lower-bound base `1.4422` (`1.4422 ^ 3 ≤ 3`). -/
@[expose] noncomputable def kfvdLowerBase : ℝ := (14422 / 10000 : ℝ)

theorem kfvdLowerBase_pow_three_le : kfvdLowerBase ^ 3 ≤ 3 := by
  unfold kfvdLowerBase; norm_num

theorem kfvdLowerBase_pow_three_mul_le (k : ℕ) :
    kfvdLowerBase ^ (3 * k) ≤ (3 ^ k : ℝ) := by
  rw [pow_mul]
  have hnonneg : (0 : ℝ) ≤ kfvdLowerBase ^ 3 := by unfold kfvdLowerBase; positivity
  exact (pow_le_pow_left₀ hnonneg kfvdLowerBase_pow_three_le k).trans_eq (by norm_cast)

/-- The disjoint union of `k` directed 3-cycles `(3i) → (3i+1) → (3i+2) → (3i)` on `Fin (3 * k)`
(Figure 1 of `arXiv:2303.10866`). -/
def disjointTriangles (k : ℕ) : Digraph (Fin (3 * k)) where
  Adj u v := u.val / 3 = v.val / 3 ∧ (u.val % 3 + 1) % 3 = v.val % 3

theorem disjointTriangles_adj_iff (k : ℕ) (u v : Fin (3 * k)) :
    (disjointTriangles k).Adj u v ↔
      u.val / 3 = v.val / 3 ∧ (u.val % 3 + 1) % 3 = v.val % 3 := by
  rfl

instance instIrreflDisjointTriangles (k : ℕ) : Std.Irrefl (disjointTriangles k).Adj where
  irrefl u h := by
    rw [disjointTriangles_adj_iff] at h
    omega

instance instDecidableRelDisjointTriangles (k : ℕ) : DecidableRel (disjointTriangles k).Adj :=
  fun u v ↦ decidable_of_iff _ (disjointTriangles_adj_iff k u v).symm

/-- The `r`-th vertex (`r ∈ {0, 1, 2}`) of the `i`-th directed triangle in `disjointTriangles k`. -/
def triVertex {k : ℕ} (i : Fin k) (r : Fin 3) : Fin (3 * k) :=
  ⟨3 * i.val + r.val, by omega⟩

theorem triVertex_val {k : ℕ} (i : Fin k) (r : Fin 3) :
    (triVertex i r).val = 3 * i.val + r.val := by rfl

theorem triVertex_div {k : ℕ} (i : Fin k) (r : Fin 3) :
    (triVertex i r).val / 3 = i.val := by
  rw [triVertex_val]; omega

theorem triVertex_mod {k : ℕ} (i : Fin k) (r : Fin 3) :
    (triVertex i r).val % 3 = r.val := by
  rw [triVertex_val]; omega

theorem triVertex_eq_iff {k : ℕ} {i j : Fin k} {r s : Fin 3} :
    triVertex i r = triVertex j s ↔ i = j ∧ r = s := by
  constructor
  · intro h
    have hv : 3 * i.val + r.val = 3 * j.val + s.val := congrArg Fin.val h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The `i`-th directed 3-cycle block `{aᵢ, bᵢ, cᵢ}` in `disjointTriangles k`. -/
def triBlock {k : ℕ} (i : Fin k) : Finset (Fin (3 * k)) :=
  {triVertex i 0, triVertex i 1, triVertex i 2}

theorem mem_triBlock_iff {k : ℕ} {i : Fin k} {u : Fin (3 * k)} :
    u ∈ triBlock i ↔ u.val / 3 = i.val := by
  simp only [triBlock, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> exact triVertex_div i _
  · intro hdiv
    have hmod : u.val % 3 = 0 ∨ u.val % 3 = 1 ∨ u.val % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · left; apply Fin.ext; rw [triVertex_val]; omega
    · right; left; apply Fin.ext; rw [triVertex_val]; omega
    · right; right; apply Fin.ext; rw [triVertex_val]; omega

theorem card_triBlock {k : ℕ} (i : Fin k) : (triBlock i).card = 3 := by
  have h01 : triVertex i 0 ≠ triVertex i 1 := by intro h; simp [triVertex_eq_iff] at h
  have h02 : triVertex i 0 ≠ triVertex i 2 := by intro h; simp [triVertex_eq_iff] at h
  have h12 : triVertex i 1 ≠ triVertex i 2 := by intro h; simp [triVertex_eq_iff] at h
  simp only [triBlock]
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]

/-- Choosing one vertex `f i ∈ {0, 1, 2}` from each directed 3-cycle `i ∈ Fin k`. -/
def triChoiceSet (k : ℕ) (f : Fin k → Fin 3) : Finset (Fin (3 * k)) :=
  Finset.univ.image fun i ↦ triVertex i (f i)

theorem mem_triChoiceSet_iff {k : ℕ} {f : Fin k → Fin 3} {u : Fin (3 * k)} :
    u ∈ triChoiceSet k f ↔ ∃ i : Fin k, u = triVertex i (f i) := by
  simp [triChoiceSet, eq_comm]

theorem triChoiceSet_injective (k : ℕ) : Function.Injective (triChoiceSet k) := by
  intro f g hfg
  funext i
  have hmem : triVertex i (f i) ∈ triChoiceSet k g := by
    rw [← hfg, mem_triChoiceSet_iff]; exact ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := mem_triChoiceSet_iff.mp hmem
  obtain ⟨hij, hrf⟩ := triVertex_eq_iff.mp hj
  subst hij
  exact hrf

theorem card_triChoiceSet (k : ℕ) (f : Fin k → Fin 3) : (triChoiceSet k f).card = k := by
  rw [triChoiceSet, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact (triVertex_eq_iff.mp hij).1

/-! ### Exact characterization of minimal KFVDs of `disjointTriangles k` -/

private theorem triBlock_isKnotIn {k : ℕ} {W : Finset (Fin (3 * k))} {i : Fin k}
    (hsub : triBlock i ⊆ W) :
    IsKnotIn (disjointTriangles k) W (triBlock i) := by
  have h0W : triVertex i 0 ∈ W := hsub (by simp [triBlock])
  have h1W : triVertex i 1 ∈ W := hsub (by simp [triBlock])
  have h2W : triVertex i 2 ∈ W := hsub (by simp [triBlock])
  have h01 : (disjointTriangles k).Adj (triVertex i 0) (triVertex i 1) := by
    rw [disjointTriangles_adj_iff, triVertex_div, triVertex_div, triVertex_mod, triVertex_mod]
    simp
  have h12 : (disjointTriangles k).Adj (triVertex i 1) (triVertex i 2) := by
    rw [disjointTriangles_adj_iff, triVertex_div, triVertex_div, triVertex_mod, triVertex_mod]
    simp
  have h20 : (disjointTriangles k).Adj (triVertex i 2) (triVertex i 0) := by
    rw [disjointTriangles_adj_iff, triVertex_div, triVertex_div, triVertex_mod, triVertex_mod]
    simp
  have r01 : ReachesIn (disjointTriangles k) W (triVertex i 0) (triVertex i 1) :=
    reachesIn_single h0W h1W h01
  have r12 : ReachesIn (disjointTriangles k) W (triVertex i 1) (triVertex i 2) :=
    reachesIn_single h1W h2W h12
  have r20 : ReachesIn (disjointTriangles k) W (triVertex i 2) (triVertex i 0) :=
    reachesIn_single h2W h0W h20
  refine ⟨hsub, by rw [card_triBlock]; omega, ?_, ?_⟩
  · intro u hu v hv
    simp only [triBlock, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact stronglyConnectedIn_refl _ _ _
    · exact ⟨r01, reachesIn_trans r12 r20⟩
    · exact ⟨reachesIn_trans r01 r12, r20⟩
    · exact ⟨reachesIn_trans r12 r20, r01⟩
    · exact stronglyConnectedIn_refl _ _ _
    · exact ⟨r12, reachesIn_trans r20 r01⟩
    · exact ⟨r20, reachesIn_trans r01 r12⟩
    · exact ⟨reachesIn_trans r20 r01, r12⟩
    · exact stronglyConnectedIn_refl _ _ _
  · intro u hu w _ hadj
    rw [mem_triBlock_iff] at hu ⊢
    rw [disjointTriangles_adj_iff] at hadj
    omega

theorem isKFVD_triChoiceSet (k : ℕ) (f : Fin k → Fin 3) :
    IsKFVD (disjointTriangles k) (triChoiceSet k f) := by
  rw [isKFVD_iff_isKFVDIn]
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [isKnotFreeIn_iff_forall_reaches_sink]
  intro u hu
  have hu_not : u ∉ triChoiceSet k f := (Finset.mem_sdiff.mp hu).2
  let i : Fin k := ⟨u.val / 3, by omega⟩
  let r : Fin 3 := ⟨u.val % 3, by omega⟩
  have hu_eq : u = triVertex i r := by
    apply Fin.ext; rw [triVertex_val]; simp only [i, r]; omega
  let sMod : Fin 3 := ⟨((f i).val + 2) % 3, by omega⟩
  let s : Fin (3 * k) := triVertex i sMod
  have hs_not : s ∉ triChoiceSet k f := by
    intro hmem
    obtain ⟨j, hj⟩ := mem_triChoiceSet_iff.mp hmem
    obtain ⟨hij, hrm⟩ := triVertex_eq_iff.mp hj
    subst hij
    have hval : ((f i).val + 2) % 3 = (f i).val := congrArg Fin.val hrm
    omega
  have hs_rem : s ∈ Finset.univ \ triChoiceSet k f :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs_not⟩
  have hs_sink : IsSinkIn (disjointTriangles k) (Finset.univ \ triChoiceSet k f) s := by
    refine ⟨hs_rem, fun w hw hadj ↦ ?_⟩
    rw [disjointTriangles_adj_iff] at hadj
    have hw_eq : w = triVertex i (f i) := by
      apply Fin.ext
      rw [triVertex_val]
      have hdiv : w.val / 3 = i.val := by rw [← hadj.1, triVertex_div]
      have hmod : w.val % 3 = (f i).val := by
        rw [← hadj.2, triVertex_mod]; dsimp only [sMod]; omega
      omega
    exact (Finset.mem_sdiff.mp hw).2 (mem_triChoiceSet_iff.mpr ⟨i, hw_eq⟩)
  refine ⟨s, hs_sink, ?_⟩
  have hr_ne : r ≠ f i := fun h ↦ hu_not (mem_triChoiceSet_iff.mpr ⟨i, h ▸ hu_eq⟩)
  by_cases hrs : r = sMod
  · rw [hu_eq, hrs]; exact reachesIn_refl _ _ _
  · have hadj_us : (disjointTriangles k).Adj u s := by
      rw [hu_eq, disjointTriangles_adj_iff, triVertex_div, triVertex_div,
        triVertex_mod, triVertex_mod]
      refine ⟨rfl, ?_⟩
      have h1 : r.val ≠ (f i).val := fun h ↦ hr_ne (Fin.ext h)
      have h2 : r.val ≠ ((f i).val + 2) % 3 := fun h ↦ hrs (Fin.ext h)
      dsimp only [sMod]
      omega
    exact reachesIn_single hu hs_rem hadj_us

theorem isMinimalKFVD_triChoiceSet (k : ℕ) (f : Fin k → Fin 3) :
    IsMinimalKFVD (disjointTriangles k) (triChoiceSet k f) := by
  refine ⟨isKFVD_triChoiceSet k f, fun S' hss hS' ↦ ?_⟩
  obtain ⟨u, huS, huS'⟩ := Finset.exists_of_ssubset hss
  obtain ⟨i, rfl⟩ := mem_triChoiceSet_iff.mp huS
  have hsub : triBlock i ⊆ Finset.univ \ S' := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvS' ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_triChoiceSet_iff.mp (hss.subset hvS')
    have hij : j = i := by
      have hdiv := mem_triBlock_iff.mp hv
      rw [hj, triVertex_div] at hdiv
      exact Fin.ext hdiv
    subst hij
    exact huS' (hj ▸ hvS')
  exact hS' (triBlock i) (triBlock_isKnotIn hsub)

/-- Exact characterization: `S` is an inclusion-wise minimal KFVD of `disjointTriangles k` if and
only if `S` picks exactly one vertex from each of the `k` directed 3-cycles. -/
theorem isMinimalKFVD_disjointTriangles_iff (k : ℕ) (S : Finset (Fin (3 * k))) :
    IsMinimalKFVD (disjointTriangles k) S ↔ ∃ f : Fin k → Fin 3, S = triChoiceSet k f := by
  constructor
  · intro hmin
    have hhit : ∀ i : Fin k, ∃ r : Fin 3, triVertex i r ∈ S := by
      intro i
      by_contra hno
      push Not at hno
      have hsub : triBlock i ⊆ Finset.univ \ S := by
        intro v hv
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvS ↦ ?_⟩
        simp only [triBlock, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hno 0 hvS
        · exact hno 1 hvS
        · exact hno 2 hvS
      exact hmin.kfvd (triBlock i) (triBlock_isKnotIn hsub)
    classical
    let f : Fin k → Fin 3 := fun i ↦ (hhit i).choose
    have hf_sub : triChoiceSet k f ⊆ S := by
      intro v hv
      obtain ⟨i, rfl⟩ := mem_triChoiceSet_iff.mp hv
      exact (hhit i).choose_spec
    have heq : triChoiceSet k f = S := by
      by_contra hne
      exact hmin.minimal (triChoiceSet k f) (Finset.ssubset_iff_subset_ne.mpr ⟨hf_sub, hne⟩)
        (isKFVD_triChoiceSet k f)
    exact ⟨f, heq.symm⟩
  · rintro ⟨f, rfl⟩
    exact isMinimalKFVD_triChoiceSet k f

/-- Exact count: `disjointTriangles k` has exactly `3 ^ k` inclusion-wise minimal KFVDs. -/
theorem card_minimalKFVD_disjointTriangles (k : ℕ) :
    (minimalKFVDs (disjointTriangles k)).card = 3 ^ k := by
  have heq : minimalKFVDs (disjointTriangles k) = Finset.univ.image (triChoiceSet k) := by
    ext S
    simp only [mem_minimalKFVDs_iff, Finset.mem_image, Finset.mem_univ, true_and,
      isMinimalKFVD_disjointTriangles_iff, eq_comm]
  rw [heq, Finset.card_image_of_injective _ (triChoiceSet_injective k), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Optimum KFVD cardinality of `disjointTriangles k` is `k`. -/
theorem kfvdNum_disjointTriangles (k : ℕ) : kfvdNum (disjointTriangles k) = k := by
  apply le_antisymm
  · calc kfvdNum (disjointTriangles k)
        ≤ (triChoiceSet k fun _ ↦ 0).card := kfvdNum_le_card (isKFVD_triChoiceSet k _)
      _ = k := card_triChoiceSet k _
  · obtain ⟨S, hS, hcard⟩ := exists_isKFVD_card_eq_kfvdNum (disjointTriangles k)
    have hmin : IsMinimalKFVD (disjointTriangles k) S := ⟨hS, fun S' hss hS' ↦ by
      have hlt : S'.card < S.card := Finset.card_lt_card hss
      have hle : kfvdNum (disjointTriangles k) ≤ S'.card := kfvdNum_le_card hS'
      omega⟩
    obtain ⟨f, rfl⟩ := (isMinimalKFVD_disjointTriangles_iff k S).mp hmin
    rw [← hcard, card_triChoiceSet]

/-! ### Theorem 6 and Theorem 4 -/

/-- `Theorem 6` (`thm:kfvd_enum_lower`): for every `k : ℕ`, the loopless digraph
`disjointTriangles k` on `n = 3 * k` vertices has exactly `3 ^ k ≥ 1.4422 ^ n` inclusion-wise
minimal knot-free vertex deletion sets. -/
theorem theorem6_minimal_kfvd_lower_bound (k : ℕ) :
    (minimalKFVDs (disjointTriangles k)).card = 3 ^ k ∧
      kfvdLowerBase ^ (Fintype.card (Fin (3 * k))) ≤
        ((minimalKFVDs (disjointTriangles k)).card : ℝ) := by
  have hcard := card_minimalKFVD_disjointTriangles k
  refine ⟨hcard, ?_⟩
  rw [Fintype.card_fin, hcard]
  exact_mod_cast kfvdLowerBase_pow_three_mul_le k

/-- `Theorem 4` (`thm:kfvd_lower`): on `disjointTriangles k` (`n = 3 * k` vertices), `Algorithm 2`
(`kfvdAlgo`) explores at least `3 ^ k ≥ 1.4422 ^ n` leaves, search-tree nodes, and work steps. -/
theorem theorem4_algorithm_lower_bound (k : ℕ) :
    3 ^ k ≤ (kfvdAlgo (disjointTriangles k)).leaves.length ∧
      kfvdLowerBase ^ (Fintype.card (Fin (3 * k))) ≤
        ((kfvdAlgo (disjointTriangles k)).leaves.length : ℝ) ∧
      kfvdLowerBase ^ (Fintype.card (Fin (3 * k))) ≤
        ((kfvdAlgo (disjointTriangles k)).nodeCount : ℝ) ∧
      kfvdLowerBase ^ (Fintype.card (Fin (3 * k))) ≤
        ((kfvdAlgo (disjointTriangles k)).workSteps : ℝ) := by
  have hsub : minimalKFVDs (disjointTriangles k) ⊆
      (kfvdAlgo (disjointTriangles k)).leaves.toFinset := by
    intro S hS
    rw [List.mem_toFinset]
    exact kfvdAlgo_mem_leaves_of_isMinimalKFVD (mem_minimalKFVDs_iff.mp hS)
  have hleaves_ge : 3 ^ k ≤ (kfvdAlgo (disjointTriangles k)).leaves.length := by
    calc 3 ^ k
        = (minimalKFVDs (disjointTriangles k)).card :=
          (card_minimalKFVD_disjointTriangles k).symm
      _ ≤ (kfvdAlgo (disjointTriangles k)).leaves.toFinset.card := Finset.card_le_card hsub
      _ ≤ (kfvdAlgo (disjointTriangles k)).leaves.length := List.toFinset_card_le _
  have hsnd := kfvdBranch_sound (disjointTriangles k) Finset.univ Finset.univ
  rw [← kfvdAlgo_eq_kfvdBranch] at hsnd
  have hln : (kfvdAlgo (disjointTriangles k)).leaves.length ≤
      (kfvdAlgo (disjointTriangles k)).nodeCount := hsnd.2.2.2.2.2.1
  have hnw : (kfvdAlgo (disjointTriangles k)).nodeCount ≤
      (kfvdAlgo (disjointTriangles k)).workSteps := hsnd.2.2.2.2.2.2
  have hpow : kfvdLowerBase ^ (Fintype.card (Fin (3 * k))) ≤ (3 ^ k : ℝ) := by
    rw [Fintype.card_fin]
    exact kfvdLowerBase_pow_three_mul_le k
  have h1 : (3 ^ k : ℝ) ≤ ((kfvdAlgo (disjointTriangles k)).leaves.length : ℝ) := by
    exact_mod_cast hleaves_ge
  have h2 : ((kfvdAlgo (disjointTriangles k)).leaves.length : ℝ) ≤
      ((kfvdAlgo (disjointTriangles k)).nodeCount : ℝ) := by exact_mod_cast hln
  have h3 : ((kfvdAlgo (disjointTriangles k)).nodeCount : ℝ) ≤
      ((kfvdAlgo (disjointTriangles k)).workSteps : ℝ) := by exact_mod_cast hnw
  exact ⟨hleaves_ge, hpow.trans h1, (hpow.trans h1).trans h2,
    ((hpow.trans h1).trans h2).trans h3⟩

end Papers.arxiv_2303_10866
