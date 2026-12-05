module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13282.CycleDecomposition
public import Papers.arxiv_2306_13282.TriangularGrid

/-!
# Triangular Lattice Grids: Perimeter Geodesic Loaded Cycles and Lower Bound on `glc`

This module formalizes the perimeter geodesic loaded cycle construction and outer diameter-width
lower bound on the finite triangular lattice graphs $T_n$ from Eli Berger and Paul Seymour's
*Bounded diameter tree-decompositions* (`arXiv:2306.13282`), together with
concrete `[Nontrivial]` witnesses on $T_1$ and $T_2$:

1. **Perimeter geodesic loaded cycle and lower bound on $\mathrm{glc}(T_n)$ (`main.tex:402–407`)**:
   - `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_triangularGridGraph` and
     `Papers.arxiv_2306_13282.le_glc_triangularGridGraph`.
   - `Papers.arxiv_2306_13282.three_mul_odw_triangularGridGraph`,
     `Papers.arxiv_2306_13282.div_three_le_odw_triangularGridGraph`, and
     `Papers.arxiv_2306_13282.exists_finite_odw_ge_and_forall_isGeodesic_length_eq_three`.
2. **Concrete `[Nontrivial]` witnesses**:
   - Positive geodesic $3$-cycle and $3 \le \mathrm{glc}(T_1)$ on `triangularGridGraph 1`
     (`Papers.arxiv_2306_13282.exists_isGeodesic_triangle_triangularGridOne`,
     `Papers.arxiv_2306_13282.three_le_glc_triangularGridOne`);
     positive geodesic loaded cycle of load $2$ and negative non-geodesic $4$-cycle on
     `triangularGridGraph 2`
     (`Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_triangularGridTwo`,
     `Papers.arxiv_2306_13282.exists_not_isGeodesic_fourCycle_triangularGridTwo`).

## Main declarations

- `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_triangularGridGraph`,
  `Papers.arxiv_2306_13282.le_glc_triangularGridGraph`,
  `Papers.arxiv_2306_13282.three_mul_odw_triangularGridGraph`,
  `Papers.arxiv_2306_13282.div_three_le_odw_triangularGridGraph`,
  `Papers.arxiv_2306_13282.div_three_le_odw_canonicalTriangularGridGraph`,
  `Papers.arxiv_2306_13282.exists_finite_odw_ge_and_forall_isGeodesic_length_eq_three`.
- `Papers.arxiv_2306_13282.exists_isGeodesic_triangle_triangularGridOne`,
  `Papers.arxiv_2306_13282.three_le_glc_triangularGridOne`,
  `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_triangularGridTwo`,
  `Papers.arxiv_2306_13282.exists_not_isGeodesic_fourCycle_triangularGridTwo`.

## Source correspondence

- `main.tex` (`\label{geodesic}`, lines 381–384, 402–407):
  `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_triangularGridGraph`,
  `Papers.arxiv_2306_13282.le_glc_triangularGridGraph`,
  `Papers.arxiv_2306_13282.three_mul_odw_triangularGridGraph`,
  `Papers.arxiv_2306_13282.div_three_le_odw_triangularGridGraph`,
  `Papers.arxiv_2306_13282.div_three_le_odw_canonicalTriangularGridGraph`,
  `Papers.arxiv_2306_13282.exists_finite_odw_ge_and_forall_isGeodesic_length_eq_three`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_13282

open SimpleGraph

/-! ### 1. Perimeter Geodesic Loaded Cycle and Lower Bound on `glc` -/

section PerimeterLoadedCycle

private def perimVert (n i : ℕ) : TriangularGridVertex (n + 1) :=
  if h1 : i ≤ n + 1 then
    triMk i (n + 1 - i) 0 (by omega)
  else if h2 : i ≤ 2 * (n + 1) then
    triMk (2 * (n + 1) - i) 0 (i - (n + 1)) (by omega)
  else if h3 : i ≤ 3 * (n + 1) then
    triMk 0 (i - 2 * (n + 1)) (3 * (n + 1) - i) (by omega)
  else
    triMk 0 (n + 1) 0 (by omega)

private lemma perimVert_end (n : ℕ) : perimVert n (3 * (n + 1)) = perimVert n 0 := by
  refine TriangularGridVertex.ext ?_ ?_ <;>
    · dsimp [perimVert]; split_ifs <;> simp only [triA_triMk, triB_triMk] <;> omega

private lemma perimVert_inj {n i j : ℕ} (hi : i < 3 * (n + 1)) (hj : j < 3 * (n + 1))
    (h : perimVert n i = perimVert n j) : i = j := by
  have ha := congrArg triA h
  have hb := congrArg triB h
  have hc := congrArg triC h
  dsimp [perimVert] at ha hb hc
  split_ifs at ha hb hc <;> simp only [triA_triMk, triB_triMk, triC_triMk] at ha hb hc <;> omega

private lemma perimVert_adj (n : ℕ) {i : ℕ} (hi : i < 3 * (n + 1)) :
    (triangularGridGraph (n + 1)).Adj (perimVert n i) (perimVert n (i + 1)) := by
  rw [triangularGridGraph_adj]
  dsimp [perimVert]
  split_ifs <;> simp only [triA_triMk, triB_triMk, triC_triMk] <;> omega

private def perimWalk (n i m : ℕ) (hm : i + m ≤ 3 * (n + 1)) :
    (triangularGridGraph (n + 1)).Walk (perimVert n i) (perimVert n (i + m)) :=
  match m with
  | 0 => Walk.nil
  | m + 1 =>
    (Walk.cons (perimVert_adj n (by omega))
      (perimWalk n (i + 1) m (by omega))).copy rfl (by rw [Nat.add_assoc, Nat.add_comm 1 m])

private lemma perimWalk_length (n i m : ℕ) (hm : i + m ≤ 3 * (n + 1)) :
    (perimWalk n i m hm).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [perimWalk, Walk.length_copy, Walk.length_cons]
    rw [ih (i + 1) (by omega)]

private lemma perimWalk_getVert (n i m : ℕ) (hm : i + m ≤ 3 * (n + 1)) {t : ℕ} (ht : t ≤ m) :
    (perimWalk n i m hm).getVert t = perimVert n (i + t) := by
  induction m generalizing i t with
  | zero => obtain rfl : t = 0 := Nat.le_zero.mp ht; rfl
  | succ m ih =>
    cases t with
    | zero => simp [perimWalk]
    | succ t =>
      simp only [perimWalk, Walk.getVert_copy, Walk.getVert_cons_succ]
      rw [ih (i + 1) (by omega) (Nat.le_of_succ_le_succ ht)]
      congr 1; omega

private lemma perimWalk_isPath (n i m : ℕ) (hm : i + m ≤ 3 * (n + 1))
    (hstrict : 0 < i ∨ m < 3 * (n + 1)) : (perimWalk n i m hm).IsPath := by
  rw [← Walk.IsPath.getVert_injOn_iff]
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Set.mem_ofPred_eq, perimWalk_length] at ht₁ ht₂
  rw [perimWalk_getVert n i m hm ht₁, perimWalk_getVert n i m hm ht₂] at heq
  rcases lt_or_eq_of_le (show i + t₁ ≤ 3 * (n + 1) by omega) with h1 | h1 <;>
    rcases lt_or_eq_of_le (show i + t₂ ≤ 3 * (n + 1) by omega) with h2 | h2
  · have := perimVert_inj h1 h2 heq; omega
  · rw [h2, perimVert_end] at heq
    have := perimVert_inj h1 (by omega) heq; omega
  · rw [h1, perimVert_end] at heq
    have := perimVert_inj (by omega) h2 heq; omega
  · omega

private lemma perimWalk_edges_subset (n i m : ℕ) (hm : i + m ≤ 3 * (n + 1)) :
    ∀ e ∈ (perimWalk n i m hm).edges,
      ∃ t : ℕ, t < 3 * (n + 1) ∧ e = s(perimVert n t, perimVert n (t + 1)) := by
  induction m generalizing i with
  | zero => intro e he; simp [perimWalk] at he
  | succ m ih =>
    intro e he
    simp only [perimWalk, Walk.edges_copy, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨i, by omega, rfl⟩
    · exact ih (i + 1) (by omega) e he'

private lemma mem_perimWalk_edges (n i m : ℕ) (hm : i + m ≤ 3 * (n + 1)) {t : ℕ}
    (hit : i ≤ t) (htim : t < i + m) :
    s(perimVert n t, perimVert n (t + 1)) ∈ (perimWalk n i m hm).edges := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    simp only [perimWalk, Walk.edges_copy, Walk.edges_cons, List.mem_cons]
    rcases eq_or_lt_of_le hit with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (ih (i + 1) (by omega) (by omega) (by omega))

private lemma perimWalk_edge_idx_bounds (n i m : ℕ) (hm : i + m < 3 * (n + 1)) {t : ℕ}
    (ht : t < 3 * (n + 1))
    (hmem : s(perimVert n t, perimVert n (t + 1)) ∈ (perimWalk n i m (Nat.le_of_lt hm)).edges) :
    i ≤ t ∧ t < i + m := by
  induction m generalizing i with
  | zero => simp [perimWalk] at hmem
  | succ m ih =>
    simp only [perimWalk, Walk.edges_copy, Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · have hset : perimVert n t ∈ s(perimVert n i, perimVert n (i + 1)) :=
        hhead ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hset with h0 | h1
      · have := perimVert_inj ht (by omega) h0; omega
      · have hti1 := perimVert_inj ht (by omega) h1
        have hset2 : perimVert n (t + 1) ∈ s(perimVert n i, perimVert n (i + 1)) :=
          hhead ▸ Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hset2 with h2 | h3
        · rcases lt_or_eq_of_le (show t + 1 ≤ 3 * (n + 1) by omega) with ht1 | ht1
          · have := perimVert_inj ht1 (by omega) h2; omega
          · rw [ht1, perimVert_end] at h2
            have := perimVert_inj (by omega) (by omega) h2; omega
        · rcases lt_or_eq_of_le (show t + 1 ≤ 3 * (n + 1) by omega) with ht1 | ht1
          · have := perimVert_inj ht1 (by omega) h3; omega
          · rw [ht1, perimVert_end] at h3
            have := perimVert_inj (by omega) (by omega) h3; omega
    · obtain ⟨h1, h2⟩ := ih (i + 1) (by omega) htail
      omega

private lemma perimWalk_disjoint_F (n i m : ℕ) (hm : i + m ≤ 3 * (n + 1)) (hi : n + 1 ≤ i)
    {F : Finset (Sym2 (TriangularGridVertex (n + 1)))}
    (hF : F = (Finset.range (n + 1)).image fun t ↦ s(perimVert n t, perimVert n (t + 1))) :
    ({e : Sym2 (TriangularGridVertex (n + 1)) | e ∈ (perimWalk n i m hm).edges} ∩
      (F : Set (Sym2 (TriangularGridVertex (n + 1))))).ncard = 0 := by
  rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro e ⟨he_w, he_F⟩
  rw [hF, Finset.mem_coe, Finset.mem_image] at he_F
  obtain ⟨t, ht, rfl⟩ := he_F
  rw [Finset.mem_range] at ht
  have hc_t0 : triC (perimVert n t) = 0 := by
    dsimp [perimVert]; split_ifs <;> simp only [triC_triMk] <;> omega
  have hc_t1 : triC (perimVert n (t + 1)) = 0 := by
    dsimp [perimVert]; split_ifs <;> simp only [triC_triMk] <;> omega
  have hc_zero : ∀ z ∈ s(perimVert n t, perimVert n (t + 1)), triC z = 0 := fun z hz ↦ by
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  induction m generalizing i with
  | zero => simp [perimWalk] at he_w
  | succ m ih =>
    simp only [perimWalk, Walk.edges_copy, Walk.edges_cons, List.mem_cons] at he_w
    rcases he_w with hhead | htail
    · have h0 : triC (perimVert n i) = 0 := hc_zero _ (hhead ▸ Sym2.mem_mk_left _ _)
      have h1 : triC (perimVert n (i + 1)) = 0 := hc_zero _ (hhead ▸ Sym2.mem_mk_right _ _)
      dsimp [perimVert] at h0 h1
      split_ifs at h0 h1 <;> simp only [triC_triMk] at h0 h1 <;> omega
    · exact ih (i + 1) (by omega) (by omega) htail

private lemma perimWalk_ncard_inter_le (n i m : ℕ) (hm : i + m ≤ 3 * (n + 1))
    (F : Finset (Sym2 (TriangularGridVertex (n + 1)))) :
    ({e : Sym2 (TriangularGridVertex (n + 1)) | e ∈ (perimWalk n i m hm).edges} ∩
      (F : Set (Sym2 (TriangularGridVertex (n + 1))))).ncard ≤ m := by
  classical
  have hsub : {e : Sym2 (TriangularGridVertex (n + 1)) | e ∈ (perimWalk n i m hm).edges} ∩
      (F : Set (Sym2 (TriangularGridVertex (n + 1)))) ⊆
      ((perimWalk n i m hm).edges.toFinset : Set (Sym2 (TriangularGridVertex (n + 1)))) :=
    fun _ he ↦ by simp [he.1]
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  exact hle.trans ((List.toFinset_card_le _).trans (by rw [Walk.length_edges, perimWalk_length]))

private def perimWalkBetween (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ 3 * (n + 1)) :
    (triangularGridGraph (n + 1)).Walk (perimVert n i) (perimVert n j) :=
  (perimWalk n i (j - i) (by omega)).copy rfl (by congr 1; omega)

private lemma ncard_inter_union_le {α : Type*} (A B C : Set α) (F : Finset α)
    (hsub : A ∩ (F : Set α) ⊆ (B ∩ (F : Set α)) ∪ (C ∩ (F : Set α))) :
    (A ∩ (F : Set α)).ncard ≤ (B ∩ (F : Set α)).ncard + (C ∩ (F : Set α)).ncard := by
  have hle1 := Set.ncard_le_ncard hsub
    ((F.finite_toSet.subset Set.inter_subset_right).union
      (F.finite_toSet.subset Set.inter_subset_right))
  exact hle1.trans (Set.ncard_union_le _ _)

private def perimFullWalk (n : ℕ) :
    (triangularGridGraph (n + 1)).Walk (perimVert n 0) (perimVert n 0) :=
  (perimWalk n 0 (3 * (n + 1)) (by omega)).copy rfl (by simpa using perimVert_end n)

private lemma perimFullWalk_isCycle (n : ℕ) : (perimFullWalk n).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by rw [perimFullWalk, Walk.length_copy, perimWalk_length]; omega⟩
  have hlen : (perimFullWalk n).length = 3 * (n + 1) := by
    rw [perimFullWalk, Walk.length_copy, perimWalk_length]
  rw [← Walk.IsPath.getVert_injOn_iff]
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq, Walk.length_tail, hlen] at ha hb
  rw [Walk.getVert_tail, Walk.getVert_tail] at hab
  have hget : ∀ k, k ≤ 3 * (n + 1) → (perimFullWalk n).getVert k = perimVert n k := fun k hk ↦ by
    dsimp [perimFullWalk]
    rw [Walk.getVert_copy, perimWalk_getVert n 0 (3 * (n + 1)) (by omega) hk, Nat.zero_add]
  rw [hget (a + 1) (by omega), hget (b + 1) (by omega)] at hab
  rcases lt_or_eq_of_le (show a + 1 ≤ 3 * (n + 1) by omega) with ha1 | ha1 <;>
    rcases lt_or_eq_of_le (show b + 1 ≤ 3 * (n + 1) by omega) with hb1 | hb1
  · have := perimVert_inj ha1 hb1 hab; omega
  · rw [hb1, perimVert_end] at hab; have := perimVert_inj ha1 (by omega) hab; omega
  · rw [ha1, perimVert_end] at hab; have := perimVert_inj (by omega) hb1 hab; omega
  · omega

private def perimCycle (n : ℕ) : SimpleCycle (triangularGridGraph (n + 1)) :=
  SimpleCycle.ofWalk (perimFullWalk n) (perimFullWalk_isCycle n)

private def perimLoad (n : ℕ) : Finset (Sym2 (TriangularGridVertex (n + 1))) :=
  (Finset.range (n + 1)).image fun t ↦ s(perimVert n t, perimVert n (t + 1))

private lemma perimCycle_isArc_between (n i j : ℕ) (hij : i < j) (hj : j < 3 * (n + 1)) :
    IsCycleArc (perimCycle n) (perimWalkBetween n i j hij.le hj.le) := by
  rw [isCycleArc_iff]
  refine ⟨?_, fun h ↦ Nat.ne_of_lt hij (perimVert_inj (by omega) hj h), fun e he ↦ ?_⟩
  · dsimp [perimWalkBetween]; rw [Walk.isPath_copy]
    exact perimWalk_isPath n i (j - i) (by omega) (Or.inr (by omega))
  · rw [perimCycle, SimpleCycle.mem_edges_ofWalk_iff]
    dsimp [perimFullWalk, perimWalkBetween] at he ⊢; rw [Walk.edges_copy] at he ⊢
    obtain ⟨t, _, rfl⟩ := perimWalk_edges_subset n i (j - i) (by omega) e he
    exact mem_perimWalk_edges n 0 (3 * (n + 1)) (by omega) (Nat.zero_le t) (by omega)

private lemma perimCycle_pair_le_wrap (n i j : ℕ) (hi_lt : i < n + 1)
    (hj_gt : 2 * (n + 1) < j) (hj : j < 3 * (n + 1)) :
    loadedCycleDist (perimCycle n) (perimLoad n) (perimVert n i) (perimVert n j) ≤
      (triangularGridGraph (n + 1)).dist (perimVert n i) (perimVert n j) := by
  have hne : perimVert n i ≠ perimVert n j := fun h ↦ by
    have := perimVert_inj (by omega) hj h; omega
  rw [triangularGridGraph_dist_eq_triDist]
  let Q₁ : (triangularGridGraph (n + 1)).Walk (perimVert n j) (perimVert n 0) :=
    (perimWalk n j (3 * (n + 1) - j) (by omega)).copy rfl
      (by rw [show j + (3 * (n + 1) - j) = 3 * (n + 1) by omega, perimVert_end])
  let Q₂ : (triangularGridGraph (n + 1)).Walk (perimVert n 0) (perimVert n i) :=
    perimWalkBetween n 0 i (Nat.zero_le i) (by omega)
  let Q_rev := Q₁.append Q₂
  have hQ_rev : IsCycleArc (perimCycle n) Q_rev := by
    rw [isCycleArc_iff]
    refine ⟨?_, hne.symm, fun e he ↦ ?_⟩
    · rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      have hnd1 : Q₁.support.Nodup := Walk.IsPath.support_nodup (by
        dsimp [Q₁]; rw [Walk.isPath_copy]
        exact perimWalk_isPath n j (3 * (n + 1) - j) (by omega) (Or.inl (by omega)))
      have hnd2 : Q₂.support.Nodup := Walk.IsPath.support_nodup (by
        dsimp [Q₂, perimWalkBetween]; rw [Walk.isPath_copy]
        exact perimWalk_isPath n 0 i (by omega) (Or.inr (by omega)))
      refine ⟨hnd1, hnd2.tail, fun x hx1 y hy2 hxy ↦ ?_⟩
      subst hxy
      have hx1_idx : ∃ t, j ≤ t ∧ t ≤ 3 * (n + 1) ∧ x = perimVert n t := by
        obtain ⟨k, hkx, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hx1
        dsimp [Q₁] at hkx hkl; rw [Walk.length_copy, perimWalk_length] at hkl
        rw [Walk.getVert_copy, perimWalk_getVert n j (3 * (n + 1) - j) (by omega) hkl] at hkx
        exact ⟨j + k, by omega, by omega, hkx.symm⟩
      have hx2_idx : ∃ s, 1 ≤ s ∧ s ≤ i ∧ x = perimVert n s := by
        rcases eq_or_ne i 0 with rfl | hi0
        · have hlen0 : Q₂.length = 0 := by
            simp only [Q₂, perimWalkBetween, Walk.length_copy, perimWalk_length]
          have hsupp1 : Q₂.support.length = 1 := by rw [Q₂.length_support, hlen0]
          have htail0 : Q₂.support.tail = [] := List.length_eq_zero_iff.mp (by simp [hsupp1])
          rw [htail0] at hy2; exact (List.not_mem_nil hy2).elim
        · have hQ₂_nil : ¬ Q₂.Nil := fun hnil ↦
            hi0 (perimVert_inj (by omega) (by omega) hnil.eq).symm
          have hy2' : x ∈ Q₂.tail.support := (Q₂.support_tail_of_not_nil hQ₂_nil).symm ▸ hy2
          obtain ⟨k, hkx, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hy2'
          rw [Walk.length_tail] at hkl; rw [Walk.getVert_tail] at hkx
          dsimp [Q₂, perimWalkBetween] at hkx hkl
          rw [Walk.length_copy, perimWalk_length] at hkl
          rw [Walk.getVert_copy, perimWalk_getVert n 0 i (by omega) (by omega),
            Nat.zero_add] at hkx
          exact ⟨k + 1, by omega, by omega, hkx.symm⟩
      obtain ⟨t, hjt, ht3, rfl⟩ := hx1_idx
      obtain ⟨s, hs1, hsi, hts⟩ := hx2_idx
      rcases lt_or_eq_of_le ht3 with ht_lt | rfl
      · have := perimVert_inj ht_lt (by omega) hts; omega
      · rw [perimVert_end] at hts; have := perimVert_inj (by omega) (by omega) hts; omega
    · rw [Walk.edges_append, List.mem_append] at he
      rw [perimCycle, SimpleCycle.mem_edges_ofWalk_iff]
      dsimp [perimFullWalk]; rw [Walk.edges_copy]
      rcases he with he1 | he2
      · dsimp [Q₁] at he1; rw [Walk.edges_copy] at he1
        obtain ⟨t, _, rfl⟩ := perimWalk_edges_subset n j (3 * (n + 1) - j) (by omega) e he1
        exact mem_perimWalk_edges n 0 (3 * (n + 1)) (by omega) (Nat.zero_le t) (by omega)
      · dsimp [Q₂, perimWalkBetween] at he2; rw [Walk.edges_copy] at he2
        obtain ⟨t, _, rfl⟩ := perimWalk_edges_subset n 0 i (by omega) e he2
        exact mem_perimWalk_edges n 0 (3 * (n + 1)) (by omega) (Nat.zero_le t) (by omega)
  have h1 := loadedCycleDist_le_ncard_of_isCycleArc (perimLoad n) hQ_rev
  rw [loadedCycleDist_comm] at h1
  have hsplit : {e | e ∈ Q_rev.edges} ∩ (perimLoad n : Set _) ⊆
      ({e | e ∈ (perimWalk n j (3 * (n + 1) - j) (by omega)).edges} ∩ (perimLoad n : Set _)) ∪
      ({e | e ∈ (perimWalk n 0 i (by omega)).edges} ∩ (perimLoad n : Set _)) := by
    rintro e ⟨heQ, heF⟩
    simp only [Q_rev, Q₁, Q₂, perimWalkBetween, Walk.edges_append, Walk.edges_copy,
      List.mem_append] at heQ
    rcases heQ with h1' | h2' <;> [exact Or.inl ⟨h1', heF⟩; exact Or.inr ⟨h2', heF⟩]
  have hnc_le := ncard_inter_union_le _ _ _ (perimLoad n) hsplit
  have hQ₁_0 := perimWalk_disjoint_F n j (3 * (n + 1) - j) (by omega) (by omega)
    (F := perimLoad n) rfl
  have hQ₂_le := perimWalk_ncard_inter_le n 0 i (by omega) (perimLoad n)
  have hda : i ≤ triDist (perimVert n i) (perimVert n j) := by
    rw [triDist_def]
    have hAi : triA (perimVert n i) = i := by simp [perimVert, hi_lt.le]
    have hAj : triA (perimVert n j) = 0 := by
      simp [perimVert, show ¬ j ≤ n + 1 by omega, show ¬ j ≤ 2 * (n + 1) by omega, hj.le]
    omega
  omega

private lemma perimCycle_pair_le (n i j : ℕ) (hij : i < j) (hj : j < 3 * (n + 1)) :
    loadedCycleDist (perimCycle n) (perimLoad n) (perimVert n i) (perimVert n j) ≤
      (triangularGridGraph (n + 1)).dist (perimVert n i) (perimVert n j) := by
  by_cases hi_ge : n + 1 ≤ i
  · rw [triangularGridGraph_dist_eq_triDist]
    have h1 := loadedCycleDist_le_ncard_of_isCycleArc (perimLoad n)
      (perimCycle_isArc_between n i j hij hj)
    have hed : {e | e ∈ (perimWalkBetween n i j hij.le hj.le).edges} =
        {e | e ∈ (perimWalk n i (j - i) (by omega)).edges} := by
      ext e; simp [perimWalkBetween]
    rw [hed, perimWalk_disjoint_F n i (j - i) (by omega) hi_ge (F := perimLoad n) rfl] at h1
    omega
  · have hi_lt : i < n + 1 := by omega
    by_cases hj_le1 : j ≤ n + 1
    · rw [triangularGridGraph_dist_eq_triDist]
      have h1 := loadedCycleDist_le_ncard_of_isCycleArc (perimLoad n)
        (perimCycle_isArc_between n i j hij hj)
      have hed : {e | e ∈ (perimWalkBetween n i j hij.le hj.le).edges} =
          {e | e ∈ (perimWalk n i (j - i) (by omega)).edges} := by
        ext e; simp [perimWalkBetween]
      rw [hed] at h1
      have h2 := perimWalk_ncard_inter_le n i (j - i) (by omega) (perimLoad n)
      have hda : j - i ≤ triDist (perimVert n i) (perimVert n j) := by
        rw [triDist_def]
        have hAi : triA (perimVert n i) = i := by simp [perimVert, hi_lt.le]
        have hAj : triA (perimVert n j) = j := by simp [perimVert, hj_le1]
        omega
      omega
    · by_cases hj_le2 : j ≤ 2 * (n + 1)
      · rw [triangularGridGraph_dist_eq_triDist]
        have h1 := loadedCycleDist_le_ncard_of_isCycleArc (perimLoad n)
          (perimCycle_isArc_between n i j hij hj)
        have hsplit : {e | e ∈ (perimWalkBetween n i j hij.le hj.le).edges} ∩
              (perimLoad n : Set _) ⊆
            ({e | e ∈ (perimWalk n i (n + 1 - i) (by omega)).edges} ∩ (perimLoad n : Set _)) ∪
            ({e | e ∈ (perimWalk n (n + 1) (j - (n + 1)) (by omega)).edges} ∩
              (perimLoad n : Set _)) := by
          rintro e ⟨heP, heF⟩
          dsimp [perimWalkBetween] at heP; rw [Walk.edges_copy] at heP
          obtain ⟨t, ht_lt, rfl⟩ := perimWalk_edges_subset n i (j - i) (by omega) e heP
          obtain ⟨ht_ge, _⟩ := perimWalk_edge_idx_bounds n i (j - i) (by omega) ht_lt heP
          by_cases ht_n : t < n + 1
          · exact Or.inl ⟨mem_perimWalk_edges n i (n + 1 - i) (by omega) ht_ge (by omega), heF⟩
          · exact Or.inr ⟨mem_perimWalk_edges n (n + 1) (j - (n + 1)) (by omega)
              (by omega) (by omega), heF⟩
        have hnc_le := ncard_inter_union_le _ _ _ (perimLoad n) hsplit
        have hP₁_le := perimWalk_ncard_inter_le n i (n + 1 - i) (by omega) (perimLoad n)
        have hP₂_0 := perimWalk_disjoint_F n (n + 1) (j - (n + 1)) (by omega) le_rfl
          (F := perimLoad n) rfl
        have hdb : n + 1 - i ≤ triDist (perimVert n i) (perimVert n j) := by
          rw [triDist_def]
          have hBi : triB (perimVert n i) = n + 1 - i := by simp [perimVert, hi_lt.le]
          have hBj : triB (perimVert n j) = 0 := by
            simp [perimVert, hj_le2, show ¬ j ≤ n + 1 by omega]
          omega
        omega
      · exact perimCycle_pair_le_wrap n i j hi_lt (by omega) hj

/-- **Perimeter Geodesic Loaded Cycle** (`main.tex:402–406`): `triangularGridGraph (n + 1)`
admits a geodesic loaded cycle `(C, F)` of load `F.card = n + 1`. -/
theorem exists_isGeodesicLoadedCycle_triangularGridGraph (n : ℕ) :
    ∃ C : SimpleCycle (triangularGridGraph (n + 1)),
      ∃ F : Finset (Sym2 (TriangularGridVertex (n + 1))),
        IsGeodesicLoadedCycle (triangularGridGraph (n + 1)) C F ∧ F.card = n + 1 := by
  classical
  have hF_sub : perimLoad n ⊆ (perimCycle n).edges := by
    intro e he
    dsimp [perimLoad] at he; rw [Finset.mem_image] at he
    obtain ⟨t, ht, rfl⟩ := he; rw [Finset.mem_range] at ht
    rw [perimCycle, SimpleCycle.mem_edges_ofWalk_iff]; dsimp [perimFullWalk]; rw [Walk.edges_copy]
    exact mem_perimWalk_edges n 0 (3 * (n + 1)) (by omega) (Nat.zero_le t) (by omega)
  have hF_card : (perimLoad n).card = n + 1 := by
    dsimp [perimLoad]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    dsimp only at heq
    have hmem : perimVert n t₁ ∈ s(perimVert n t₂, perimVert n (t₂ + 1)) :=
      heq ▸ Sym2.mem_mk_left _ _
    have hmem2 : perimVert n (t₁ + 1) ∈ s(perimVert n t₂, perimVert n (t₂ + 1)) :=
      heq ▸ Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hmem with h1 | h1
    · exact perimVert_inj (by omega) (by omega) h1
    · rcases Sym2.mem_iff.mp hmem2 with h2 | h2 <;>
        · have := perimVert_inj (by omega) (by omega) h1
          have := perimVert_inj (by omega) (by omega) h2; omega
  have hvert_idx : ∀ z ∈ cycleVerts (perimCycle n), ∃ i < 3 * (n + 1), z = perimVert n i := by
    intro z hz
    rw [perimCycle, mem_cycleVerts_ofWalk_iff] at hz
    obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    dsimp [perimFullWalk] at hk_eq hk_le; rw [Walk.length_copy, perimWalk_length] at hk_le
    rw [Walk.getVert_copy, perimWalk_getVert n 0 (3 * (n + 1)) (by omega) hk_le,
      Nat.zero_add] at hk_eq
    rcases lt_or_eq_of_le hk_le with hlt | heq
    · exact ⟨k, hlt, hk_eq.symm⟩
    · exact ⟨0, by omega, by rw [← hk_eq, heq, perimVert_end]⟩
  refine ⟨perimCycle n, perimLoad n,
    isGeodesicLoadedCycle_iff_dist.mpr ⟨hF_sub, fun u hu v hv ↦ ?_⟩, hF_card⟩
  obtain ⟨i, hi, rfl⟩ := hvert_idx u hu
  obtain ⟨j, hj, rfl⟩ := hvert_idx v hv
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact perimCycle_pair_le n i j hij hj
  · simp
  · rw [loadedCycleDist_comm, dist_comm]; exact perimCycle_pair_le n j i hij hi

/-- For every `n : ℕ`, `(n : ℕ∞) ≤ glc (triangularGridGraph n)`. -/
theorem le_glc_triangularGridGraph (n : ℕ) : (n : ℕ∞) ≤ glc (triangularGridGraph n) := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    obtain ⟨C, F, hglc, hcard⟩ := exists_isGeodesicLoadedCycle_triangularGridGraph m
    have hle := le_glc_of_isGeodesicLoadedCycle hglc
    rwa [hcard, Nat.cast_add, Nat.cast_one] at hle

/-- For every `n : ℕ`, `(n : ℕ∞) ≤ 3 * (triangularGridGraph n).odw` (`main.tex:405–406`). -/
theorem three_mul_odw_triangularGridGraph (n : ℕ) :
    (n : ℕ∞) ≤ 3 * (triangularGridGraph n).odw :=
  (le_glc_triangularGridGraph n).trans (glc_le_three_mul_odw (triangularGridGraph n))

/-- Outer diameter-width lower bound (`main.tex:406`):
`((n / 3 : ℕ) : ℕ∞) ≤ (triangularGridGraph n).odw`. -/
theorem div_three_le_odw_triangularGridGraph (n : ℕ) :
    ((n / 3 : ℕ) : ℕ∞) ≤ (triangularGridGraph n).odw := by
  cases hd : (triangularGridGraph n).odw with
  | top => exact le_top
  | coe d =>
    have h := three_mul_odw_triangularGridGraph n
    rw [hd] at h
    norm_cast at h ⊢
    omega

/-- Canonical-carrier corollary (`main.tex:406`):
`((n / 3 : ℕ) : ℕ∞) ≤ (Combinatorics.Grid.triangularGridGraph n).odw`. -/
theorem div_three_le_odw_canonicalTriangularGridGraph (n : ℕ) :
    ((n / 3 : ℕ) : ℕ∞) ≤ (Combinatorics.Grid.triangularGridGraph n).odw := by
  rw [← (triangularGridGraphIso n).odw_eq]
  exact div_three_le_odw_triangularGridGraph n

/-- Unbounded outer diameter-width with bounded geodesic cycle length (`main.tex:381–384,
405–407`): for every `k : ℕ`, there is a finite connected graph `G` with `(k : ℕ∞) ≤ G.odw`
whose geodesic simple cycles all have length `3`. -/
theorem exists_finite_odw_ge_and_forall_isGeodesic_length_eq_three :
    ∀ k : ℕ, ∃ (V : Type) (G : SimpleGraph V), Finite V ∧
      G.Connected ∧ (k : ℕ∞) ≤ G.odw ∧ ∀ C : SimpleCycle G, IsGeodesicCycle C → C.length = 3 := by
  intro k
  have hodw := div_three_le_odw_canonicalTriangularGridGraph (3 * k)
  rw [show 3 * k / 3 = k by omega] at hodw
  exact ⟨Combinatorics.Grid.TriangularVertex (3 * k),
    Combinatorics.Grid.triangularGridGraph (3 * k), inferInstance,
    Combinatorics.Grid.connected_triangularGridGraph (3 * k), hodw,
    fun _ hC ↦ length_eq_three_of_geodesic_canonicalTriangularGridGraph hC⟩

end PerimeterLoadedCycle

/-! ### 2. Concrete `[Nontrivial]` Witnesses -/

section TriangularGridWitnesses

private def triGrid1V0 : TriangularGridVertex 1 := triMk 1 0 0 rfl
private def triGrid1V1 : TriangularGridVertex 1 := triMk 0 1 0 rfl
private def triGrid1V2 : TriangularGridVertex 1 := triMk 0 0 1 rfl
private lemma triGrid1_adj01 : (triangularGridGraph 1).Adj triGrid1V0 triGrid1V1 := by
  rw [triangularGridGraph_adj]; decide
private lemma triGrid1_adj12 : (triangularGridGraph 1).Adj triGrid1V1 triGrid1V2 := by
  rw [triangularGridGraph_adj]; decide
private lemma triGrid1_adj20 : (triangularGridGraph 1).Adj triGrid1V2 triGrid1V0 := by
  rw [triangularGridGraph_adj]; decide

/-- Positive witness on `triangularGridGraph 1`: the $3$-cycle on $(1, 0, 0)$, $(0, 1, 0)$,
$(0, 0, 1)$ is a geodesic simple cycle of length $3$. -/
theorem exists_isGeodesic_triangle_triangularGridOne :
    ∃ C : SimpleCycle (triangularGridGraph 1), IsGeodesicCycle C ∧ C.length = 3 := by
  let c : (triangularGridGraph 1).Walk triGrid1V0 triGrid1V0 :=
    Walk.cons triGrid1_adj01 (Walk.cons triGrid1_adj12 (Walk.cons triGrid1_adj20 .nil))
  have hc : c.IsCycle := by
    dsimp [c]; rw [Walk.cons_isCycle_iff]; refine ⟨?_, by decide⟩
    rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.of_adj _, by decide⟩
  let C : SimpleCycle (triangularGridGraph 1) := SimpleCycle.ofWalk c hc
  have hlen : C.length = 3 := by rw [SimpleCycle.length_ofWalk]; rfl
  exact ⟨C, isGeodesicCycle_of_length_eq_three hlen, hlen⟩

/-- Lower bound `3 ≤ glc (triangularGridGraph 1)` witnessed by the $3$-cycle in `T_1`. -/
theorem three_le_glc_triangularGridOne : (3 : ℕ∞) ≤ glc (triangularGridGraph 1) := by
  obtain ⟨C, _, _⟩ := exists_isGeodesic_triangle_triangularGridOne
  exact three_le_glc_of_simpleCycle C

/-- Positive witness on `triangularGridGraph 2`: `triangularGridGraph 2` admits a geodesic loaded
cycle `(C, F)` of load `2`. -/
theorem exists_isGeodesicLoadedCycle_triangularGridTwo :
    ∃ C : SimpleCycle (triangularGridGraph 2),
      ∃ F : Finset (Sym2 (TriangularGridVertex 2)),
        IsGeodesicLoadedCycle (triangularGridGraph 2) C F ∧ F.card = 2 :=
  exists_isGeodesicLoadedCycle_triangularGridGraph 1

private def triGrid2V0 : TriangularGridVertex 2 := triMk 1 1 0 rfl
private def triGrid2V1 : TriangularGridVertex 2 := triMk 1 0 1 rfl
private def triGrid2V2 : TriangularGridVertex 2 := triMk 0 0 2 rfl
private def triGrid2V3 : TriangularGridVertex 2 := triMk 0 1 1 rfl
private lemma triGrid2_adj01 : (triangularGridGraph 2).Adj triGrid2V0 triGrid2V1 := by
  rw [triangularGridGraph_adj]; decide
private lemma triGrid2_adj12 : (triangularGridGraph 2).Adj triGrid2V1 triGrid2V2 := by
  rw [triangularGridGraph_adj]; decide
private lemma triGrid2_adj23 : (triangularGridGraph 2).Adj triGrid2V2 triGrid2V3 := by
  rw [triangularGridGraph_adj]; decide
private lemma triGrid2_adj30 : (triangularGridGraph 2).Adj triGrid2V3 triGrid2V0 := by
  rw [triangularGridGraph_adj]; decide

/-- Negative witness on `triangularGridGraph 2`: the $4$-cycle
`(1, 1, 0) - (1, 0, 1) - (0, 0, 2) - (0, 1, 1) - (1, 1, 0)` has length `4` and is NOT geodesic,
since `s((1, 0, 1), (0, 1, 1))` is a chord outside the cycle. -/
theorem exists_not_isGeodesic_fourCycle_triangularGridTwo :
    ∃ C : SimpleCycle (triangularGridGraph 2), C.length = 4 ∧ ¬ IsGeodesicCycle C := by
  let c : (triangularGridGraph 2).Walk triGrid2V0 triGrid2V0 :=
    Walk.cons triGrid2_adj01 (Walk.cons triGrid2_adj12
      (Walk.cons triGrid2_adj23 (Walk.cons triGrid2_adj30 .nil)))
  have hc : c.IsCycle := by
    dsimp [c]
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, by decide⟩
    rw [Walk.cons_isPath_iff]
    refine ⟨?_, by decide⟩
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.of_adj _, by decide⟩
  let C : SimpleCycle (triangularGridGraph 2) := SimpleCycle.ofWalk c hc
  have hlen : C.length = 4 := by rw [SimpleCycle.length_ofWalk]; rfl
  refine ⟨C, hlen, fun hgeo ↦ ?_⟩
  have h1 : triGrid2V1 ∈ cycleVerts C := by rw [mem_cycleVerts_ofWalk_iff]; decide
  have h3 : triGrid2V3 ∈ cycleVerts C := by rw [mem_cycleVerts_ofWalk_iff]; decide
  have h13 : (triangularGridGraph 2).Adj triGrid2V1 triGrid2V3 := by
    rw [triangularGridGraph_adj]; decide
  have hmem : s(triGrid2V1, triGrid2V3) ∈ C.edges := (hgeo.adj_iff_mem_edges h1 h3).mp h13
  rw [SimpleCycle.mem_edges_ofWalk_iff] at hmem
  exact absurd hmem (by decide)

end TriangularGridWitnesses

end Papers.arxiv_2306_13282
