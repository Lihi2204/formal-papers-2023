module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.FPTPathISCore
import Mathlib.Data.List.GetD

/-!
# Soundness and Completeness of the Budgeted FPT Decider (Theorem 10)

This module proves `mem_minMaxProblem_iff_fptPathISDecider`: for any `MinMaxInstance` and any
unary budget dominating `(k + 1) ^ (k * d)` and `2 ^ k`, the budgeted decider `fptPathISDecider`
accepts iff the instance belongs to `MinMaxProblem`.
-/

namespace Papers.arxiv_2312_01804

public section

private theorem range_countP_lt_of_eq_true (p : ℕ → Bool) {a b : ℕ}
    (hab : a < b) (ha : p a = true) :
    (List.range a).countP p < (List.range b).countP p := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases h : a = b
    · subst h; simp [ha]
    · have := ih (by omega); omega

private theorem path_reaches_of_le (G : DigraphRep) (L : List ℕ)
    (hlt_L : ∀ x ∈ L, x < G.numVertices)
    (hadj_L : ∀ i j (hi : i < L.length) (hj : j < L.length)
      (h1 : L[i] < G.numVertices) (h2 : L[j] < G.numVertices),
      G.toDigraph.Adj ⟨L[i], h1⟩ ⟨L[j], h2⟩ ↔ j = i + 1)
    {a b : ℕ} (ha : a < L.length) (hb : b < L.length) (hab : a ≤ b) :
    Reaches G.toDigraph ⟨L[a], hlt_L _ (List.getElem_mem ha)⟩
      ⟨L[b], hlt_L _ (List.getElem_mem hb)⟩ := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact reaches_refl _ _
  | succ b ih =>
    by_cases heq_ab : a = b + 1
    · subst heq_ab; exact reaches_refl _ _
    · exact reaches_trans (ih (by omega) (by omega))
        (reaches_single ((hadj_L b (b + 1) (by omega) hb _ _).mpr rfl))

private noncomputable def fptPathAssigned (n k : ℕ) (π : Allocation (Fin n) k)
    (L : List ℕ) : List ℕ := by
  classical
  exact (List.range L.length).filter fun pos =>
    (List.range k).any fun j =>
      decide (∃ hj : j < k, ∃ hlt : L.getD pos 0 < n,
        (⟨L.getD pos 0, hlt⟩ : Fin n) ∈ π.items ⟨j, hj⟩)

private theorem fptPathAssigned_props (G : DigraphRep) (k : ℕ)
    (π : Allocation (Fin G.numVertices) k)
    (hπ_anti : ∀ j : Fin k, IsAntichain G.toDigraph (π.items j))
    (L : List ℕ) (hnd_L : L.Nodup) (hlt_L : ∀ x ∈ L, x < G.numVertices)
    (hadj_L : ∀ i j (hi : i < L.length) (hj : j < L.length)
      (h1 : L[i] < G.numVertices) (h2 : L[j] < G.numVertices),
      G.toDigraph.Adj ⟨L[i], h1⟩ ⟨L[j], h2⟩ ↔ j = i + 1) :
    let pa := fptPathAssigned G.numVertices k π L
    pa.Pairwise (· < ·) ∧
    (∀ pos ∈ pa, pos < L.length ∧
      ∃! j : Fin k, ∃ hlt : L.getD pos 0 < G.numVertices,
        (⟨L.getD pos 0, hlt⟩ : Fin G.numVertices) ∈ π.items j) ∧
    (∀ (j : Fin k) (v : Fin G.numVertices), v ∈ π.items j → v ∈ finsetOfNatList G.numVertices L →
      ∃ pos ∈ pa, L.getD pos 0 = v.val) ∧
    pa.length ≤ min k L.length := by
  classical
  let n := G.numVertices
  dsimp only
  have hpw : (fptPathAssigned n k π L).Pairwise (· < ·) := by
    dsimp only [fptPathAssigned]
    exact List.pairwise_lt_range.filter _
  have hmem_ex : ∀ pos ∈ fptPathAssigned n k π L, pos < L.length ∧
      ∃! j : Fin k, ∃ hlt : L.getD pos 0 < n,
        (⟨L.getD pos 0, hlt⟩ : Fin n) ∈ π.items j := by
    intro pos hpos
    dsimp only [fptPathAssigned] at hpos
    obtain ⟨hpos_lt, hany⟩ := List.mem_filter.mp hpos
    rw [List.mem_range] at hpos_lt
    rw [List.any_eq_true] at hany
    obtain ⟨j, hj_lt, hj_dec⟩ := hany
    rw [decide_eq_true_eq] at hj_dec
    obtain ⟨hj, hlt, hmem⟩ := hj_dec
    refine ⟨hpos_lt, ⟨j, hj⟩, ⟨hlt, hmem⟩, fun j' ⟨hlt', hmem'⟩ => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (π.pairwiseDisjoint _ _ hne) hmem' hmem
  have hcov_L : ∀ (j : Fin k) (v : Fin n), v ∈ π.items j → v ∈ finsetOfNatList n L →
      ∃ pos ∈ fptPathAssigned n k π L, L.getD pos 0 = v.val := by
    intro j v hvj hvM
    obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.mem_iff_getElem.mp (mem_finsetOfNatList.mp hvM)
    have hgetD : L.getD pos 0 = v.val := (List.getD_eq_getElem _ _ hpos_lt).trans hpos_eq
    refine ⟨pos, ?_, hgetD⟩
    dsimp only [fptPathAssigned]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hpos_lt,
      List.any_eq_true.mpr ⟨j.val, List.mem_range.mpr j.isLt,
        decide_eq_true ⟨j.isLt, hgetD ▸ v.isLt, by
          convert hvj using 1; exact Fin.ext hgetD⟩⟩⟩
  have hle_L : (fptPathAssigned n k π L).length ≤ L.length := by
    dsimp only [fptPathAssigned]
    exact (List.length_filter_le _ _).trans (by simp)
  have hle_k : (fptPathAssigned n k π L).length ≤ k := by
    let pa := fptPathAssigned n k π L
    have hpw' : pa.Pairwise (· < ·) := hpw
    have hmem_ex' : ∀ pos ∈ pa, pos < L.length ∧
        ∃! j : Fin k, ∃ hlt : L.getD pos 0 < n,
          (⟨L.getD pos 0, hlt⟩ : Fin n) ∈ π.items j := hmem_ex
    change pa.length ≤ k
    clear_value pa
    let ownerOfPos : Fin pa.length → Fin k := fun r =>
      (hmem_ex' pa[r.val] (List.getElem_mem _)).2.choose
    have hinj : Function.Injective ownerOfPos := by
      intro r₁ r₂ heq
      by_contra hne
      have hpos1 := (hmem_ex' pa[r₁.val] (List.getElem_mem _)).1
      have hpos2 := (hmem_ex' pa[r₂.val] (List.getElem_mem _)).1
      obtain ⟨hlt1, hmem1⟩ :=
        (hmem_ex' pa[r₁.val] (List.getElem_mem _)).2.choose_spec.1
      obtain ⟨hlt2, hmem2⟩ :=
        (hmem_ex' pa[r₂.val] (List.getElem_mem _)).2.choose_spec.1
      dsimp only [ownerOfPos] at heq
      rw [← heq] at hmem2
      have hne_pos : pa[r₁.val] ≠ pa[r₂.val] := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact Nat.ne_of_lt
            (List.pairwise_iff_getElem.mp hpw' r₁.val r₂.val r₁.isLt r₂.isLt hlt)
        · exact Nat.ne_of_gt
            (List.pairwise_iff_getElem.mp hpw' r₂.val r₁.val r₂.isLt r₁.isLt hgt)
      have hne_v : (⟨L.getD pa[r₁.val] 0, hlt1⟩ : Fin n) ≠
          ⟨L.getD pa[r₂.val] 0, hlt2⟩ := fun hv => by
        have hv' : L.getD pa[r₁.val] 0 = L.getD pa[r₂.val] 0 := congrArg Fin.val hv
        rw [List.getD_eq_getElem _ _ hpos1, List.getD_eq_getElem _ _ hpos2] at hv'
        have := (List.nodup_iff_injective_getElem.mp hnd_L)
          (a₁ := ⟨_, hpos1⟩) (a₂ := ⟨_, hpos2⟩) hv'
        exact hne_pos (congrArg Fin.val this)
      rcases lt_or_gt_of_ne hne_pos with hlt | hgt
      · have hreach := path_reaches_of_le G _ hlt_L hadj_L hpos1 hpos2 (Nat.le_of_lt hlt)
        have hreach' : Reaches G.toDigraph
            ⟨L.getD pa[r₁.val] 0, hlt1⟩ ⟨L.getD pa[r₂.val] 0, hlt2⟩ := by
          convert hreach using 1
          · exact Fin.ext (List.getD_eq_getElem _ _ hpos1)
          · exact Fin.ext (List.getD_eq_getElem _ _ hpos2)
        exact (isAntichain_iff.mp (hπ_anti _)) _ hmem1 _ hmem2 hne_v hreach'
      · have hreach := path_reaches_of_le G _ hlt_L hadj_L hpos2 hpos1 (Nat.le_of_lt hgt)
        have hreach' : Reaches G.toDigraph
            ⟨L.getD pa[r₂.val] 0, hlt2⟩ ⟨L.getD pa[r₁.val] 0, hlt1⟩ := by
          convert hreach using 1
          · exact Fin.ext (List.getD_eq_getElem _ _ hpos2)
          · exact Fin.ext (List.getD_eq_getElem _ _ hpos1)
        exact (isAntichain_iff.mp (hπ_anti _)) _ hmem2 _ hmem1 hne_v.symm hreach'
    have hcard := Fintype.card_le_of_injective ownerOfPos hinj
    simpa using hcard
  exact ⟨hpw, hmem_ex, hcov_L, le_min hle_k hle_L⟩

private theorem fptPathIS_sat_eq (G : DigraphRep) (k : ℕ) (parts : List (Bool × List ℕ))
    (digits : List ℕ) (j : Fin k)
    (hltB : ∀ u ∈ guessBaseVerts k parts digits j.val, u < G.numVertices) :
    ((List.range G.numVertices).countP fun w =>
      (guessBaseVerts k parts digits j.val).any fun u =>
        (G.reachFrom u).getD w false) =
    (dominatedSet G.toDigraph
      (finsetOfNatList G.numVertices (guessBaseVerts k parts digits j.val))).card := by
  classical
  set n := G.numVertices
  have hbij : ((List.range n).filter fun w =>
      (guessBaseVerts k parts digits j.val).any fun u =>
        (G.reachFrom u).getD w false).length =
      (dominatedSet G.toDigraph
        (finsetOfNatList n (guessBaseVerts k parts digits j.val))).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij (fun w hw => ⟨w, List.mem_range.mp
        (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩)
      (fun w hw => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun w hw => ?_)
    · rw [List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true] at hw
      obtain ⟨hw_lt, u, huB, hreach⟩ := hw
      refine mem_dominatedSet.mpr ⟨⟨u, hltB u huB⟩, mem_finsetOfNatList.mpr huB, ?_⟩
      exact (G.reachFrom_getD_eq_true_iff ⟨u, hltB u huB⟩ ⟨w, hw_lt⟩).mp hreach
    · obtain ⟨u, huB, hreach⟩ := mem_dominatedSet.mp hw
      refine ⟨w.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr w.isLt, List.any_eq_true.mpr
          ⟨u.val, mem_finsetOfNatList.mp huB,
            (G.reachFrom_getD_eq_true_iff u w).mpr hreach⟩⟩), rfl⟩
  rw [List.countP_eq_length_filter]
  exact hbij

private theorem fptPathIS_base_mem (n k : ℕ) (parts : List (Bool × List ℕ))
    (digits : List ℕ) (j : Fin k) (v : Fin n) :
    v ∈ finsetOfNatList n (guessBaseVerts k parts digits j.val) ↔
      ∃ i : Fin parts.length,
        (if (parts[i.val]).1 then
          ∃ r : ℕ, ∃ hr : r < min k (parts[i.val]).2.length,
            digits.getD (i.val * k + r) 0 = j.val ∧
            v.val = (parts[i.val]).2[r]'(by omega)
        else
          digits.getD (i.val * k + j.val) 0 = 1 ∧
          v.val = (parts[i.val]).2.getD
            ((List.range j.val).countP fun j' => digits.getD (i.val * k + j') 0 == 1) 0) := by
  classical
  rw [mem_finsetOfNatList]
  simp only [guessBaseVerts_eq, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hv⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hi] at hv
    by_cases hp : (parts[i]).1 = true
    · simp only [hp, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range,
        beq_iff_eq] at hv ⊢
      obtain ⟨r, ⟨hr, hd⟩, heq⟩ := hv
      exact ⟨r, hr, hd, by rw [← heq, List.getD_eq_getElem _ _ (by omega)]⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      by_cases h1 : (digits.getD (i * k + j.val) 0 == 1) = true
      · simp only [h1, ↓reduceIte, List.mem_singleton] at hv
        exact ⟨beq_iff_eq.mp h1, hv⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hv
  · rintro ⟨i, hi⟩
    refine ⟨i.val, i.isLt, ?_⟩
    rw [List.getD_eq_getElem _ _ i.isLt]
    by_cases hp : (parts[i.val]).1 = true
    · simp only [hp, ↓reduceIte] at hi ⊢
      obtain ⟨r, hr, hd, hv⟩ := hi
      refine List.mem_map.mpr ⟨r, List.mem_filter.mpr
        ⟨List.mem_range.mpr hr, beq_iff_eq.mpr hd⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), hv]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      simp only [beq_iff_eq.mpr hi.1, ↓reduceIte, List.mem_singleton]
      exact hi.2

private theorem fptPathIS_blocks_props (G : DigraphRep) (parts : List (Bool × List ℕ))
    (hparts_nd : (parts.map fun e => finsetOfNatList G.numVertices e.2).Nodup)
    (hparts_part : IsPathOrISModularPartition G.toDigraph
      (parts.map fun e => finsetOfNatList G.numVertices e.2).toFinset) :
    (Pairwise fun i₁ i₂ : Fin parts.length =>
      Disjoint (finsetOfNatList G.numVertices (parts[i₁.val]).2)
        (finsetOfNatList G.numVertices (parts[i₂.val]).2)) ∧
    (∀ v : Fin G.numVertices, ∃ i : Fin parts.length,
      v ∈ finsetOfNatList G.numVertices (parts[i.val]).2) := by
  classical
  set n := G.numVertices
  constructor
  · intro i₁ i₂ hne
    have hne_fin : finsetOfNatList n (parts[i₁.val]).2 ≠ finsetOfNatList n (parts[i₂.val]).2 :=
      fun heq => by
        have hinj := List.nodup_iff_injective_getElem.mp hparts_nd
        have hidx := hinj (a₁ := ⟨i₁.val, by rw [List.length_map]; exact i₁.isLt⟩)
          (a₂ := ⟨i₂.val, by rw [List.length_map]; exact i₂.isLt⟩)
          (by simpa using heq)
        exact hne (Fin.ext (by simpa [Fin.ext_iff] using hidx))
    have hm1 : finsetOfNatList n (parts[i₁.val]).2 ∈
        (parts.map fun e => finsetOfNatList n e.2).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨parts[i₁.val], List.getElem_mem _, rfl⟩)
    have hm2 : finsetOfNatList n (parts[i₂.val]).2 ∈
        (parts.map fun e => finsetOfNatList n e.2).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨parts[i₂.val], List.getElem_mem _, rfl⟩)
    exact (isPathOrISModularPartition_iff.mp hparts_part).2.1 hm1 hm2 hne_fin
  · intro v
    have hv : v ∈ (parts.map fun e => finsetOfNatList n e.2).toFinset.biUnion id :=
      (isPathOrISModularPartition_iff.mp hparts_part).2.2 ▸ Finset.mem_univ v
    obtain ⟨X, hX, hvX⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hX)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨i, hi⟩, hvX⟩

private theorem fptPathIS_forward (G : DigraphRep) (k thr budget : ℕ)
    (parts : List (Bool × List ℕ))
    (hDAG : IsDAG G.toDigraph)
    (hk_ge1 : 1 ≤ k) (hk_le_n : k ≤ G.numVertices)
    (hB_g : (k + 1) ^ (k * parts.length) ≤ budget)
    (hparts_el : ∀ e ∈ parts, e.2.Nodup ∧ e.2 ≠ [] ∧ (∀ x ∈ e.2, x < G.numVertices) ∧
      (e.1 = true → IsPathModule G.toDigraph (finsetOfNatList G.numVertices e.2) ∧
        ∀ i j (hi : i < e.2.length) (hj : j < e.2.length)
          (h1 : e.2[i] < G.numVertices) (h2 : e.2[j] < G.numVertices),
          G.toDigraph.Adj ⟨e.2[i], h1⟩ ⟨e.2[j], h2⟩ ↔ j = i + 1) ∧
      (e.1 = false → IsIndepSetModule G.toDigraph (finsetOfNatList G.numVertices e.2)))
    (hparts_nd : (parts.map fun e => finsetOfNatList G.numVertices e.2).Nodup)
    (hparts_part : IsPathOrISModularPartition G.toDigraph
      (parts.map fun e => finsetOfNatList G.numVertices e.2).toFinset)
    (hfeas : MinMaxFeasible G.toDigraph k thr) :
    ∃ code < budget,
      fptPathISCheckGuess G k (min G.numVertices thr) parts (2 ^ k) code = true := by
  classical
  set n := G.numVertices
  set δ := min n thr
  set d := parts.length
  have htarget_eq : n - δ = n - thr := by dsimp [δ]; omega
  let M : Fin d → Finset (Fin n) := fun i => finsetOfNatList n (parts[i.val]).2
  have hM_getD : ∀ i : Fin d, parts.getD i.val (false, []) = parts[i.val] :=
    fun i => List.getD_eq_getElem _ _ i.isLt
  obtain ⟨hM_disj, hM_cov⟩ := fptPathIS_blocks_props G parts hparts_nd hparts_part
  have hsat_eq := fptPathIS_sat_eq G k parts
  have hbase_mem := fptPathIS_base_mem n k parts
  -- Forward direction (`MinMaxFeasible → ∃ code < budget, fptPathISCheckGuess = true`).
  obtain ⟨π, hπ_alloc, hπ_diss⟩ :=
    (minMaxFeasible_iff_nonemptyAntichain hDAG (by simpa using hk_le_n)).mp hfeas
  have hπ_anti : ∀ j : Fin k, IsAntichain G.toDigraph (π.items j) :=
    fun j => ((isNonemptyAntichainAlloc_iff.mp hπ_alloc) j).2
  -- On each path block `i`, collect assigned positions in increasing order.
  let pathAssigned (i : Fin d) : List ℕ := fptPathAssigned n k π (parts[i.val]).2
  have hpathAssigned_props : ∀ i : Fin d, (parts[i.val]).1 = true →
      (pathAssigned i).Pairwise (· < ·) ∧
      (∀ pos ∈ pathAssigned i, pos < (parts[i.val]).2.length ∧
        ∃! j : Fin k, ∃ hlt : (parts[i.val]).2.getD pos 0 < n,
          (⟨(parts[i.val]).2.getD pos 0, hlt⟩ : Fin n) ∈ π.items j) ∧
      (∀ (j : Fin k) (v : Fin n), v ∈ π.items j → v ∈ M i →
        ∃ pos ∈ pathAssigned i, (parts[i.val]).2.getD pos 0 = v.val) ∧
      (pathAssigned i).length ≤ min k (parts[i.val]).2.length := by
    intro i hp
    obtain ⟨hnd_L, _, hlt_L, hpath_L, _⟩ := hparts_el (parts[i.val]) (List.getElem_mem _)
    exact fptPathAssigned_props G k π hπ_anti (parts[i.val]).2 hnd_L hlt_L (hpath_L hp).2
  -- Build the digit function `f : Fin (k * d) → ℕ` with `f idx < k + 1`.
  let fPair (i : Fin d) (r : Fin k) : ℕ :=
    if hp : (parts[i.val]).1 = true then
      if hr : r.val < (pathAssigned i).length then
        ((hpathAssigned_props i hp).2.1 (pathAssigned i)[r.val]
          (List.getElem_mem hr)).2.choose.val
      else k
    else
      if (π.items r ∩ M i).Nonempty then 1 else 0
  let f : Fin (k * d) → ℕ := fun idx =>
    fPair ⟨idx.val / k, Nat.div_lt_of_lt_mul idx.isLt⟩
      ⟨idx.val % k, Nat.mod_lt _ hk_ge1⟩
  have hf_lt : ∀ idx : Fin (k * d), f idx < k + 1 := by
    intro idx; dsimp only [f, fPair]
    split_ifs
    · exact Nat.lt_succ_of_lt (Fin.isLt _)
    · omega
    · omega
    · omega
  set code := encodeDigits (k + 1) (k * d) f
  have hcode_lt : code < budget :=
    lt_of_lt_of_le (encodeDigits_lt f hf_lt) hB_g
  refine ⟨code, hcode_lt, ?_⟩
  set digits := decodeDigits (k + 1) (k * d) code
  have hdig : ∀ (i : Fin d) (r : Fin k),
      digits.getD (i.val * k + r.val) 0 =
        if hp : (parts[i.val]).1 = true then
          if hr : r.val < (pathAssigned i).length then
            ((hpathAssigned_props i hp).2.1 (pathAssigned i)[r.val]
              (List.getElem_mem hr)).2.choose.val
          else k
        else
          if (π.items r ∩ M i).Nonempty then 1 else 0 := by
    intro i r
    have hidx_lt : i.val * k + r.val < k * d := by
      have hi1 : i.val + 1 ≤ d := i.isLt
      calc i.val * k + r.val < i.val * k + k := by omega
        _ = (i.val + 1) * k := by ring
        _ ≤ d * k := Nat.mul_le_mul_right k hi1
        _ = k * d := Nat.mul_comm d k
    have hdec := decodeDigits_encodeDigits (base := k + 1) (by omega) f hf_lt
      ⟨i.val * k + r.val, hidx_lt⟩
    dsimp only [digits]
    rw [hdec]
    dsimp only [f]
    have hdiv : (i.val * k + r.val) / k = i.val := by
      rw [Nat.mul_comm i.val k, Nat.mul_add_div hk_ge1, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (i.val * k + r.val) % k = r.val := by
      rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hfi : (⟨(i.val * k + r.val) / k, Nat.div_lt_of_lt_mul hidx_lt⟩ : Fin d) = i :=
      Fin.ext hdiv
    have hfr : (⟨(i.val * k + r.val) % k, Nat.mod_lt _ hk_ge1⟩ : Fin k) = r :=
      Fin.ext hmod
    rw [hfi, hfr]
  rw [fptPathISCheckGuess_eq]
  dsimp only
  change (guessIsValid k parts digits && guessIsAntichainCompat G k parts digits &&
    hallCheckBool G k δ parts digits (2 ^ k)) = true
  clear_value digits
  clear fPair f hf_lt code hcode_lt
  -- Helper: on any path block, `r ≤ (pathAssigned i)[r]` (strictly increasing list!).
  have hpos_ge_idx : ∀ (L : List ℕ), L.Pairwise (· < ·) →
      ∀ r (hr : r < L.length), r ≤ L[r] := by
    intro L hpw r
    induction r with
    | zero => intro _; omega
    | succ r ih =>
      intro hr
      have hlt := List.pairwise_iff_getElem.mp hpw r (r + 1) (by omega) hr (by omega)
      have := ih (by omega)
      omega
  -- Helper: distinct owners on `pathAssigned i`!
  have hpath_inj : ∀ (i : Fin d) (hp : (parts[i.val]).1 = true)
      (r₁ r₂ : ℕ) (h1 : r₁ < (pathAssigned i).length) (h2 : r₂ < (pathAssigned i).length),
      ((hpathAssigned_props i hp).2.1 (pathAssigned i)[r₁] (List.getElem_mem h1)).2.choose =
      ((hpathAssigned_props i hp).2.1 (pathAssigned i)[r₂] (List.getElem_mem h2)).2.choose →
      r₁ = r₂ := by
    intro i hp r₁ r₂ h1 h2 heq
    obtain ⟨hnd_L, _, hlt_L, hpath_L, _⟩ := hparts_el (parts[i.val]) (List.getElem_mem _)
    have hadj_L := (hpath_L hp).2
    by_contra hne
    have hpw := (hpathAssigned_props i hp).1
    have hpos1 := ((hpathAssigned_props i hp).2.1 _ (List.getElem_mem h1)).1
    have hpos2 := ((hpathAssigned_props i hp).2.1 _ (List.getElem_mem h2)).1
    obtain ⟨hlt1, hmem1⟩ :=
      ((hpathAssigned_props i hp).2.1 _ (List.getElem_mem h1)).2.choose_spec.1
    obtain ⟨hlt2, hmem2⟩ :=
      ((hpathAssigned_props i hp).2.1 _ (List.getElem_mem h2)).2.choose_spec.1
    rw [← heq] at hmem2
    have hne_pos : (pathAssigned i)[r₁] ≠ (pathAssigned i)[r₂] := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.ne_of_lt (List.pairwise_iff_getElem.mp hpw r₁ r₂ h1 h2 hlt)
      · exact Nat.ne_of_gt (List.pairwise_iff_getElem.mp hpw r₂ r₁ h2 h1 hgt)
    have hne_v : (⟨(parts[i.val]).2.getD (pathAssigned i)[r₁] 0, hlt1⟩ : Fin n) ≠
        ⟨(parts[i.val]).2.getD (pathAssigned i)[r₂] 0, hlt2⟩ := fun hv => by
      have hv' : (parts[i.val]).2.getD (pathAssigned i)[r₁] 0 =
          (parts[i.val]).2.getD (pathAssigned i)[r₂] 0 := congrArg Fin.val hv
      rw [List.getD_eq_getElem _ _ hpos1, List.getD_eq_getElem _ _ hpos2] at hv'
      have := (List.nodup_iff_injective_getElem.mp hnd_L)
        (a₁ := ⟨_, hpos1⟩) (a₂ := ⟨_, hpos2⟩) hv'
      exact hne_pos (congrArg Fin.val this)
    rcases lt_or_gt_of_ne hne_pos with hlt | hgt
    · have hreach' : Reaches G.toDigraph
          ⟨(parts[i.val]).2.getD (pathAssigned i)[r₁] 0, hlt1⟩
          ⟨(parts[i.val]).2.getD (pathAssigned i)[r₂] 0, hlt2⟩ := by
        convert path_reaches_of_le G _ hlt_L hadj_L hpos1 hpos2 (Nat.le_of_lt hlt) using 1
        · exact Fin.ext (List.getD_eq_getElem _ _ hpos1)
        · exact Fin.ext (List.getD_eq_getElem _ _ hpos2)
      exact (isAntichain_iff.mp (hπ_anti _)) _ hmem1 _ hmem2 hne_v hreach'
    · have hreach' : Reaches G.toDigraph
          ⟨(parts[i.val]).2.getD (pathAssigned i)[r₂] 0, hlt2⟩
          ⟨(parts[i.val]).2.getD (pathAssigned i)[r₁] 0, hlt1⟩ := by
        convert path_reaches_of_le G _ hlt_L hadj_L hpos2 hpos1 (Nat.le_of_lt hgt) using 1
        · exact Fin.ext (List.getD_eq_getElem _ _ hpos2)
        · exact Fin.ext (List.getD_eq_getElem _ _ hpos1)
      exact (isAntichain_iff.mp (hπ_anti _)) _ hmem2 _ hmem1 hne_v.symm hreach'
  -- Check (1) `guessIsValid = true`.
  have hvalid : guessIsValid k parts digits = true := by
    rw [guessIsValid_eq]
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    rw [hM_getD ⟨i, hi⟩]
    by_cases hp : (parts[i]).1 = true
    · simp only [hp, ↓reduceIte, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true']
      intro r₁ hr₁ r₂ hr₂
      by_cases hr12 : r₁ = r₂
      · exact Or.inl (Or.inl hr12)
      · have h1 := hdig ⟨i, hi⟩ ⟨r₁, by omega⟩
        have h2 := hdig ⟨i, hi⟩ ⟨r₂, by omega⟩
        simp only [hp, ↓reduceDIte] at h1 h2
        by_cases hlt1 : r₁ < (pathAssigned ⟨i, hi⟩).length
        · by_cases hlt2 : r₂ < (pathAssigned ⟨i, hi⟩).length
          · right
            simp only [hlt1, hlt2, ↓reduceDIte] at h1 h2
            rw [h1, h2, beq_eq_false_iff_ne]
            intro heq
            exact hr12 (hpath_inj ⟨i, hi⟩ hp r₁ r₂ hlt1 hlt2 (Fin.ext heq))
          · right
            simp only [hlt1, hlt2, ↓reduceDIte] at h1 h2
            rw [h1, h2, beq_eq_false_iff_ne]
            exact Nat.ne_of_lt (Fin.isLt _)
        · left; right
          simp only [hlt1, ↓reduceDIte] at h1
          rw [h1]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      -- Active agent count `≤ |M i|`: each active agent owns a distinct vertex in `M i`!
      obtain ⟨hnd_L, _, hlt_L, _, _⟩ := hparts_el (parts[i]) (List.getElem_mem _)
      rw [List.countP_eq_length_filter]
      have hcard_eq : ((List.range k).filter fun j =>
          digits.getD (i * k + j) 0 == 1).length =
          (Finset.univ.filter fun j : Fin k => (π.items j ∩ M ⟨i, hi⟩).Nonempty).card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine Finset.card_bij
          (fun j hj => ⟨j, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1⟩)
          (fun j hj => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun j hj => ?_)
        · obtain ⟨hj_r, hj_d⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
          have hp_f : (parts[i]).1 = false := Bool.eq_false_iff.mpr hp
          have hd := hdig ⟨i, hi⟩ ⟨j, List.mem_range.mp hj_r⟩
          simp only [hp_f, Bool.false_eq_true, ↓reduceDIte] at hd
          rw [beq_iff_eq, hd] at hj_d
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hne; simp only [hne, ↓reduceIte] at hj_d; omega
        · have hne := (Finset.mem_filter.mp hj).2
          have hp_f : (parts[i]).1 = false := Bool.eq_false_iff.mpr hp
          refine ⟨j.val, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_range.mpr j.isLt, ?_⟩), rfl⟩
          have hd := hdig ⟨i, hi⟩ j
          simp only [hp_f, Bool.false_eq_true, ↓reduceDIte, hne, ↓reduceIte] at hd
          exact beq_iff_eq.mpr hd
      rw [hcard_eq, ← card_finsetOfNatList hnd_L hlt_L]
      calc (Finset.univ.filter fun j : Fin k => (π.items j ∩ M ⟨i, hi⟩).Nonempty).card
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin k =>
              (π.items j ∩ M ⟨i, hi⟩).Nonempty), 1 := by simp
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k =>
              (π.items j ∩ M ⟨i, hi⟩).Nonempty), (π.items j ∩ M ⟨i, hi⟩).card :=
            Finset.sum_le_sum fun j hj =>
              Finset.card_pos.mpr (Finset.mem_filter.mp hj).2
        _ = ((Finset.univ.filter fun j : Fin k =>
              (π.items j ∩ M ⟨i, hi⟩).Nonempty).biUnion
              (fun j => π.items j ∩ M ⟨i, hi⟩)).card := by
            symm
            refine Finset.card_biUnion fun j₁ _ j₂ _ hne => ?_
            exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
              (π.pairwiseDisjoint _ _ hne)
        _ ≤ (M ⟨i, hi⟩).card := Finset.card_le_card (Finset.biUnion_subset.mpr
            fun _ _ => Finset.inter_subset_right)
  -- Helper: every `u ∈ guessBaseVerts k parts digits j` is `< n` and comes from a block
  -- `i'` where `π.items j ∩ M i'` is nonempty!
  have hbase_props : ∀ (j : Fin k) (u : ℕ), u ∈ guessBaseVerts k parts digits j.val →
      ∃ hu : u < n, ∃ i' : Fin d, (⟨u, hu⟩ : Fin n) ∈ M i' ∧
        (π.items j ∩ M i').Nonempty := by
    intro j u hu
    simp only [guessBaseVerts_eq, List.mem_flatMap, List.mem_range] at hu
    obtain ⟨i', hi', hu'⟩ := hu
    rw [hM_getD ⟨i', hi'⟩] at hu'
    obtain ⟨hnd_L, _, hlt_L, _, _⟩ := hparts_el (parts[i']) (List.getElem_mem _)
    by_cases hp : (parts[i']).1 = true
    · simp only [hp, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range,
        beq_iff_eq] at hu'
      obtain ⟨r, ⟨hr, hd_r⟩, rfl⟩ := hu'
      have hd := hdig ⟨i', hi'⟩ ⟨r, by omega⟩
      simp only [hp, ↓reduceDIte] at hd
      have hr_lt : r < (pathAssigned ⟨i', hi'⟩).length := by
        by_contra hge
        simp only [hge, ↓reduceDIte] at hd; rw [hd] at hd_r; omega
      simp only [hr_lt, ↓reduceDIte] at hd
      have hown_eq : ((hpathAssigned_props ⟨i', hi'⟩ hp).2.1
          (pathAssigned ⟨i', hi'⟩)[r] (List.getElem_mem hr_lt)).2.choose = j :=
        Fin.ext (hd.symm.trans hd_r)
      obtain ⟨hlt_v, hmem_v⟩ := ((hpathAssigned_props ⟨i', hi'⟩ hp).2.1
        (pathAssigned ⟨i', hi'⟩)[r] (List.getElem_mem hr_lt)).2.choose_spec.1
      rw [hown_eq] at hmem_v
      have hpos_lt := ((hpathAssigned_props ⟨i', hi'⟩ hp).2.1
        (pathAssigned ⟨i', hi'⟩)[r] (List.getElem_mem hr_lt)).1
      have hu_lt : (parts[i']).2.getD r 0 < n := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hlt_L _ (List.getElem_mem _)
      refine ⟨hu_lt, ⟨i', hi'⟩, mem_finsetOfNatList.mpr (by
        dsimp only; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _),
        ⟨⟨(parts[i']).2.getD (pathAssigned ⟨i', hi'⟩)[r] 0, hlt_v⟩,
          Finset.mem_inter.mpr ⟨hmem_v, mem_finsetOfNatList.mpr (by
            dsimp only; rw [List.getD_eq_getElem _ _ hpos_lt]; exact List.getElem_mem _)⟩⟩⟩
    · have hp_f : (parts[i']).1 = false := Bool.eq_false_iff.mpr hp
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte] at hu'
      by_cases h1 : (digits.getD (i' * k + j.val) 0 == 1) = true
      · simp only [h1, ↓reduceIte, List.mem_singleton] at hu'
        have hvalid_i := (List.all_eq_true.mp hvalid) i' (List.mem_range.mpr hi')
        rw [hM_getD ⟨i', hi'⟩] at hvalid_i
        simp only [hp_f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hvalid_i
        have hrank_lt : ((List.range j.val).countP fun j' =>
            digits.getD (i' * k + j') 0 == 1) < (parts[i']).2.length := by
          have hlt_all : ((List.range j.val).countP fun j' =>
              digits.getD (i' * k + j') 0 == 1) <
              ((List.range k).countP fun j' => digits.getD (i' * k + j') 0 == 1) :=
            range_countP_lt_of_eq_true (fun j' => digits.getD (i' * k + j') 0 == 1) j.isLt h1
          omega
        have hu_lt : u < n := by
          rw [hu', List.getD_eq_getElem _ _ hrank_lt]; exact hlt_L _ (List.getElem_mem _)
        have hne_inter : (π.items j ∩ M ⟨i', hi'⟩).Nonempty := by
          have hd := hdig ⟨i', hi'⟩ j
          simp only [hp_f, Bool.false_eq_true, ↓reduceDIte] at hd
          rw [beq_iff_eq, hd] at h1
          by_contra hno; simp only [hno, ↓reduceIte] at h1; omega
        refine ⟨hu_lt, ⟨i', hi'⟩, mem_finsetOfNatList.mpr (by
          dsimp only; rw [hu', List.getD_eq_getElem _ _ hrank_lt]; exact List.getElem_mem _),
          hne_inter⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hu'
  -- Check (2) `guessIsAntichainCompat = true`.
  have hanti : guessIsAntichainCompat G k parts digits = true := by
    rw [guessIsAntichainCompat_eq]
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    rw [hM_getD ⟨i, hi⟩]
    by_cases hp : (parts[i]).1 = true
    · simp [hp]
    · have hp_f : (parts[i]).1 = false := Bool.eq_false_iff.mpr hp
      simp only [hp_f, Bool.false_or]
      by_cases h1 : (digits.getD (i * k + j) 0 == 1) = true
      · simp only [h1, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
          List.any_eq_true, beq_iff_eq, Bool.not_eq_true']
        intro u hu
        obtain ⟨hu_lt, i', huMi', ⟨u', hu'⟩⟩ := hbase_props ⟨j, hj⟩ u hu
        by_cases hii' : i' = ⟨i, hi⟩
        · left
          refine ⟨u, ?_, rfl⟩
          exact mem_finsetOfNatList.mp (hii' ▸ huMi')
        · right
          apply Bool.eq_false_iff.mpr
          intro hreach_b
          obtain ⟨_, hne_i, hlt_i, _, hIS_i⟩ := hparts_el (parts[i]) (List.getElem_mem _)
          have hIS_M : IsIndepSetModule G.toDigraph (M ⟨i, hi⟩) := hIS_i hp_f
          have hhead_mem : (parts[i]).2.headD 0 ∈ (parts[i]).2 := by
            cases hL : (parts[i]).2 with
            | nil => exact absurd hL hne_i
            | cons a tl => exact List.mem_cons_self ..
          have hhead_lt : (parts[i]).2.headD 0 < n := hlt_i _ hhead_mem
          have hreach : Reaches G.toDigraph ⟨u, hu_lt⟩ ⟨(parts[i]).2.headD 0, hhead_lt⟩ :=
            (G.reachFrom_getD_eq_true_iff ⟨u, hu_lt⟩ ⟨(parts[i]).2.headD 0, hhead_lt⟩).mp
              hreach_b
          have hne_inter : (π.items ⟨j, hj⟩ ∩ M ⟨i, hi⟩).Nonempty := by
            have hd := hdig ⟨i, hi⟩ ⟨j, hj⟩
            simp only [hp_f, Bool.false_eq_true, ↓reduceDIte] at hd
            rw [beq_iff_eq, hd] at h1
            by_contra hno; simp only [hno, ↓reduceIte] at h1; omega
          obtain ⟨v', hv'⟩ := hne_inter
          have hmod_i' : IsModule G.toDigraph (M i') := by
            rcases ((isPathOrISModularPartition_iff.mp hparts_part).1 (M i')
              (List.mem_toFinset.mpr (List.mem_map.mpr
                ⟨parts[i'.val], List.getElem_mem _, rfl⟩))).2 with hpm | his
            · exact (isPathModule_iff.mp hpm).1
            · exact (isIndepSetModule_iff.mp his).2.1
          have hdisj_ii' := hM_disj hii'
          have hhead_notin : (⟨(parts[i]).2.headD 0, hhead_lt⟩ : Fin n) ∉ M i' :=
            Finset.disjoint_right.mp hdisj_ii' (mem_finsetOfNatList.mpr hhead_mem)
          have hu'_notin : u' ∉ M ⟨i, hi⟩ :=
            Finset.disjoint_left.mp hdisj_ii' (Finset.mem_inter.mp hu').2
          have hreach1 : Reaches G.toDigraph u' ⟨(parts[i]).2.headD 0, hhead_lt⟩ :=
            (reaches_of_isModule_left hmod_i' huMi' (Finset.mem_inter.mp hu').2
              hhead_notin).mp hreach
          have hreach2 : Reaches G.toDigraph u' v' :=
            (reaches_of_isModule_right (isIndepSetModule_iff.mp hIS_M).2.1 hu'_notin
              (mem_finsetOfNatList.mpr hhead_mem) (Finset.mem_inter.mp hv').2).mp hreach1
          have hne_uv : u' ≠ v' := fun h => hu'_notin (h ▸ (Finset.mem_inter.mp hv').2)
          exact (isAntichain_iff.mp (hπ_anti ⟨j, hj⟩)) u' (Finset.mem_inter.mp hu').1
            v' (Finset.mem_inter.mp hv').1 hne_uv hreach2
      · have h1_f := Bool.eq_false_iff.mpr h1
        simp only [h1_f, Bool.not_false, Bool.true_or]
  -- Check (3) `hallCheckBool = true` via `HasIntegerTransport`!
  have hhall : hallCheckBool G k δ parts digits (2 ^ k) = true := by
    rw [hallCheckBool_eq_true_iff G k δ parts digits rfl]
    rw [← (auxFlowNetwork_iff_hall k d _ _ _).2, hasIntegerTransport_iff]
    refine ⟨fun j i =>
      if !(parts[i.val]).1 ∧ (π.items j ∩ M i).Nonempty then
        (π.items j ∩ M i).card - 1
      else 0, ?_, ?_, ?_⟩
    · intro j i hc
      simp only [guessCompat_eq, hM_getD i, Bool.and_eq_false_iff, Bool.not_eq_false',
        beq_eq_false_iff_ne] at hc
      dsimp only
      split_ifs with h
      · rcases hc with hp | hne1
        · exact absurd hp (by simpa using h.1)
        · have hp_f : (parts[i.val]).1 = false := by simpa using h.1
          have hd := hdig i j
          simp only [hp_f, Bool.false_eq_true, ↓reduceDIte, h.2, ↓reduceIte] at hd
          exact absurd hd hne1
      · rfl
    · intro j
      -- `demand j ≤ ∑ i, x j i` using the disjoint decomposition outside/inside active IS!
      have hltB : ∀ u ∈ guessBaseVerts k parts digits j.val, u < n :=
        fun u hu => (hbase_props j u hu).1
      rw [guessDemand_eq]; dsimp only
      rw [hsat_eq digits j hltB, htarget_eq]
      set B := finsetOfNatList n (guessBaseVerts k parts digits j.val)
      set activeIS : Finset (Fin d) :=
        Finset.univ.filter fun i : Fin d =>
          (parts[i.val]).1 = false ∧ (π.items j ∩ M i).Nonempty
      set U_j : Finset (Fin n) := activeIS.biUnion M
      have hdom_pi_ge : n - thr ≤ (dominatedSet G.toDigraph (π.items j)).card := by
        have hsat_ge := (dissatisfaction_le_iff_card_sub_le_satisfaction G.toDigraph π j
          thr).mp (hπ_diss j)
        simpa [Fintype.card_fin, satisfaction_eq_card_dominatedSet] using hsat_ge
      -- (a) Outside `U_j`: `dominatedSet (π.items j) \ U_j ⊆ dominatedSet B \ U_j`.
      have hout_sub : dominatedSet G.toDigraph (π.items j) \ U_j ⊆
          dominatedSet G.toDigraph B \ U_j := by
        intro w hw
        rw [Finset.mem_sdiff] at hw ⊢
        refine ⟨?_, hw.2⟩
        obtain ⟨v, hv_pi, hvw⟩ := mem_dominatedSet.mp hw.1
        obtain ⟨i, hvMi⟩ := hM_cov v
        by_cases hp : (parts[i.val]).1 = true
        · obtain ⟨pos, hpos_in, hpos_eq⟩ :=
            (hpathAssigned_props i hp).2.2.1 j v hv_pi hvMi
          obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hpos_in
          have hr_min : r < min k (parts[i.val]).2.length :=
            lt_of_lt_of_le hr_lt (hpathAssigned_props i hp).2.2.2
          have hr_le_pos : r ≤ pos := by
            rw [← hr_eq]; exact hpos_ge_idx _ (hpathAssigned_props i hp).1 r hr_lt
          have hpos_lt : pos < (parts[i.val]).2.length :=
            ((hpathAssigned_props i hp).2.1 pos hpos_in).1
          obtain ⟨_, _, hlt_L, hpath_L, _⟩ := hparts_el (parts[i.val]) (List.getElem_mem _)
          have hadj_L := (hpath_L hp).2
          have hown_j : ((hpathAssigned_props i hp).2.1
              (pathAssigned i)[r] (List.getElem_mem hr_lt)).2.choose = j := by
            symm
            refine ((hpathAssigned_props i hp).2.1
              (pathAssigned i)[r] (List.getElem_mem hr_lt)).2.unique
              ⟨?_, ?_⟩
              ((hpathAssigned_props i hp).2.1
                (pathAssigned i)[r] (List.getElem_mem hr_lt)).2.choose_spec.1
            · rw [hr_eq, hpos_eq]; exact v.isLt
            · convert hv_pi using 1; exact Fin.ext (by dsimp only; rw [hr_eq, hpos_eq])
          set u : Fin n := ⟨(parts[i.val]).2[r]'(by omega), hlt_L _ (List.getElem_mem _)⟩
          have huB : u ∈ B := by
            rw [hbase_mem]
            refine ⟨i, ?_⟩
            simp only [hp, ↓reduceIte]
            have hd := hdig i ⟨r, by omega⟩
            simp only [hp, hr_lt, ↓reduceDIte, hown_j] at hd
            exact ⟨r, hr_min, hd, rfl⟩
          have huv : Reaches G.toDigraph u v := by
            convert path_reaches_of_le G _ hlt_L hadj_L (by omega) hpos_lt hr_le_pos using 1
            exact Fin.ext (by rw [← hpos_eq, List.getD_eq_getElem _ _ hpos_lt])
          exact mem_dominatedSet.mpr ⟨u, huB, reaches_trans huv hvw⟩
        · have hp_f : (parts[i.val]).1 = false := Bool.eq_false_iff.mpr hp
          have hi_act : i ∈ activeIS :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_f, ⟨v, Finset.mem_inter.mpr ⟨hv_pi, hvMi⟩⟩⟩
          have hw_notin : w ∉ M i := fun hwM =>
            hw.2 (Finset.mem_biUnion.mpr ⟨i, hi_act, hwM⟩)
          obtain ⟨_, _, hlt_L, _, hIS_i⟩ := hparts_el (parts[i.val]) (List.getElem_mem _)
          have hIS_M := hIS_i hp_f
          have hvalid_i := (List.all_eq_true.mp hvalid) i.val (List.mem_range.mpr i.isLt)
          rw [hM_getD i] at hvalid_i
          simp only [hp_f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hvalid_i
          have hd_j := hdig i j
          have hne_ij : (π.items j ∩ M i).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hv_pi, hvMi⟩⟩
          simp only [hp_f, Bool.false_eq_true, ↓reduceDIte, hne_ij, ↓reduceIte] at hd_j
          have hrank_lt : ((List.range j.val).countP fun j' =>
              digits.getD (i.val * k + j') 0 == 1) < (parts[i.val]).2.length :=
            lt_of_lt_of_le
              (range_countP_lt_of_eq_true (fun j' => digits.getD (i.val * k + j') 0 == 1)
                j.isLt (beq_iff_eq.mpr hd_j))
              hvalid_i
          set rep : Fin n := ⟨(parts[i.val]).2.getD
            ((List.range j.val).countP fun j' => digits.getD (i.val * k + j') 0 == 1) 0,
            by rw [List.getD_eq_getElem _ _ hrank_lt]; exact hlt_L _ (List.getElem_mem _)⟩
          have hrepB : rep ∈ B := by
            rw [hbase_mem]
            refine ⟨i, ?_⟩
            simp only [hp_f, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hd_j, rfl⟩
          have hrepM : rep ∈ M i := mem_finsetOfNatList.mpr (by
            dsimp [rep]; rw [List.getD_eq_getElem _ _ hrank_lt]; exact List.getElem_mem _)
          exact mem_dominatedSet.mpr ⟨rep, hrepB,
            (reaches_of_isModule_left (isIndepSetModule_iff.mp hIS_M).2.1
              hvMi hrepM hw_notin).mp hvw⟩
      -- (b) Inside each `i ∈ activeIS`:
      -- `dominatedSet (π.items j) ∩ M i = π.items j ∩ M i`, and `1 ≤ |dominatedSet B ∩ M i|`.
      have hin_pi : ∀ i ∈ activeIS,
          dominatedSet G.toDigraph (π.items j) ∩ M i = π.items j ∩ M i := by
        intro i hi
        obtain ⟨hp_f, ⟨v₀, hv₀⟩⟩ := (Finset.mem_filter.mp hi).2
        have hIS_M := (hparts_el (parts[i.val]) (List.getElem_mem _)).2.2.2.2 hp_f
        ext w
        simp only [Finset.mem_inter, mem_dominatedSet]
        refine and_congr_left fun hwM => ⟨?_, fun hw => ⟨w, hw, reaches_refl _ _⟩⟩
        rintro ⟨u, hu_pi, huw⟩
        by_cases huM : u ∈ M i
        · by_cases heq : u = w
          · exact heq ▸ hu_pi
          · exact absurd huw (not_reaches_of_mem_isIndepSetModule hDAG hIS_M huM hwM heq)
        · have huv0 : Reaches G.toDigraph u v₀ :=
            (reaches_of_isModule_right (isIndepSetModule_iff.mp hIS_M).2.1 huM hwM
              (Finset.mem_inter.mp hv₀).2).mp huw
          have hne : u ≠ v₀ := fun h => huM (h ▸ (Finset.mem_inter.mp hv₀).2)
          exact absurd huv0
            ((isAntichain_iff.mp (hπ_anti j)) u hu_pi v₀ (Finset.mem_inter.mp hv₀).1 hne)
      have hin_B : ∀ i ∈ activeIS, 1 ≤ (dominatedSet G.toDigraph B ∩ M i).card := by
        intro i hi
        obtain ⟨hp_f, hne_i⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨_, _, hlt_L, _, _⟩ := hparts_el (parts[i.val]) (List.getElem_mem _)
        have hvalid_i := (List.all_eq_true.mp hvalid) i.val (List.mem_range.mpr i.isLt)
        rw [hM_getD i] at hvalid_i
        simp only [hp_f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hvalid_i
        have hd_j := hdig i j
        simp only [hp_f, Bool.false_eq_true, ↓reduceDIte, hne_i, ↓reduceIte] at hd_j
        have hrank_lt : ((List.range j.val).countP fun j' =>
            digits.getD (i.val * k + j') 0 == 1) < (parts[i.val]).2.length :=
          lt_of_lt_of_le
            (range_countP_lt_of_eq_true (fun j' => digits.getD (i.val * k + j') 0 == 1)
              j.isLt (beq_iff_eq.mpr hd_j))
            hvalid_i
        set rep : Fin n := ⟨(parts[i.val]).2.getD
          ((List.range j.val).countP fun j' => digits.getD (i.val * k + j') 0 == 1) 0,
          by rw [List.getD_eq_getElem _ _ hrank_lt]; exact hlt_L _ (List.getElem_mem _)⟩
        have hrepB : rep ∈ B := by
          rw [hbase_mem]; refine ⟨i, ?_⟩
          simp only [hp_f, Bool.false_eq_true, ↓reduceIte]; exact ⟨hd_j, rfl⟩
        have hrepM : rep ∈ M i := mem_finsetOfNatList.mpr (by
          dsimp [rep]; rw [List.getD_eq_getElem _ _ hrank_lt]; exact List.getElem_mem _)
        exact Finset.card_pos.mpr ⟨rep, Finset.mem_inter.mpr
          ⟨mem_dominatedSet.mpr ⟨rep, hrepB, reaches_refl _ _⟩, hrepM⟩⟩
      -- Combine (a) and (b)!
      have hsplit_card : ∀ S : Finset (Fin n),
          S.card = (S \ U_j).card + ∑ i ∈ activeIS, (S ∩ M i).card := by
        intro S
        have h1 : S = (S \ U_j) ∪ (S ∩ U_j) := (Finset.sdiff_union_inter S U_j).symm
        have h2 : S ∩ U_j = activeIS.biUnion (fun i => S ∩ M i) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_biUnion, U_j]
          exact ⟨fun ⟨hx, a, ha, hxa⟩ => ⟨a, ha, hx, hxa⟩,
            fun ⟨a, ha, hx, hxa⟩ => ⟨hx, a, ha, hxa⟩⟩
        calc S.card
            = ((S \ U_j) ∪ (S ∩ U_j)).card := congrArg Finset.card h1
          _ = (S \ U_j).card + (S ∩ U_j).card :=
              Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S U_j)
          _ = (S \ U_j).card + (activeIS.biUnion fun i => S ∩ M i).card := by rw [h2]
          _ = (S \ U_j).card + ∑ i ∈ activeIS, (S ∩ M i).card := by
              rw [Finset.card_biUnion]
              intro i₁ _ i₂ _ hne
              exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
                (hM_disj hne)
      have hsum_x : ∑ i : Fin d, (if !(parts[i.val]).1 ∧ (π.items j ∩ M i).Nonempty then
          (π.items j ∩ M i).card - 1 else 0) =
          ∑ i ∈ activeIS, ((π.items j ∩ M i).card - 1) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp [activeIS]
      rw [hsum_x]
      have hcard_pi := hsplit_card (dominatedSet G.toDigraph (π.items j))
      have hcard_B := hsplit_card (dominatedSet G.toDigraph B)
      have hle_out := Finset.card_le_card hout_sub
      have hle_in : ∑ i ∈ activeIS, (dominatedSet G.toDigraph (π.items j) ∩ M i).card ≤
          (∑ i ∈ activeIS, (dominatedSet G.toDigraph B ∩ M i).card) +
          ∑ i ∈ activeIS, ((π.items j ∩ M i).card - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [hin_pi i hi]
        have hpos1 := Finset.card_pos.mpr (Finset.mem_filter.mp hi).2.2
        have hB1 := hin_B i hi
        omega
      omega
    · intro i
      -- `∑ j, x j i ≤ guessSupply k parts digits i.val`.
      rw [guessSupply_eq]; dsimp only
      rw [hM_getD i]
      by_cases hp : (parts[i.val]).1 = true
      · simp [hp]
      · have hp_f : (parts[i.val]).1 = false := Bool.eq_false_iff.mpr hp
        simp only [hp_f, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and]
        obtain ⟨hnd_L, _, hlt_L, _, _⟩ := hparts_el (parts[i.val]) (List.getElem_mem _)
        set A := Finset.univ.filter fun j : Fin k => (π.items j ∩ M i).Nonempty
        have hcnt_eq : ((List.range k).countP fun j =>
            digits.getD (i.val * k + j) 0 == 1) = A.card := by
          rw [List.countP_eq_length_filter,
            ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          refine Finset.card_bij
            (fun j hj => ⟨j, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1⟩)
            (fun j hj => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun j hj => ?_)
          · obtain ⟨hj_r, hj_d⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
            have hd := hdig i ⟨j, List.mem_range.mp hj_r⟩
            simp only [hp_f, Bool.false_eq_true, ↓reduceDIte] at hd
            rw [beq_iff_eq, hd] at hj_d
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hno; simp only [hno, ↓reduceIte] at hj_d; omega
          · have hne := (Finset.mem_filter.mp hj).2
            refine ⟨j.val, List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨List.mem_range.mpr j.isLt, ?_⟩), rfl⟩
            have hd := hdig i j
            simp only [hp_f, Bool.false_eq_true, ↓reduceDIte, hne, ↓reduceIte] at hd
            exact beq_iff_eq.mpr hd
        rw [hcnt_eq, ← card_finsetOfNatList hnd_L hlt_L]
        have hsum_A : (∑ j : Fin k, if (π.items j ∩ M i).Nonempty then
            (π.items j ∩ M i).card - 1 else 0) + A.card =
            ∑ j ∈ A, (π.items j ∩ M i).card := by
          rw [← Finset.sum_filter]
          have hA_eq : Finset.univ.filter (fun j : Fin k => (π.items j ∩ M i).Nonempty) = A := rfl
          rw [hA_eq]
          calc (∑ j ∈ A, ((π.items j ∩ M i).card - 1)) + A.card
              = ∑ j ∈ A, (((π.items j ∩ M i).card - 1) + 1) := by
                rw [Finset.sum_add_distrib]; simp
            _ = ∑ j ∈ A, (π.items j ∩ M i).card := Finset.sum_congr rfl fun j hj => by
                have := Finset.card_pos.mpr (Finset.mem_filter.mp hj).2; omega
        have hle_M : ∑ j ∈ A, (π.items j ∩ M i).card ≤ (M i).card := by
          rw [← Finset.card_biUnion]
          · exact Finset.card_le_card
              (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
          · intro j₁ _ j₂ _ hne
            exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
              (π.pairwiseDisjoint _ _ hne)
        change ∑ j : Fin k, (if (π.items j ∩ M i).Nonempty then
            (π.items j ∩ M i).card - 1 else 0) ≤ (M i).card - A.card
        omega
  simp [hvalid, hanti, hhall]

private theorem fptPathIS_backward (G : DigraphRep) (k thr : ℕ)
    (parts : List (Bool × List ℕ))
    (hDAG : IsDAG G.toDigraph)
    (hparts_el : ∀ e ∈ parts, e.2.Nodup ∧ e.2 ≠ [] ∧ (∀ x ∈ e.2, x < G.numVertices) ∧
      (e.1 = true → IsPathModule G.toDigraph (finsetOfNatList G.numVertices e.2) ∧
        ∀ i j (hi : i < e.2.length) (hj : j < e.2.length)
          (h1 : e.2[i] < G.numVertices) (h2 : e.2[j] < G.numVertices),
          G.toDigraph.Adj ⟨e.2[i], h1⟩ ⟨e.2[j], h2⟩ ↔ j = i + 1) ∧
      (e.1 = false → IsIndepSetModule G.toDigraph (finsetOfNatList G.numVertices e.2)))
    (hparts_nd : (parts.map fun e => finsetOfNatList G.numVertices e.2).Nodup)
    (hparts_part : IsPathOrISModularPartition G.toDigraph
      (parts.map fun e => finsetOfNatList G.numVertices e.2).toFinset)
    (code : ℕ)
    (hchk : fptPathISCheckGuess G k (min G.numVertices thr) parts (2 ^ k) code = true) :
    MinMaxFeasible G.toDigraph k thr := by
  classical
  set n := G.numVertices
  set δ := min n thr
  set d := parts.length
  have htarget_eq : n - δ = n - thr := by dsimp [δ]; omega
  let M : Fin d → Finset (Fin n) := fun i => finsetOfNatList n (parts[i.val]).2
  have hM_getD : ∀ i : Fin d, parts.getD i.val (false, []) = parts[i.val] :=
    fun i => List.getD_eq_getElem _ _ i.isLt
  obtain ⟨hM_disj, hM_cov⟩ := fptPathIS_blocks_props G parts hparts_nd hparts_part
  have hsat_eq := fptPathIS_sat_eq G k parts
  have hbase_mem := fptPathIS_base_mem n k parts
  simp only [fptPathISCheckGuess_eq, Bool.and_eq_true] at hchk
  obtain ⟨⟨hvalid, hanti⟩, hhall⟩ := hchk
  set digits := decodeDigits (k + 1) (k * d) code
  rw [hallCheckBool_eq_true_iff G k δ parts digits rfl] at hhall
  obtain ⟨x, hx_compat, hx_dem, hx_sup⟩ :=
    hasIntegerTransport_iff.mp ((auxFlowNetwork_iff_hall k d _ _ _).2.mpr hhall)
  -- Define base Finsets `B j` and check disjointness & IS-block reps.
  let B : Fin k → Finset (Fin n) := fun j =>
    finsetOfNatList n (guessBaseVerts k parts digits j.val)
  have hrank_lt_of_active : ∀ (i : Fin d) (j : Fin k),
      (parts[i.val]).1 = false → digits.getD (i.val * k + j.val) 0 = 1 →
      ((List.range j.val).countP fun j' => digits.getD (i.val * k + j') 0 == 1) <
        (parts[i.val]).2.length := by
    intro i j hp_f hd1
    have hvalid_i := (List.all_eq_true.mp hvalid) i.val (List.mem_range.mpr i.isLt)
    rw [hM_getD i] at hvalid_i
    simp only [hp_f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hvalid_i
    exact lt_of_lt_of_le
      (range_countP_lt_of_eq_true (fun j' => digits.getD (i.val * k + j') 0 == 1)
        j.isLt (beq_iff_eq.mpr hd1))
      hvalid_i
  have hB_lt : ∀ (j : Fin k) (u : ℕ), u ∈ guessBaseVerts k parts digits j.val → u < n := by
    intro j u hu
    simp only [guessBaseVerts_eq, List.mem_flatMap, List.mem_range] at hu
    obtain ⟨i, hi, hu'⟩ := hu
    rw [hM_getD ⟨i, hi⟩] at hu'
    obtain ⟨_, _, hlt_L, _, _⟩ := hparts_el (parts[i]) (List.getElem_mem _)
    by_cases hp : (parts[i]).1 = true
    · simp only [hp, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range] at hu'
      obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hu'
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hlt_L _ (List.getElem_mem _)
    · have hp_f : (parts[i]).1 = false := Bool.eq_false_iff.mpr hp
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte] at hu'
      by_cases h1 : (digits.getD (i * k + j.val) 0 == 1) = true
      · simp only [h1, ↓reduceIte, List.mem_singleton] at hu'
        have hlt := hrank_lt_of_active ⟨i, hi⟩ j hp_f (beq_iff_eq.mp h1)
        rw [hu', List.getD_eq_getElem _ _ hlt]; exact hlt_L _ (List.getElem_mem _)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hu'
  -- Helper: on any block `i`, `B j ∩ M i` is pairwise disjoint across `j`, and for IS block
  -- `i` equals `{rep(i, j)}` if active and `∅` otherwise!
  have hB_in_M : ∀ (j : Fin k) (i : Fin d) (v : Fin n),
      v ∈ B j → v ∈ M i →
      (if (parts[i.val]).1 then
        ∃ r : ℕ, ∃ hr : r < min k (parts[i.val]).2.length,
          digits.getD (i.val * k + r) 0 = j.val ∧
          v.val = (parts[i.val]).2[r]'(by omega)
      else
        digits.getD (i.val * k + j.val) 0 = 1 ∧
        v.val = (parts[i.val]).2.getD
          ((List.range j.val).countP fun j' => digits.getD (i.val * k + j') 0 == 1) 0) := by
    intro j i v hvB hvM
    obtain ⟨i', hi'⟩ := (hbase_mem digits j v).mp hvB
    have hii' : i' = i := by
      by_contra hne
      have hvMi' : v ∈ M i' := by
        by_cases hp : (parts[i'.val]).1 = true
        · simp only [hp, ↓reduceIte] at hi'
          obtain ⟨r, hr, _, hv⟩ := hi'
          exact mem_finsetOfNatList.mpr (hv ▸ List.getElem_mem (by omega))
        · have hp_f : (parts[i'.val]).1 = false := Bool.eq_false_iff.mpr hp
          simp only [hp_f, Bool.false_eq_true, ↓reduceIte] at hi'
          have hlt := hrank_lt_of_active i' j hp_f hi'.1
          exact mem_finsetOfNatList.mpr (by
            rw [hi'.2, List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _)
      exact Finset.disjoint_left.mp (hM_disj hne) hvMi' hvM
    exact hii' ▸ hi'
  have hB_pw : Pairwise fun j₁ j₂ : Fin k => Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, hvM⟩ := hM_cov v
    have h1 := hB_in_M j₁ i v hv1 hvM
    have h2 := hB_in_M j₂ i v hv2 hvM
    obtain ⟨hnd_L, _, _, _, _⟩ := hparts_el (parts[i.val]) (List.getElem_mem _)
    by_cases hp : (parts[i.val]).1 = true
    · simp only [hp, ↓reduceIte] at h1 h2
      obtain ⟨r₁, hr₁, hd₁, hv₁⟩ := h1
      obtain ⟨r₂, hr₂, hd₂, hv₂⟩ := h2
      have hr12 : r₁ = r₂ := by
        have := (List.nodup_iff_injective_getElem.mp hnd_L)
          (a₁ := ⟨r₁, by omega⟩) (a₂ := ⟨r₂, by omega⟩) (hv₁.symm.trans hv₂)
        exact congrArg Fin.val this
      subst hr12
      exact hne (Fin.ext (hd₁.symm.trans hd₂))
    · have hp_f : (parts[i.val]).1 = false := Bool.eq_false_iff.mpr hp
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hlt1 := hrank_lt_of_active i j₁ hp_f h1.1
      have hlt2 := hrank_lt_of_active i j₂ hp_f h2.1
      have heq_rank : ((List.range j₁.val).countP fun j' =>
          digits.getD (i.val * k + j') 0 == 1) =
          ((List.range j₂.val).countP fun j' => digits.getD (i.val * k + j') 0 == 1) := by
        have hv' : (parts[i.val]).2[((List.range j₁.val).countP fun j' =>
            digits.getD (i.val * k + j') 0 == 1)]'hlt1 =
            (parts[i.val]).2[((List.range j₂.val).countP fun j' =>
            digits.getD (i.val * k + j') 0 == 1)]'hlt2 := by
          rw [← List.getD_eq_getElem _ _ hlt1, ← List.getD_eq_getElem _ _ hlt2]
          exact h1.2.symm.trans h2.2
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_L)
          (a₁ := ⟨_, hlt1⟩) (a₂ := ⟨_, hlt2⟩) hv')
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hlt' := range_countP_lt_of_eq_true
          (fun j' => digits.getD (i.val * k + j') 0 == 1) hlt (beq_iff_eq.mpr h1.1)
        omega
      · have hlt' := range_countP_lt_of_eq_true
          (fun j' => digits.getD (i.val * k + j') 0 == 1) hgt (beq_iff_eq.mpr h2.1)
        omega
  -- For each block `i`, allocate `x j i` extra vertices from `M i \ ⋃ j, B j`!
  have hex_extra : ∀ i : Fin d, ∃ E : Fin k → Finset (Fin n),
      (∀ j, E j ⊆ M i \ (Finset.univ.biUnion B)) ∧
      (∀ j, (E j).card = x j i) ∧
      Pairwise (fun j₁ j₂ => Disjoint (E j₁) (E j₂)) := by
    intro i
    refine exists_disjoint_subsets_of_sum_le (M i \ Finset.univ.biUnion B) (fun j => x j i) ?_
    have hsup_i := hx_sup i
    rw [guessSupply_eq] at hsup_i; dsimp only at hsup_i
    rw [hM_getD i] at hsup_i
    by_cases hp : (parts[i.val]).1 = true
    · simp only [hp, ↓reduceIte] at hsup_i; omega
    · have hp_f : (parts[i.val]).1 = false := Bool.eq_false_iff.mpr hp
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte] at hsup_i
      obtain ⟨hnd_L, _, hlt_L, _, _⟩ := hparts_el (parts[i.val]) (List.getElem_mem _)
      have hcard_inter : (M i ∩ Finset.univ.biUnion B).card ≤
          ((List.range k).countP fun j => digits.getD (i.val * k + j) 0 == 1) := by
        have hsub_biU : M i ∩ Finset.univ.biUnion B ⊆
            (Finset.univ.filter fun j : Fin k => digits.getD (i.val * k + j.val) 0 = 1).biUnion
              fun j => B j ∩ M i := by
          intro v hv
          obtain ⟨hvM, hvB⟩ := Finset.mem_inter.mp hv
          obtain ⟨j, _, hvBj⟩ := Finset.mem_biUnion.mp hvB
          have hji := hB_in_M j i v hvBj hvM
          simp only [hp_f, Bool.false_eq_true, ↓reduceIte] at hji
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.1⟩,
            Finset.mem_inter.mpr ⟨hvBj, hvM⟩⟩
        have hcard1 : ∀ j : Fin k, digits.getD (i.val * k + j.val) 0 = 1 →
            (B j ∩ M i).card ≤ 1 := by
          intro j _
          rw [Finset.card_le_one]
          intro v₁ hv₁ v₂ hv₂
          have h1 := hB_in_M j i v₁ (Finset.mem_inter.mp hv₁).1 (Finset.mem_inter.mp hv₁).2
          have h2 := hB_in_M j i v₂ (Finset.mem_inter.mp hv₂).1 (Finset.mem_inter.mp hv₂).2
          simp only [hp_f, Bool.false_eq_true, ↓reduceIte] at h1 h2
          exact Fin.ext (h1.2.trans h2.2.symm)
        have hcnt_eq : ((List.range k).countP fun j =>
            digits.getD (i.val * k + j) 0 == 1) =
            (Finset.univ.filter fun j : Fin k =>
              digits.getD (i.val * k + j.val) 0 = 1).card := by
          rw [List.countP_eq_length_filter,
            ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          refine Finset.card_bij
            (fun j hj => ⟨j, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1⟩)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).2⟩)
            (fun _ _ _ _ h => congrArg Fin.val h)
            (fun j hj => ⟨j.val, List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨List.mem_range.mpr j.isLt,
                beq_iff_eq.mpr (Finset.mem_filter.mp hj).2⟩), rfl⟩)
        rw [hcnt_eq]
        calc (M i ∩ Finset.univ.biUnion B).card
            ≤ ((Finset.univ.filter fun j : Fin k =>
                digits.getD (i.val * k + j.val) 0 = 1).biUnion fun j => B j ∩ M i).card :=
              Finset.card_le_card hsub_biU
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k =>
                digits.getD (i.val * k + j.val) 0 = 1), (B j ∩ M i).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin k =>
                digits.getD (i.val * k + j.val) 0 = 1), 1 :=
              Finset.sum_le_sum fun j hj => hcard1 j (Finset.mem_filter.mp hj).2
          _ = _ := by simp
      rw [Finset.card_sdiff, Finset.inter_comm, card_finsetOfNatList hnd_L hlt_L]
      omega
  choose E hE_sub hE_card hE_pw using hex_extra
  -- Assemble the final allocation `π.items j = B j ∪ ⋃ i, E i j`!
  let π : Allocation (Fin n) k :=
    { items := fun j => B j ∪ Finset.univ.biUnion (fun i => E i j)
      pairwiseDisjoint := by
        intro j₁ j₂ hne
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
          Finset.disjoint_union_right]
        refine ⟨⟨hB_pw hne, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [Finset.disjoint_biUnion_right]
          intro i _
          exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
            (Finset.mem_sdiff.mp (hE_sub i j₂ hv2)).2
              (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hv1⟩)
        · rw [Finset.disjoint_biUnion_left]
          intro i _
          exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
            (Finset.mem_sdiff.mp (hE_sub i j₁ hv1)).2
              (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, hv2⟩)
        · rw [Finset.disjoint_biUnion_left]
          intro i₁ _
          rw [Finset.disjoint_biUnion_right]
          intro i₂ _
          by_cases hi : i₁ = i₂
          · subst hi; exact hE_pw i₁ hne
          · exact Disjoint.mono ((hE_sub i₁ j₁).trans Finset.sdiff_subset)
              ((hE_sub i₂ j₂).trans Finset.sdiff_subset) (hM_disj hi) }
  refine minMaxFeasible_iff.mpr ⟨π, fun j => ?_⟩
  -- Prove `(dominatedSet G.toDigraph (π.items j)).card = (dominatedSet G (B j)).card + ∑ i, x j i`!
  have hadd_card : ∀ (S : Finset (Fin d)),
      (dominatedSet G.toDigraph (B j ∪ S.biUnion fun i => E i j)).card =
        (dominatedSet G.toDigraph (B j)).card + ∑ i ∈ S, x j i ∧
      ∀ i' : Fin d, i' ∉ S → (parts[i'.val]).1 = false →
        digits.getD (i'.val * k + j.val) 0 = 1 →
        ∀ u ∈ B j ∪ S.biUnion (fun i => E i j), u ∉ M i' →
          ∀ rep ∈ M i', ¬ Reaches G.toDigraph u rep := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp, fun i' _ hp_f hd1 u hu huM' rep hrepM' => ?_⟩
      simp only [Finset.biUnion_empty, Finset.union_empty] at hu
      have hanti_j := (List.all_eq_true.mp hanti) j.val (List.mem_range.mpr j.isLt)
      have hanti_i := (List.all_eq_true.mp hanti_j) i'.val (List.mem_range.mpr i'.isLt)
      rw [hM_getD i'] at hanti_i
      simp only [hp_f, Bool.false_or, beq_iff_eq.mpr hd1, Bool.not_true,
        List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
        Bool.not_eq_true'] at hanti_i
      have hanti_u := hanti_i u.val (mem_finsetOfNatList.mp hu)
      rcases hanti_u with ⟨w, hw, heq⟩ | hnotr
      · exact absurd (mem_finsetOfNatList.mpr (heq ▸ hw)) huM'
      · intro hreach
        obtain ⟨_, hne_i', hlt_i', _, hIS_i'⟩ :=
          hparts_el (parts[i'.val]) (List.getElem_mem _)
        have hhead_mem : (parts[i'.val]).2.headD 0 ∈ (parts[i'.val]).2 := by
          cases hL : (parts[i'.val]).2 with
          | nil => exact absurd hL hne_i'
          | cons a tl => exact List.mem_cons_self ..
        have hhead_lt := hlt_i' _ hhead_mem
        have hr_head : Reaches G.toDigraph u ⟨(parts[i'.val]).2.headD 0, hhead_lt⟩ :=
          (reaches_of_isModule_right (isIndepSetModule_iff.mp (hIS_i' hp_f)).2.1
            huM' hrepM' (mem_finsetOfNatList.mpr hhead_mem)).mp hreach
        exact absurd ((G.reachFrom_getD_eq_true_iff u _).mpr hr_head) (by rw [hnotr]; decide)
    | @insert i S hiS ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hiS]
      have hunion : B j ∪ (E i j ∪ S.biUnion fun i' => E i' j) =
          (B j ∪ S.biUnion fun i' => E i' j) ∪ E i j := by
        ext x; simp [or_comm, or_left_comm]
      rw [hunion]
      by_cases hc : guessCompat k parts digits j.val i.val = true
      · simp only [guessCompat_eq, hM_getD i, Bool.and_eq_true, Bool.not_eq_true',
          beq_iff_eq] at hc
        have hp_f : (parts[i.val]).1 = false := hc.1
        obtain ⟨_, _, hlt_L, _, hIS_i⟩ := hparts_el (parts[i.val]) (List.getElem_mem _)
        have hIS_M := hIS_i hp_f
        have hrank_lt := hrank_lt_of_active i j hp_f hc.2
        set rep : Fin n := ⟨(parts[i.val]).2.getD
          ((List.range j.val).countP fun j' => digits.getD (i.val * k + j') 0 == 1) 0,
          by rw [List.getD_eq_getElem _ _ hrank_lt]; exact hlt_L _ (List.getElem_mem _)⟩
        have hrepM : rep ∈ M i := mem_finsetOfNatList.mpr (by
          dsimp [rep]; rw [List.getD_eq_getElem _ _ hrank_lt]; exact List.getElem_mem _)
        have hrepB : rep ∈ B j := by
          rw [hbase_mem]; refine ⟨i, ?_⟩
          simp only [hp_f, Bool.false_eq_true, ↓reduceIte]; exact ⟨hc.2, rfl⟩
        have hstep := dom_union_extra_isModule hDAG hIS_M hrepM
          (Finset.mem_union_left _ hrepB)
          (fun x hx hxM => by
            rcases Finset.mem_union.mp hx with hxB | hxS
            · have hji := hB_in_M j i x hxB hxM
              simp only [hp_f, Bool.false_eq_true, ↓reduceIte] at hji
              exact Fin.ext hji.2
            · obtain ⟨i', hi'S, hxi'⟩ := Finset.mem_biUnion.mp hxS
              have hne : i' ≠ i := fun h => hiS (h ▸ hi'S)
              exact absurd hxM (Finset.disjoint_left.mp (hM_disj hne)
                ((hE_sub i' j).trans Finset.sdiff_subset hxi')))
          (fun u hu huM => ih.2 i hiS hp_f hc.2 u hu huM rep hrepM)
          ((hE_sub i j).trans Finset.sdiff_subset)
          (fun hrepE => (Finset.mem_sdiff.mp (hE_sub i j hrepE)).2
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hrepB⟩))
        refine ⟨?_, ?_⟩
        · rw [hstep.1, Finset.card_union_of_disjoint hstep.2, ih.1, hE_card i j]; omega
        · intro i' hi' hp'_f hd1' u hu huM' rep' hrep'M'
          have hi'ne : i' ≠ i := fun h => hi' (h ▸ Finset.mem_insert_self _ _)
          have hi'notS : i' ∉ S := fun h => hi' (Finset.mem_insert_of_mem h)
          rcases Finset.mem_union.mp hu with hu_prev | huE
          · exact ih.2 i' hi'notS hp'_f hd1' u hu_prev huM' rep' hrep'M'
          · intro hreach
            have huMi : u ∈ M i := (hE_sub i j).trans Finset.sdiff_subset huE
            have hrep'_notin : rep' ∉ M i := Finset.disjoint_right.mp (hM_disj hi'ne.symm) hrep'M'
            have hrep_notin : rep ∉ M i' := Finset.disjoint_left.mp (hM_disj hi'ne.symm) hrepM
            have hrep_reach : Reaches G.toDigraph rep rep' :=
              (reaches_of_isModule_left (isIndepSetModule_iff.mp hIS_M).2.1
                huMi hrepM hrep'_notin).mp hreach
            exact ih.2 i' hi'notS hp'_f hd1' rep (Finset.mem_union_left _ hrepB)
              hrep_notin rep' hrep'M' hrep_reach
      · have hc_f : guessCompat k parts digits j.val i.val = false := Bool.eq_false_iff.mpr hc
        have hx0 : x j i = 0 := hx_compat j i hc_f
        have hE0 : E i j = ∅ := Finset.card_eq_zero.mp ((hE_card i j).trans hx0)
        rw [hE0, Finset.union_empty, hx0, zero_add]
        exact ⟨ih.1, fun i' hi' hp'_f hd1' u hu huM' rep' hrep'M' =>
          ih.2 i' (fun h => hi' (Finset.mem_insert_of_mem h)) hp'_f hd1' u hu huM' rep' hrep'M'⟩
  have hcard_j := (hadd_card Finset.univ).1
  dsimp only [B, n] at hcard_j
  have hdem_j := hx_dem j
  rw [guessDemand_eq] at hdem_j; dsimp only at hdem_j
  rw [hsat_eq digits j (hB_lt j), htarget_eq] at hdem_j
  rw [dissatisfaction_le_iff_card_sub_le_satisfaction, satisfaction_eq_card_dominatedSet]
  simp only [Fintype.card_fin]
  change G.numVertices - thr ≤
    (dominatedSet G.toDigraph
      (finsetOfNatList G.numVertices (guessBaseVerts k parts digits j.val) ∪
        Finset.univ.biUnion fun i => E i j)).card
  dsimp only [n] at hdem_j
  omega

/-- Exact correctness of `fptPathISDecider` whenever `budget` is at least `(k + 1) ^ (k * d)` and
`2 ^ k`. -/
theorem mem_minMaxProblem_iff_fptPathISDecider (inst : MinMaxInstance) (budget : ℕ)
    (hB_guess : inst.graph.isDAGBool = true → 1 ≤ inst.numAgents →
      inst.numAgents ≤ inst.graph.numVertices →
      (inst.numAgents + 1) ^
        (inst.numAgents * (computePathISModularPartition inst.graph).length) ≤ budget)
    (hB_pow : inst.graph.isDAGBool = true → 1 ≤ inst.numAgents →
      inst.numAgents ≤ inst.graph.numVertices →
      2 ^ inst.numAgents ≤ budget) :
    inst ∈ MinMaxProblem ↔ fptPathISDecider (inst, budget) = true := by
  classical
  rw [fptPathISDecider_eq]
  dsimp only
  by_cases hdag : inst.graph.isDAGBool = true
  · have hDAG : IsDAG inst.graph.toDigraph := (inst.graph.isDAGBool_eq_true_iff).mp hdag
    simp only [hdag, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : inst.numAgents = 0
    · simp only [hk0, decide_true, ↓reduceIte, mem_minMaxProblem_iff, hDAG, true_and, iff_true]
      exact (minMaxFeasible_iff_nonemptyAntichain hDAG (Nat.zero_le _)).mpr
        ⟨Allocation.empty (Fin inst.graph.numVertices) 0,
          isNonemptyAntichainAlloc_iff.mpr fun i => i.elim0, fun i => i.elim0⟩
    · simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte]
      by_cases hkn : inst.graph.numVertices < inst.numAgents
      · simp only [hkn, decide_true, ↓reduceIte, decide_eq_true_eq, mem_minMaxProblem_iff,
          hDAG, true_and]
        have hlt_card : Fintype.card (Fin inst.graph.numVertices) < inst.numAgents := by
          simpa using hkn
        simpa [Fintype.card_fin] using minMaxFeasible_iff_of_gt_card inst.graph.toDigraph hlt_card
      · simp only [decide_eq_false hkn, Bool.false_eq_true, ↓reduceIte, mem_minMaxProblem_iff,
          hDAG, true_and]
        have hk_ge1 : 1 ≤ inst.numAgents := by omega
        have hk_le_n : inst.numAgents ≤ inst.graph.numVertices := by omega
        have hmin_k : min inst.graph.numVertices inst.numAgents = inst.numAgents :=
          min_eq_right hk_le_n
        have htwo : capTwoPow budget inst.numAgents = 2 ^ inst.numAgents :=
          capTwoPow_eq_two_pow (hB_pow hdag hk_ge1 hk_le_n)
        rw [hmin_k, htwo]
        simp only [List.any_eq_true, List.mem_range]
        obtain ⟨hparts_el, hparts_nd, hparts_part, _⟩ :=
          computePathISModularPartition_spec inst.graph hDAG
        refine ⟨fptPathIS_forward inst.graph inst.numAgents inst.threshold budget _
            hDAG hk_ge1 hk_le_n (hB_guess hdag hk_ge1 hk_le_n) hparts_el hparts_nd hparts_part,
          fun ⟨code, _, hchk⟩ => fptPathIS_backward inst.graph inst.numAgents inst.threshold _
            hDAG hparts_el hparts_nd hparts_part code hchk⟩
  · have hnotDAG : ¬ IsDAG inst.graph.toDigraph := fun h =>
      hdag ((inst.graph.isDAGBool_eq_true_iff).mpr h)
    have hf : inst.graph.isDAGBool = false := Bool.eq_false_iff.mpr hdag
    simp [mem_minMaxProblem_iff, hnotDAG, hf]

end

end Papers.arxiv_2312_01804
