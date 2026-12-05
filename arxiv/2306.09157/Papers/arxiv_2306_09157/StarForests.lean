module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Abhishek Methuku, David
   Munhá Correia, Benny Sudakov, "Cycles with many chords", arXiv:2306.09157,
   https://arxiv.org/abs/2306.09157, DOI: https://doi.org/10.1002/rsa.21207. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09157.Defs

/-!
# Star-Forest Decompositions in Almost-Regular Bipartite Graphs (Section 3.1)

This module formalizes Section 3.1 of Draganić–Methuku–Munhá Correia–Sudakov (2024), *Cycles
with many chords*:

* `lemma_first_star_forest` (Lemma 3.1): every `1000`-almost-regular bipartite graph `G = (A, B)`
  on `n` vertices with `d = δ(G) ≥ 10^6` contains an `AB`-star-forest with at least `n / (100 d)`
  stars, each of size at least `d / 10^6`.
* `cor_star_forests` (Corollary 3.2): every `100`-almost-regular bipartite graph `G = (A, B)` on
  `n` vertices with `d = δ(G) ≥ 10^7` contains at least `d / 10` pairwise root-disjoint
  `AB`-star-forests, each having at least `n / (10^5 d)` stars of size at least `d / 10^7`.
-/

public section

namespace Papers.arxiv_2306_09157

open Finset SimpleGraph

section Helpers

variable {V : Type*}

private theorem nonempty_of_minDegree_pos [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 0 < G.minDegree) : Nonempty V := by
  by_contra hne
  have : IsEmpty V := not_nonempty_iff.mp hne
  have h0 : G.minDegree = 0 := by
    rw [SimpleGraph.minDegree, WithTop.untopD_eq_iff]
    right
    simp
  omega

private theorem degree_le_mul_minDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {K : ℕ} (hreg : IsKAlmostRegular G (K : ℝ)) (v : V) :
    G.degree v ≤ K * G.minDegree := by
  have h1 : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree v
  have h2 : (G.degree v : ℝ) ≤ ((K * G.minDegree : ℕ) : ℝ) := by
    push_cast
    exact h1.trans ((isKAlmostRegular_iff G (K : ℝ)).mp hreg)
  exact_mod_cast h2

private theorem card_filter_adj_eq_degree_left [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) {a : V} (ha : a ∈ A) :
    (B.filter (G.Adj a)).card = G.degree a := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext b
  simp only [mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · exact fun h => h.2
  · intro hadj
    refine ⟨?_, hadj⟩
    rcases hbip.mem_of_adj hadj with ⟨_, hb⟩ | ⟨haB, _⟩
    · exact hb
    · exact absurd haB (Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbip.disjoint) ha)

private theorem card_filter_adj_eq_degree_right [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) {b : V} (hb : b ∈ B) :
    (A.filter (G.Adj b)).card = G.degree b := by
  have hbip' : G.IsBipartiteWith (B : Set V) (A : Set V) :=
    ⟨hbip.disjoint.symm, fun _ _ h => (hbip.mem_of_adj h).symm⟩
  exact card_filter_adj_eq_degree_left G hbip' hb

private theorem card_filter_adj_le_degree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    (S.filter (G.Adj v)).card ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun u hu => ?_
  simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hu ⊢
  exact hu.2

private theorem card_induce_filter_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v.1)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hu
    exact Finset.mem_filter.mpr ⟨u.2, hu⟩
  · intro u₁ _ u₂ _ h
    exact Subtype.ext h
  · intro u hu
    simp only [mem_filter] at hu
    refine ⟨⟨u, hu.1⟩, ?_, rfl⟩
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
    exact hu.2

private theorem edgeCut_self_erase [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    edgeCut G S S = edgeCut G (S.erase v) (S.erase v) + 2 * (S.filter (G.Adj v)).card := by
  rw [edgeCut_eq_sum_card_filter, edgeCut_eq_sum_card_filter, ← Finset.add_sum_erase S _ hv]
  have hstep : ∀ u ∈ S.erase v,
      (S.filter (G.Adj u)).card =
        ((S.erase v).filter (G.Adj u)).card + if G.Adj u v then 1 else 0 := by
    intro u _
    have hins : S = insert v (S.erase v) := (Finset.insert_erase hv).symm
    conv_lhs => rw [hins]
    rw [Finset.filter_insert]
    by_cases h : G.Adj u v
    · simp [h, Finset.card_insert_of_notMem]
    · simp [h]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hsym : (∑ u ∈ S.erase v, if G.Adj u v then 1 else 0) = (S.filter (G.Adj v)).card := by
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hu⟩, hadj⟩
      exact ⟨hu, G.adj_symm hadj⟩
    · rintro ⟨hu, hadj⟩
      exact ⟨⟨(G.ne_of_adj hadj).symm, hu⟩, G.adj_symm hadj⟩
  rw [hsym]
  omega

private theorem exists_minDegree_subset
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V) (t : ℕ) :
    ∃ S ⊆ S₀, (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) ∧
      edgeCut G S₀ S₀ ≤ edgeCut G S S + 2 * (S₀.card - S.card) * t := by
  classical
  induction hn : S₀.card using Nat.strong_induction_on generalizing S₀ with
  | ind k ih =>
    by_cases hall : ∀ v ∈ S₀, t ≤ (S₀.filter (G.Adj v)).card
    · exact ⟨S₀, Subset.rfl, hall, by simp⟩
    · push Not at hall
      obtain ⟨v, hv, hlt⟩ := hall
      let S₁ := S₀.erase v
      have hcard₁ : S₁.card < k := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hv
      obtain ⟨S, hSsub, hSdeg, hSedge⟩ := ih S₁.card hcard₁ S₁ rfl
      refine ⟨S, hSsub.trans (Finset.erase_subset v S₀), hSdeg, ?_⟩
      have hcut := edgeCut_self_erase G hv
      have hcard_eq : S₀.card = S₁.card + 1 := (Finset.card_erase_add_one hv).symm
      have hSle : S.card ≤ S₁.card := Finset.card_le_card hSsub
      have hdiff : k - S.card = (S₁.card - S.card) + 1 := by omega
      rw [hcut, hdiff]
      nlinarith

private theorem sum_degree_le_edgeCut_sdiff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∑ v : V, G.degree v ≤
      edgeCut G (Finset.univ \ U) (Finset.univ \ U) + 2 * ∑ u ∈ U, G.degree u := by
  let V' := Finset.univ \ U
  have hdisj : Disjoint U V' := Finset.disjoint_sdiff
  have hunion : U ∪ V' = Finset.univ := by
    ext v
    simp [V']
  have hsplit : ∑ v : V, G.degree v = (∑ u ∈ U, G.degree u) + ∑ v ∈ V', G.degree v := by
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisj
  have hdegV' : ∀ v ∈ V',
      G.degree v = (U.filter (G.Adj v)).card + (V'.filter (G.Adj v)).card := by
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hfilt : G.neighborFinset v = (U ∪ V').filter (G.Adj v) := by
      rw [hunion]
      ext u
      simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.filter_union, Finset.card_union_of_disjoint]
    exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsumV' : ∑ v ∈ V', G.degree v = edgeCut G V' U + edgeCut G V' V' := by
    rw [Finset.sum_congr rfl hdegV', Finset.sum_add_distrib,
      edgeCut_eq_sum_card_filter, edgeCut_eq_sum_card_filter]
  have hcut_le : edgeCut G V' U ≤ ∑ u ∈ U, G.degree u := by
    rw [edgeCut_comm, edgeCut_eq_sum_card_filter]
    exact Finset.sum_le_sum fun u _ => card_filter_adj_le_degree G V' u
  rw [hsplit, hsumV']
  change (∑ u ∈ U, G.degree u) + (edgeCut G V' U + edgeCut G V' V') ≤
    edgeCut G V' V' + 2 * ∑ u ∈ U, G.degree u
  omega

/-- Generalized Lemma 3.1 parameterized by a degree scale `d₀` with
`10^6 ≤ d₀ ≤ δ(G)` and `Δ(G) ≤ 1000 d₀`. -/
private theorem first_star_forest_of_bounds [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hne : Nonempty V) {d₀ : ℕ} (hd₀ : 10 ^ 6 ≤ d₀)
    (hmin : ∀ v : V, d₀ ≤ G.degree v) (hmax : ∀ v : V, G.degree v ≤ 1000 * d₀) :
    ∃ F : ABStarForest G A B,
      Fintype.card V ≤ 100 * d₀ * F.roots.card ∧
      ∀ r ∈ F.roots, d₀ ≤ 10 ^ 6 * (F.leaves r).card := by
  classical
  let n := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  have hB_le_A : B.card ≤ 1000 * A.card := by
    have hsum_eq : ∑ b ∈ B, G.degree b = ∑ a ∈ A, G.degree a := by
      have h1 : edgeCut G B A = ∑ b ∈ B, G.degree b := by
        rw [edgeCut_eq_sum_card_filter]
        exact Finset.sum_congr rfl fun b hb => card_filter_adj_eq_degree_right G hbip hb
      have h2 : edgeCut G A B = ∑ a ∈ A, G.degree a := by
        rw [edgeCut_eq_sum_card_filter]
        exact Finset.sum_congr rfl fun a ha => card_filter_adj_eq_degree_left G hbip ha
      rw [← h1, edgeCut_comm, h2]
    have hlow : B.card * d₀ ≤ ∑ b ∈ B, G.degree b := by
      calc B.card * d₀ = ∑ _b ∈ B, d₀ := by simp
        _ ≤ ∑ b ∈ B, G.degree b := Finset.sum_le_sum fun b _ => hmin b
    have hhigh : ∑ a ∈ A, G.degree a ≤ A.card * (1000 * d₀) := by
      calc ∑ a ∈ A, G.degree a ≤ ∑ _a ∈ A, (1000 * d₀) :=
            Finset.sum_le_sum fun a _ => hmax a
        _ = A.card * (1000 * d₀) := by simp
    have hmul : B.card * d₀ ≤ (1000 * A.card) * d₀ := by
      calc B.card * d₀ ≤ ∑ b ∈ B, G.degree b := hlow
        _ = ∑ a ∈ A, G.degree a := hsum_eq
        _ ≤ A.card * (1000 * d₀) := hhigh
        _ = (1000 * A.card) * d₀ := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < d₀)
  have hn_le_A : n ≤ 1001 * A.card := by
    have hcard_ab : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
    omega
  let s := (d₀ + 10 ^ 6 - 1) / 10 ^ 6
  have hs_ge : d₀ ≤ 10 ^ 6 * s := by omega
  have hs_le : 10 ^ 6 * s ≤ 2 * d₀ := by omega
  have hs_pred : 2 * (s - 1) ≤ d₀ := by omega
  let P : ℕ → Prop := fun k =>
    ∃ F : ABStarForest G A B, F.roots.card = k ∧ ∀ r ∈ F.roots, (F.leaves r).card = s
  have hP0 : P 0 :=
    ⟨{ roots := ∅
       leaves := fun _ => ∅
       roots_subset := Finset.empty_subset A
       leaves_subset := fun _ h => (Finset.notMem_empty _ h).elim
       leaves_adj := fun _ h => (Finset.notMem_empty _ h).elim
       leaves_disjoint := by simp }, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  let k_max := Nat.findGreatest P A.card
  have hPk : P k_max := Nat.findGreatest_spec (Nat.zero_le A.card) hP0
  obtain ⟨F, hFcard, hFsize⟩ := hPk
  refine ⟨F, ?_, fun r hr => by rw [hFsize r hr]; exact hs_ge⟩
  by_contra hlt
  push Not at hlt
  let A'' := F.roots
  let A' := A \ A''
  let B'' := F.roots.biUnion F.leaves
  let B' := B \ B''
  have hA''_sub : A'' ⊆ A := F.roots_subset
  have hB''_sub : B'' ⊆ B := Finset.biUnion_subset.mpr F.leaves_subset
  have hA_split : A'.card + A''.card = A.card := Finset.card_sdiff_add_card_eq_card hA''_sub
  have hA'_ge : 3 * A.card ≤ 4 * A'.card := by
    have h1 : 10 ^ 8 * A''.card ≤ 100 * d₀ * A''.card :=
      Nat.mul_le_mul_right _ (by omega : 10 ^ 8 ≤ 100 * d₀)
    have hlt' : 100 * d₀ * A''.card < n := hlt
    omega
  have hB''_card : B''.card = F.roots.card * s := by
    rw [Finset.card_biUnion F.leaves_disjoint]
    calc ∑ r ∈ F.roots, (F.leaves r).card = ∑ _r ∈ F.roots, s :=
          Finset.sum_congr rfl fun r hr => hFsize r hr
      _ = F.roots.card * s := by simp
  have hmax_step : ∀ a ∈ A', (B'.filter (G.Adj a)).card < s := by
    intro a ha
    by_contra hge
    push Not at hge
    obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hge
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
    have haNotR : a ∉ F.roots := (Finset.mem_sdiff.mp ha).2
    let F' : ABStarForest G A B :=
      { roots := insert a F.roots
        leaves := fun r => if r = a then L else F.leaves r
        roots_subset := Finset.insert_subset haA F.roots_subset
        leaves_subset := fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · simp only [↓reduceIte]
            exact hLsub.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
          · have hne' : r ≠ a := fun h => haNotR (h ▸ hr')
            simp only [hne', ↓reduceIte]
            exact F.leaves_subset r hr'
        leaves_adj := fun r hr b hb => by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · simp only [↓reduceIte] at hb
            exact (Finset.mem_filter.mp (hLsub hb)).2
          · have hne' : r ≠ a := fun h => haNotR (h ▸ hr')
            simp only [hne', ↓reduceIte] at hb
            exact F.leaves_adj r hr' b hb
        leaves_disjoint := by
          intro r₁ hr₁ r₂ hr₂ hne₁₂
          simp only [Finset.mem_coe, Finset.mem_insert] at hr₁ hr₂
          have hdisj_L : ∀ r ∈ F.roots, Disjoint L (F.leaves r) := fun r hr => by
            rw [Finset.disjoint_left]
            intro b hbL hbr
            have hbB' : b ∈ B' := (Finset.mem_filter.mp (hLsub hbL)).1
            have hbB'' : b ∈ B'' := Finset.mem_biUnion.mpr ⟨r, hr, hbr⟩
            exact (Finset.mem_sdiff.mp hbB').2 hbB''
          rcases hr₁ with h1 | hr₁' <;> rcases hr₂ with h2 | hr₂'
          · exact (hne₁₂ (h1.trans h2.symm)).elim
          · have hne2 : r₂ ≠ a := fun h => haNotR (h ▸ hr₂')
            simp only [Function.onFun, h1, hne2, ↓reduceIte]
            exact hdisj_L r₂ hr₂'
          · have hne1 : r₁ ≠ a := fun h => haNotR (h ▸ hr₁')
            simp only [Function.onFun, hne1, h2, ↓reduceIte]
            exact (hdisj_L r₁ hr₁').symm
          · have hne1 : r₁ ≠ a := fun h => haNotR (h ▸ hr₁')
            have hne2 : r₂ ≠ a := fun h => haNotR (h ▸ hr₂')
            simp only [Function.onFun, hne1, hne2, ↓reduceIte]
            exact F.leaves_disjoint hr₁' hr₂' hne₁₂ }
    have hPnext : P (k_max + 1) := by
      refine ⟨F', ?_, ?_⟩
      · simp [F', Finset.card_insert_of_notMem haNotR, hFcard]
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · simp [F', hLcard]
        · have hne' : r ≠ a := fun h => haNotR (h ▸ hr')
          simp [F', hne', hFsize r hr']
    have hleA : k_max + 1 ≤ A.card := by
      have hcard' : F'.roots.card = k_max + 1 := by
        simp [F', Finset.card_insert_of_notMem haNotR, hFcard]
      rw [← hcard']
      exact Finset.card_le_card F'.roots_subset
    have hleMax : k_max + 1 ≤ k_max := Nat.le_findGreatest hleA hPnext
    omega
  have hdeg_B'' : ∀ a ∈ A', d₀ ≤ 2 * (B''.filter (G.Adj a)).card := by
    intro a ha
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
    have hB_union : B' ∪ B'' = B := Finset.sdiff_union_of_subset hB''_sub
    have hB_disj : Disjoint B' B'' := Finset.sdiff_disjoint
    have hdeg_split :
        G.degree a = (B'.filter (G.Adj a)).card + (B''.filter (G.Adj a)).card := by
      rw [← card_filter_adj_eq_degree_left G hbip haA, ← hB_union, Finset.filter_union,
        Finset.card_union_of_disjoint
          (hB_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hlt_s := hmax_step a ha
    have hmin_a := hmin a
    omega
  have hcut_low : 3 * n * d₀ ≤ 8008 * edgeCut G A' B'' := by
    have hsum_low : A'.card * d₀ ≤ 2 * edgeCut G A' B'' := by
      rw [edgeCut_eq_sum_card_filter, Finset.mul_sum]
      calc A'.card * d₀ = ∑ _a ∈ A', d₀ := by simp
        _ ≤ ∑ a ∈ A', 2 * (B''.filter (G.Adj a)).card :=
            Finset.sum_le_sum fun a ha => hdeg_B'' a ha
    calc 3 * n * d₀ ≤ 3 * (1001 * A.card) * d₀ := by nlinarith
      _ = 1001 * (3 * A.card) * d₀ := by ring
      _ ≤ 1001 * (4 * A'.card) * d₀ := by nlinarith
      _ = 4004 * (A'.card * d₀) := by ring
      _ ≤ 4004 * (2 * edgeCut G A' B'') := by nlinarith
      _ = 8008 * edgeCut G A' B'' := by ring
  have hB''_small : 5 * 10 ^ 7 * B''.card < n := by
    calc 5 * 10 ^ 7 * B''.card = 50 * F.roots.card * (10 ^ 6 * s) := by rw [hB''_card]; ring
      _ ≤ 50 * F.roots.card * (2 * d₀) := by nlinarith
      _ = 100 * d₀ * F.roots.card := by ring
      _ < n := hlt
  have hcut_high : edgeCut G A' B'' ≤ B''.card * (1000 * d₀) := by
    rw [edgeCut_comm, edgeCut_eq_sum_card_filter]
    calc ∑ b ∈ B'', (A'.filter (G.Adj b)).card ≤ ∑ b ∈ B'', G.degree b :=
          Finset.sum_le_sum fun b _ => card_filter_adj_le_degree G A' b
      _ ≤ ∑ _b ∈ B'', (1000 * d₀) := Finset.sum_le_sum fun b _ => hmax b
      _ = B''.card * (1000 * d₀) := by simp
  have hcontra_high : 8008 * (5 * 10 ^ 7) * edgeCut G A' B'' < 8008000 * (n * d₀) := by
    have h1 : 5 * 10 ^ 7 * edgeCut G A' B'' ≤ (5 * 10 ^ 7 * B''.card) * (1000 * d₀) := by
      nlinarith
    have h2 : (5 * 10 ^ 7 * B''.card) * (1000 * d₀) < n * (1000 * d₀) :=
      Nat.mul_lt_mul_of_pos_right hB''_small (by omega)
    nlinarith
  have hcontra_low : 150000000 * (n * d₀) ≤ 8008 * (5 * 10 ^ 7) * edgeCut G A' B'' := by
    nlinarith
  have hnd_pos : 0 < n * d₀ := Nat.mul_pos hn_pos (by omega)
  nlinarith

private theorem exists_star_forest_avoiding [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hreg : IsKAlmostRegular G 100) (hd : 10 ^ 7 ≤ G.minDegree)
    (hbig : 10 ^ 5 * G.minDegree ≤ Fintype.card V)
    {U : Finset V}
    (hU : 10 ^ 6 * U.card * G.minDegree ≤ 4 * Fintype.card V * G.minDegree) :
    let d := G.minDegree
    let rTarget := (Fintype.card V + 10 ^ 5 * d - 1) / (10 ^ 5 * d)
    ∃ F : ABStarForest G A B,
      Disjoint F.roots U ∧ F.roots.card = rTarget ∧
      ∀ r ∈ F.roots, d ≤ 10 ^ 7 * (F.leaves r).card := by
  classical
  let d := G.minDegree
  let n := Fintype.card V
  let rTarget := (n + 10 ^ 5 * d - 1) / (10 ^ 5 * d)
  let d₀ := d / 4
  have hne : Nonempty V := nonempty_of_minDegree_pos G (by omega)
  have hn_pos : 0 < n := Fintype.card_pos
  have hmaxG : ∀ v : V, G.degree v ≤ 100 * d :=
    degree_le_mul_minDegree G (by simpa using hreg)
  have hd₀_ge : 10 ^ 6 ≤ d₀ := by omega
  have hd₀_mul4 : 4 * d₀ ≤ d := by omega
  have hd_le_10d₀ : d ≤ 10 * d₀ := by omega
  have hmax_1000 : 100 * d ≤ 1000 * d₀ := by omega
  let V' := Finset.univ \ U
  obtain ⟨S, hSsub, hSdeg, hSedge⟩ := exists_minDegree_subset G V' d₀
  have hsum_univ : n * d ≤ ∑ v : V, G.degree v := by
    calc n * d = ∑ _v : V, d := by simp [n]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => G.minDegree_le_degree v
  have hsum_U : ∑ u ∈ U, G.degree u ≤ U.card * (100 * d) := by
    calc ∑ u ∈ U, G.degree u ≤ ∑ _u ∈ U, (100 * d) := Finset.sum_le_sum fun u _ => hmaxG u
      _ = U.card * (100 * d) := by simp
  have hcut_total : n * d ≤ edgeCut G S S + 2 * (U.card * (100 * d)) + 2 * n * d₀ := by
    have h1 := sum_degree_le_edgeCut_sdiff G U
    have hcard_diff : V'.card - S.card ≤ n := by
      have : V'.card ≤ Fintype.card V := Finset.card_le_univ V'
      omega
    have h2 : 2 * (V'.card - S.card) * d₀ ≤ 2 * n * d₀ := by nlinarith
    dsimp only [V'] at hSedge h2
    omega
  have hU_scaled : 10 ^ 4 * (2 * (U.card * (100 * d))) ≤ 8 * (n * d) := by
    have : 10 ^ 4 * (2 * (U.card * (100 * d))) = 2 * (10 ^ 6 * U.card * d) := by ring
    nlinarith
  have hd₀_scaled : 10 ^ 4 * (2 * n * d₀) ≤ 5000 * (n * d) := by nlinarith
  have hcut_S_low : 4992 * (n * d) ≤ 10 ^ 4 * edgeCut G S S := by nlinarith
  have hcut_S_high : edgeCut G S S ≤ S.card * (100 * d) := by
    rw [edgeCut_eq_sum_card_filter]
    calc ∑ v ∈ S, (S.filter (G.Adj v)).card ≤ ∑ v ∈ S, G.degree v :=
          Finset.sum_le_sum fun v _ => card_filter_adj_le_degree G S v
      _ ≤ ∑ _v ∈ S, (100 * d) := Finset.sum_le_sum fun v _ => hmaxG v
      _ = S.card * (100 * d) := by simp
  have hn_le_S : n ≤ 250 * S.card := by
    have h1 : 4992 * (n * d) ≤ 10 ^ 6 * (S.card * d) := by nlinarith
    have h2 : 4992 * n * d ≤ 10 ^ 6 * S.card * d := by linarith
    have h3 : 4992 * n ≤ 10 ^ 6 * S.card := Nat.le_of_mul_le_mul_right h2 (by omega)
    omega
  have hS_ne : Nonempty S := by
    have hpos : 0 < S.card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨v, hv⟩⟩
  let H : SimpleGraph S := G.induce (S : Set V)
  let A_S : Finset S := Finset.univ.filter (fun v : S => v.1 ∈ A)
  let B_S : Finset S := Finset.univ.filter (fun v : S => v.1 ∈ B)
  have hdisj_S : Disjoint A_S B_S := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp hvB).2
  have hcov_S : A_S ∪ B_S = Finset.univ := by
    ext v
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, A_S, B_S]
    have hv : v.1 ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ _
    exact Finset.mem_union.mp hv
  have hbip_S : H.IsBipartiteWith (A_S : Set S) (B_S : Set S) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj_S, fun u v hadj => ?_⟩
    simp only [H, SimpleGraph.induce_adj] at hadj
    rcases hbip.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · left
      exact ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩)⟩
    · right
      exact ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩)⟩
  have hmin_H : ∀ v : S, d₀ ≤ H.degree v := by
    intro v
    rw [card_induce_filter_eq]
    exact hSdeg v.1 v.2
  have hmax_H : ∀ v : S, H.degree v ≤ 1000 * d₀ := by
    intro v
    rw [card_induce_filter_eq]
    exact (card_filter_adj_le_degree G S v.1).trans ((hmaxG v.1).trans hmax_1000)
  obtain ⟨F_H, hFH_roots, hFH_leaves⟩ :=
    first_star_forest_of_bounds H hbip_S hdisj_S hcov_S hS_ne hd₀_ge hmin_H hmax_H
  have hcardS : Fintype.card S = S.card := Fintype.card_coe S
  rw [hcardS] at hFH_roots
  have hrTarget_le : rTarget ≤ F_H.roots.card := by
    have hD_pos : 0 < 10 ^ 5 * d := by omega
    have hr_upper : 10 ^ 5 * d * rTarget ≤ 2 * n := by
      have h1 : 10 ^ 5 * d * rTarget ≤ n + 10 ^ 5 * d - 1 :=
        Nat.mul_div_le (n + 10 ^ 5 * d - 1) (10 ^ 5 * d)
      omega
    have hmul : 10 ^ 5 * d * rTarget ≤ 10 ^ 5 * d * F_H.roots.card := by
      calc 10 ^ 5 * d * rTarget ≤ 2 * n := hr_upper
        _ ≤ 500 * S.card := by omega
        _ ≤ 500 * (100 * d₀ * F_H.roots.card) := by nlinarith
        _ = 12500 * (4 * d₀) * F_H.roots.card := by ring
        _ ≤ 12500 * d * F_H.roots.card := by nlinarith
        _ ≤ 10 ^ 5 * d * F_H.roots.card := by nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hD_pos
  obtain ⟨R_H, hRH_sub, hRH_card⟩ := Finset.exists_subset_card_eq hrTarget_le
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let F : ABStarForest G A B :=
    { roots := R_H.map emb
      leaves := fun v => if hv : v ∈ S then (F_H.leaves ⟨v, hv⟩).map emb else ∅
      roots_subset := fun v hv => by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hv
        exact (Finset.mem_filter.mp (F_H.roots_subset (hRH_sub hr))).2
      leaves_subset := fun v hv b hb => by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hv
        simp only [emb, Function.Embedding.coeFn_mk, r.2, ↓reduceDIte] at hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
        exact (Finset.mem_filter.mp (F_H.leaves_subset r (hRH_sub hr) hx)).2
      leaves_adj := fun v hv b hb => by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hv
        simp only [emb, Function.Embedding.coeFn_mk, r.2, ↓reduceDIte] at hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
        exact F_H.leaves_adj r (hRH_sub hr) x hx
      leaves_disjoint := by
        intro v₁ hv₁ v₂ hv₂ hne₁₂
        simp only [Finset.mem_coe] at hv₁ hv₂
        obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_map.mp hv₁
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_map.mp hv₂
        have hr_ne : r₁ ≠ r₂ := fun h => hne₁₂ (congrArg Subtype.val h)
        simp only [Function.onFun, emb, Function.Embedding.coeFn_mk, r₁.2, r₂.2, ↓reduceDIte]
        rw [Finset.disjoint_left]
        intro b hb₁ hb₂
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hb₁
        obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_map.mp hb₂
        have hx_eq : x₁ = x₂ := Subtype.ext heq.symm
        exact Finset.disjoint_left.mp
          (F_H.leaves_disjoint (hRH_sub hr₁) (hRH_sub hr₂) hr_ne) hx₁ (hx_eq ▸ hx₂) }
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvF hvU
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hvF
    exact (Finset.mem_sdiff.mp (hSsub r.2)).2 hvU
  · exact (Finset.card_map emb).trans hRH_card
  · intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hv
    simp only [F, emb, Function.Embedding.coeFn_mk, r.2, ↓reduceDIte, Finset.card_map]
    have hleaf := hFH_leaves r (hRH_sub hr)
    nlinarith

end Helpers

section MainResults

variable {V : Type*}

/-- **Lemma 3.1** (`main.tex:293-302`): Every `1000`-almost-regular bipartite graph `G = (A, B)`
on `n` vertices with minimum degree `d ≥ 10^6` contains an `AB`-star-forest with at least
`n / (100 d)` stars, each having at least `d / 10^6` leaves. -/
theorem lemma_first_star_forest [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hreg : IsKAlmostRegular G 1000) (hd : 10 ^ 6 ≤ G.minDegree) :
    ∃ F : ABStarForest G A B,
      (Fintype.card V : ℝ) / (100 * (G.minDegree : ℝ)) ≤ (F.roots.card : ℝ) ∧
      ∀ r ∈ F.roots, (G.minDegree : ℝ) / (10 ^ 6 : ℝ) ≤ ((F.leaves r).card : ℝ) := by
  have hne : Nonempty V := nonempty_of_minDegree_pos G (by omega)
  have hmax : ∀ v : V, G.degree v ≤ 1000 * G.minDegree :=
    degree_le_mul_minDegree G (by simpa using hreg)
  obtain ⟨F, hroots, hleaves⟩ :=
    first_star_forest_of_bounds G hbip hdisj hcov hne hd G.minDegree_le_degree hmax
  have hd_pos : (0 : ℝ) < (G.minDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨F, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 100 * (G.minDegree : ℝ))]
    have hcast : (Fintype.card V : ℝ) ≤ ((100 * G.minDegree * F.roots.card : ℕ) : ℝ) := by
      exact_mod_cast hroots
    push_cast at hcast
    linarith
  · intro r hr
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (10 ^ 6 : ℝ))]
    have hcast : (G.minDegree : ℝ) ≤ ((10 ^ 6 * (F.leaves r).card : ℕ) : ℝ) := by
      exact_mod_cast hleaves r hr
    push_cast at hcast
    linarith

/-- **Corollary 3.2** (`main.tex:304-310`): Every `100`-almost-regular bipartite graph `G = (A, B)`
on `n` vertices with minimum degree `d ≥ 10^7` contains at least `d / 10` pairwise root-disjoint
`AB`-star-forests, each having at least `n / (10^5 d)` stars of size at least `d / 10^7`. -/
theorem cor_star_forests [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hreg : IsKAlmostRegular G 100) (hd : 10 ^ 7 ≤ G.minDegree) :
    ∃ (m : ℕ) (Fs : Fin m → ABStarForest G A B),
      (G.minDegree : ℝ) / 10 ≤ (m : ℝ) ∧
      (∀ i j : Fin m, i ≠ j → RootDisjoint (Fs i) (Fs j)) ∧
      (∀ i : Fin m,
        (Fintype.card V : ℝ) / (10 ^ 5 * (G.minDegree : ℝ)) ≤ ((Fs i).roots.card : ℝ) ∧
        ∀ r ∈ (Fs i).roots, (G.minDegree : ℝ) / (10 ^ 7 : ℝ) ≤ (((Fs i).leaves r).card : ℝ)) := by
  classical
  let d := G.minDegree
  let n := Fintype.card V
  let m := (d + 9) / 10
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : (d : ℝ) / 10 ≤ (m : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10)]
    have h1 : d ≤ 10 * m := by omega
    have hcast : (d : ℝ) ≤ ((10 * m : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hcast
    linarith
  have hm_le_d : m ≤ d := by omega
  have h10m_le : 10 * m ≤ 2 * d := by omega
  by_cases hsmall : n < 10 ^ 5 * d
  · have hne : Nonempty V := nonempty_of_minDegree_pos G (by omega)
    obtain ⟨v₀⟩ := hne
    have hdeg_pos : 0 < G.degree v₀ := lt_of_lt_of_le (by omega) (G.minDegree_le_degree v₀)
    have hnb_pos : 0 < (G.neighborFinset v₀).card := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨v₁, hadj₀⟩ := Finset.card_pos.mp hnb_pos
    rw [SimpleGraph.mem_neighborFinset] at hadj₀
    have hB_ne : B.Nonempty := by
      rcases hbip.mem_of_adj hadj₀ with ⟨_, hv₁B⟩ | ⟨hv₀B, _⟩
      · exact ⟨v₁, hv₁B⟩
      · exact ⟨v₀, hv₀B⟩
    obtain ⟨b₀, hb₀⟩ := hB_ne
    have hd_le_A : d ≤ A.card := by
      calc d ≤ G.degree b₀ := G.minDegree_le_degree b₀
        _ = (A.filter (G.Adj b₀)).card := (card_filter_adj_eq_degree_right G hbip hb₀).symm
        _ ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq (hm_le_d.trans hd_le_A)
    let e : Fin m ≃ R := (R.equivFinOfCardEq hRcard).symm
    let sTarget := (d + 10 ^ 7 - 1) / 10 ^ 7
    have hs_le_d : sTarget ≤ d := by omega
    have hs_ge : d ≤ 10 ^ 7 * sTarget := by omega
    have hleaves_ex : ∀ i : Fin m,
        ∃ L ⊆ B.filter (G.Adj (e i).1), L.card = sTarget := by
      intro i
      have hiA : (e i).1 ∈ A := hRsub (e i).2
      have hcard : sTarget ≤ (B.filter (G.Adj (e i).1)).card := by
        rw [card_filter_adj_eq_degree_left G hbip hiA]
        exact hs_le_d.trans (G.minDegree_le_degree _)
      exact Finset.exists_subset_card_eq hcard
    choose L hLsub hLcard using hleaves_ex
    let Fs : Fin m → ABStarForest G A B := fun i =>
      { roots := {(e i).1}
        leaves := fun _ => L i
        roots_subset := Finset.singleton_subset_iff.mpr (hRsub (e i).2)
        leaves_subset := fun _ _ => (hLsub i).trans (Finset.filter_subset _ _)
        leaves_adj := fun r hr b hb => by
          rw [Finset.mem_singleton.mp hr]
          exact (Finset.mem_filter.mp (hLsub i hb)).2
        leaves_disjoint := by simp }
    refine ⟨m, Fs, hm_ge, ?_, ?_⟩
    · intro i j hij
      rw [rootDisjoint_def]
      simp only [Fs, Finset.disjoint_singleton]
      intro heq
      exact hij (e.injective (Subtype.ext heq))
    · intro i
      refine ⟨?_, ?_⟩
      · simp only [Fs, Finset.card_singleton, Nat.cast_one]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10 ^ 5 * (d : ℝ))]
        have hcast : (n : ℝ) ≤ ((10 ^ 5 * d : ℕ) : ℝ) := by exact_mod_cast hsmall.le
        push_cast at hcast
        linarith
      · intro r _
        simp only [Fs, hLcard i]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (10 ^ 7 : ℝ))]
        have hcast : (d : ℝ) ≤ ((10 ^ 7 * sTarget : ℕ) : ℝ) := by exact_mod_cast hs_ge
        push_cast at hcast
        linarith
  · push Not at hsmall
    let rTarget := (n + 10 ^ 5 * d - 1) / (10 ^ 5 * d)
    have hr_ge : n ≤ 10 ^ 5 * d * rTarget := by
      have hD_pos : 0 < 10 ^ 5 * d := by omega
      have hmod := Nat.div_add_mod (n + 10 ^ 5 * d - 1) (10 ^ 5 * d)
      have hlt := Nat.mod_lt (n + 10 ^ 5 * d - 1) hD_pos
      change 10 ^ 5 * d * rTarget + (n + 10 ^ 5 * d - 1) % (10 ^ 5 * d) =
        n + 10 ^ 5 * d - 1 at hmod
      omega
    have hr_upper : 10 ^ 5 * d * rTarget ≤ 2 * n := by
      have h1 : 10 ^ 5 * d * rTarget ≤ n + 10 ^ 5 * d - 1 :=
        Nat.mul_div_le (n + 10 ^ 5 * d - 1) (10 ^ 5 * d)
      omega
    have hstep : ∀ k ≤ m, ∃ Fs : Fin k → ABStarForest G A B,
        (∀ i j : Fin k, i ≠ j → RootDisjoint (Fs i) (Fs j)) ∧
        (∀ i : Fin k, (Fs i).roots.card = rTarget ∧
          ∀ r ∈ (Fs i).roots, d ≤ 10 ^ 7 * ((Fs i).leaves r).card) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      | succ k ih =>
        intro hk
        obtain ⟨Fs, hFs_disj, hFs_prop⟩ := ih (Nat.le_of_succ_le hk)
        let U := Finset.univ.biUnion fun i : Fin k => (Fs i).roots
        have hU_card : U.card ≤ m * rTarget := by
          calc U.card ≤ ∑ i : Fin k, (Fs i).roots.card := Finset.card_biUnion_le
            _ = ∑ _i : Fin k, rTarget := Finset.sum_congr rfl fun i _ => (hFs_prop i).1
            _ = k * rTarget := by simp
            _ ≤ m * rTarget := Nat.mul_le_mul_right rTarget (Nat.le_of_succ_le hk)
        have hU_bound : 10 ^ 6 * U.card * d ≤ 4 * n * d := by
          calc 10 ^ 6 * U.card * d ≤ 10 ^ 6 * (m * rTarget) * d := by nlinarith
            _ = (10 * m) * (10 ^ 5 * d * rTarget) := by ring
            _ ≤ (2 * d) * (2 * n) := Nat.mul_le_mul h10m_le hr_upper
            _ = 4 * n * d := by ring
        obtain ⟨Fnext, hFnext_disj, hFnext_card, hFnext_leaves⟩ :=
          exists_star_forest_avoiding G hbip hdisj hcov hreg hd hsmall hU_bound
        let Fs' : Fin (k + 1) → ABStarForest G A B := Fin.snoc Fs Fnext
        refine ⟨Fs', ?_, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
            rw [rootDisjoint_def]
            simp only [Fs', Fin.snoc_last, Fin.snoc_castSucc]
            exact hFnext_disj.mono_right
              (Finset.subset_biUnion_of_mem (fun x : Fin k => (Fs x).roots) (Finset.mem_univ j'))
          · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
            · rw [rootDisjoint_def]
              simp only [Fs', Fin.snoc_castSucc, Fin.snoc_last]
              exact (hFnext_disj.mono_right
                (Finset.subset_biUnion_of_mem
                  (fun x : Fin k => (Fs x).roots) (Finset.mem_univ i'))).symm
            · have hne' : i' ≠ j' := fun h => hij' (congrArg Fin.castSucc h)
              simpa only [Fs', Fin.snoc_castSucc] using hFs_disj i' j' hne'
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simpa only [Fs', Fin.snoc_last] using ⟨hFnext_card, hFnext_leaves⟩
          · simpa only [Fs', Fin.snoc_castSucc] using hFs_prop i'
    obtain ⟨Fs, hFs_disj, hFs_prop⟩ := hstep m le_rfl
    refine ⟨m, Fs, hm_ge, hFs_disj, fun i => ⟨?_, ?_⟩⟩
    · rw [(hFs_prop i).1]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10 ^ 5 * (d : ℝ))]
      have hcast : (n : ℝ) ≤ ((10 ^ 5 * d * rTarget : ℕ) : ℝ) := by exact_mod_cast hr_ge
      push_cast at hcast
      linarith
    · intro r hr
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (10 ^ 7 : ℝ))]
      have hcast : (d : ℝ) ≤ ((10 ^ 7 * ((Fs i).leaves r).card : ℕ) : ℝ) := by
        exact_mod_cast (hFs_prop i).2 r hr
      push_cast at hcast
      linarith

end MainResults

end Papers.arxiv_2306_09157
