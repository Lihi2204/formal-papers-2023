module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Keusch, "A solution to the 1-2-3
   conjecture", arXiv:2303.02611, https://arxiv.org/abs/2303.02611, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic
public import Papers.arxiv_2303_02611.MaxCutFlow

/-!
# Odd Designated Colorings and Near-Exact 3-Edge-Weightings

This module formalizes the odd designated coloring and near-exact $3$-edge-weighting construction
from Ralph Keusch, *A solution to the 1-2-3 conjecture* (`arXiv:2303.02611`,
`123ConjectureRevisedVersion.tex`):

1. **Odd designated colorings and near-exact $3$-edge-weightings**:
   `exists_odd_designated_coloring_and_edgeWeighting`, constructing for every finite simple graph
   `G` (not necessarily connected) and every even-valued function `h : V → ℕ` an edge weighting
   `ω : G.EdgeLabeling ℕ` with weights in `{1, 2, 3}` and an odd-valued proper vertex coloring
   `f : V → ℕ` satisfying `|s_ω(v) + h(v) - f(v)| = 1` for every vertex `v`.
2. **Concrete nontrivial witness**:
   `exists_odd_designated_coloring_witness_top_fin3` on `⊤ : SimpleGraph (Fin 3)` with `h ≡ 2`.

All results are proved under standard Lean axioms.

## Paper correspondence

-  (`123ConjectureRevisedVersion.tex:130-136`, proof `L150-195`):
  `exists_odd_designated_coloring_and_edgeWeighting`.
-/

public section

namespace Papers.arxiv_2303_02611

open Finset SimpleGraph
open scoped MaxCutFlowVertex MaxCutFlowHom

/-! ### 1. Greedy Odd Designated Coloring and Flow-Adjusted Weighting -/

section OddDesignatedColoring

/-- Moving all isolated vertices of `G` into the left part preserves being a maximum cut. -/
private theorem exists_isMaxCut_isolated_subset_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S T : Finset V, G.IsMaxCut S T ∧ ∀ v : V, G.degree v = 0 → v ∈ S := by
  obtain ⟨S₀, T₀, hmax⟩ := G.exists_isMaxCut
  let I : Finset V := Finset.univ.filter fun v ↦ G.degree v = 0
  let S : Finset V := S₀ ∪ I
  let T : Finset V := T₀ \ I
  have hbip : IsBipartition S T := by
    rw [isBipartition_iff]
    refine ⟨Finset.disjoint_left.mpr fun v hvS hvT ↦ ?_, ?_⟩
    · rw [Finset.mem_sdiff] at hvT
      rcases Finset.mem_union.mp hvS with hvS₀ | hvI
      · exact Finset.disjoint_left.mp hmax.1.1 hvS₀ hvT.1
      · exact hvT.2 hvI
    · ext v; simp only [S, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
      by_cases hvI : v ∈ I
      · exact Or.inl (Or.inr hvI)
      · rcases hmax.1.mem_or_mem v with hvS₀ | hvT₀
        · exact Or.inl (Or.inl hvS₀)
        · exact Or.inr ⟨hvT₀, hvI⟩
  have hcut_eq : G.cutEdgeCount S T = G.cutEdgeCount S₀ T₀ := by
    rw [G.cutEdgeCount_def, G.cutEdgeCount_def]; congr 1; ext ⟨u, v⟩
    simp only [SimpleGraph.mem_interedges_iff, S, T, Finset.mem_union, Finset.mem_sdiff, I,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hpos_of_adj : ∀ a b : V, G.Adj a b → G.degree a ≠ 0 := fun a b hab ↦ by
      have : 0 < G.degree a := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
      omega
    exact ⟨fun ⟨hu, ⟨hvT₀, _⟩, hadj⟩ ↦ ⟨hu.resolve_right (hpos_of_adj u v hadj), hvT₀, hadj⟩,
      fun ⟨huS₀, hvT₀, hadj⟩ ↦ ⟨Or.inl huS₀, ⟨hvT₀, hpos_of_adj v u hadj.symm⟩, hadj⟩⟩
  refine ⟨S, T, ?_, fun v hv ↦ Finset.mem_union_right _ (by simp [I, hv])⟩
  rw [isMaxCut_iff]
  exact ⟨hbip, fun A B hAB ↦ hcut_eq ▸ hmax.2 A B hAB⟩

/-- Admissible odd candidate colors in `[s - 2k - 1, s + 2k + 1]` congruent to `r (mod 4)`. -/
private def admCandidates (s k : ℕ) (r : ℤ) : Finset ℤ :=
  (Finset.range (2 * k + 2)).image (fun t : ℕ ↦ (s : ℤ) - 2 * (k : ℤ) - 1 + 2 * (t : ℤ))
    |>.filter fun c ↦ c % 4 = r

private lemma card_admCandidates (s k : ℕ) (hs : Even s) {r : ℤ} (hr : r = 1 ∨ r = 3) :
    (admCandidates s k r).card = k + 1 := by
  let a : ℤ := (s : ℤ) - 2 * (k : ℤ) - 1
  obtain ⟨m, hm⟩ := hs
  let shift : ℤ := if a % 4 = r then 0 else 2
  have hcard_eq : (admCandidates s k r).card =
      ((Finset.range (k + 1)).image fun j : ℕ ↦ a + 4 * (j : ℤ) + shift).card := by
    congr 1; ext c
    simp only [admCandidates, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hmod⟩
      refine ⟨t / 2, by omega, ?_⟩
      dsimp [a, shift] at hmod ⊢; rcases hr with rfl | rfl <;> split_ifs <;> omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨2 * j + (if a % 4 = r then 0 else 1), by split_ifs <;> omega, ?_⟩, ?_⟩ <;>
        (dsimp [a, shift]; rcases hr with rfl | rfl <;> split_ifs <;> omega)
  rw [hcard_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]

private lemma mem_admCandidates_bounds {s k : ℕ} {r c : ℤ} (hc : c ∈ admCandidates s k r) :
    c % 4 = r ∧ |(c - (s : ℤ))| ≤ 2 * (k : ℤ) + 1 := by
  simp only [admCandidates, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hc
  rcases hc with ⟨⟨t, ht, rfl⟩, hmod⟩
  exact ⟨hmod, by rw [abs_le]; omega⟩

private lemma mem_admCandidates_pos {s k d : ℕ} (hs : s ≥ 2 * d) (hk : 2 * k ≤ d)
    {r c : ℤ} (hr : r = 1 ∨ r = 3) (hd0 : d = 0 → r = 1) (hc : c ∈ admCandidates s k r) :
    1 ≤ c := by
  simp only [admCandidates, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hc
  rcases hc with ⟨⟨t, ht, rfl⟩, hmod⟩
  by_cases hd : d = 0
  · have hr1 := hd0 hd; subst hr1; have hk0 : k = 0 := by omega
    subst hk0; omega
  · omega

/-- Greedy construction of proper positive odd designated colors `f : Fin n → ℕ` on a graph over
`Fin n` with a maximum cut `(S, T)` placing all isolated vertices in `S`. -/
private theorem exists_greedy_odd_coloring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S T : Finset (Fin n)} (hmax : G.IsMaxCut S T) (hiso : ∀ v : Fin n, G.degree v = 0 → v ∈ S)
    (h : Fin n → ℕ) (hh : ∀ v, Even (h v)) :
    ∃ f : Fin n → ℕ,
      (∀ v, Odd (f v)) ∧
      (∀ u v, G.Adj u v → f u ≠ f v) ∧
      (∀ v, |(f v : ℤ) - ((h v : ℤ) + 2 * (G.degree v : ℤ))| ≤
        2 * ((Finset.univ.filter fun u : Fin n ↦
          u < v ∧ G.Adj v u ∧ ((v ∈ S ∧ u ∈ S) ∨ (v ∈ T ∧ u ∈ T))).card : ℤ) + 1) := by
  let samePrev : Fin n → Finset (Fin n) := fun v ↦
    Finset.univ.filter fun u : Fin n ↦
      u < v ∧ G.Adj v u ∧ ((v ∈ S ∧ u ∈ S) ∨ (v ∈ T ∧ u ∈ T))
  let res : Fin n → ℤ := fun v ↦ if v ∈ S then 1 else 3
  have hprefix : ∀ m : ℕ, m ≤ n →
      ∃ f : ∀ i : Fin n, i.1 < m → ℕ,
        (∀ i (hi : i.1 < m), (f i hi : ℤ) ∈
          admCandidates (h i + 2 * G.degree i) (samePrev i).card (res i)) ∧
        (∀ i (hi : i.1 < m) j (hj : j.1 < m), G.Adj i j → f i hi ≠ f j hj) := by
    intro m; induction m with
    | zero =>
      intro _
      exact ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
        fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
        fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hmn
      obtain ⟨f, hf_adm, hf_adj⟩ := ih (Nat.le_of_succ_le hmn)
      let v : Fin n := ⟨m, hmn⟩
      let s : ℕ := h v + 2 * G.degree v
      let k : ℕ := (samePrev v).card
      have hres_13 : res v = 1 ∨ res v = 3 := by dsimp [res]; split_ifs <;> simp
      have hcard_cand : (admCandidates s k (res v)).card = k + 1 :=
        card_admCandidates s k ((hh v).add (even_two_mul (G.degree v))) hres_13
      let forb : Finset ℤ :=
        (samePrev v).attach.image fun u ↦ (f u.1 (Finset.mem_filter.mp u.2).2.1 : ℤ)
      have hforb_card : forb.card ≤ k := (Finset.card_image_le).trans (by simp [k])
      obtain ⟨c, hc_mem, hc_not_forb⟩ : ∃ c ∈ admCandidates s k (res v), c ∉ forb := by
        by_contra hnone; push Not at hnone
        have := Finset.card_le_card (show admCandidates s k (res v) ⊆ forb from hnone); omega
      have hk_deg : 2 * k ≤ G.degree v := by
        have htot := hmax.1.degreeIn_add_degreeIn (G := G) v
        by_cases hvS : v ∈ S
        · have hsub : samePrev v ⊆ G.neighborFinsetIn S v := fun u hu ↦ by
            rw [Finset.mem_filter] at hu; rw [mem_neighborFinsetIn]
            rcases hu.2.2.2 with ⟨_, huS⟩ | ⟨hvT, _⟩
            · exact ⟨huS, hu.2.2.1⟩
            · exact absurd hvT (Finset.disjoint_left.mp hmax.1.1 hvS)
          have h1 : k ≤ G.degreeIn S v := G.degreeIn_def S v ▸ Finset.card_le_card hsub
          have h2 := hmax.degreeIn_le_degreeIn_other hvS; omega
        · have hvT : v ∈ T := (hmax.1.mem_or_mem v).resolve_left hvS
          have hsub : samePrev v ⊆ G.neighborFinsetIn T v := fun u hu ↦ by
            rw [Finset.mem_filter] at hu; rw [mem_neighborFinsetIn]
            rcases hu.2.2.2 with ⟨hvS', _⟩ | ⟨_, huT⟩
            · exact absurd hvS' hvS
            · exact ⟨huT, hu.2.2.1⟩
          have h1 : k ≤ G.degreeIn T v := G.degreeIn_def T v ▸ Finset.card_le_card hsub
          have h2 := hmax.degreeIn_le_degreeIn_other_right hvT; omega
      have hc_pos : 1 ≤ c := mem_admCandidates_pos (d := G.degree v) (by omega) hk_deg hres_13
        (fun hd0 ↦ by simp [res, hiso v hd0]) hc_mem
      let cNat : ℕ := c.toNat
      have hcNat_cast : (cNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
      have hne_prev : ∀ u (hu : u.1 < m), G.Adj u v → f u hu ≠ cNat := fun u hu hadj heq ↦ by
        have hcast : (f u hu : ℤ) = c := by rw [← hcNat_cast, ← heq]
        have hu_mod := (mem_admCandidates_bounds (hf_adm u hu)).1
        have hc_mod := (mem_admCandidates_bounds hc_mem).1
        by_cases hsame : (v ∈ S ∧ u ∈ S) ∨ (v ∈ T ∧ u ∈ T)
        · have hu_mem : u ∈ samePrev v := by
            simp only [samePrev, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hu, hadj.symm, hsame⟩
          exact hc_not_forb
            (hcast ▸ Finset.mem_image.mpr ⟨⟨u, hu_mem⟩, Finset.mem_attach _ _, rfl⟩)
        · have hmod_ne : res u ≠ res v := by
            dsimp [res]
            rcases hmax.1.mem_or_mem v with hvS | hvT <;>
              rcases hmax.1.mem_or_mem u with huS | huT
            · exact absurd (Or.inl ⟨hvS, huS⟩) hsame
            · simp [hvS, Finset.disjoint_right.mp hmax.1.1 huT]
            · simp [huS, Finset.disjoint_right.mp hmax.1.1 hvT]
            · exact absurd (Or.inr ⟨hvT, huT⟩) hsame
          exact hmod_ne ((hcast ▸ hu_mod).symm.trans hc_mod)
      let f' : ∀ i : Fin n, i.1 < m + 1 → ℕ := fun i _ ↦
        if hlt : i.1 < m then f i hlt else cNat
      refine ⟨f', fun i hi ↦ ?_, fun i hi j hj hadj ↦ ?_⟩
      · dsimp [f']; split_ifs with hlt
        · exact hf_adm i hlt
        · have hiv : i = v := Fin.ext (by dsimp [v]; omega)
          subst hiv; rwa [hcNat_cast]
      · dsimp [f']
        by_cases hilt : i.1 < m <;> by_cases hjlt : j.1 < m
        · simp only [hilt, hjlt, ↓reduceDIte]
          exact hf_adj i hilt j hjlt hadj
        · simp only [hilt, hjlt, ↓reduceDIte]
          have hjv : j = v := Fin.ext (by dsimp [v]; omega)
          subst hjv; exact hne_prev i hilt hadj
        · simp only [hilt, hjlt, ↓reduceDIte]
          have hiv : i = v := Fin.ext (by dsimp [v]; omega)
          subst hiv; exact (hne_prev j hjlt hadj.symm).symm
        · have hij : i = j := Fin.ext (by omega)
          subst hij; exact absurd hadj G.irrefl
  obtain ⟨f, hf_adm, hf_adj⟩ := hprefix n le_rfl
  refine ⟨fun i ↦ f i i.2, fun i ↦ ?_, fun u v hadj ↦ hf_adj u u.2 v v.2 hadj, fun i ↦ ?_⟩
  · have hmod := (mem_admCandidates_bounds (hf_adm i i.2)).1
    have hres_13 : res i = 1 ∨ res i = 3 := by dsimp [res]; split_ifs <;> simp
    rw [Nat.odd_iff]
    change (f i i.2) % 2 = 1
    rcases hres_13 with hr | hr <;> (rw [hr] at hmod; omega)
  · have hb := (mem_admCandidates_bounds (hf_adm i i.2)).2
    push_cast at hb; exact hb

/-- Step 3 accounting for `exists_odd_designated_coloring_fin`: expresses the sum of preliminary
weight deviations `δ₀ v w` at `v` in terms of `2 * g v` and `orientInDegree / orientOutDegree`. -/
private lemma preliminary_weight_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S T : Finset (Fin n)} (hST : IsBipartition S T)
    (g : Fin n → ℤ) (N : Fin n → Finset (Fin n))
    (hN_card : ∀ v, (N v).card = (g v).natAbs)
    (hN_lt : ∀ v u, u ∈ N v → u < v)
    (hN_adj : ∀ v u, u ∈ N v → G.Adj v u)
    (hN_same : ∀ v u, u ∈ N v → (v ∈ S ∧ u ∈ S) ∨ (v ∈ T ∧ u ∈ T))
    {F : Finset (Sym2 (Fin n))} {σ : Finset (Fin n × Fin n)}
    (hσ_orient : IsEdgeSubsetOrientation G F σ)
    (hmem_σ : ∀ a b : Fin n, (a, b) ∈ σ ↔
      (b ∈ N a ∧ ((a ∈ S ∧ 0 < g a) ∨ (a ∈ T ∧ g a < 0))) ∨
      (a ∈ N b ∧ ((b ∈ S ∧ g b < 0) ∨ (b ∈ T ∧ 0 < g b))))
    (v : Fin n) :
    (∑ w ∈ G.neighborFinset v,
        (if w ∈ N v then (if 0 < g v then (1 : ℤ) else -1)
         else if v ∈ N w then (if 0 < g w then 1 else -1) else 0)) =
      2 * g v + if v ∈ S then (orientInDegree σ v : ℤ) - (orientOutDegree σ v : ℤ)
                else (orientOutDegree σ v : ℤ) - (orientInDegree σ v : ℤ) := by
  have hdisj : ∀ x, x ∈ S → x ∉ T := fun _ hs ↦ Finset.disjoint_left.mp hST.1 hs
  have hne0 : ∀ a b, b ∈ N a → g a ≠ 0 := fun a b hab h0 ↦
    Finset.notMem_empty b (Finset.card_eq_zero.mp (by rw [hN_card a, h0]; rfl) ▸ hab)
  have hasym : ∀ a b, b ∈ N a → a ∉ N b := fun a b h1 h2 ↦
    lt_asymm (hN_lt a b h1) (hN_lt b a h2)
  have hout_eq : (orientOutDegree σ v : ℤ) =
      ∑ w ∈ G.neighborFinset v, if (v, w) ∈ σ then (1 : ℤ) else 0 := by
    rw [orientOutDegree_def, Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.2)
      (fun ⟨a, b⟩ hp ↦ by
        rw [Finset.mem_filter] at hp ⊢; rcases hp with ⟨hm, rfl⟩
        exact ⟨(G.mem_neighborFinset a b).mpr (hσ_orient.adj_of_mem hm), hm⟩)
      (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
        rw [Finset.mem_filter] at h₁ h₂
        exact Prod.ext (h₁.2.trans h₂.2.symm) heq)
      (fun w hw ↦ by
        rw [Finset.mem_filter] at hw; exact ⟨(v, w), Finset.mem_filter.mpr ⟨hw.2, rfl⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hin_eq : (orientInDegree σ v : ℤ) =
      ∑ w ∈ G.neighborFinset v, if (w, v) ∈ σ then (1 : ℤ) else 0 := by
    rw [orientInDegree_def, Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun ⟨a, b⟩ hp ↦ by
        rw [Finset.mem_filter] at hp ⊢; rcases hp with ⟨hm, rfl⟩
        exact ⟨(G.mem_neighborFinset b a).mpr (hσ_orient.adj_of_mem hm).symm, hm⟩)
      (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
        rw [Finset.mem_filter] at h₁ h₂
        exact Prod.ext heq (h₁.2.trans h₂.2.symm))
      (fun w hw ↦ by
        rw [Finset.mem_filter] at hw; exact ⟨(w, v), Finset.mem_filter.mpr ⟨hw.2, rfl⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hg_eq : g v =
      ∑ w ∈ G.neighborFinset v, if w ∈ N v then (if 0 < g v then (1 : ℤ) else -1) else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : (G.neighborFinset v).filter (fun w ↦ w ∈ N v) = N v := by
      ext w; simp only [Finset.mem_filter, G.mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hN_adj v w h, h⟩⟩
    rw [hfilt, Finset.sum_const, hN_card v]
    by_cases hpos : 0 < g v
    · simp only [hpos, ↓reduceIte, nsmul_one]; omega
    · simp only [hpos, ↓reduceIte, nsmul_eq_mul, mul_neg_one]; omega
  rw [hout_eq, hin_eq]
  conv_rhs => rw [hg_eq]
  by_cases hvS : v ∈ S
  · have hvNT : v ∉ T := hdisj v hvS
    simp only [hvS, ↓reduceIte]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [hmem_σ w v, hmem_σ v w]
    by_cases hvw : w ∈ N v
    · have hwv := hasym v w hvw; have hgv := hne0 v w hvw
      simp only [hvw, hwv, hvS, hvNT, true_and, false_and, or_false, false_or, ↓reduceIte]
      by_cases hpos : 0 < g v <;> simp [hpos] <;> omega
    · by_cases hwv : v ∈ N w
      · have hgw := hne0 w v hwv
        have hwS : w ∈ S := (hN_same w v hwv).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 hvNT)
        have hwNT : w ∉ T := hdisj w hwS
        simp only [hvw, hwv, hwS, hwNT, true_and, false_and, or_false, false_or, ↓reduceIte]
        by_cases hpos : 0 < g w <;> simp [hpos] <;> omega
      · simp [hvw, hwv]
  · have hvT : v ∈ T := (hST.mem_or_mem v).resolve_left hvS
    simp only [hvS, ↓reduceIte]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [hmem_σ v w, hmem_σ w v]
    by_cases hvw : w ∈ N v
    · have hwv := hasym v w hvw; have hgv := hne0 v w hvw
      simp only [hvw, hwv, hvS, hvT, true_and, false_and, or_false, false_or, ↓reduceIte]
      by_cases hpos : 0 < g v <;> simp [hpos] <;> omega
    · by_cases hwv : v ∈ N w
      · have hgw := hne0 w v hwv
        have hwT : w ∈ T := (hN_same w v hwv).elim (fun h ↦ absurd h.2 hvS) (fun h ↦ h.1)
        have hwNS : w ∉ S := fun h ↦ hdisj w h hwT
        simp only [hvw, hwv, hwNS, hwT, true_and, false_and, or_false, false_or, ↓reduceIte]
        by_cases hpos : 0 < g w <;> simp [hpos] <;> omega
      · simp [hvw, hwv]

/-- Step 4 accounting for `exists_odd_designated_coloring_fin`: flow conservation at `base v`
identifies the sum of cut-edge flow adjustments incident to `v`. -/
private lemma flow_adjustment_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S T : Finset (Fin n)} (hST : IsBipartition S T) (σ : Finset (Fin n × Fin n))
    (φ : TauCeti.Flow (maxCutFlowCap G S T σ) .source .sink)
    (hφsrc : ∀ (u : Fin n) (e : MaxCutFlowHom G S T σ .source (.base u)), φ.toFun e = 1)
    (hφsink : ∀ (v : Fin n) (e : MaxCutFlowHom G S T σ (.base v) .sink), φ.toFun e = 1)
    (v : Fin n) :
    let flowArc : ∀ u w : Fin n, G.Adj u w → ((u ∈ S ∧ w ∈ T) ∨ (u ∈ T ∧ w ∈ S)) → ℤ :=
      fun u w hadj hcross ↦ φ.toFun (x := .base u) (y := .base w) ⟨PUnit.unit, hadj, hcross⟩
    let δ₁ : Fin n → Fin n → ℤ := fun u w ↦
      if h1 : G.Adj u w ∧ u ∈ S ∧ w ∈ T then
        flowArc u w h1.1 (Or.inl h1.2) - flowArc w u h1.1.symm (Or.inr ⟨h1.2.2, h1.2.1⟩)
      else if h2 : G.Adj u w ∧ u ∈ T ∧ w ∈ S then
        flowArc w u h2.1.symm (Or.inl ⟨h2.2.2, h2.2.1⟩) - flowArc u w h2.1 (Or.inr h2.2)
      else 0
    (∑ w ∈ G.neighborFinset v, δ₁ v w) =
      if v ∈ S then (orientOutDegree σ v : ℤ) - (orientInDegree σ v : ℤ)
      else (orientInDegree σ v : ℤ) - (orientOutDegree σ v : ℤ) := by
  intro flowArc δ₁
  have hdisj : ∀ x, x ∈ S → x ∉ T := fun _ hs ↦ Finset.disjoint_left.mp hST.1 hs
  have hcons := φ.conserve (.base v) (MaxCutFlowVertex.base_ne_source v)
    (MaxCutFlowVertex.base_ne_sink v)
  rw [TauCeti.excessAt_def, MaxCutFlowVertex.sum_eq, MaxCutFlowVertex.sum_eq] at hcons
  simp only [Fintype.sum_empty, add_zero] at hcons
  have hsrc_in : ∑ e : MaxCutFlowHom G S T σ .source (.base v), φ.toFun e =
      (orientOutDegree σ v : ℤ) := by
    simp_rw [hφsrc v, Finset.sum_const, Finset.card_univ, MaxCutFlowHom.card_source_base, nsmul_one]
  have hsink_out : ∑ e : MaxCutFlowHom G S T σ (.base v) .sink, φ.toFun e =
      (orientInDegree σ v : ℤ) := by
    simp_rw [hφsink v, Finset.sum_const, Finset.card_univ, MaxCutFlowHom.card_base_sink, nsmul_one]
  rw [hsrc_in, hsink_out] at hcons
  have hbase_diff :
      (∑ w : Fin n, ∑ e : MaxCutFlowHom G S T σ (.base v) (.base w), φ.toFun e) -
      (∑ w : Fin n, ∑ e : MaxCutFlowHom G S T σ (.base w) (.base v), φ.toFun e) =
      (orientOutDegree σ v : ℤ) - (orientInDegree σ v : ℤ) := by omega
  have hsum_eq : ∀ u w : Fin n,
      (∑ e : MaxCutFlowHom G S T σ (.base u) (.base w), φ.toFun e) =
      if h : G.Adj u w ∧ ((u ∈ S ∧ w ∈ T) ∨ (u ∈ T ∧ w ∈ S)) then
        flowArc u w h.1 h.2 else 0 := fun u w ↦ by
    by_cases h : G.Adj u w ∧ ((u ∈ S ∧ w ∈ T) ∨ (u ∈ T ∧ w ∈ S))
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      have : Unique (MaxCutFlowHom G S T σ (.base u) (.base w)) :=
        ⟨⟨⟨PUnit.unit, h⟩⟩, fun ⟨PUnit.unit, _⟩ ↦ rfl⟩
      rw [Fintype.sum_unique]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have : IsEmpty (MaxCutFlowHom G S T σ (.base u) (.base w)) := ⟨fun ⟨_, he⟩ ↦ h he⟩
      simp
  rw [← Finset.sum_sub_distrib] at hbase_diff
  simp_rw [hsum_eq] at hbase_diff
  let term : Fin n → ℤ := fun w ↦
    (if h : G.Adj v w ∧ ((v ∈ S ∧ w ∈ T) ∨ (v ∈ T ∧ w ∈ S)) then flowArc v w h.1 h.2 else 0) -
    (if h : G.Adj w v ∧ ((w ∈ S ∧ v ∈ T) ∨ (w ∈ T ∧ v ∈ S)) then flowArc w v h.1 h.2 else 0)
  have hrestr : (∑ w : Fin n, term w) = ∑ w ∈ G.neighborFinset v, term w := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
    rw [G.mem_neighborFinset] at hw
    have hw' : ¬ G.Adj w v := fun h ↦ hw h.symm
    dsimp [term]; simp [hw, hw']
  change (∑ w : Fin n, term w) = _ at hbase_diff
  rw [hrestr] at hbase_diff
  by_cases hvS : v ∈ S
  · have hvNT : v ∉ T := hdisj v hvS
    simp only [hvS, ↓reduceIte]
    rw [← hbase_diff]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    by_cases hwT : w ∈ T
    · have h1 : G.Adj v w ∧ v ∈ S ∧ w ∈ T := ⟨hadj, hvS, hwT⟩
      have h1' : G.Adj v w ∧ ((v ∈ S ∧ w ∈ T) ∨ (v ∈ T ∧ w ∈ S)) := ⟨hadj, Or.inl ⟨hvS, hwT⟩⟩
      have h2' : G.Adj w v ∧ ((w ∈ S ∧ v ∈ T) ∨ (w ∈ T ∧ v ∈ S)) :=
        ⟨hadj.symm, Or.inr ⟨hwT, hvS⟩⟩
      dsimp only [δ₁, term]
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1'),
        dite_eq_left_of_eq_true (eq_true h2')]
    · dsimp only [δ₁, term]
      rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hwT h.2.2),
        dite_eq_right_of_eq_false (eq_false fun h ↦ hvNT h.2.1),
        dite_eq_right_of_eq_false
          (eq_false fun h ↦ h.2.elim (fun h' ↦ hwT h'.2) (fun h' ↦ hvNT h'.1)),
        dite_eq_right_of_eq_false
          (eq_false fun h ↦ h.2.elim (fun h' ↦ hvNT h'.2) (fun h' ↦ hwT h'.1)),
        sub_self]
  · have hvT : v ∈ T := (hST.mem_or_mem v).resolve_left hvS
    simp only [hvS, ↓reduceIte]
    have hneg : (∑ w ∈ G.neighborFinset v, δ₁ v w) = -(∑ w ∈ G.neighborFinset v, term w) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      by_cases hwS : w ∈ S
      · have hn1 : ¬ (G.Adj v w ∧ v ∈ S ∧ w ∈ T) := fun h ↦ hvS h.2.1
        have h2 : G.Adj v w ∧ v ∈ T ∧ w ∈ S := ⟨hadj, hvT, hwS⟩
        have h1' : G.Adj v w ∧ ((v ∈ S ∧ w ∈ T) ∨ (v ∈ T ∧ w ∈ S)) := ⟨hadj, Or.inr ⟨hvT, hwS⟩⟩
        have h2' : G.Adj w v ∧ ((w ∈ S ∧ v ∈ T) ∨ (w ∈ T ∧ v ∈ S)) :=
          ⟨hadj.symm, Or.inl ⟨hwS, hvT⟩⟩
        dsimp only [δ₁, term]
        rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_left_of_eq_true (eq_true h2),
          dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h2'), neg_sub]
      · dsimp only [δ₁, term]
        rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hvS h.2.1),
          dite_eq_right_of_eq_false (eq_false fun h ↦ hwS h.2.2),
          dite_eq_right_of_eq_false
            (eq_false fun h ↦ h.2.elim (fun h' ↦ hvS h'.1) (fun h' ↦ hwS h'.2)),
          dite_eq_right_of_eq_false
            (eq_false fun h ↦ h.2.elim (fun h' ↦ hwS h'.1) (fun h' ↦ hvS h'.2)),
          sub_self, neg_zero]
    rw [hneg, hbase_diff]; omega

/-- **Odd Designated Coloring and Near-Exact $3$-Edge-Weighting** (`Fin n` version). -/
private theorem exists_odd_designated_coloring_fin {n : ℕ} (G : SimpleGraph (Fin n))
    (h : Fin n → ℕ) (hh : ∀ v, Even (h v)) :
    ∃ (ω : G.EdgeLabeling ℕ) (f : Fin n → ℕ),
      (∀ e : G.edgeSet, 1 ≤ ω e ∧ ω e ≤ 3) ∧
      (∀ v : Fin n, Odd (f v)) ∧
      (∀ ⦃u v : Fin n⦄, G.Adj u v → f u ≠ f v) ∧
      (∀ v : Fin n, |(((G.inducedWeight ω v : ℕ) : ℤ) + (h v : ℤ) - (f v : ℤ))| = 1) := by
  classical
  obtain ⟨S, T, hmax, hiso⟩ := exists_isMaxCut_isolated_subset_left G
  obtain ⟨f, hf_odd, hf_adj, hf_win⟩ := exists_greedy_odd_coloring G hmax hiso h hh
  let samePrev : Fin n → Finset (Fin n) := fun v ↦
    Finset.univ.filter fun u : Fin n ↦
      u < v ∧ G.Adj v u ∧ ((v ∈ S ∧ u ∈ S) ∨ (v ∈ T ∧ u ∈ T))
  let s : Fin n → ℤ := fun v ↦ (h v : ℤ) + 2 * (G.degree v : ℤ)
  let g : Fin n → ℤ := fun v ↦
    if s v < (f v : ℤ) then ((f v : ℤ) - s v - 1) / 2 else ((f v : ℤ) - s v + 1) / 2
  have hg_props : ∀ v : Fin n,
      |2 * g v + s v - (f v : ℤ)| = 1 ∧ (g v).natAbs ≤ (samePrev v).card := fun v ↦ by
    have hwin : |(f v : ℤ) - s v| ≤ 2 * ((samePrev v).card : ℤ) + 1 := hf_win v
    have hodd : (f v : ℤ) % 2 = 1 := by have := Nat.odd_iff.mp (hf_odd v); omega
    obtain ⟨m, hm⟩ := hh v
    have hs_even : s v % 2 = 0 := by dsimp [s]; omega
    rw [abs_le] at hwin
    dsimp only [g]
    split_ifs with hlt
    · exact ⟨by rw [abs_eq (by omega)]; right; omega, by omega⟩
    · exact ⟨by rw [abs_eq (by omega)]; left; omega, by omega⟩
  choose N hN_sub hN_card using fun v : Fin n ↦ Finset.exists_subset_card_eq (hg_props v).2
  have hN_lt : ∀ v u, u ∈ N v → u < v := fun v u hu ↦ (Finset.mem_filter.mp (hN_sub v hu)).2.1
  have hN_adj : ∀ v u, u ∈ N v → G.Adj v u :=
    fun v u hu ↦ (Finset.mem_filter.mp (hN_sub v hu)).2.2.1
  have hN_same : ∀ v u, u ∈ N v → (v ∈ S ∧ u ∈ S) ∨ (v ∈ T ∧ u ∈ T) :=
    fun v u hu ↦ (Finset.mem_filter.mp (hN_sub v hu)).2.2.2
  have hN_asym : ∀ v u, u ∈ N v → v ∉ N u := fun v u h1 h2 ↦ lt_asymm (hN_lt v u h1) (hN_lt u v h2)
  have hg_ne0 : ∀ v u, u ∈ N v → g v ≠ 0 := fun v u hu h0 ↦
    Finset.notMem_empty u (Finset.card_eq_zero.mp (by rw [hN_card v, h0]; rfl) ▸ hu)
  let F : Finset (Sym2 (Fin n)) :=
    (Finset.univ : Finset (Fin n)).biUnion fun v ↦ (N v).image fun u ↦ s(v, u)
  let orientPair : Fin n → Fin n → Fin n × Fin n := fun v u ↦
    if (v ∈ S ∧ 0 < g v) ∨ (v ∈ T ∧ g v < 0) then (v, u) else (u, v)
  let σ : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n)).biUnion fun v ↦ (N v).image fun u ↦ orientPair v u
  have hmem_F : ∀ a b : Fin n, s(a, b) ∈ F ↔ b ∈ N a ∨ a ∈ N b := fun a b ↦ by
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Sym2.eq_iff]
    exact ⟨fun ⟨v, u, hu, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Or.inl hu)
        (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Or.inr hu),
      fun h ↦ h.elim (fun hab ↦ ⟨a, b, hab, Or.inl ⟨rfl, rfl⟩⟩)
        (fun hba ↦ ⟨b, a, hba, Or.inr ⟨rfl, rfl⟩⟩)⟩
  have hdisj : ∀ x, x ∈ S → x ∉ T := fun _ hs ↦ Finset.disjoint_left.mp hmax.1.1 hs
  have hmem_σ : ∀ a b : Fin n, (a, b) ∈ σ ↔
      (b ∈ N a ∧ ((a ∈ S ∧ 0 < g a) ∨ (a ∈ T ∧ g a < 0))) ∨
      (a ∈ N b ∧ ((b ∈ S ∧ g b < 0) ∨ (b ∈ T ∧ 0 < g b))) := fun a b ↦ by
    simp only [σ, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨v, u, hu, heq⟩
      have hgv := hg_ne0 v u hu
      dsimp [orientPair] at heq; split_ifs at heq with hc
      · injection heq with h1 h2; subst h1; subst h2; exact Or.inl ⟨hu, hc⟩
      · injection heq with h1 h2; subst h1; subst h2
        rcases hmax.1.mem_or_mem v with hvS | hvT
        · exact Or.inr ⟨hu, Or.inl ⟨hvS, by by_contra hge; exact hc (Or.inl ⟨hvS, by omega⟩)⟩⟩
        · exact Or.inr ⟨hu, Or.inr ⟨hvT, by by_contra hle; exact hc (Or.inr ⟨hvT, by omega⟩)⟩⟩
    · rintro (⟨hab, hc⟩ | ⟨hba, hc⟩)
      · exact ⟨a, b, hab, by simp only [orientPair, hc, ↓reduceIte]⟩
      · refine ⟨b, a, hba, ?_⟩
        have hnot : ¬ ((b ∈ S ∧ 0 < g b) ∨ (b ∈ T ∧ g b < 0)) := by
          rintro (⟨hbS, hp⟩ | ⟨hbT, hn⟩)
          · rcases hc with ⟨_, hn⟩ | ⟨hbT, _⟩
            · omega
            · exact hdisj b hbS hbT
          · rcases hc with ⟨hbS, _⟩ | ⟨_, hp⟩
            · exact hdisj b hbS hbT
            · omega
        simp only [orientPair, hnot, ↓reduceIte]
  have hF_noncut : ∀ u v : Fin n, s(u, v) ∈ F → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T) := by
    intro u v huv; rw [hmem_F] at huv
    rcases huv with h1 | h2
    · exact hN_same u v h1
    · exact (hN_same v u h2).elim (fun h ↦ Or.inl ⟨h.2, h.1⟩) (fun h ↦ Or.inr ⟨h.2, h.1⟩)
  have hσ_orient : IsEdgeSubsetOrientation G F σ := by
    rw [isEdgeSubsetOrientation_iff]
    refine ⟨fun e he ↦ ?_,
      fun ⟨a, b⟩ hab ↦ (hmem_F a b).mpr ((hmem_σ a b).mp hab |>.imp And.left And.left),
      fun a b hab ↦ ?_⟩
    · induction e using Sym2.ind with | _ a b =>
      rw [G.mem_edgeSet]; exact ((hmem_F a b).mp he).elim (hN_adj a b) (fun h ↦ (hN_adj b a h).symm)
    · rw [hmem_F] at hab; rw [hmem_σ, hmem_σ]
      rcases hab with h1 | h2
      · have hnot := hN_asym a b h1; have hga := hg_ne0 a b h1
        simp only [h1, hnot, true_and, false_and, or_false, false_or]
        rcases hmax.1.mem_or_mem a with haS | haT
        · simp [haS, hdisj a haS]; omega
        · have haNS : a ∉ S := fun h ↦ hdisj a h haT
          simp [haNS, haT]; omega
      · have hnot := hN_asym b a h2; have hgb := hg_ne0 b a h2
        simp only [h2, hnot, true_and, false_and, or_false, false_or]
        rcases hmax.1.mem_or_mem b with hbS | hbT
        · simp [hbS, hdisj b hbS]; omega
        · have hbNS : b ∉ S := fun h ↦ hdisj b h hbT
          simp [hbNS, hbT]; omega
  obtain ⟨φ, _, hφ01, hφsrc, hφsink⟩ := exists_maxCutFlow hmax hF_noncut hσ_orient
  let δ₀ : Fin n → Fin n → ℤ := fun u w ↦
    if w ∈ N u then (if 0 < g u then 1 else -1)
    else if u ∈ N w then (if 0 < g w then 1 else -1) else 0
  let flowArc : ∀ u w : Fin n, G.Adj u w → ((u ∈ S ∧ w ∈ T) ∨ (u ∈ T ∧ w ∈ S)) → ℤ :=
    fun u w hadj hcross ↦ φ.toFun (x := .base u) (y := .base w) ⟨PUnit.unit, hadj, hcross⟩
  let δ₁ : Fin n → Fin n → ℤ := fun u w ↦
    if h1 : G.Adj u w ∧ u ∈ S ∧ w ∈ T then
      flowArc u w h1.1 (Or.inl h1.2) - flowArc w u h1.1.symm (Or.inr ⟨h1.2.2, h1.2.1⟩)
    else if h2 : G.Adj u w ∧ u ∈ T ∧ w ∈ S then
      flowArc w u h2.1.symm (Or.inl ⟨h2.2.2, h2.2.1⟩) - flowArc u w h2.1 (Or.inr h2.2)
    else 0
  have hδ₀_symm : ∀ u w, δ₀ u w = δ₀ w u := fun u w ↦ by
    dsimp [δ₀]
    by_cases h1 : w ∈ N u
    · simp [h1, hN_asym u w h1]
    · by_cases h2 : u ∈ N w <;> simp [h1, h2]
  have hδ₁_symm : ∀ u w, δ₁ u w = δ₁ w u := fun u w ↦ by
    dsimp [δ₁]
    by_cases h1 : G.Adj u w ∧ u ∈ S ∧ w ∈ T
    · have h2 : G.Adj w u ∧ w ∈ T ∧ u ∈ S := ⟨h1.1.symm, h1.2.2, h1.2.1⟩
      have hn1 : ¬ (G.Adj w u ∧ w ∈ S ∧ u ∈ T) := fun h ↦ hdisj w h.2.1 h1.2.2
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false hn1),
        dite_eq_left_of_eq_true (eq_true h2)]
    · by_cases h2 : G.Adj u w ∧ u ∈ T ∧ w ∈ S
      · have h1' : G.Adj w u ∧ w ∈ S ∧ u ∈ T := ⟨h2.1.symm, h2.2.2, h2.2.1⟩
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2),
          dite_eq_left_of_eq_true (eq_true h1')]
      · have hn1' : ¬ (G.Adj w u ∧ w ∈ S ∧ u ∈ T) := fun h ↦ h2 ⟨h.1.symm, h.2.2, h.2.1⟩
        have hn2' : ¬ (G.Adj w u ∧ w ∈ T ∧ u ∈ S) := fun h ↦ h1 ⟨h.1.symm, h.2.2, h.2.1⟩
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
          dite_eq_right_of_eq_false (eq_false hn1'), dite_eq_right_of_eq_false (eq_false hn2')]
  have hw_bounds : ∀ u w, -1 ≤ δ₀ u w + δ₁ u w ∧ δ₀ u w + δ₁ u w ≤ 1 := fun u w ↦ by
    have hδ₀_b : -1 ≤ δ₀ u w ∧ δ₀ u w ≤ 1 := by dsimp [δ₀]; split_ifs <;> omega
    have hδ₁_b : -1 ≤ δ₁ u w ∧ δ₁ u w ≤ 1 := by
      dsimp [δ₁, flowArc]
      split_ifs with h1 h2
      · have := hφ01 (.base u) (.base w) ⟨PUnit.unit, h1.1, Or.inl h1.2⟩
        have := hφ01 (.base w) (.base u) ⟨PUnit.unit, h1.1.symm, Or.inr ⟨h1.2.2, h1.2.1⟩⟩
        omega
      · have := hφ01 (.base w) (.base u) ⟨PUnit.unit, h2.1.symm, Or.inl ⟨h2.2.2, h2.2.1⟩⟩
        have := hφ01 (.base u) (.base w) ⟨PUnit.unit, h2.1, Or.inr h2.2⟩
        omega
      · omega
    by_cases hcut : (G.Adj u w ∧ u ∈ S ∧ w ∈ T) ∨ (G.Adj u w ∧ u ∈ T ∧ w ∈ S)
    · have h0 : δ₀ u w = 0 := by
        have hn1 : w ∉ N u := fun h ↦ by
          rcases hN_same u w h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hcut with ⟨_, h3, h4⟩ | ⟨_, h3, h4⟩
          · exact hdisj w h2 h4
          · exact hdisj u h1 h3
          · exact hdisj u h3 h1
          · exact hdisj w h4 h2
        have hn2 : u ∉ N w := fun h ↦ by
          rcases hN_same w u h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hcut with ⟨_, h3, h4⟩ | ⟨_, h3, h4⟩
          · exact hdisj w h1 h4
          · exact hdisj u h2 h3
          · exact hdisj u h3 h2
          · exact hdisj w h4 h1
        simp [δ₀, hn1, hn2]
      omega
    · have h1 : δ₁ u w = 0 := by
        dsimp [δ₁]
        rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hcut (Or.inl h)),
          dite_eq_right_of_eq_false (eq_false fun h ↦ hcut (Or.inr h))]
      omega
  let wPair : Fin n → Fin n → ℕ := fun u w ↦ (2 + (δ₀ u w + δ₁ u w)).toNat
  have hwPair_symm : ∀ u w, wPair u w = wPair w u := fun u w ↦ by
    dsimp [wPair]; rw [hδ₀_symm u w, hδ₁_symm u w]
  let ω : G.EdgeLabeling ℕ := fun e ↦ Sym2.lift ⟨wPair, hwPair_symm⟩ e.1
  refine ⟨ω, f, ?_, hf_odd, fun u v hadj ↦ hf_adj u v hadj, ?_⟩
  · intro ⟨e, _⟩
    induction e using Sym2.ind with | _ u w =>
    have hb := hw_bounds u w; dsimp [ω, wPair]; omega
  · intro v
    have hstep3 := preliminary_weight_sum G hmax.1 g N hN_card hN_lt hN_adj hN_same
      hσ_orient hmem_σ v
    have hstep4 := flow_adjustment_sum G hmax.1 σ φ hφsrc hφsink v
    have hind : ((G.inducedWeight ω v : ℕ) : ℤ) = 2 * (G.degree v : ℤ) + 2 * g v := by
      rw [G.inducedWeight_eq_sum_neighborFinset (M := ℕ) ω v, Nat.cast_sum]
      have hterm : ∀ w ∈ (G.neighborFinset v).attach,
          (ω ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩ : ℤ) =
          2 + δ₀ v w.1 + δ₁ v w.1 := fun w _ ↦ by
        have hb := hw_bounds v w.1; dsimp [ω, wPair]; omega
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_attach (G.neighborFinset v) (fun w ↦ 2 + δ₀ v w + δ₁ v w),
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        G.card_neighborFinset_eq_degree, nsmul_eq_mul, hstep3, hstep4]
      split_ifs <;> ring
    rw [hind]
    have hgoal := (hg_props v).1
    dsimp [s] at hgoal
    have heq : 2 * (G.degree v : ℤ) + 2 * g v + (h v : ℤ) - (f v : ℤ) =
        2 * g v + ((h v : ℤ) + 2 * (G.degree v : ℤ)) - (f v : ℤ) := by ring
    rwa [heq]

/-- **Odd Designated Coloring and Near-Exact $3$-Edge-Weighting.**
For every finite simple graph `G` (not necessarily connected) and every even-valued function
`h : V → ℕ`, there exist a $3$-edge-weighting `ω : G.EdgeLabeling ℕ` and an odd-valued proper
vertex coloring `f : V → ℕ` such that `|s_ω(v) + h(v) - f(v)| = 1` for every `v : V`. -/
theorem exists_odd_designated_coloring_and_edgeWeighting {V : Type*} [Finite V]
    (G : SimpleGraph V) (h : V → ℕ) (hh : ∀ v : V, Even (h v)) :
    ∃ (ω : G.EdgeLabeling ℕ) (f : V → ℕ),
      (∀ e : G.edgeSet, 1 ≤ ω e ∧ ω e ≤ 3) ∧
      (∀ v : V, Odd (f v)) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v) ∧
      (∀ v : V, |(((G.inducedWeight ω v : ℕ) : ℤ) + (h v : ℤ) - (f v : ℤ))| = 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map eV.toEmbedding
  let φ : G ≃g G' :=
    { toEquiv := eV
      map_rel_iff' := by
        intro u v
        constructor
        · rintro ⟨_, a, b, hab, ha, hb⟩
          have hua : a = u := eV.injective ha
          have hvb : b = v := eV.injective hb
          subst hua; subst hvb; exact hab
        · intro huv; exact ⟨fun heq ↦ G.ne_of_adj huv (eV.injective heq), u, v, huv, rfl, rfl⟩ }
  obtain ⟨ω', f', hω', hf'_odd, hf'_adj, hf'_diff⟩ :=
    exists_odd_designated_coloring_fin G' (h ∘ eV.symm) (fun i ↦ hh (eV.symm i))
  refine ⟨ω'.pullback φ.toHom, f' ∘ φ, fun e ↦ hω' (φ.mapEdgeSet e),
    fun v ↦ hf'_odd (φ v), fun _ _ hadj ↦ hf'_adj (φ.map_rel_iff.mpr hadj), fun v ↦ ?_⟩
  rw [φ.inducedWeight_pullback ω' v]
  have hv : eV.symm (φ v) = v := eV.symm_apply_apply v
  have hgoal := hf'_diff (φ v)
  dsimp only [Function.comp_apply] at hgoal ⊢
  rwa [hv] at hgoal

end OddDesignatedColoring

/-! ### 2. Concrete Nontrivial Witness -/

section Witnesses

/-- Concrete witness for `exists_odd_designated_coloring_and_edgeWeighting` on the nontrivial
complete graph `⊤ : SimpleGraph (Fin 3)` with `h ≡ 2`. -/
theorem exists_odd_designated_coloring_witness_top_fin3 :
    ∃ (ω : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling ℕ) (f : Fin 3 → ℕ),
      (∀ e : (⊤ : SimpleGraph (Fin 3)).edgeSet, 1 ≤ ω e ∧ ω e ≤ 3) ∧
      (∀ v : Fin 3, Odd (f v)) ∧
      (∀ ⦃u v : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj u v → f u ≠ f v) ∧
      (∀ v : Fin 3,
        |((((⊤ : SimpleGraph (Fin 3)).inducedWeight ω v : ℕ) : ℤ) + 2 - (f v : ℤ))| = 1) :=
  exists_odd_designated_coloring_and_edgeWeighting (⊤ : SimpleGraph (Fin 3))
    (fun _ ↦ 2) (fun _ ↦ ⟨1, rfl⟩)

end Witnesses

end Papers.arxiv_2303_02611
