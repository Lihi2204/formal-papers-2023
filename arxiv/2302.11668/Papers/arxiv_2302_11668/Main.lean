module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, Nathaniel Harms,
   George B. Mertzios, Viktor Zamaraev, "Graphs with minimum fractional domatic number",
   arXiv:2302.11668, https://arxiv.org/abs/2302.11668. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11668.CycleDumbbells
public import Papers.arxiv_2302_11668.EarExtension
public import Papers.arxiv_2302_11668.OpenEarBipartite

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# General Dumbbells, $2$-Connected Graphs, Main Characterization, and Benchmarks

Completes the formalization of `arXiv:2302.11668` under standard Lean axioms:

1. **General $(H_1, H_2)$-dumbbells**: every $(H_1, H_2)$-dumbbell
   whose right plate has minimum degree at least `2` and whose plates admit `(2r + 1, r)`- and
   `(2k + 1, k)`-configurations (`r ≥ k ≥ 2`) admits a `(2r + 1, r)`-configuration (generalizing
   the symmetric minimum-degree assumption on `H₁`).
2. **$2$-connected graphs other than $C_4$**: every finite `2`-vertex-connected
   graph not isomorphic to `cycleGraph 4` has fractional domatic number strictly greater than `2`.
3. **Main characterization** (`\label{th:main}`, and Corollary):
   - Every finite connected graph with minimum degree at least `2` not isomorphic to `cycleGraph 4`
     has fractional domatic number strictly greater than `2`.
   - Every nonempty finite graph without isolated vertices has fractional domatic number `2` if and
     only if it contains a vertex of degree `1` or a connected component isomorphic to
     `cycleGraph 4` (equivalently, `2 < fracDomaticNumber G` if and only if every vertex has
     degree at least `2` and no connected component is isomorphic to `cycleGraph 4`).
4. **Benchmark witnesses**: non-degenerate finite graphs verifying the main theorems and
   fractional domatic bounds (`C_5`, `C_4`, `K_{2,3}`, and a `(C_4, C_4)`-dumbbell).

## Main declarations

- `Papers.arxiv_2302_11668.admitsConfig_of_isDumbbellSubgraphs`:
  `\label{lem:H1H2dumbbell}` for plate subgraphs `H₁, H₂`.
- `Papers.arxiv_2302_11668.admitsConfig_of_isDumbbell`:
  `\label{lem:H1H2dumbbell}` for abstract plate graphs `K₁, K₂`.
- `Papers.arxiv_2302_11668.two_lt_fracDomaticNumber_of_isVertexConnected_two`:
  `\label{th:2con}`.
- `Papers.arxiv_2302_11668.two_lt_fracDomaticNumber_of_connected_minDegree_ge_two`:
  `\label{th:main}` (using `(G.neighborSet v).ncard ≥ 2`).
- `Papers.arxiv_2302_11668.two_lt_fracDomaticNumber_of_connected_minDegree`:
  `\label{th:main}` (using `2 ≤ G.minDegree`).
- `Papers.arxiv_2302_11668.fracDomaticNumber_eq_two_iff`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_eq_two_iff_degree`:
  `\label{th:main-intro}`.
- `Papers.arxiv_2302_11668.two_lt_fracDomaticNumber_iff`,
  `Papers.arxiv_2302_11668.two_lt_fracDomaticNumber_iff_minDegree`:
  the unlabelled Corollary of `\label{th:main-intro}`.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 1 (`\label{th:main-intro}` and Corollary): `fracDomaticNumber_eq_two_iff`,
  `fracDomaticNumber_eq_two_iff_degree`, `two_lt_fracDomaticNumber_iff`,
  `two_lt_fracDomaticNumber_iff_minDegree`.
- Subsection 3.1: `admitsConfig_of_isDumbbellSubgraphs`,
  `admitsConfig_of_isDumbbell`.
- Subsection 3.2: `two_lt_fracDomaticNumber_of_isVertexConnected_two`.
- Subsection 3.3:
  `two_lt_fracDomaticNumber_of_connected_minDegree_ge_two`,
  `two_lt_fracDomaticNumber_of_connected_minDegree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11668

open SimpleGraph

/-! ### 1. General $(H_1, H_2)$-Dumbbells -/

private lemma exists_isConfig_prefix_cover {V : Type*} {G : SimpleGraph V} {k s : ℕ}
    (hs : s ≤ k) (hG : AdmitsConfig G k s) (x : V) :
    ∃ (f : Fin k → Finset V) (t : ℕ),
      t ≤ s ∧
      IsConfig G k s ((List.ofFn f : Multiset (Finset V))) ∧
      ∀ i : Fin k, x ∈ f i ↔ i.1 < t := by
  classical
  obtain ⟨D, h1k, hcard, hdom, hcov⟩ := hG
  let Din := D.filter (x ∈ ·)
  let Dout := D.filter (x ∉ ·)
  have hsplit : Din + Dout = D := Multiset.filter_add_not (x ∈ ·) D
  have hDin_card : Din.card = vertexCoverCount D x := (vertexCoverCount_def D x).symm
  have ht_le : Din.card ≤ s := hDin_card ▸ hcov x
  have htot : Din.card + Dout.card = k := by rw [← Multiset.card_add, hsplit, hcard]
  obtain ⟨L₁, hL₁⟩ := Quot.exists_rep Din
  obtain ⟨L₂, hL₂⟩ := Quot.exists_rep Dout
  have hL₁_eq : (L₁ : Multiset (Finset V)) = Din := hL₁
  have hL₂_eq : (L₂ : Multiset (Finset V)) = Dout := hL₂
  have hL₁_len : L₁.length = Din.card := by simp [← hL₁_eq]
  have hL₂_len : L₂.length = Dout.card := by simp [← hL₂_eq]
  have hmem_L₁ : ∀ a, a ∈ L₁ → a ∈ Din := fun a ha ↦ by
    have hcoe : a ∈ (L₁ : Multiset (Finset V)) := Multiset.mem_coe.mpr ha
    exact hL₁_eq ▸ hcoe
  have hmem_L₂ : ∀ a, a ∈ L₂ → a ∈ Dout := fun a ha ↦ by
    have hcoe : a ∈ (L₂ : Multiset (Finset V)) := Multiset.mem_coe.mpr ha
    exact hL₂_eq ▸ hcoe
  let L : List (Finset V) := L₁ ++ L₂
  have hL_len : L.length = k := by simp [L, hL₁_len, hL₂_len, htot]
  have hL_coe : (L : Multiset (Finset V)) = D := by
    rw [← hsplit, ← hL₁_eq, ← hL₂_eq]
    exact Multiset.coe_add L₁ L₂
  let f : Fin k → Finset V := fun i ↦ L[i.1]'(hL_len ▸ i.2)
  have hofFn : List.ofFn f = L := List.ext_getElem (by simp [hL_len]) fun i hi _ ↦ by simp [f]
  refine ⟨f, Din.card, ht_le, ?_, fun i ↦ ?_⟩
  · rw [hofFn, hL_coe]
    exact ⟨h1k, hcard, hdom, hcov⟩
  · dsimp only [f]
    by_cases hi : i.1 < Din.card
    · rw [List.getElem_append_left (hL₁_len ▸ hi)]
      have hmem : L₁[i.1]'(hL₁_len ▸ hi) ∈ Din := hmem_L₁ _ (List.getElem_mem _)
      simp only [hi, iff_true]
      exact (Multiset.mem_filter.mp hmem).2
    · have hi' : i.1 - L₁.length < L₂.length := by omega
      rw [List.getElem_append_right (by omega)]
      have hmem : L₂[i.1 - L₁.length]'hi' ∈ Dout := hmem_L₂ _ (List.getElem_mem _)
      simp only [hi, iff_false]
      exact (Multiset.mem_filter.mp hmem).2

private lemma finset_ofFn_sum_vertexCoverCount {V : Type*} [DecidableEq V] {m : ℕ}
    (g : Fin m → Finset V) (z : V) :
    vertexCoverCount (List.ofFn g : Multiset (Finset V)) z =
      (Finset.univ.filter fun i : Fin m ↦ z ∈ g i).card := by
  have hrec : ∀ {n : ℕ} (h : Fin n → Finset V),
      vertexCoverCount (List.ofFn h : Multiset (Finset V)) z =
        (Finset.univ.filter fun i : Fin n ↦ z ∈ h i).card := by
    intro n
    induction n with
    | zero =>
      intro h
      simp [List.ofFn_zero]
    | succ n ih =>
      intro h
      rw [List.ofFn_succ]
      change vertexCoverCount (h 0 ::ₘ (List.ofFn (fun i ↦ h i.succ) : Multiset (Finset V))) z = _
      rw [vertexCoverCount_cons, ih (fun i ↦ h i.succ)]
      have huniv : (Finset.univ : Finset (Fin (n + 1))) =
          insert 0 (Finset.image Fin.succ Finset.univ) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        exact Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
      rw [huniv, Finset.filter_insert]
      by_cases hz : z ∈ h 0
      · rw [Finset.filter_image]
        have hnot : (0 : Fin (n + 1)) ∉ Finset.image Fin.succ
            (Finset.univ.filter fun i : Fin n ↦ z ∈ h i.succ) := by
          simp
        simp [hz, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (Fin.succ_injective _), Nat.add_comm]
      · rw [Finset.filter_image]
        simp [hz, Finset.card_image_of_injective _ (Fin.succ_injective _)]
  exact hrec g

private lemma exists_isConfig_exact_prefix_cover {V : Type*} {G : SimpleGraph V} {m r : ℕ}
    (hr : r ≤ m) (hG : AdmitsConfig G m r) (x : V) :
    ∃ f : Fin m → Finset V,
      IsConfig G m r (List.ofFn f : Multiset (Finset V)) ∧
      ∀ i : Fin m, x ∈ f i ↔ i.1 < r := by
  classical
  obtain ⟨f₀, t, ht, hcfg₀, hcov₀⟩ := exists_isConfig_prefix_cover hr hG x
  let f : Fin m → Finset V := fun i ↦ if i.1 < r then insert x (f₀ i) else f₀ i
  have hfx : ∀ i : Fin m, x ∈ f i ↔ i.1 < r := fun i ↦ by
    dsimp only [f]
    split_ifs with h
    · simp [h]
    · have hnt : ¬(i.1 < t) := fun hlt ↦ h (lt_of_lt_of_le hlt ht)
      simp [h, (hcov₀ i).not.mpr hnt]
  refine ⟨f, ⟨hcfg₀.one_le, by simp, fun S hS ↦ ?_, fun z ↦ ?_⟩, hfx⟩
  · rw [Multiset.mem_coe, List.mem_ofFn] at hS
    obtain ⟨i, rfl⟩ := hS
    have hdom₀ : G.IsDominatingSet ((f₀ i : Finset V) : Set V) :=
      hcfg₀.isDominatingSet (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    dsimp only [f]
    split_ifs
    · exact hdom₀.mono (by simp)
    · exact hdom₀
  · by_cases hzx : z = x
    · subst hzx
      rw [finset_ofFn_sum_vertexCoverCount]
      have hflt : (Finset.univ.filter fun i : Fin m ↦ z ∈ f i) =
          Finset.univ.filter fun i : Fin m ↦ i.1 < r := by
        ext i; simp [hfx i]
      rw [hflt]
      have hcard_lt : (Finset.univ.filter fun i : Fin m ↦ i.1 < r).card = r := by
        refine (Finset.card_bij (fun i _ ↦ (i.1 : ℕ)) (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩, ?_, rfl⟩)).trans
            (Finset.card_range r)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_range.mp hj
      rw [hcard_lt]
    · have hvc : vertexCoverCount (List.ofFn f : Multiset (Finset V)) z =
          vertexCoverCount (List.ofFn f₀ : Multiset (Finset V)) z := by
        rw [finset_ofFn_sum_vertexCoverCount, finset_ofFn_sum_vertexCoverCount]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [f]
        split_ifs <;> simp [hzx]
      exact hvc ▸ hcfg₀.vertexCoverCount_le z

private lemma isDominatingSet_sup_union {V : Type*} {G : SimpleGraph V} {H₁ H₂ : G.Subgraph}
    {S₁ : Set H₁.verts} {S₂ : Set H₂.verts}
    (hS₁ : H₁.coe.IsDominatingSet S₁) (hS₂ : H₂.coe.IsDominatingSet S₂) :
    (H₁ ⊔ H₂).coe.IsDominatingSet
      ((Subgraph.inclusion (le_sup_left : H₁ ≤ H₁ ⊔ H₂) '' S₁) ∪
       (Subgraph.inclusion (le_sup_right : H₂ ≤ H₁ ⊔ H₂) '' S₂)) := by
  rw [SimpleGraph.isDominatingSet_iff]
  rintro ⟨w, hw⟩ hw_not
  simp only [Set.mem_union, Set.mem_image, not_or, not_exists, not_and] at hw_not
  rcases hw with hw₁ | hw₂
  · have hw₁_not : (⟨w, hw₁⟩ : H₁.verts) ∉ S₁ := fun hmem ↦
      hw_not.1 ⟨w, hw₁⟩ hmem rfl
    obtain ⟨y, hyS₁, hadj⟩ := (H₁.coe.isDominatingSet_iff S₁).mp hS₁ ⟨w, hw₁⟩ hw₁_not
    refine ⟨Subgraph.inclusion le_sup_left y, Or.inl ⟨y, hyS₁, rfl⟩, ?_⟩
    exact (H₁ ⊔ H₂).coe_adj _ _ |>.mpr (Or.inl ((H₁.coe_adj _ _).mp hadj))
  · have hw₂_not : (⟨w, hw₂⟩ : H₂.verts) ∉ S₂ := fun hmem ↦
      hw_not.2 ⟨w, hw₂⟩ hmem rfl
    obtain ⟨y, hyS₂, hadj⟩ := (H₂.coe.isDominatingSet_iff S₂).mp hS₂ ⟨w, hw₂⟩ hw₂_not
    refine ⟨Subgraph.inclusion le_sup_right y, Or.inr ⟨y, hyS₂, rfl⟩, ?_⟩
    exact (H₁ ⊔ H₂).coe_adj _ _ |>.mpr (Or.inr ((H₂.coe_adj _ _).mp hadj))

private lemma admitsConfig_of_isDumbbellSubgraphs_aux {V : Type*} [Finite V] {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} (hd : IsDumbbellSubgraphs G H₁ H₂)
    (hdeg₂ : ∀ y : H₂.verts, 2 ≤ (H₂.coe.neighborSet y).ncard)
    {r k : ℕ} (hk : 2 ≤ k) (hkr : k ≤ r)
    (hH₁ : AdmitsConfig H₁.coe (2 * r + 1) r)
    (hH₂ : AdmitsConfig H₂.coe (2 * k + 1) k) :
    AdmitsConfig G (2 * r + 1) r := by
  classical
  have hiso₂ : ∀ y : H₂.verts, ¬H₂.coe.IsIsolated y := fun y hy ↦ by
    have hempty : H₂.coe.neighborSet y = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hy z hz
    have h0 := hdeg₂ y
    rw [hempty, Set.ncard_empty] at h0
    omega
  have hH₂_two : AdmitsConfig H₂.coe 2 1 :=
    admitsConfig_two_one_of_forall_not_isIsolated hiso₂
  have hH₂_r : AdmitsConfig H₂.coe (2 * r + 1) r := by
    rcases eq_or_lt_of_le hkr with rfl | hlt
    · exact hH₂
    · convert hH₂.add (hH₂_two.nsmul (m := r - k) (by omega)) using 1 <;> omega
  obtain ⟨u, v, p, hsub, hsup, hbin, hH₁_p, hH₂_p, hdisj⟩ :=
    (isDumbbellSubgraphs_iff_oriented G H₁ H₂).mp hd
  have hu₁ : u ∈ H₁.verts := (hH₁_p.symm.subset rfl).1
  have hv₂ : v ∈ H₂.verts := (hH₂_p.symm.subset rfl).1
  let emb₁ : H₁.verts ↪ (H₁ ⊔ H₂).verts :=
    ⟨Subgraph.inclusion le_sup_left, fun a b h ↦ by cases a; cases b; cases h; rfl⟩
  let emb₂ : H₂.verts ↪ (H₁ ⊔ H₂).verts :=
    ⟨Subgraph.inclusion le_sup_right, fun a b h ↦ by cases a; cases b; cases h; rfl⟩
  have hemb₁ : ∀ {a : H₁.verts} {b : (H₁ ⊔ H₂).verts}, emb₁ a = b → a.1 = b.1 :=
    fun h ↦ congrArg Subtype.val h
  have hemb₂ : ∀ {a : H₂.verts} {b : (H₁ ⊔ H₂).verts}, emb₂ a = b → a.1 = b.1 :=
    fun h ↦ congrArg Subtype.val h
  by_cases huv : u = v
  · subst huv
    obtain ⟨f₁, t₁, ht₁, hcfg₁, hf₁_cov⟩ :=
      exists_isConfig_prefix_cover (by omega : r ≤ 2 * r + 1) hH₁ ⟨u, hu₁⟩
    obtain ⟨f₂, t₂, ht₂, hcfg₂, hf₂_cov⟩ :=
      exists_isConfig_prefix_cover (by omega : r ≤ 2 * r + 1) hH₂_r ⟨u, hv₂⟩
    have hsup_top : H₁ ⊔ H₂ = ⊤ :=
      (sup_eq_top_and_inter_eq_singleton_of_oriented_eq hsub hsup hbin hH₁_p hH₂_p).1
    have hinter_eq : H₁.verts ∩ H₂.verts = {u} :=
      (sup_eq_top_and_inter_eq_singleton_of_oriented_eq hsub hsup hbin hH₁_p hH₂_p).2
    let f : Fin (2 * r + 1) → Finset (H₁ ⊔ H₂).verts :=
      fun i ↦ (f₁ i).map emb₁ ∪ (f₂ i).map emb₂
    have hcfg_sup : IsConfig (H₁ ⊔ H₂).coe (2 * r + 1) r (List.ofFn f : Multiset _) := by
      refine ⟨by omega, by simp, fun S hS ↦ ?_, fun z ↦ ?_⟩
      · rw [Multiset.mem_coe, List.mem_ofFn] at hS
        obtain ⟨i, rfl⟩ := hS
        have hdom₁ := hcfg₁.isDominatingSet (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
        have hdom₂ := hcfg₂.isDominatingSet (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
        have hsup_dom := isDominatingSet_sup_union hdom₁ hdom₂
        have hemb_img₁ : (emb₁ '' (f₁ i : Set H₁.verts)) =
            Subgraph.inclusion (le_sup_left : H₁ ≤ H₁ ⊔ H₂) '' (f₁ i : Set H₁.verts) := rfl
        have hemb_img₂ : (emb₂ '' (f₂ i : Set H₂.verts)) =
            Subgraph.inclusion (le_sup_right : H₂ ≤ H₁ ⊔ H₂) '' (f₂ i : Set H₂.verts) := rfl
        rw [Finset.coe_union, Finset.coe_map, Finset.coe_map, hemb_img₁, hemb_img₂]
        exact hsup_dom
      · rw [finset_ofFn_sum_vertexCoverCount]
        have hz_cases : (∃ hz₁ : z.1 ∈ H₁.verts, z.1 ∉ H₂.verts) ∨
            (∃ hz₂ : z.1 ∈ H₂.verts, z.1 ∉ H₁.verts) ∨ z.1 = u := by
          by_cases hz₁ : z.1 ∈ H₁.verts <;> by_cases hz₂ : z.1 ∈ H₂.verts
          · right; right
            have : z.1 ∈ H₁.verts ∩ H₂.verts := ⟨hz₁, hz₂⟩
            rwa [hinter_eq, Set.mem_singleton_iff] at this
          · exact Or.inl ⟨hz₁, hz₂⟩
          · exact Or.inr (Or.inl ⟨hz₂, hz₁⟩)
          · exfalso; rcases z.2 with h | h <;> contradiction
        rcases hz_cases with ⟨hz₁, hz₂⟩ | ⟨hz₂, hz₁⟩ | hzu
        · have hflt : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ z ∈ f i) =
              Finset.univ.filter fun i : Fin (2 * r + 1) ↦ (⟨z.1, hz₁⟩ : H₁.verts) ∈ f₁ i := by
            ext i
            simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map]
            constructor
            · rintro (⟨a, ha, ha_eq⟩ | ⟨b, _, hb_eq⟩)
              · exact (Subtype.ext (hemb₁ ha_eq) : a = ⟨z.1, hz₁⟩) ▸ ha
              · exact absurd (hemb₂ hb_eq ▸ b.2) hz₂
            · intro hmem
              exact Or.inl ⟨⟨z.1, hz₁⟩, hmem, Subtype.ext rfl⟩
          rw [hflt, ← finset_ofFn_sum_vertexCoverCount f₁ ⟨z.1, hz₁⟩]
          exact hcfg₁.vertexCoverCount_le ⟨z.1, hz₁⟩
        · have hflt : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ z ∈ f i) =
              Finset.univ.filter fun i : Fin (2 * r + 1) ↦ (⟨z.1, hz₂⟩ : H₂.verts) ∈ f₂ i := by
            ext i
            simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map]
            constructor
            · rintro (⟨a, _, ha_eq⟩ | ⟨b, hb, hb_eq⟩)
              · exact absurd (hemb₁ ha_eq ▸ a.2) hz₁
              · exact (Subtype.ext (hemb₂ hb_eq) : b = ⟨z.1, hz₂⟩) ▸ hb
            · intro hmem
              exact Or.inr ⟨⟨z.1, hz₂⟩, hmem, Subtype.ext rfl⟩
          rw [hflt, ← finset_ofFn_sum_vertexCoverCount f₂ ⟨z.1, hz₂⟩]
          exact hcfg₂.vertexCoverCount_le ⟨z.1, hz₂⟩
        · have hflt : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ z ∈ f i) =
              Finset.univ.filter fun i : Fin (2 * r + 1) ↦ i.1 < max t₁ t₂ := by
            ext i
            simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map]
            have h1 : (∃ a ∈ f₁ i, emb₁ a = z) ↔ i.1 < t₁ := by
              constructor
              · rintro ⟨a, ha, ha_eq⟩
                have ha_u : a = ⟨u, hu₁⟩ := Subtype.ext ((hemb₁ ha_eq).trans hzu)
                exact (hf₁_cov i).mp (ha_u ▸ ha)
              · intro hi
                exact ⟨⟨u, hu₁⟩, (hf₁_cov i).mpr hi, Subtype.ext hzu.symm⟩
            have h2 : (∃ b ∈ f₂ i, emb₂ b = z) ↔ i.1 < t₂ := by
              constructor
              · rintro ⟨b, hb, hb_eq⟩
                have hb_u : b = ⟨u, hv₂⟩ := Subtype.ext ((hemb₂ hb_eq).trans hzu)
                exact (hf₂_cov i).mp (hb_u ▸ hb)
              · intro hi
                exact ⟨⟨u, hv₂⟩, (hf₂_cov i).mpr hi, Subtype.ext hzu.symm⟩
            rw [h1, h2, lt_sup_iff]
          rw [hflt]
          have hcard_le : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ i.1 < max t₁ t₂).card ≤
              max t₁ t₂ := by
            refine (Finset.card_le_card_of_injOn Fin.val
              (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h ↦ Fin.ext h)).trans ?_
            simp
          exact hcard_le.trans (max_le ht₁ ht₂)
    have htop_adm : AdmitsConfig (⊤ : G.Subgraph).coe (2 * r + 1) r := by
      have h_eq : H₁ ⊔ H₂ = ⊤ := hsup_top
      have h_adm : AdmitsConfig (H₁ ⊔ H₂).coe (2 * r + 1) r := ⟨_, hcfg_sup⟩
      exact h_eq ▸ h_adm
    exact (admitsConfig_iff_of_iso Subgraph.topIso (2 * r + 1) r).mp htop_adm
  · have hdisj_12 : Disjoint H₁.verts H₂.verts := hdisj huv
    obtain ⟨f₁, hcfg₁, hf₁_cov⟩ :=
      exists_isConfig_exact_prefix_cover (by omega : r ≤ 2 * r + 1) hH₁ ⟨u, hu₁⟩
    obtain ⟨f₂, hcfg₂, hf₂_cov⟩ :=
      exists_isConfig_exact_prefix_cover (by omega : r ≤ 2 * r + 1) hH₂_r ⟨v, hv₂⟩
    let σ : Fin (2 * r + 1) → Fin (2 * r + 1) := fun i ↦
      if i.1 = 0 then ⟨r, by omega⟩
      else if i.1 = r then ⟨0, by omega⟩
      else i
    have hσ_invol : ∀ i : Fin (2 * r + 1), σ (σ i) = i := by
      intro i
      have hr0 : r ≠ 0 := by omega
      dsimp only [σ]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte, Fin.val_mk, hr0]
        exact Fin.ext hi0.symm
      · by_cases hir : i.1 = r
        · have h1 : (if i.1 = 0 then (⟨r, by omega⟩ : Fin (2 * r + 1)) else
              if i.1 = r then ⟨0, by omega⟩ else i) = ⟨0, by omega⟩ := by
            simp only [hir, hr0, ↓reduceIte]
          rw [h1]
          simp only [↓reduceIte]
          exact Fin.ext hir.symm
        · simp only [hi0, ↓reduceIte, hir]
    have hσ_inj : Function.Injective σ :=
      Function.LeftInverse.injective hσ_invol
    have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
    let f : Fin (2 * r + 1) → Finset (H₁ ⊔ H₂).verts :=
      fun i ↦ (f₁ i).map emb₁ ∪ (f₂ (σ i)).map emb₂
    have hu_sup : u ∈ (H₁ ⊔ H₂).verts := Or.inl hu₁
    have hv_sup : v ∈ (H₁ ⊔ H₂).verts := Or.inr hv₂
    have hnice : IsXYNice (H₁ ⊔ H₂).coe ⟨u, hu_sup⟩ ⟨v, hv_sup⟩ r (List.ofFn f : Multiset _) := by
      have hcfg_sup : IsConfig (H₁ ⊔ H₂).coe (2 * r + 1) r (List.ofFn f : Multiset _) := by
        refine ⟨by omega, by simp, fun S hS ↦ ?_, fun z ↦ ?_⟩
        · rw [Multiset.mem_coe, List.mem_ofFn] at hS
          obtain ⟨i, rfl⟩ := hS
          have hdom₁ := hcfg₁.isDominatingSet (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
          have hdom₂ :=
            hcfg₂.isDominatingSet (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨σ i, rfl⟩))
          have hsup_dom := isDominatingSet_sup_union hdom₁ hdom₂
          have hemb_img₁ : (emb₁ '' (f₁ i : Set H₁.verts)) =
              Subgraph.inclusion (le_sup_left : H₁ ≤ H₁ ⊔ H₂) '' (f₁ i : Set H₁.verts) := rfl
          have hemb_img₂ : (emb₂ '' (f₂ (σ i) : Set H₂.verts)) =
              Subgraph.inclusion (le_sup_right : H₂ ≤ H₁ ⊔ H₂) '' (f₂ (σ i) : Set H₂.verts) := rfl
          rw [Finset.coe_union, Finset.coe_map, Finset.coe_map, hemb_img₁, hemb_img₂]
          exact hsup_dom
        · rw [finset_ofFn_sum_vertexCoverCount]
          rcases z.2 with hz₁ | hz₂
          · have hz₂ : z.1 ∉ H₂.verts := Set.disjoint_left.mp hdisj_12 hz₁
            have hflt : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ z ∈ f i) =
                Finset.univ.filter fun i : Fin (2 * r + 1) ↦ (⟨z.1, hz₁⟩ : H₁.verts) ∈ f₁ i := by
              ext i
              simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_map]
              constructor
              · rintro (⟨a, ha, ha_eq⟩ | ⟨b, _, hb_eq⟩)
                · exact (Subtype.ext (hemb₁ ha_eq) : a = ⟨z.1, hz₁⟩) ▸ ha
                · exact absurd (hemb₂ hb_eq ▸ b.2) hz₂
              · intro hmem
                exact Or.inl ⟨⟨z.1, hz₁⟩, hmem, Subtype.ext rfl⟩
            rw [hflt, ← finset_ofFn_sum_vertexCoverCount f₁ ⟨z.1, hz₁⟩]
            exact hcfg₁.vertexCoverCount_le ⟨z.1, hz₁⟩
          · have hz₁ : z.1 ∉ H₁.verts := Set.disjoint_right.mp hdisj_12 hz₂
            have hflt : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ z ∈ f i) =
                Finset.univ.filter fun i : Fin (2 * r + 1) ↦
                  (⟨z.1, hz₂⟩ : H₂.verts) ∈ f₂ (σ i) := by
              ext i
              simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_map]
              constructor
              · rintro (⟨a, _, ha_eq⟩ | ⟨b, hb, hb_eq⟩)
                · exact absurd (hemb₁ ha_eq ▸ a.2) hz₁
                · exact (Subtype.ext (hemb₂ hb_eq) : b = ⟨z.1, hz₂⟩) ▸ hb
              · intro hmem
                exact Or.inr ⟨⟨z.1, hz₂⟩, hmem, Subtype.ext rfl⟩
            rw [hflt]
            have hcard_eq :
                (Finset.univ.filter fun i : Fin (2 * r + 1) ↦
                  (⟨z.1, hz₂⟩ : H₂.verts) ∈ f₂ (σ i)).card =
                (Finset.univ.filter fun j : Fin (2 * r + 1) ↦
                  (⟨z.1, hz₂⟩ : H₂.verts) ∈ f₂ j).card := by
              refine Finset.card_bij (fun i _ ↦ σ i)
                (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ _ _ h ↦ hσ_inj h)
                (fun j hj ↦ ?_)
              obtain ⟨i, rfl⟩ := hσ_bij.2 j
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
            rw [hcard_eq, ← finset_ofFn_sum_vertexCoverCount f₂ ⟨z.1, hz₂⟩]
            exact hcfg₂.vertexCoverCount_le ⟨z.1, hz₂⟩
      have hu_not₂ : u ∉ H₂.verts := Set.disjoint_left.mp hdisj_12 hu₁
      have hv_not₁ : v ∉ H₁.verts := Set.disjoint_right.mp hdisj_12 hv₂
      have hu_mem : ∀ i : Fin (2 * r + 1), (⟨u, hu_sup⟩ : (H₁ ⊔ H₂).verts) ∈ f i ↔ i.1 < r := by
        intro i
        simp only [f, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨a, ha, ha_eq⟩ | ⟨b, _, hb_eq⟩)
          · exact (hf₁_cov i).mp ((Subtype.ext (hemb₁ ha_eq) : a = ⟨u, hu₁⟩) ▸ ha)
          · have hbu : b.1 = u := hemb₂ hb_eq
            exact absurd (hbu ▸ b.2) hu_not₂
        · intro hi
          exact Or.inl ⟨⟨u, hu₁⟩, (hf₁_cov i).mpr hi, Subtype.ext rfl⟩
      have hv_mem : ∀ i : Fin (2 * r + 1),
          (⟨v, hv_sup⟩ : (H₁ ⊔ H₂).verts) ∈ f i ↔ (σ i).1 < r := by
        intro i
        simp only [f, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨a, _, ha_eq⟩ | ⟨b, hb, hb_eq⟩)
          · have hav : a.1 = v := hemb₁ ha_eq
            exact absurd (hav ▸ a.2) hv_not₁
          · exact (hf₂_cov (σ i)).mp ((Subtype.ext (hemb₂ hb_eq) : b = ⟨v, hv₂⟩) ▸ hb)
        · intro hi
          exact Or.inr ⟨⟨v, hv₂⟩, (hf₂_cov (σ i)).mpr hi, Subtype.ext rfl⟩
      have hcov_u : vertexCoverCount (List.ofFn f : Multiset _) (⟨u, hu_sup⟩ : (H₁ ⊔ H₂).verts) =
          r := by
        rw [finset_ofFn_sum_vertexCoverCount]
        have hflt : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦
            (⟨u, hu_sup⟩ : (H₁ ⊔ H₂).verts) ∈ f i) =
            Finset.univ.filter fun i : Fin (2 * r + 1) ↦ i.1 < r := by
          ext i; simp [hu_mem i]
        rw [hflt]
        refine (Finset.card_bij (fun i _ ↦ (i.1 : ℕ))
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩, ?_, rfl⟩)).trans
            (Finset.card_range r)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_range.mp hj
      have hcov_v : vertexCoverCount (List.ofFn f : Multiset _) (⟨v, hv_sup⟩ : (H₁ ⊔ H₂).verts) =
          r := by
        rw [finset_ofFn_sum_vertexCoverCount]
        have hflt : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦
            (⟨v, hv_sup⟩ : (H₁ ⊔ H₂).verts) ∈ f i) =
            Finset.univ.filter fun i : Fin (2 * r + 1) ↦ (σ i).1 < r := by
          ext i; simp [hv_mem i]
        rw [hflt]
        refine (Finset.card_bij (fun i _ ↦ ((σ i).1 : ℕ))
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ hσ_inj (Fin.ext h))
          (fun j hj ↦ ?_)).trans (Finset.card_range r)
        have hjr : j < r := Finset.mem_range.mp hj
        obtain ⟨i, hi⟩ := hσ_bij.2 ⟨j, by omega⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hjr⟩,
          congrArg Fin.val hi⟩
      have hr2_ge : 2 ≤ r := le_trans hk hkr
      have hne_onlyLeft : configOnlyLeft (List.ofFn f : Multiset _)
          (⟨u, hu_sup⟩ : (H₁ ⊔ H₂).verts) ⟨v, hv_sup⟩ ≠ 0 := by
        refine Multiset.ne_zero_iff_exists_mem.mpr ⟨f ⟨0, by omega⟩, ?_⟩
        rw [mem_configOnlyLeft]
        refine ⟨Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩),
          (hu_mem ⟨0, by omega⟩).mpr (by dsimp; omega), fun hv0 ↦ ?_⟩
        have hlt := (hv_mem ⟨0, by omega⟩).mp hv0
        dsimp only [σ] at hlt
        simp only [ite_true] at hlt
        exact lt_irrefl r hlt
      have hne_onlyRight : configOnlyRight (List.ofFn f : Multiset _)
          (⟨u, hu_sup⟩ : (H₁ ⊔ H₂).verts) ⟨v, hv_sup⟩ ≠ 0 := by
        refine Multiset.ne_zero_iff_exists_mem.mpr ⟨f ⟨r, by omega⟩, ?_⟩
        rw [mem_configOnlyRight]
        refine ⟨Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨⟨r, by omega⟩, rfl⟩),
          fun hu0 ↦ ?_, (hv_mem ⟨r, by omega⟩).mpr ?_⟩
        · have hlt := (hu_mem ⟨r, by omega⟩).mp hu0
          exact lt_irrefl r hlt
        · dsimp only [σ]
          have hr0 : r ≠ 0 := by omega
          simp only [hr0, ↓reduceIte]
          exact Nat.lt_of_lt_of_le (by omega) hr2_ge
      have hne_both : configBoth (List.ofFn f : Multiset _)
          (⟨u, hu_sup⟩ : (H₁ ⊔ H₂).verts) ⟨v, hv_sup⟩ ≠ 0 := by
        refine Multiset.ne_zero_iff_exists_mem.mpr ⟨f ⟨1, by omega⟩, ?_⟩
        rw [mem_configBoth]
        refine ⟨Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨⟨1, by omega⟩, rfl⟩),
          (hu_mem ⟨1, by omega⟩).mpr (by dsimp; omega), (hv_mem ⟨1, by omega⟩).mpr ?_⟩
        dsimp only [σ]
        have hr1 : r ≠ 1 := by omega
        have h10 : (1 : ℕ) ≠ 0 := by omega
        simp only [h10, ↓reduceIte, hr1.symm]
        exact hr2_ge
      exact ⟨fun h ↦ huv (congrArg Subtype.val h), hcfg_sup, hcov_u, hcov_v,
        hne_onlyLeft, hne_onlyRight, hne_both⟩
    have hverts : (H₁ ⊔ H₂).verts = (internalSupport p)ᶜ :=
      verts_sup_eq_compl_internalSupport_of_oriented hsup hH₁_p hH₂_p
    exact admitsConfig_of_admitsXYNice_subgraph hbin.1 hverts ⟨_, hnice⟩

/-- Every `(H₁, H₂)`-dumbbell whose right plate subgraph `H₂` has minimum degree at least `2`
and whose plates admit `(2r + 1, r)`- and `(2k + 1, k)`-configurations (`r ≥ k ≥ 2`) admits a
`(2r + 1, r)`-configuration (generalizing the symmetric assumption on `H₁`). -/
theorem admitsConfig_of_isDumbbellSubgraphs {V : Type*} [Finite V] {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} (hd : IsDumbbellSubgraphs G H₁ H₂)
    (hdeg₂ : ∀ y : H₂.verts, 2 ≤ (H₂.coe.neighborSet y).ncard)
    {r k : ℕ} (hk : 2 ≤ k) (hkr : k ≤ r)
    (hH₁ : AdmitsConfig H₁.coe (2 * r + 1) r)
    (hH₂ : AdmitsConfig H₂.coe (2 * k + 1) k) :
    AdmitsConfig G (2 * r + 1) r :=
  admitsConfig_of_isDumbbellSubgraphs_aux hd hdeg₂ hk hkr hH₁ hH₂

/-- Abstract-plate version of `admitsConfig_of_isDumbbellSubgraphs`: if `G` is a `(K₁, K₂)`-dumbbell
where `K₂` has minimum degree at least `2` and `K₁`, `K₂` admit `(2r + 1, r)`- and
`(2k + 1, k)`-configurations (`r ≥ k ≥ 2`), then `G` admits a `(2r + 1, r)`-configuration. -/
theorem admitsConfig_of_isDumbbell {V W₁ W₂ : Type*} [Finite V] {G : SimpleGraph V}
    {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂} (hd : IsDumbbell G K₁ K₂)
    (hdeg₂ : ∀ y : W₂, 2 ≤ (K₂.neighborSet y).ncard)
    {r k : ℕ} (hk : 2 ≤ k) (hkr : k ≤ r)
    (hK₁ : AdmitsConfig K₁ (2 * r + 1) r)
    (hK₂ : AdmitsConfig K₂ (2 * k + 1) k) :
    AdmitsConfig G (2 * r + 1) r := by
  obtain ⟨H₁, H₂, hdsub, ⟨e₁⟩, ⟨e₂⟩⟩ := hd
  refine admitsConfig_of_isDumbbellSubgraphs hdsub (fun y ↦ ?_) hk hkr
    ((admitsConfig_iff_of_iso e₁ (2 * r + 1) r).mpr hK₁)
    ((admitsConfig_iff_of_iso e₂ (2 * k + 1) k).mpr hK₂)
  have himg : e₂ '' H₂.coe.neighborSet y = K₂.neighborSet (e₂ y) := by
    ext z
    simp only [Set.mem_image, mem_neighborSet]
    refine ⟨fun ⟨w, hw, hweq⟩ ↦ hweq ▸ (e₂.map_rel_iff.mpr hw), fun hz ↦ ?_⟩
    refine ⟨e₂.symm z, ?_, e₂.apply_symm_apply z⟩
    rw [← e₂.map_rel_iff, e₂.apply_symm_apply]
    exact hz
  have hcard_eq : (H₂.coe.neighborSet y).ncard = (K₂.neighborSet (e₂ y)).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ e₂.injective]
  rw [hcard_eq]
  exact hdeg₂ (e₂ y)

/-! ### 2. $2$-Connected Graphs Not Isomorphic to $C_4$ -/

private lemma two_lt_fracDomaticNumber_of_iso_cycleGraph_ne_four
    {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn3 : 3 ≤ n) (hn4 : n ≠ 4) (e : Nonempty (G ≃g cycleGraph n)) :
    2 < fracDomaticNumber G := by
  obtain ⟨e₀⟩ := e
  rw [fracDomaticNumber_eq_of_iso e₀]
  exact two_lt_fracDomaticNumber_cycleGraph hn3 hn4

private def k22IsoC4 : completeBipartiteGraph (Fin 2) (Fin 2) ≃g cycleGraph 4 where
  toFun
    | .inl 0 => 0
    | .inr 0 => 1
    | .inl 1 => 2
    | .inr 1 => 3
  invFun
    | 0 => .inl 0
    | 1 => .inr 0
    | 2 => .inl 1
    | 3 => .inr 1
  left_inv x := by rcases x with a | b <;> [fin_cases a; fin_cases b] <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {x y} := by
    rw [cycleGraph_adj, completeBipartiteGraph_adj]
    rcases x with a | b <;> rcases y with c | d <;>
      first
      | (fin_cases a <;> fin_cases c <;> decide)
      | (fin_cases a <;> fin_cases d <;> decide)
      | (fin_cases b <;> fin_cases c <;> decide)
      | (fin_cases b <;> fin_cases d <;> decide)

/-- Every finite `2`-vertex-connected graph `G` not isomorphic to `cycleGraph 4` satisfies
`2 < fracDomaticNumber G`. -/
theorem two_lt_fracDomaticNumber_of_isVertexConnected_two
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hnc4 : IsEmpty (G ≃g cycleGraph 4)) :
    2 < fracDomaticNumber G := by
  classical
  have hcard3 : 3 ≤ Nat.card V := h2.add_one_le_natCard
  have : Nonempty V := Finite.card_pos_iff.mp (by omega)
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hall4 : ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length = 4
  · obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
    obtain ⟨c₀, hc₀⟩ :=
      exists_isCycle_of_two_le_isEdgeReachable huv₀ le_rfl (h2.isEdgeConnected u₀ v₀)
    have hcard4 : 4 ≤ Nat.card V :=
      four_le_natCard_of_isCycle_length_eq_four hc₀ (hall4 u₀ c₀ hc₀)
    obtain ⟨e_bip⟩ := nonempty_iso_completeBipartiteGraph_of_isVertexConnected_two h2 hcard4 hall4
    have hne4 : Nat.card V ≠ 4 := by
      intro h4
      rw [h4] at e_bip
      exact hnc4.false (k22IsoC4.comp e_bip)
    have hp3 : 3 ≤ Nat.card V - 2 := by omega
    rw [fracDomaticNumber_eq_of_iso e_bip]
    exact two_lt_fracDomaticNumber_completeBipartiteGraph_two hp3
  · push Not at hall4
    obtain ⟨u₀, c₀, hc₀, hc₀_ne4⟩ := hall4
    obtain ⟨d, hd, hinit⟩ := h2.exists_isOpen_earDecomposition_initial_eq c₀ hc₀
    have hfd_init : 2 < fracDomaticNumber d.initial.coe := by
      have : Nonempty c₀.toSubgraph.verts := ⟨⟨u₀, c₀.start_mem_verts_toSubgraph⟩⟩
      obtain ⟨hn3, ⟨e_cyc⟩⟩ := nonempty_iso_cycleGraph_of_isCycle hc₀
      have hfd_c := two_lt_fracDomaticNumber_of_iso_cycleGraph_ne_four hn3 hc₀_ne4 ⟨e_cyc⟩
      exact hinit ▸ hfd_c
    have htop_fd : ∀ i : Fin (d.length + 1),
        2 < fracDomaticNumber (d.subgraphAfter i).coe := by
      intro i
      refine d.subgraphAfter_induction (P := fun K ↦ 2 < fracDomaticNumber K.coe)
        hfd_init (fun j ih ↦ ?_) i
      let e : G.Ear (d.subgraphAfter j.castSucc) := d.earAt j
      have he_open : e.kind = .«open» := hd.earAt_kind_eq_open j
      obtain ⟨x₀, y₀, x, y, p, hx₀y₀, hxy, hbin, hstep⟩ :=
        exists_isBinaryPath_admitsXYNice_of_open_ear e he_open
      have : Nonempty (d.subgraphAfter j.castSucc).verts := ⟨x₀⟩
      obtain ⟨k₀, _, hk₀⟩ := exists_forall_admitsConfig_two_mul_add_one _ ih
      obtain ⟨r, hr1, _, hnice_H⟩ := exists_admitsXYNice_of_admitsConfig hx₀y₀ (hk₀ k₀ le_rfl)
      have hnice_K := hstep r hnice_H
      have hadm_adj : AdmitsConfig e.adjoin.coe (2 * r + 1) r :=
        admitsConfig_of_admitsXYNice_of_isBinaryPath hbin hxy hnice_K
      have : Nonempty e.adjoin.verts := ⟨⟨x₀.1, e.le_adjoin.1 x₀.2⟩⟩
      have hr_pos : 1 ≤ r := hr1
      have hlt2 : (2 : ℝ) < (2 * (r : ℝ) + 1) / (r : ℝ) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have hle := hadm_adj.div_le_fracDomaticNumber
      push_cast at hle
      exact lt_of_lt_of_le hlt2 hle
    have htop_lt := htop_fd (Fin.last d.length)
    rw [d.subgraphAfter_last] at htop_lt
    exact (fracDomaticNumber_eq_of_iso Subgraph.topIso).symm ▸ htop_lt

/-! ### 3. Main Theorem and Fractional Domatic `= 2` Characterization -/

private lemma connected_ncard_ge_two_not_iso_cycleGraph_four
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    (hnc4 : IsEmpty (G ≃g cycleGraph 4)) :
    2 < fracDomaticNumber G := by
  classical
  have hstrong : ∀ n : ℕ, ∀ (W : Type _) [Finite W] (H : SimpleGraph W),
      Nat.card W = n → H.Connected → (∀ w : W, 2 ≤ (H.neighborSet w).ncard) →
      IsEmpty (H ≃g cycleGraph 4) → 2 < fracDomaticNumber H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ H hn hconn' hdeg' hnc4'
      rcases isVertexConnected_two_or_exists_isDumbbellSubgraphs hconn' hdeg' with h2 |
          ⟨H₁, H₂, hdumb, hc₁, hc₂, hd₁, hd₂⟩
      · exact two_lt_fracDomaticNumber_of_isVertexConnected_two h2 hnc4'
      · have hcard1_lt : Nat.card H₁.verts < n := by
          rw [← hn]
          refine hdumb.natCard_verts_left_lt ?_
          obtain ⟨y₀, hy₀⟩ := hc₂.nonempty
          let y₀' : H₂.verts := ⟨y₀, hy₀⟩
          have hsub : insert y₀' (H₂.coe.neighborSet y₀') ⊆ Set.univ := Set.subset_univ _
          have hnc := Set.ncard_le_ncard hsub Set.finite_univ
          have hnot₂ : y₀' ∉ H₂.coe.neighborSet y₀' := fun hmem ↦ (H₂.coe.ne_of_adj hmem) rfl
          rw [Set.ncard_insert_of_notMem hnot₂ (Set.toFinite _), Set.ncard_univ] at hnc
          have h2 := hd₂ y₀'
          omega
        have hcard2_lt : Nat.card H₂.verts < n := by
          rw [← hn]
          refine hdumb.natCard_verts_right_lt ?_
          obtain ⟨x₀, hx₀⟩ := hc₁.nonempty
          let x₀' : H₁.verts := ⟨x₀, hx₀⟩
          have hsub : insert x₀' (H₁.coe.neighborSet x₀') ⊆ Set.univ := Set.subset_univ _
          have hnc := Set.ncard_le_ncard hsub Set.finite_univ
          have hnot₁ : x₀' ∉ H₁.coe.neighborSet x₀' := fun hmem ↦ (H₁.coe.ne_of_adj hmem) rfl
          rw [Set.ncard_insert_of_notMem hnot₁ (Set.toFinite _), Set.ncard_univ] at hnc
          have h2 := hd₁ x₀'
          omega
        by_cases h1_c4 : Nonempty (H₁.coe ≃g cycleGraph 4) <;>
            by_cases h2_c4 : Nonempty (H₂.coe ≃g cycleGraph 4)
        · have hd_c4 : IsDumbbell H (cycleGraph 4) (cycleGraph 4) :=
            ⟨H₁, H₂, hdumb, h1_c4, h2_c4⟩
          have hadm := admitsConfig_seven_three_of_isDumbbell_cycleGraph_four hd_c4
          have : Nonempty W := hconn'.nonempty
          exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < (7 : ℕ) / (3 : ℕ))
            hadm.div_le_fracDomaticNumber
        · have h2_not : IsEmpty (H₂.coe ≃g cycleGraph 4) := not_nonempty_iff.mp h2_c4
          have hfd₂ : 2 < fracDomaticNumber H₂.coe :=
            ih (Nat.card H₂.verts) hcard2_lt H₂.verts H₂.coe rfl hc₂.coe hd₂ h2_not
          have : Nonempty H₂.verts := hc₂.nonempty.to_subtype
          obtain ⟨k₀, _, hk₀⟩ := exists_forall_admitsConfig_two_mul_add_one H₂.coe hfd₂
          let k := max k₀ 3
          have hk3 : 3 ≤ k := le_max_right _ _
          have hH₂_adm : AdmitsConfig H₂.coe (2 * k + 1) k := hk₀ k (le_max_left _ _)
          have hd_c4h : IsDumbbell H (cycleGraph 4) H₂.coe :=
            ⟨H₁, H₂, hdumb, h1_c4, ⟨Iso.refl⟩⟩
          have hadm := admitsConfig_of_isDumbbell_cycleGraph_four_left hd_c4h hk3 hH₂_adm
          have : Nonempty W := hconn'.nonempty
          have hlt2 : (2 : ℝ) < (2 * (k : ℝ) + 1) / (k : ℝ) := by
            rw [lt_div_iff₀ (by positivity)]; linarith
          have hle := hadm.div_le_fracDomaticNumber
          push_cast at hle
          exact lt_of_lt_of_le hlt2 hle
        · have h1_not : IsEmpty (H₁.coe ≃g cycleGraph 4) := not_nonempty_iff.mp h1_c4
          have hfd₁ : 2 < fracDomaticNumber H₁.coe :=
            ih (Nat.card H₁.verts) hcard1_lt H₁.verts H₁.coe rfl hc₁.coe hd₁ h1_not
          have : Nonempty H₁.verts := hc₁.nonempty.to_subtype
          obtain ⟨k₀, _, hk₀⟩ := exists_forall_admitsConfig_two_mul_add_one H₁.coe hfd₁
          let k := max k₀ 3
          have hk3 : 3 ≤ k := le_max_right _ _
          have hH₁_adm : AdmitsConfig H₁.coe (2 * k + 1) k := hk₀ k (le_max_left _ _)
          have hd_hc4 : IsDumbbell H H₁.coe (cycleGraph 4) :=
            ⟨H₁, H₂, hdumb, ⟨Iso.refl⟩, h2_c4⟩
          have hadm := admitsConfig_of_isDumbbell_cycleGraph_four_right hd_hc4 hk3 hH₁_adm
          have : Nonempty W := hconn'.nonempty
          have hlt2 : (2 : ℝ) < (2 * (k : ℝ) + 1) / (k : ℝ) := by
            rw [lt_div_iff₀ (by positivity)]; linarith
          have hle := hadm.div_le_fracDomaticNumber
          push_cast at hle
          exact lt_of_lt_of_le hlt2 hle
        · have h1_not : IsEmpty (H₁.coe ≃g cycleGraph 4) := not_nonempty_iff.mp h1_c4
          have h2_not : IsEmpty (H₂.coe ≃g cycleGraph 4) := not_nonempty_iff.mp h2_c4
          have hfd₁ : 2 < fracDomaticNumber H₁.coe :=
            ih (Nat.card H₁.verts) hcard1_lt H₁.verts H₁.coe rfl hc₁.coe hd₁ h1_not
          have hfd₂ : 2 < fracDomaticNumber H₂.coe :=
            ih (Nat.card H₂.verts) hcard2_lt H₂.verts H₂.coe rfl hc₂.coe hd₂ h2_not
          have : Nonempty H₁.verts := hc₁.nonempty.to_subtype
          have : Nonempty H₂.verts := hc₂.nonempty.to_subtype
          obtain ⟨r₀, _, hr₀⟩ := exists_forall_admitsConfig_two_mul_add_one H₁.coe hfd₁
          obtain ⟨k₀, _, hk₀⟩ := exists_forall_admitsConfig_two_mul_add_one H₂.coe hfd₂
          let k := max k₀ 2
          let r := max r₀ k
          have hadm := admitsConfig_of_isDumbbellSubgraphs hdumb hd₂ (le_max_right _ _)
            (le_max_right _ _) (hr₀ r (le_max_left _ _)) (hk₀ k (le_max_left _ _))
          have : Nonempty W := hconn'.nonempty
          have hlt2 : (2 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) := by
            have hr2 : 2 ≤ r := (le_max_right k₀ 2).trans (le_max_right r₀ k)
            push_cast
            rw [lt_div_iff₀ (by positivity)]
            linarith
          have hle := hadm.div_le_fracDomaticNumber
          exact lt_of_lt_of_le hlt2 hle
  exact hstrong (Nat.card V) V G rfl hconn hdeg hnc4

/-- Every finite connected graph `G` with minimum degree at least `2` (in `ncard` form) that is
not isomorphic to `cycleGraph 4` has fractional domatic number strictly greater than `2`. -/
theorem two_lt_fracDomaticNumber_of_connected_minDegree_ge_two
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    (hnc4 : IsEmpty (G ≃g cycleGraph 4)) :
    2 < fracDomaticNumber G :=
  connected_ncard_ge_two_not_iso_cycleGraph_four hconn hdeg hnc4

/-- `SimpleGraph.minDegree` version of `two_lt_fracDomaticNumber_of_connected_minDegree_ge_two`. -/
theorem two_lt_fracDomaticNumber_of_connected_minDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : 2 ≤ G.minDegree)
    (hnc4 : IsEmpty (G ≃g cycleGraph 4)) :
    2 < fracDomaticNumber G := by
  refine two_lt_fracDomaticNumber_of_connected_minDegree_ge_two hconn (fun v ↦ ?_) hnc4
  have hncard : (G.neighborSet v).ncard = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
      Set.ncard_eq_toFinset_card']
  rw [hncard]
  exact hdeg.trans (G.minDegree_le_degree v)

/-- Strict lower-bound characterization: a nonempty finite graph `G` satisfies
`2 < fracDomaticNumber G` if and only if every vertex has degree at least `2` and no connected
component of `G` is isomorphic to `cycleGraph 4`. -/
theorem two_lt_fracDomaticNumber_iff {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    2 < fracDomaticNumber G ↔
      (∀ v : V, 2 ≤ (G.neighborSet v).ncard) ∧
      (∀ C : G.ConnectedComponent, IsEmpty (C.toSimpleGraph ≃g cycleGraph 4)) := by
  classical
  cases nonempty_fintype V
  constructor
  · intro hlt
    refine ⟨fun v ↦ ?_, fun C ↦ ?_⟩
    · have hle := fracDomaticNumber_le_ncard_neighborSet_add_one G v
      have hgt1 : (1 : ℝ) < ((G.neighborSet v).ncard : ℝ) := by linarith
      exact_mod_cast hgt1
    · refine ⟨fun e ↦ ?_⟩
      have hC_lt := (lt_fracDomaticNumber_iff_forall_connectedComponent G).mp hlt C
      rw [fracDomaticNumber_eq_of_iso e, fracDomaticNumber_cycleGraph_four] at hC_lt
      norm_num at hC_lt
  · rintro ⟨hdeg, hnc4⟩
    rw [lt_fracDomaticNumber_iff_forall_connectedComponent]
    intro C
    refine two_lt_fracDomaticNumber_of_connected_minDegree_ge_two
      C.connected_toSimpleGraph ?_ (hnc4 C)
    intro ⟨v, hv⟩
    have himg : Subtype.val '' C.toSimpleGraph.neighborSet ⟨v, hv⟩ = G.neighborSet v := by
      ext w
      simp only [Set.mem_image, mem_neighborSet, ConnectedComponent.toSimpleGraph_adj,
        Subtype.exists]
      refine ⟨fun ⟨u, hu, hadj, hueq⟩ ↦ hueq ▸ hadj, fun hvw ↦ ?_⟩
      have hw : w ∈ C := (C.mem_supp_congr_adj hvw).mp hv
      exact ⟨w, hw, hvw, rfl⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    exact hdeg v

/-- `SimpleGraph.minDegree` version of `two_lt_fracDomaticNumber_iff`. -/
theorem two_lt_fracDomaticNumber_iff_minDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 < fracDomaticNumber G ↔
      2 ≤ G.minDegree ∧
      (∀ C : G.ConnectedComponent, IsEmpty (C.toSimpleGraph ≃g cycleGraph 4)) := by
  have hdeg_iff : 2 ≤ G.minDegree ↔ ∀ v : V, 2 ≤ (G.neighborSet v).ncard := by
    have hncard : ∀ v : V, (G.neighborSet v).ncard = G.degree v := fun v ↦ by
      rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
        Set.ncard_eq_toFinset_card']
    simp only [hncard]
    exact ⟨fun h v ↦ h.trans (G.minDegree_le_degree v),
      fun h ↦ G.le_minDegree_of_forall_le_degree 2 h⟩
  rw [hdeg_iff]
  exact two_lt_fracDomaticNumber_iff G

/-- Main characterization theorem: a nonempty finite graph `G` without isolated vertices has
fractional domatic number `2` if and only if it contains a vertex of degree `1` or a connected
component isomorphic to `cycleGraph 4`. -/
theorem fracDomaticNumber_eq_two_iff {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hiso : ∀ v : V, ¬G.IsIsolated v) :
    fracDomaticNumber G = 2 ↔
      (∃ v : V, (G.neighborSet v).ncard = 1) ∨
      (∃ C : G.ConnectedComponent, Nonempty (C.toSimpleGraph ≃g cycleGraph 4)) := by
  have hge2 : 2 ≤ fracDomaticNumber G := two_le_fracDomaticNumber_of_forall_not_isIsolated hiso
  have hneq0 : ∀ v : V, (G.neighborSet v).ncard ≠ 0 := fun v h0 ↦ by
    have hempty : G.neighborSet v = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite (G.neighborSet v))).mp h0
    have h_is_iso : G.IsIsolated v := fun w hw ↦ by
      have : w ∈ G.neighborSet v := hw
      rw [hempty] at this
      exact this
    exact hiso v h_is_iso
  have hiff : fracDomaticNumber G = 2 ↔ ¬(2 < fracDomaticNumber G) := by
    constructor
    · intro h2; rw [h2]; norm_num
    · intro hnot; linarith
  rw [hiff, two_lt_fracDomaticNumber_iff G, not_and_or]
  push Not
  constructor
  · rintro (⟨v, hv⟩ | ⟨C, hc⟩)
    · have := hneq0 v
      exact Or.inl ⟨v, by omega⟩
    · exact Or.inr ⟨C, hc⟩
  · rintro (⟨v, hv⟩ | ⟨C, ⟨e⟩⟩)
    · exact Or.inl ⟨v, by omega⟩
    · exact Or.inr ⟨C, ⟨e⟩⟩

/-- `SimpleGraph.degree` version of `fracDomaticNumber_eq_two_iff`. -/
theorem fracDomaticNumber_eq_two_iff_degree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hiso : ∀ v : V, ¬G.IsIsolated v) :
    fracDomaticNumber G = 2 ↔
      (∃ v : V, G.degree v = 1) ∨
      (∃ C : G.ConnectedComponent, Nonempty (C.toSimpleGraph ≃g cycleGraph 4)) := by
  have hncard : ∀ v : V, (G.neighborSet v).ncard = G.degree v := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
      Set.ncard_eq_toFinset_card']
  simpa [hncard] using fracDomaticNumber_eq_two_iff G hiso

/-! ### 4. Benchmark Witnesses on Non-Degenerate Graphs -/

private lemma five_cycle_fracDomaticNumber : fracDomaticNumber (cycleGraph 5) = 5 / 2 := by
  rw [fracDomaticNumber_cycleGraph (by decide)]
  norm_num

private lemma four_cycle_fracDomaticNumber : fracDomaticNumber (cycleGraph 4) = 2 :=
  fracDomaticNumber_cycleGraph_four

private lemma k23_fracDomaticNumber_ge :
    (7 : ℝ) / 3 ≤ fracDomaticNumber (completeBipartiteGraph (Fin 2) (Fin 3)) :=
  seven_thirds_le_fracDomaticNumber_completeBipartiteGraph_two (by decide)

private def c4Bowtie : SimpleGraph (Fin 7) where
  Adj a b :=
    ((a = 0 ∨ a = 3) ∧ (b = 1 ∨ b = 2)) ∨ ((b = 0 ∨ b = 3) ∧ (a = 1 ∨ a = 2)) ∨
    ((a = 0 ∨ a = 6) ∧ (b = 4 ∨ b = 5)) ∨ ((b = 0 ∨ b = 6) ∧ (a = 4 ∨ a = 5))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

private instance : DecidableRel c4Bowtie.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma c4Bowtie_fracDomaticNumber_gt_two : 2 < fracDomaticNumber c4Bowtie := by
  have hconn : c4Bowtie.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : c4Bowtie.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : c4Bowtie.Adj 0 4)).trans (Adj.reachable (by decide))
  have hdeg : ∀ v : Fin 7, 2 ≤ (c4Bowtie.neighborSet v).ncard := by
    intro v
    have hncard : (c4Bowtie.neighborSet v).ncard = c4Bowtie.degree v := by
      rw [← c4Bowtie.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
        Set.ncard_eq_toFinset_card']
    rw [hncard]
    fin_cases v <;> decide
  have hnc4 : IsEmpty (c4Bowtie ≃g cycleGraph 4) := ⟨fun e ↦ by
    have hc := Fintype.card_congr e.toEquiv
    simp at hc⟩
  exact two_lt_fracDomaticNumber_of_connected_minDegree_ge_two hconn hdeg hnc4

end Papers.arxiv_2302_11668
