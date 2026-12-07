module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Christian
   Reiher, "The next case of Andrásfai's conjecture", arXiv:2308.06070,
   https://arxiv.org/abs/2308.06070, DOI: https://doi.org/10.1016/j.jctb.2024.12.010. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06070.Defs
public import Papers.arxiv_2308_06070.Moulds
public import Papers.arxiv_2308_06070.FortressTricks
public import Papers.arxiv_2308_06070.PentagonMould

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Elimination of Pentagon Imprints

Formalization of the elimination of `andrasfaiGraph 2`-imprints in minimal counterexamples from
Tomasz Łuczak, Joanna Polcyn, and Christian Reiher, *The next case of Andrásfai's conjecture*
(`arXiv:2308.06070`), proven under standard Lean axioms:
- `not_nonempty_imprint_andrasfaiGraph_two`: for a minimal counterexample `(n, s)`, no extremal
  graph `G ∈ 𝔈(n, s)` admits an imprint of `andrasfaiGraph 2`.
-/

public section

namespace Papers.arxiv_2308_06070

open Finset SimpleGraph PaperLib

/-! ### Pentagon Symmetry, Zykov Transfer, and Mould Helpers -/

/-- Symmetry helper for negated disjointness. -/
private theorem not_disjoint_symm {V : Type*} {A B : Finset V} (h : ¬ Disjoint A B) :
    ¬ Disjoint B A := fun hd ↦ h hd.symm

/-- Reflection automorphism of `andrasfaiGraph 2` fixing `2`, swapping `0 ↔ 4` and `1 ↔ 3`. -/
private def andrasfaiGraphTwoReflectIso :
    SimpleGraph.andrasfaiGraph 2 ≃g SimpleGraph.andrasfaiGraph 2 where
  toFun v := ⟨(4 - v.val) % 5, Nat.mod_lt _ (by decide)⟩
  invFun v := ⟨(4 - v.val) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv v := by fin_cases v <;> decide
  right_inv v := by fin_cases v <;> decide
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide

/-- Relabelling a mould along an automorphism of the pattern graph `H`. -/
private def Mould.relabel {V W : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    {H : SimpleGraph W} (M : Mould G s H) (e : H ≃g H) : Mould G s H where
  φ := M.φ.comp e.toEmbedding
  ψ x := M.ψ (e x)
  ψ_isNIndepSet x := M.ψ_isNIndepSet (e x)
  adj_φ_ψ x := M.adj_φ_ψ (e x)

/-- Preserving independence of `X` under `genZykovSymm G A B` when `X` is disjoint from `A` or `B`.
-/
private theorem isIndepSet_genZykovSymm_of_disjoint {V : Type*} {G : SimpleGraph V}
    {A B X : Finset V} (hAB : Disjoint A B) (hX : G.IsIndepSet (X : Set V))
    (hdisj : Disjoint A X ∨ Disjoint B X) :
    (G.genZykovSymm (A : Set V) (B : Set V)).IsIndepSet (X : Set V) := by
  have hAB' : Disjoint (A : Set V) (B : Set V) := Finset.disjoint_coe.mpr hAB
  intro u hu v hv huv hadj
  rw [SimpleGraph.genZykovSymm_adj_of_disjoint hAB'] at hadj
  rcases hadj with ⟨_, _, hadj'⟩ | ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · exact hX hu hv huv hadj'
  · rcases hdisj with hAX | hBX
    · exact Finset.disjoint_left.mp hAX huA hu
    · exact Finset.disjoint_left.mp hBX hvB hv
  · rcases hdisj with hAX | hBX
    · exact Finset.disjoint_left.mp hAX hvA hv
    · exact Finset.disjoint_left.mp hBX huB hu

/-- If `G' = G.genZykovSymm A B` has `G'.indepNum ≤ s`, `Disjoint A B`, `X` is independent of size
`s` in `G`, and `Disjoint A X`, then `B ⊆ X`. -/
private theorem subset_of_genZykovSymm_disjoint {V : Type*} [Finite V]
    {G : SimpleGraph V} {s : ℕ} {A B X : Finset V} (hAB : Disjoint A B)
    (hind' : (G.genZykovSymm (A : Set V) (B : Set V)).indepNum ≤ s)
    (hX : G.IsNIndepSet s X) (hAX : Disjoint A X) : B ⊆ X := by
  classical
  have hAB' : Disjoint (A : Set V) (B : Set V) := Finset.disjoint_coe.mpr hAB
  have hX' := isIndepSet_genZykovSymm_of_disjoint hAB hX.1 (Or.inl hAX)
  have hunion : (G.genZykovSymm (A : Set V) (B : Set V)).IsIndepSet ((B ∪ X : Finset V) : Set V) :=
    by
    intro u hu v hv huv hadj
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
    rcases hu with huB | huX <;> rcases hv with hvB | hvX
    · exact G.isIndepSet_genZykovSymm_right hAB' huB hvB huv hadj
    · have hv_mem : v ∈ (G.genZykovSymm (A : Set V) (B : Set V)).neighborSet u := hadj
      rw [SimpleGraph.neighborSet_genZykovSymm_of_mem_right hAB' huB, Finset.mem_coe] at hv_mem
      exact Finset.disjoint_left.mp hAX hv_mem hvX
    · have hu_mem : u ∈ (G.genZykovSymm (A : Set V) (B : Set V)).neighborSet v := hadj.symm
      rw [SimpleGraph.neighborSet_genZykovSymm_of_mem_right hAB' hvB, Finset.mem_coe] at hu_mem
      exact Finset.disjoint_left.mp hAX hu_mem huX
    · exact hX' huX hvX huv hadj
  have hcard_le : (B ∪ X).card ≤ X.card := by
    rw [hX.card_eq]
    exact hunion.card_le_indepNum.trans hind'
  have heq : X = B ∪ X := Finset.eq_of_subset_of_card_le Finset.subset_union_right hcard_le
  intro b hb
  rw [heq]
  exact Finset.mem_union_left X hb

/-- Preserving complete bipartite adjacency `K(X, Y) ⊆ E(G)` under `G.genZykovSymm A B`. -/
private theorem adj_genZykovSymm_of_forall_adj {V : Type*} {G : SimpleGraph V}
    {A B X Y : Finset V} (hAB : Disjoint A B) (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y)
    (h1 : Disjoint B X ∨ Y ⊆ A) (h2 : Disjoint B Y ∨ X ⊆ A) :
    ∀ x ∈ X, ∀ y ∈ Y, (G.genZykovSymm (A : Set V) (B : Set V)).Adj x y := by
  have hAB' : Disjoint (A : Set V) (B : Set V) := Finset.disjoint_coe.mpr hAB
  intro x hx y hy
  rw [SimpleGraph.genZykovSymm_adj_of_disjoint hAB']
  by_cases hxB : x ∈ B
  · rcases h1 with hBX | hYA
    · exact absurd hxB (Finset.disjoint_right.mp hBX hx)
    · exact Or.inr (Or.inr ⟨hxB, hYA hy⟩)
  · by_cases hyB : y ∈ B
    · rcases h2 with hBY | hXA
      · exact absurd hyB (Finset.disjoint_right.mp hBY hy)
      · exact Or.inr (Or.inl ⟨hXA hx, hyB⟩)
    · exact Or.inl ⟨hxB, hyB, hXY x hx y hy⟩

/-- Three pairwise disjoint `s`-element sets cannot fit inside `V` when `|V| < 3 * s`. -/
private theorem not_disjoint_of_common_disjoint {V : Type*} [Fintype V] {s : ℕ}
    (h3s : Fintype.card V < 3 * s) {X Y Z : Finset V}
    (hX : X.card = s) (hY : Y.card = s) (hZ : Z.card = s)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) : ¬ Disjoint Y Z := by
  classical
  intro hYZ
  have h1 : Disjoint (X ∪ Y) Z := Finset.disjoint_union_left.mpr ⟨hXZ, hYZ⟩
  have hcard : (X ∪ Y ∪ Z).card = 3 * s := by
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hXY, hX, hY, hZ]
    omega
  have hle : (X ∪ Y ∪ Z).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- From a maximum bipartite matching `M` between `(A₆ ∪ A₇)ᶜ` and `A₇`, extract a subset `B₆` of
`A₇ \ M.verts` of cardinality `3 * s - |V|`. -/
private theorem exists_subset_sdiff_verts_of_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ} {A₆ A₇ : Finset V} (hd67 : Disjoint A₆ A₇)
    (hA₆ : A₆.card = s) (hA₇ : A₇.card = s) (h2s : 2 * s ≤ Fintype.card V)
    {M : G.Subgraph}
    (hM : M.IsMaxBipartiteMatchingBetween (((A₆ ∪ A₇ : Finset V) : Set V)ᶜ) (A₇ : Set V)) :
    ∃ B₆ : Finset V, B₆ ⊆ A₇ ∧ (B₆ : Set V) ⊆ (A₇ : Set V) \ M.verts ∧
      B₆.card = 3 * s - Fintype.card V := by
  classical
  set n : ℕ := Fintype.card V
  let R : Set V := ((A₆ ∪ A₇ : Finset V) : Set V)ᶜ
  have hMB := hM.isBipartiteMatchingBetween
  have hcard_R : R.ncard = n - 2 * s := by
    have hfin : (Finset.univ \ (A₆ ∪ A₇)).card = n - 2 * s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_union_of_disjoint hd67, hA₆, hA₇]
      omega
    have hset : R = ((Finset.univ \ (A₆ ∪ A₇) : Finset V) : Set V) := by
      ext v
      simp [R]
    rw [hset, Set.ncard_coe_finset, hfin]
  have hM_le : (M.verts ∩ (A₇ : Set V)).ncard ≤ n - 2 * s := by
    rw [hMB.ncard_verts_inter_right, ← hcard_R]
    exact hMB.ncard_edgeSet_le_left
  let U : Finset V := A₇.filter (· ∉ M.verts)
  have hU_coe : (U : Set V) = (A₇ : Set V) \ M.verts := by
    ext v
    simp [U]
  have hsplit : (A₇ : Set V) \ M.verts ∪ (M.verts ∩ (A₇ : Set V)) = (A₇ : Set V) := by
    ext v
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    by_cases hv : v ∈ M.verts <;> simp [hv]
  have hdisj_s : Disjoint ((A₇ : Set V) \ M.verts) (M.verts ∩ (A₇ : Set V)) := by
    rw [Set.disjoint_left]
    intro v h1 h2
    exact h1.2 h2.1
  have hadd : ((A₇ : Set V) \ M.verts).ncard + (M.verts ∩ (A₇ : Set V)).ncard = s := by
    rw [← Set.ncard_union_eq hdisj_s (Set.toFinite _) (Set.toFinite _), hsplit,
      Set.ncard_coe_finset, hA₇]
  have hU_card : 3 * s - n ≤ U.card := by
    rw [← Set.ncard_coe_finset, hU_coe]
    omega
  obtain ⟨B₆, hB₆_sub_U, hB₆_card⟩ := Finset.exists_subset_card_eq hU_card
  refine ⟨B₆, hB₆_sub_U.trans (Finset.filter_subset _ _), ?_, hB₆_card⟩
  intro v hv
  have hvU := Finset.mem_filter.mp (hB₆_sub_U hv)
  exact ⟨hvU.1, hvU.2⟩

/-- Single-pair wrapper for Fact 2.6: if `K(X, BX) ⊆ E(G)` with `|X| = s` and `|BX| = 3s - n`,
then for any independent set `Y` of size `s`, `BX ⊆ Y ↔ Disjoint X Y`. -/
private theorem pair_subset_iff_disjoint {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hG : G.IsRamseyTuranExtremal 3 s) (h3s : Fintype.card V < 3 * s)
    {X BX Y : Finset V} (hX : G.IsNIndepSet s X)
    (hBX : G.IsNIndepSet (3 * s - Fintype.card V) BX)
    (hadj : ∀ a ∈ X, ∀ b ∈ BX, G.Adj a b) (hY : G.IsNIndepSet s Y) :
    BX ⊆ Y ↔ Disjoint X Y := by
  obtain ⟨hcf, hind, -⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  let M : Mould G s (⊥ : SimpleGraph (Fin 1)) :=
    { φ :=
        { toFun := fun _ ↦ ⟨X, hX⟩
          inj' := fun i j _ ↦ Subsingleton.elim i j
          map_rel_iff' := fun {i j} ↦ by
            have : i = j := Subsingleton.elim i j
            subst this
            simp }
      ψ := fun _ ↦ BX
      ψ_isNIndepSet := fun _ ↦ hBX
      adj_φ_ψ := fun _ ↦ hadj }
  exact M.ψ_subset_iff_disjoint_φ hcf hind h3s ⟨Y, hY⟩ 0

/-- Single-pair corollary of Fact 2.6: if `¬ Disjoint X Y`, then `Disjoint Y BX`. -/
private theorem pair_disjoint_of_not_disjoint {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hG : G.IsRamseyTuranExtremal 3 s) (h3s : Fintype.card V < 3 * s)
    {X BX Y : Finset V} (hX : G.IsNIndepSet s X)
    (hBX : G.IsNIndepSet (3 * s - Fintype.card V) BX)
    (hadj : ∀ a ∈ X, ∀ b ∈ BX, G.Adj a b) (hY : G.IsNIndepSet s Y)
    (hnot : ¬ Disjoint X Y) : Disjoint Y BX := by
  classical
  obtain ⟨hcf, hind, -⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  let M : Mould G s (⊥ : SimpleGraph (Fin 1)) :=
    { φ :=
        { toFun := fun _ ↦ ⟨X, hX⟩
          inj' := fun i j _ ↦ Subsingleton.elim i j
          map_rel_iff' := fun {i j} ↦ by
            have : i = j := Subsingleton.elim i j
            subst this
            simp }
      ψ := fun _ ↦ BX
      ψ_isNIndepSet := fun _ ↦ hBX
      adj_φ_ψ := fun _ ↦ hadj }
  have hnot_ne : ¬ (BX ∩ Y).Nonempty := by
    rwa [M.inter_ψ_nonempty_iff_disjoint_φ hcf hind h3s ⟨Y, hY⟩ 0]
  rw [Finset.not_nonempty_iff_eq_empty, Finset.inter_comm, ← Finset.disjoint_iff_inter_eq_empty]
    at hnot_ne
  exact hnot_ne

/-- Helper invoking Fact 4.2 (`Mould.exists_adj_of_edge_triple`) for three distinct mould pairs. -/
private theorem exists_disjoint_of_edge_triple {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hlo : 4 * Fintype.card V < 11 * s) (hG : G.IsRamseyTuranExtremal 3 s)
    {U V' X₁ X₂ X₃ B₁ B₂ B₃ : Finset V}
    (hU : G.IsNIndepSet s U) (hV' : G.IsNIndepSet s V') (hUV : Disjoint U V')
    (hX₁ : G.IsNIndepSet s X₁) (hX₂ : G.IsNIndepSet s X₂) (hX₃ : G.IsNIndepSet s X₃)
    (hB₁ : G.IsNIndepSet (3 * s - Fintype.card V) B₁)
    (hB₂ : G.IsNIndepSet (3 * s - Fintype.card V) B₂)
    (hB₃ : G.IsNIndepSet (3 * s - Fintype.card V) B₃)
    (hK₁ : ∀ a ∈ X₁, ∀ b ∈ B₁, G.Adj a b)
    (hK₂ : ∀ a ∈ X₂, ∀ b ∈ B₂, G.Adj a b)
    (hK₃ : ∀ a ∈ X₃, ∀ b ∈ B₃, G.Adj a b)
    (h12 : X₁ ≠ X₂) (h13 : X₁ ≠ X₃) (h23 : X₂ ≠ X₃) :
    Disjoint U X₁ ∨ Disjoint U X₂ ∨ Disjoint U X₃ ∨
      Disjoint V' X₁ ∨ Disjoint V' X₂ ∨ Disjoint V' X₃ := by
  have hs_pos : 0 < s := by omega
  let f : Fin 3 → { X : Finset V // G.IsNIndepSet s X } :=
    ![⟨X₁, hX₁⟩, ⟨X₂, hX₂⟩, ⟨X₃, hX₃⟩]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hval
    · rfl
    · exact absurd hval h12
    · exact absurd hval h13
    · exact absurd hval.symm h12
    · rfl
    · exact absurd hval h23
    · exact absurd hval.symm h13
    · exact absurd hval.symm h23
    · rfl
  let M : Mould G s ((fortress G s).comap f) :=
    { φ :=
        { toFun := f
          inj' := hf_inj
          map_rel_iff' := Iff.rfl }
      ψ := ![B₁, B₂, B₃]
      ψ_isNIndepSet := fun i ↦ by fin_cases i <;> simpa using ‹_›
      adj_φ_ψ := fun i ↦ by
        fin_cases i
        · exact hK₁
        · exact hK₂
        · exact hK₃ }
  have hres := M.exists_adj_of_edge_triple hlo hG
    (X := ⟨U, hU⟩) (Y := ⟨V', hV'⟩) ((fortress_adj_iff_disjoint hs_pos).mpr hUV)
    (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  simp only [M, f, fortress_adj_iff_disjoint hs_pos] at hres
  exact hres

/-- Helper invoking Fact 4.3 (`Mould.exists_adj_of_claw_mould`) for a claw with centre `(X, BX)`
and three distinct leaves `(Y₁, BY₁), (Y₂, BY₂), (Y₃, BY₃)`. -/
private theorem exists_disjoint_of_claw {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hlo : 4 * Fintype.card V < 11 * s) (hG : G.IsRamseyTuranExtremal 3 s)
    {X BX Y₁ BY₁ Y₂ BY₂ Y₃ BY₃ Z : Finset V}
    (hX : G.IsNIndepSet s X) (hY₁ : G.IsNIndepSet s Y₁)
    (hY₂ : G.IsNIndepSet s Y₂) (hY₃ : G.IsNIndepSet s Y₃)
    (hBX : G.IsNIndepSet (3 * s - Fintype.card V) BX)
    (hBY₁ : G.IsNIndepSet (3 * s - Fintype.card V) BY₁)
    (hBY₂ : G.IsNIndepSet (3 * s - Fintype.card V) BY₂)
    (hBY₃ : G.IsNIndepSet (3 * s - Fintype.card V) BY₃)
    (hKX : ∀ a ∈ X, ∀ b ∈ BX, G.Adj a b)
    (hKY₁ : ∀ a ∈ Y₁, ∀ b ∈ BY₁, G.Adj a b)
    (hKY₂ : ∀ a ∈ Y₂, ∀ b ∈ BY₂, G.Adj a b)
    (hKY₃ : ∀ a ∈ Y₃, ∀ b ∈ BY₃, G.Adj a b)
    (hXY₁ : Disjoint X Y₁) (hXY₂ : Disjoint X Y₂) (hXY₃ : Disjoint X Y₃)
    (h12 : Y₁ ≠ Y₂) (h13 : Y₁ ≠ Y₃) (h23 : Y₂ ≠ Y₃)
    (hZ : G.IsNIndepSet s Z) :
    Disjoint Z X ∨ Disjoint Z Y₁ ∨ Disjoint Z Y₂ ∨ Disjoint Z Y₃ := by
  classical
  have h3s : Fintype.card V < 3 * s := by omega
  have hs_pos : 0 < s := by omega
  have hne_of_disj : ∀ {A B : Finset V}, A.card = s → Disjoint A B → A ≠ B := by
    intro A B hA hAB heq
    subst heq
    have : A = ∅ := disjoint_self.mp hAB
    rw [this, Finset.card_empty] at hA
    omega
  have hX1 : X ≠ Y₁ := hne_of_disj hX.card_eq hXY₁
  have hX2 : X ≠ Y₂ := hne_of_disj hX.card_eq hXY₂
  have hX3 : X ≠ Y₃ := hne_of_disj hX.card_eq hXY₃
  have hn12 : ¬ Disjoint Y₁ Y₂ :=
    not_disjoint_of_common_disjoint h3s hX.card_eq hY₁.card_eq hY₂.card_eq hXY₁ hXY₂
  have hn13 : ¬ Disjoint Y₁ Y₃ :=
    not_disjoint_of_common_disjoint h3s hX.card_eq hY₁.card_eq hY₃.card_eq hXY₁ hXY₃
  have hn23 : ¬ Disjoint Y₂ Y₃ :=
    not_disjoint_of_common_disjoint h3s hX.card_eq hY₂.card_eq hY₃.card_eq hXY₂ hXY₃
  let f : Fin 1 ⊕ Fin 3 → { A : Finset V // G.IsNIndepSet s A } :=
    Sum.elim (fun _ ↦ ⟨X, hX⟩) ![⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩, ⟨Y₃, hY₃⟩]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
    rcases a with i | i <;> rcases b with j | j
    · fin_cases i; fin_cases j; rfl
    · fin_cases i; fin_cases j <;> dsimp only [f] at hval
      · exact absurd hval hX1
      · exact absurd hval hX2
      · exact absurd hval hX3
    · fin_cases i <;> fin_cases j <;> dsimp only [f] at hval
      · exact absurd hval.symm hX1
      · exact absurd hval.symm hX2
      · exact absurd hval.symm hX3
    · fin_cases i <;> fin_cases j <;> dsimp only [f] at hval
      · rfl
      · exact absurd hval h12
      · exact absurd hval h13
      · exact absurd hval.symm h12
      · rfl
      · exact absurd hval h23
      · exact absurd hval.symm h13
      · exact absurd hval.symm h23
      · rfl
  let M : Mould G s (completeBipartiteGraph (Fin 1) (Fin 3)) :=
    { φ :=
        { toFun := f
          inj' := hf_inj
          map_rel_iff' := fun {a b} ↦ by
            change (fortress G s).Adj (f a) (f b) ↔
              (completeBipartiteGraph (Fin 1) (Fin 3)).Adj a b
            rw [fortress_adj_iff_disjoint hs_pos, completeBipartiteGraph_adj]
            rcases a with i | i <;> rcases b with j | j
            · fin_cases i; fin_cases j
              simp [f, hne_of_disj hX.card_eq]
            · fin_cases i; fin_cases j <;> simp [f, hXY₁, hXY₂, hXY₃]
            · fin_cases i <;> fin_cases j <;> simp [f, hXY₁.symm, hXY₂.symm, hXY₃.symm]
            · fin_cases i <;> fin_cases j <;>
                simp [f, hn12, hn13, hn23, not_disjoint_symm hn12, not_disjoint_symm hn13,
                  not_disjoint_symm hn23, hne_of_disj hY₁.card_eq, hne_of_disj hY₂.card_eq,
                  hne_of_disj hY₃.card_eq] }
      ψ := Sum.elim (fun _ ↦ BX) ![BY₁, BY₂, BY₃]
      ψ_isNIndepSet := fun a ↦ by
        rcases a with i | i
        · exact hBX
        · fin_cases i <;> simpa using ‹_›
      adj_φ_ψ := fun a ↦ by
        rcases a with i | i
        · exact hKX
        · fin_cases i
          · exact hKY₁
          · exact hKY₂
          · exact hKY₃ }
  obtain ⟨v, hv⟩ := M.exists_adj_of_claw_mould hlo hG ⟨Z, hZ⟩
  rw [fortress_adj_iff_disjoint hs_pos] at hv
  rcases v with i | i
  · exact Or.inl hv
  · fin_cases i
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr hv))

/-! ### Stages D and E: Finding `A₈` and Producing a `Γ₃`-Imprint -/

/-- Stages D and E of the pentagon-imprint elimination: given the two symmetrised extremal graphs
`G₂ = G₁.genZykovSymm A₆ B₆` and `G₃ = G₁.genZykovSymm A₆ (B₆ \ A₄)` together with the seven sets
`A₁..A₇` and their mould classes, derive a contradiction by constructing an `andrasfaiGraph 3`
imprint in `G₃`. -/
private theorem false_of_stages_DE {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ G₃ : SimpleGraph V} [DecidableRel G₂.Adj] [DecidableRel G₃.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG₂ : G₂.IsRamseyTuranExtremal 3 s) (hG₃ : G₃.IsRamseyTuranExtremal 3 s)
    {A₁ A₂ A₃ A₄ A₅ A₆ A₇ B₁ B₂ B₃ B₄ B₅ B₆ B₇ : Finset V}
    (hG₂_eq : G₂ = G₁.genZykovSymm (A₆ : Set V) (B₆ : Set V))
    (hG₃_eq : G₃ = G₁.genZykovSymm (A₆ : Set V) ((B₆ \ A₄ : Finset V) : Set V))
    (hB₆_sub_A₃ : B₆ ⊆ A₃) (hB₆_sub_A₇ : B₆ ⊆ A₇) (hB₆_card : B₆.card = 3 * s - Fintype.card V)
    (hA₁_2 : G₂.IsNIndepSet s A₁) (hA₂_2 : G₂.IsNIndepSet s A₂)
    (hA₃_2 : G₂.IsNIndepSet s A₃) (hA₅_2 : G₂.IsNIndepSet s A₅)
    (hA₆_2 : G₂.IsNIndepSet s A₆) (hA₇_2 : G₂.IsNIndepSet s A₇)
    (hB₁_2 : G₂.IsNIndepSet (3 * s - Fintype.card V) B₁)
    (hB₂_2 : G₂.IsNIndepSet (3 * s - Fintype.card V) B₂)
    (hB₃_2 : G₂.IsNIndepSet (3 * s - Fintype.card V) B₃)
    (hB₅_2 : G₂.IsNIndepSet (3 * s - Fintype.card V) B₅)
    (hB₆_2 : G₂.IsNIndepSet (3 * s - Fintype.card V) B₆)
    (hB₇_2 : G₂.IsNIndepSet (3 * s - Fintype.card V) B₇)
    (hK₁_2 : ∀ a ∈ A₁, ∀ b ∈ B₁, G₂.Adj a b) (hK₂_2 : ∀ a ∈ A₂, ∀ b ∈ B₂, G₂.Adj a b)
    (hK₃_2 : ∀ a ∈ A₃, ∀ b ∈ B₃, G₂.Adj a b) (hK₅_2 : ∀ a ∈ A₅, ∀ b ∈ B₅, G₂.Adj a b)
    (hK₆_2 : ∀ a ∈ A₆, ∀ b ∈ B₆, G₂.Adj a b) (hK₇_2 : ∀ a ∈ A₇, ∀ b ∈ B₇, G₂.Adj a b)
    (hA₁_3 : G₃.IsNIndepSet s A₁) (hA₂_3 : G₃.IsNIndepSet s A₂)
    (hA₃_3 : G₃.IsNIndepSet s A₃) (hA₄_3 : G₃.IsNIndepSet s A₄)
    (hA₅_3 : G₃.IsNIndepSet s A₅) (hA₆_3 : G₃.IsNIndepSet s A₆)
    (hA₇_3 : G₃.IsNIndepSet s A₇)
    (hB₁_3 : G₃.IsNIndepSet (3 * s - Fintype.card V) B₁)
    (hB₂_3 : G₃.IsNIndepSet (3 * s - Fintype.card V) B₂)
    (hB₃_3 : G₃.IsNIndepSet (3 * s - Fintype.card V) B₃)
    (hB₄_3 : G₃.IsNIndepSet (3 * s - Fintype.card V) B₄)
    (hB₅_3 : G₃.IsNIndepSet (3 * s - Fintype.card V) B₅)
    (hB₇_3 : G₃.IsNIndepSet (3 * s - Fintype.card V) B₇)
    (hK₁_3 : ∀ a ∈ A₁, ∀ b ∈ B₁, G₃.Adj a b) (hK₂_3 : ∀ a ∈ A₂, ∀ b ∈ B₂, G₃.Adj a b)
    (hK₃_3 : ∀ a ∈ A₃, ∀ b ∈ B₃, G₃.Adj a b) (hK₄_3 : ∀ a ∈ A₄, ∀ b ∈ B₄, G₃.Adj a b)
    (hK₅_3 : ∀ a ∈ A₅, ∀ b ∈ B₅, G₃.Adj a b) (hK₇_3 : ∀ a ∈ A₇, ∀ b ∈ B₇, G₃.Adj a b)
    (hd13 : Disjoint A₁ A₃) (hd14 : Disjoint A₁ A₄) (hd17 : Disjoint A₁ A₇)
    (hd24 : Disjoint A₂ A₄) (hd25 : Disjoint A₂ A₅) (hd27 : Disjoint A₂ A₇)
    (hd35 : Disjoint A₃ A₅) (hd36 : Disjoint A₃ A₆) (hd67 : Disjoint A₆ A₇)
    (hnd12 : ¬ Disjoint A₁ A₂) (hnd15 : ¬ Disjoint A₁ A₅) (hnd16 : ¬ Disjoint A₁ A₆)
    (hnd23 : ¬ Disjoint A₂ A₃) (hnd26 : ¬ Disjoint A₂ A₆) (hnd34 : ¬ Disjoint A₃ A₄)
    (hnd37 : ¬ Disjoint A₃ A₇) (hnd45 : ¬ Disjoint A₄ A₅) (hnd46 : ¬ Disjoint A₄ A₆)
    (hnd47 : ¬ Disjoint A₄ A₇) (hnd56 : ¬ Disjoint A₅ A₆) (hnd57 : ¬ Disjoint A₅ A₇) :
    False := by
  classical
  set n : ℕ := Fintype.card V
  have hlo : 4 * n < 11 * s := hmin.four_mul_lt_eleven_mul
  have hhi : 8 * s < 3 * n := hmin.eight_mul_lt_three_mul
  have h3s : n < 3 * s := hmin.lt_three_mul
  have hs_pos : 0 < s := by
    have := hmin.ge_nineteen_and_seven
    omega
  have hA₆_disj_B₆ : Disjoint A₆ B₆ := hd67.mono_right hB₆_sub_A₇
  have hA₆_disj_B₆t : Disjoint A₆ (B₆ \ A₄) := hA₆_disj_B₆.mono_right Finset.sdiff_subset
  have hne_empty : ∀ {X : Finset V}, X.card = s → X ≠ ∅ := by
    intro X hX heq
    rw [heq, Finset.card_empty] at hX
    omega
  have hnd_self : ∀ {X : Finset V}, X.card = s → ¬ Disjoint X X :=
    fun hX hd ↦ hne_empty hX (disjoint_self.mp hd)
  -- Distinctness facts needed for mould embeddings.
  have hne_12 : A₁ ≠ A₂ := fun h ↦ hnd23 (h ▸ hd13)
  have hne_14 : A₁ ≠ A₄ := fun h ↦ hnd_self hA₁_3.card_eq (h ▸ hd14)
  have hne_15 : A₁ ≠ A₅ := fun h ↦ hnd45 (h ▸ hd14.symm)
  have hne_16 : A₁ ≠ A₆ := fun h ↦ hnd46 (h ▸ hd14.symm)
  have hne_17 : A₁ ≠ A₇ := fun h ↦ hnd_self hA₁_3.card_eq (h ▸ hd17)
  have hne_26 : A₂ ≠ A₆ := fun h ↦ hnd46 (h ▸ hd24.symm)
  have hne_34 : A₃ ≠ A₄ := fun h ↦ hnd45 (h ▸ hd35)
  have hne_37 : A₃ ≠ A₇ := fun h ↦ hnd23 (h ▸ hd27)
  have hne_45 : A₄ ≠ A₅ := fun h ↦ hnd15 (h ▸ hd14)
  have hne_47 : A₄ ≠ A₇ := fun h ↦ hnd46 (h ▸ hd67.symm)
  have hne_56 : A₅ ≠ A₆ := fun h ↦ hnd26 (h ▸ hd25)
  have hne_57 : A₅ ≠ A₇ := fun h ↦ hnd56 (h ▸ hd67.symm)
  have hne_67 : A₆ ≠ A₇ := fun h ↦ hnd_self hA₆_3.card_eq (h ▸ hd67)
  -- **Stage D: Pentagon mould `(A₁, A₂, A₃, A₇, A₅)` in `G₃` and the eighth vertex `A₈`.**
  let f₃ : Fin 5 → { X : Finset V // G₃.IsNIndepSet s X } :=
    ![⟨A₁, hA₁_3⟩, ⟨A₂, hA₂_3⟩, ⟨A₃, hA₃_3⟩, ⟨A₇, hA₇_3⟩, ⟨A₅, hA₅_3⟩]
  have hf₃_adj : ∀ i j : Fin 5,
      Disjoint (f₃ i).1 (f₃ j).1 ↔ (SimpleGraph.andrasfaiGraph 2).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f₃, hd13, hd13.symm, hd17, hd17.symm, hd25, hd25.symm, hd27, hd27.symm,
        hd35, hd35.symm, hnd12, not_disjoint_symm hnd12, hnd15, not_disjoint_symm hnd15,
        hnd23, not_disjoint_symm hnd23, hnd37, not_disjoint_symm hnd37, hnd57,
        not_disjoint_symm hnd57, hne_empty hA₁_3.card_eq, hne_empty hA₂_3.card_eq,
        hne_empty hA₃_3.card_eq, hne_empty hA₇_3.card_eq, hne_empty hA₅_3.card_eq]
  have hf₃_inj : Function.Injective f₃ := by
    intro i j hij
    by_contra hne
    have hval : (f₃ i).1 = (f₃ j).1 := congrArg Subtype.val hij
    have hex : ∃ k : Fin 5, (SimpleGraph.andrasfaiGraph 2).Adj i k ∧
        ¬ (SimpleGraph.andrasfaiGraph 2).Adj j k := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
    obtain ⟨k, hik, hjk⟩ := hex
    have hd : Disjoint (f₃ i).1 (f₃ k).1 := (hf₃_adj i k).mpr hik
    rw [hval] at hd
    exact hjk ((hf₃_adj j k).mp hd)
  let M₃ : Mould G₃ s (SimpleGraph.andrasfaiGraph 2) :=
    { φ :=
        { toFun := f₃
          inj' := hf₃_inj
          map_rel_iff' := fun {i j} ↦ by
            change (fortress G₃ s).Adj (f₃ i) (f₃ j) ↔ (SimpleGraph.andrasfaiGraph 2).Adj i j
            rw [fortress_adj_iff_disjoint hs_pos, hf₃_adj i j] }
      ψ := ![B₁, B₂, B₃, B₇, B₅]
      ψ_isNIndepSet := fun i ↦ by fin_cases i <;> simpa using ‹_›
      adj_φ_ψ := fun i ↦ by
        fin_cases i
        · exact hK₁_3
        · exact hK₂_3
        · exact hK₃_3
        · exact hK₇_3
        · exact hK₅_3 }
  obtain ⟨A₈_v, i₈, hA₈_i₈, hA₈_uniq⟩ :=
    exists_fortress_unique_adj_of_pentagon_mould hmin hG₃ M₃
  set A₈ : Finset V := A₈_v.1
  have hA₈_3 : G₃.IsNIndepSet s A₈ := A₈_v.2
  have hA₈_in_G₂ : Disjoint B₆ A₈ → G₂.IsNIndepSet s A₈ := by
    intro hB₆A₈
    have hA₈_3' : (G₁.genZykovSymm (A₆ : Set V) ((B₆ \ A₄ : Finset V) : Set V)).IsIndepSet
        (A₈ : Set V) := by
      rw [← hG₃_eq]
      exact hA₈_3.1
    have hA₈_1 : G₁.IsIndepSet (A₈ : Set V) :=
      hA₈_3'.of_genZykovSymm_of_disjoint_right
        (Finset.disjoint_coe.mpr (hB₆A₈.mono_left Finset.sdiff_subset).symm)
    refine ⟨?_, hA₈_3.card_eq⟩
    rw [hG₂_eq]
    exact isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hA₈_1 (Or.inr hB₆A₈)
  -- Eliminate `i₈ ∈ {0, 1, 2, 3}` using Fact 4.3 on the four claws of Figure 4.
  have hi₈_eq_4 : i₈ = 4 := by
    have hnot_other : ∀ j : Fin 5, j ≠ i₈ → ¬ Disjoint A₈ (f₃ j).1 := by
      intro j hj hd
      exact hj (hA₈_uniq j ((fortress_adj_iff_disjoint hs_pos).mpr hd))
    have hdisj_i₈ : Disjoint A₈ (f₃ i₈).1 := (fortress_adj_iff_disjoint hs_pos).mp hA₈_i₈
    fin_cases i₈
    · have h18 : Disjoint A₈ A₁ := hdisj_i₈
      have hn28 : ¬ Disjoint A₈ A₂ := hnot_other 1 (by decide)
      have hn78 : ¬ Disjoint A₈ A₇ := hnot_other 3 (by decide)
      have hn58 : ¬ Disjoint A₈ A₅ := hnot_other 4 (by decide)
      have hclaw := exists_disjoint_of_claw hlo hG₃ hA₂_3 hA₄_3 hA₅_3 hA₇_3
        hB₂_3 hB₄_3 hB₅_3 hB₇_3 hK₂_3 hK₄_3 hK₅_3 hK₇_3
        hd24 hd25 hd27 hne_45 hne_47 hne_57 hA₈_3
      have h48 : Disjoint A₈ A₄ := by
        rcases hclaw with h | h | h | h
        · exact absurd h hn28
        · exact h
        · exact absurd h hn58
        · exact absurd h hn78
      exact absurd h48.symm
        (not_disjoint_of_common_disjoint h3s hA₁_3.card_eq hA₄_3.card_eq hA₈_3.card_eq
          hd14 h18.symm)
    · have h28 : Disjoint A₈ A₂ := hdisj_i₈
      have hn18 : ¬ Disjoint A₈ A₁ := hnot_other 0 (by decide)
      have hn38 : ¬ Disjoint A₈ A₃ := hnot_other 2 (by decide)
      have hn78 : ¬ Disjoint A₈ A₇ := hnot_other 3 (by decide)
      have hclaw := exists_disjoint_of_claw hlo hG₃ hA₁_3 hA₃_3 hA₄_3 hA₇_3
        hB₁_3 hB₃_3 hB₄_3 hB₇_3 hK₁_3 hK₃_3 hK₄_3 hK₇_3
        hd13 hd14 hd17 hne_34 hne_37 hne_47 hA₈_3
      have h48 : Disjoint A₈ A₄ := by
        rcases hclaw with h | h | h | h
        · exact absurd h hn18
        · exact absurd h hn38
        · exact h
        · exact absurd h hn78
      exact absurd h48.symm
        (not_disjoint_of_common_disjoint h3s hA₂_3.card_eq hA₄_3.card_eq hA₈_3.card_eq
          hd24 h28.symm)
    · have h38 : Disjoint A₈ A₃ := hdisj_i₈
      have hn18 : ¬ Disjoint A₈ A₁ := hnot_other 0 (by decide)
      have hn28 : ¬ Disjoint A₈ A₂ := hnot_other 1 (by decide)
      have hn78 : ¬ Disjoint A₈ A₇ := hnot_other 3 (by decide)
      have hA₈_2 : G₂.IsNIndepSet s A₈ := hA₈_in_G₂ (h38.symm.mono_left hB₆_sub_A₃)
      have hclaw := exists_disjoint_of_claw hlo hG₂ hA₇_2 hA₁_2 hA₂_2 hA₆_2
        hB₇_2 hB₁_2 hB₂_2 hB₆_2 hK₇_2 hK₁_2 hK₂_2 hK₆_2
        hd17.symm hd27.symm hd67.symm hne_12 hne_16 hne_26 hA₈_2
      have h68 : Disjoint A₈ A₆ := by
        rcases hclaw with h | h | h | h
        · exact absurd h hn78
        · exact absurd h hn18
        · exact absurd h hn28
        · exact h
      exact absurd h68.symm
        (not_disjoint_of_common_disjoint h3s hA₃_3.card_eq hA₆_3.card_eq hA₈_3.card_eq
          hd36 h38.symm)
    · have h78 : Disjoint A₈ A₇ := hdisj_i₈
      have hn18 : ¬ Disjoint A₈ A₁ := hnot_other 0 (by decide)
      have hn38 : ¬ Disjoint A₈ A₃ := hnot_other 2 (by decide)
      have hn58 : ¬ Disjoint A₈ A₅ := hnot_other 4 (by decide)
      have hA₈_2 : G₂.IsNIndepSet s A₈ := hA₈_in_G₂ (h78.symm.mono_left hB₆_sub_A₇)
      have hclaw := exists_disjoint_of_claw hlo hG₂ hA₃_2 hA₁_2 hA₅_2 hA₆_2
        hB₃_2 hB₁_2 hB₅_2 hB₆_2 hK₃_2 hK₁_2 hK₅_2 hK₆_2
        hd13.symm hd35 hd36 hne_15 hne_16 hne_56 hA₈_2
      have h68 : Disjoint A₈ A₆ := by
        rcases hclaw with h | h | h | h
        · exact absurd h hn38
        · exact absurd h hn18
        · exact absurd h hn58
        · exact h
      exact absurd h68.symm
        (not_disjoint_of_common_disjoint h3s hA₇_3.card_eq hA₆_3.card_eq hA₈_3.card_eq
          hd67.symm h78.symm)
    · rfl
  subst hi₈_eq_4
  have hd58 : Disjoint A₅ A₈ := ((fortress_adj_iff_disjoint hs_pos).mp hA₈_i₈).symm
  have hnd18 : ¬ Disjoint A₁ A₈ := fun h ↦
    absurd (hA₈_uniq 0 ((fortress_adj_iff_disjoint hs_pos).mpr h.symm)) (by decide)
  have hnd28 : ¬ Disjoint A₂ A₈ := fun h ↦
    absurd (hA₈_uniq 1 ((fortress_adj_iff_disjoint hs_pos).mpr h.symm)) (by decide)
  have hnd38 : ¬ Disjoint A₃ A₈ := fun h ↦
    absurd (hA₈_uniq 2 ((fortress_adj_iff_disjoint hs_pos).mpr h.symm)) (by decide)
  have hnd78 : ¬ Disjoint A₇ A₈ := fun h ↦
    absurd (hA₈_uniq 3 ((fortress_adj_iff_disjoint hs_pos).mpr h.symm)) (by decide)
  -- **Stage E: Last two edges `A₄A₈` and `A₆A₈`, and the `Γ₃`-imprint in `G₃`.**
  have hd48 : Disjoint A₄ A₈ := by
    have h42 := exists_disjoint_of_edge_triple hlo hG₃ hA₅_3 hA₈_3 hd58
      hA₁_3 hA₄_3 hA₇_3 hB₁_3 hB₄_3 hB₇_3 hK₁_3 hK₄_3 hK₇_3 hne_14 hne_17 hne_47
    rcases h42 with h | h | h | h | h | h
    · exact absurd h.symm hnd15
    · exact absurd h.symm hnd45
    · exact absurd h hnd57
    · exact absurd h.symm hnd18
    · exact h.symm
    · exact absurd h.symm hnd78
  have hB₆_inter_A₈ : (B₆ ∩ A₈).Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hnot
    have hA₈_2 : G₂.IsNIndepSet s A₈ := hA₈_in_G₂ hnot
    have h42 := exists_disjoint_of_edge_triple hlo hG₂ hA₅_2 hA₈_2 hd58
      hA₁_2 hA₆_2 hA₇_2 hB₁_2 hB₆_2 hB₇_2 hK₁_2 hK₆_2 hK₇_2 hne_16 hne_17 hne_67
    have hd68 : Disjoint A₆ A₈ := by
      rcases h42 with h | h | h | h | h | h
      · exact absurd h.symm hnd15
      · exact absurd h hnd56
      · exact absurd h hnd57
      · exact absurd h.symm hnd18
      · exact h.symm
      · exact absurd h.symm hnd78
    have hB₆_sub_A₈ : B₆ ⊆ A₈ :=
      (pair_subset_iff_disjoint hG₂ h3s hA₆_2 hB₆_2 hK₆_2 hA₈_2).mpr hd68
    have hB₆_ne : B₆.Nonempty := by
      rw [← Finset.card_pos, hB₆_card]; omega
    obtain ⟨v, hv⟩ := hB₆_ne
    exact Finset.disjoint_left.mp hnot hv (hB₆_sub_A₈ hv)
  have hd68 : Disjoint A₆ A₈ := by
    obtain ⟨x, hx⟩ := hB₆_inter_A₈
    rw [Finset.mem_inter] at hx
    have hx_not_A₄ : x ∉ A₄ := Finset.disjoint_right.mp hd48 hx.2
    have hx_B₆t : x ∈ B₆ \ A₄ := Finset.mem_sdiff.mpr ⟨hx.1, hx_not_A₄⟩
    rw [Finset.disjoint_left]
    intro a ha6 ha8
    have hadj : G₃.Adj a x := by
      rw [hG₃_eq, SimpleGraph.genZykovSymm_adj_of_disjoint (Finset.disjoint_coe.mpr hA₆_disj_B₆t)]
      exact Or.inr (Or.inl ⟨ha6, hx_B₆t⟩)
    exact hA₈_3.1 ha8 hx.2 hadj.ne hadj
  -- Assemble the `andrasfaiGraph 3`-imprint in `G₃` in order `A₁, A₂, A₈, A₃, A₇, A₄, A₅, A₆`.
  let f₈ : Fin 8 → { X : Finset V // G₃.IsNIndepSet s X } :=
    ![⟨A₁, hA₁_3⟩, ⟨A₂, hA₂_3⟩, ⟨A₈, hA₈_3⟩, ⟨A₃, hA₃_3⟩,
      ⟨A₇, hA₇_3⟩, ⟨A₄, hA₄_3⟩, ⟨A₅, hA₅_3⟩, ⟨A₆, hA₆_3⟩]
  have hf₈_adj : ∀ i j : Fin 8,
      Disjoint (f₈ i).1 (f₈ j).1 ↔ (SimpleGraph.andrasfaiGraph 3).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f₈, hd13, hd13.symm, hd14, hd14.symm, hd17, hd17.symm,
        hd24, hd24.symm, hd25, hd25.symm, hd27, hd27.symm,
        hd35, hd35.symm, hd36, hd36.symm, hd48, hd48.symm,
        hd58, hd58.symm, hd67, hd67.symm, hd68, hd68.symm,
        hnd12, not_disjoint_symm hnd12, hnd15, not_disjoint_symm hnd15,
        hnd16, not_disjoint_symm hnd16, hnd18, not_disjoint_symm hnd18,
        hnd23, not_disjoint_symm hnd23, hnd26, not_disjoint_symm hnd26,
        hnd28, not_disjoint_symm hnd28, hnd34, not_disjoint_symm hnd34,
        hnd37, not_disjoint_symm hnd37, hnd38, not_disjoint_symm hnd38,
        hnd45, not_disjoint_symm hnd45, hnd46, not_disjoint_symm hnd46,
        hnd47, not_disjoint_symm hnd47, hnd56, not_disjoint_symm hnd56,
        hnd57, not_disjoint_symm hnd57, hnd78, not_disjoint_symm hnd78,
        hne_empty hA₁_3.card_eq, hne_empty hA₂_3.card_eq, hne_empty hA₃_3.card_eq,
        hne_empty hA₄_3.card_eq, hne_empty hA₅_3.card_eq, hne_empty hA₆_3.card_eq,
        hne_empty hA₇_3.card_eq, hne_empty hA₈_3.card_eq]
  have hf₈_inj : Function.Injective f₈ := by
    intro i j hij
    by_contra hne
    have hval : (f₈ i).1 = (f₈ j).1 := congrArg Subtype.val hij
    have hex : ∃ k : Fin 8, (SimpleGraph.andrasfaiGraph 3).Adj i k ∧
        ¬ (SimpleGraph.andrasfaiGraph 3).Adj j k := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
    obtain ⟨k, hik, hjk⟩ := hex
    have hd : Disjoint (f₈ i).1 (f₈ k).1 := (hf₈_adj i k).mpr hik
    rw [hval] at hd
    exact hjk ((hf₈_adj j k).mp hd)
  let φ₃ : Imprint G₃ s (SimpleGraph.andrasfaiGraph 3) :=
    { toFun := f₈
      inj' := hf₈_inj
      map_rel_iff' := fun {i j} ↦ by
        change (fortress G₃ s).Adj (f₈ i) (f₈ j) ↔ (SimpleGraph.andrasfaiGraph 3).Adj i j
        rw [fortress_adj_iff_disjoint hs_pos, hf₈_adj i j] }
  have hle : (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) ≤ SimpleGraph.andrasfaiQuad 4 n s :=
    ramseyTuranNumber_le_andrasfaiQuad_four_of_imprint hlo hhi hG₃ φ₃
  have hce : SimpleGraph.andrasfaiQuad 4 n s < (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) :=
    ((isMinCounterexample_def n s).mp hmin).1
  omega

/-! ### Main Theorem: Elimination of Pentagon Imprints (Stages A–C + Stages D–E) -/

/-- For a minimal counterexample `(n, s)`, no extremal graph `G ∈ 𝔈(n, s)` contains an imprint of
`andrasfaiGraph 2`. -/
theorem not_nonempty_imprint_andrasfaiGraph_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s) :
    ¬ Nonempty (Imprint G s (SimpleGraph.andrasfaiGraph 2)) := by
  classical
  rintro ⟨φ_init⟩
  set n : ℕ := Fintype.card V
  have hlo : 4 * n < 11 * s := hmin.four_mul_lt_eleven_mul
  have h3s : n < 3 * s := hmin.lt_three_mul
  have h2s : 2 * s ≤ n := hmin.two_mul_lt.le
  have hs_pos : 0 < s := by
    have := hmin.ge_nineteen_and_seven
    omega
  -- **Stage A: The graph `G₀` and vertices `A₁, ..., A₇`.**
  obtain ⟨G₀, dG₀, hG₀, ⟨M_raw⟩⟩ :=
    exists_mould_of_imprint h3s h2s (by omega : 1 ≤ 2) hG φ_init
  obtain ⟨A₆_v, i₀, hA₆_i₀, hA₆_uniq⟩ :=
    exists_fortress_unique_adj_of_pentagon_mould hmin hG₀ M_raw
  let k_rot : ℕ := (i₀.val + 3) % 5
  let M_rot : Mould G₀ s (SimpleGraph.andrasfaiGraph 2) :=
    M_raw.relabel (SimpleGraph.andrasfaiGraphShiftIso 2 k_rot)
  have hrot_two : SimpleGraph.andrasfaiGraphShiftIso 2 k_rot (2 : Fin 5) = i₀ := by
    ext
    rw [SimpleGraph.andrasfaiGraphShiftIso_apply]
    dsimp only [k_rot]
    fin_cases i₀ <;> decide
  have hA₆_rot_iff : ∀ j : Fin 5, (fortress G₀ s).Adj A₆_v (M_rot.φ j) ↔ j = 2 := by
    intro j
    constructor
    · intro hj
      have heq : SimpleGraph.andrasfaiGraphShiftIso 2 k_rot j = i₀ := hA₆_uniq _ hj
      exact (SimpleGraph.andrasfaiGraphShiftIso 2 k_rot).injective (heq.trans hrot_two.symm)
    · rintro rfl
      change (fortress G₀ s).Adj A₆_v (M_raw.φ (SimpleGraph.andrasfaiGraphShiftIso 2 k_rot 2))
      rw [hrot_two]
      exact hA₆_i₀
  have h13_rot : (fortress G₀ s).Adj (M_rot.φ 1) (M_rot.φ 3) :=
    M_rot.φ.map_adj_iff.mpr (by decide)
  obtain ⟨A₇_v, hA₆A₇_adj, hA₇_13⟩ :=
    exists_fortress_adj_and_adj_of_edge hmin hG₀ h13_rot A₆_v
  let e_sym : SimpleGraph.andrasfaiGraph 2 ≃g SimpleGraph.andrasfaiGraph 2 :=
    if (fortress G₀ s).Adj (M_rot.φ 1) A₇_v then SimpleGraph.Iso.refl
    else andrasfaiGraphTwoReflectIso
  let M₀ : Mould G₀ s (SimpleGraph.andrasfaiGraph 2) := M_rot.relabel e_sym
  have hA₆_iff : ∀ j : Fin 5, (fortress G₀ s).Adj A₆_v (M₀.φ j) ↔ j = 2 := by
    intro j
    change (fortress G₀ s).Adj A₆_v (M_rot.φ (e_sym j)) ↔ j = 2
    rw [hA₆_rot_iff]
    by_cases h1 : (fortress G₀ s).Adj (M_rot.φ 1) A₇_v
    · simp only [e_sym, h1, ite_true]
      rfl
    · simp only [e_sym, h1, ite_false]
      fin_cases j <;> decide
  have hA₂A₇_adj : (fortress G₀ s).Adj (M₀.φ 1) A₇_v := by
    change (fortress G₀ s).Adj (M_rot.φ (e_sym 1)) A₇_v
    by_cases h1 : (fortress G₀ s).Adj (M_rot.φ 1) A₇_v
    · simp only [e_sym, h1, ite_true]
      exact h1
    · simp only [e_sym, h1, ite_false]
      have h3 : (fortress G₀ s).Adj (M_rot.φ 3) A₇_v := hA₇_13.resolve_left h1
      have he1 : andrasfaiGraphTwoReflectIso 1 = 3 := by decide
      rwa [he1]
  set A₁ : Finset V := (M₀.φ 0).1
  set A₂ : Finset V := (M₀.φ 1).1
  set A₃ : Finset V := (M₀.φ 2).1
  set A₄ : Finset V := (M₀.φ 3).1
  set A₅ : Finset V := (M₀.φ 4).1
  set A₆ : Finset V := A₆_v.1
  set A₇ : Finset V := A₇_v.1
  set B₁ : Finset V := M₀.ψ 0
  set B₂ : Finset V := M₀.ψ 1
  set B₃ : Finset V := M₀.ψ 2
  set B₄ : Finset V := M₀.ψ 3
  set B₅ : Finset V := M₀.ψ 4
  have hA₁_0 : G₀.IsNIndepSet s A₁ := (M₀.φ 0).2
  have hA₂_0 : G₀.IsNIndepSet s A₂ := (M₀.φ 1).2
  have hA₃_0 : G₀.IsNIndepSet s A₃ := (M₀.φ 2).2
  have hA₄_0 : G₀.IsNIndepSet s A₄ := (M₀.φ 3).2
  have hA₅_0 : G₀.IsNIndepSet s A₅ := (M₀.φ 4).2
  have hA₆_0 : G₀.IsNIndepSet s A₆ := A₆_v.2
  have hA₇_0 : G₀.IsNIndepSet s A₇ := A₇_v.2
  have hB₁_0 : G₀.IsNIndepSet (3 * s - n) B₁ := M₀.ψ_isNIndepSet 0
  have hB₂_0 : G₀.IsNIndepSet (3 * s - n) B₂ := M₀.ψ_isNIndepSet 1
  have hB₃_0 : G₀.IsNIndepSet (3 * s - n) B₃ := M₀.ψ_isNIndepSet 2
  have hB₄_0 : G₀.IsNIndepSet (3 * s - n) B₄ := M₀.ψ_isNIndepSet 3
  have hB₅_0 : G₀.IsNIndepSet (3 * s - n) B₅ := M₀.ψ_isNIndepSet 4
  have hK₁_0 : ∀ a ∈ A₁, ∀ b ∈ B₁, G₀.Adj a b := M₀.adj_φ_ψ 0
  have hK₂_0 : ∀ a ∈ A₂, ∀ b ∈ B₂, G₀.Adj a b := M₀.adj_φ_ψ 1
  have hK₃_0 : ∀ a ∈ A₃, ∀ b ∈ B₃, G₀.Adj a b := M₀.adj_φ_ψ 2
  have hK₄_0 : ∀ a ∈ A₄, ∀ b ∈ B₄, G₀.Adj a b := M₀.adj_φ_ψ 3
  have hK₅_0 : ∀ a ∈ A₅, ∀ b ∈ B₅, G₀.Adj a b := M₀.adj_φ_ψ 4
  have hΓ₂_adj : ∀ i j : Fin 5,
      Disjoint (M₀.φ i).1 (M₀.φ j).1 ↔ (SimpleGraph.andrasfaiGraph 2).Adj i j := by
    intro i j
    rw [← fortress_adj_iff_disjoint hs_pos, M₀.φ.map_adj_iff]
  have hd13 : Disjoint A₁ A₃ := (hΓ₂_adj 0 2).mpr (by decide)
  have hd14 : Disjoint A₁ A₄ := (hΓ₂_adj 0 3).mpr (by decide)
  have hd24 : Disjoint A₂ A₄ := (hΓ₂_adj 1 3).mpr (by decide)
  have hd25 : Disjoint A₂ A₅ := (hΓ₂_adj 1 4).mpr (by decide)
  have hd35 : Disjoint A₃ A₅ := (hΓ₂_adj 2 4).mpr (by decide)
  have hnd12 : ¬ Disjoint A₁ A₂ := by rw [hΓ₂_adj 0 1]; decide
  have hnd15 : ¬ Disjoint A₁ A₅ := by rw [hΓ₂_adj 0 4]; decide
  have hnd23 : ¬ Disjoint A₂ A₃ := by rw [hΓ₂_adj 1 2]; decide
  have hnd34 : ¬ Disjoint A₃ A₄ := by rw [hΓ₂_adj 2 3]; decide
  have hnd45 : ¬ Disjoint A₄ A₅ := by rw [hΓ₂_adj 3 4]; decide
  have hd36 : Disjoint A₃ A₆ := ((fortress_adj_iff_disjoint hs_pos).mp ((hA₆_iff 2).mpr rfl)).symm
  have hnd16 : ¬ Disjoint A₁ A₆ := by
    intro h
    exact absurd ((hA₆_iff 0).mp ((fortress_adj_iff_disjoint hs_pos).mpr h.symm)) (by decide)
  have hnd26 : ¬ Disjoint A₂ A₆ := by
    intro h
    exact absurd ((hA₆_iff 1).mp ((fortress_adj_iff_disjoint hs_pos).mpr h.symm)) (by decide)
  have hnd46 : ¬ Disjoint A₄ A₆ := by
    intro h
    exact absurd ((hA₆_iff 3).mp ((fortress_adj_iff_disjoint hs_pos).mpr h.symm)) (by decide)
  have hnd56 : ¬ Disjoint A₅ A₆ := by
    intro h
    exact absurd ((hA₆_iff 4).mp ((fortress_adj_iff_disjoint hs_pos).mpr h.symm)) (by decide)
  have hd67 : Disjoint A₆ A₇ := (fortress_adj_iff_disjoint hs_pos).mp hA₆A₇_adj
  have hd27 : Disjoint A₂ A₇ := (fortress_adj_iff_disjoint hs_pos).mp hA₂A₇_adj
  have hnd47 : ¬ Disjoint A₄ A₇ :=
    not_disjoint_of_common_disjoint h3s hA₂_0.card_eq hA₄_0.card_eq hA₇_0.card_eq hd24 hd27
  have hnd57 : ¬ Disjoint A₅ A₇ :=
    not_disjoint_of_common_disjoint h3s hA₂_0.card_eq hA₅_0.card_eq hA₇_0.card_eq hd25 hd27
  have hnd37 : ¬ Disjoint A₃ A₇ :=
    not_disjoint_of_common_disjoint h3s hA₆_0.card_eq hA₃_0.card_eq hA₇_0.card_eq hd36.symm hd67
  have hd17 : Disjoint A₁ A₇ := by
    have h42 := M₀.exists_adj_of_edge_triple hlo hG₀ hA₆A₇_adj
      (i := (0 : Fin 5)) (j := 3) (k := 4) (by decide) (by decide) (by decide)
    simp only [fortress_adj_iff_disjoint hs_pos] at h42
    rcases h42 with h | h | h | h | h | h
    · exact absurd h.symm hnd16
    · exact absurd h.symm hnd46
    · exact absurd h.symm hnd56
    · exact h.symm
    · exact absurd h.symm hnd47
    · exact absurd h.symm hnd57
  have hB₁_sub_A₇ : B₁ ⊆ A₇ :=
    (pair_subset_iff_disjoint hG₀ h3s hA₁_0 hB₁_0 hK₁_0 hA₇_0).mpr hd17
  have hB₂_sub_A₇ : B₂ ⊆ A₇ :=
    (pair_subset_iff_disjoint hG₀ h3s hA₂_0 hB₂_0 hK₂_0 hA₇_0).mpr hd27
  have hB₃_sub_A₆ : B₃ ⊆ A₆ :=
    (pair_subset_iff_disjoint hG₀ h3s hA₃_0 hB₃_0 hK₃_0 hA₆_0).mpr hd36
  have hB₁_sub_A₄ : B₁ ⊆ A₄ :=
    (pair_subset_iff_disjoint hG₀ h3s hA₁_0 hB₁_0 hK₁_0 hA₄_0).mpr hd14
  have hA₁_disj_B₅ : Disjoint A₁ B₅ :=
    pair_disjoint_of_not_disjoint hG₀ h3s hA₅_0 hB₅_0 hK₅_0 hA₁_0 (not_disjoint_symm hnd15)
  have hA₂_disj_B₃ : Disjoint A₂ B₃ :=
    pair_disjoint_of_not_disjoint hG₀ h3s hA₃_0 hB₃_0 hK₃_0 hA₂_0 (not_disjoint_symm hnd23)
  have hA₆_disj_B₄ : Disjoint A₆ B₄ :=
    pair_disjoint_of_not_disjoint hG₀ h3s hA₄_0 hB₄_0 hK₄_0 hA₆_0 hnd46
  have hA₇_disj_B₄ : Disjoint A₇ B₄ :=
    pair_disjoint_of_not_disjoint hG₀ h3s hA₄_0 hB₄_0 hK₄_0 hA₇_0 hnd47
  have hA₇_disj_B₅ : Disjoint A₇ B₅ :=
    pair_disjoint_of_not_disjoint hG₀ h3s hA₅_0 hB₅_0 hK₅_0 hA₇_0 hnd57
  have hA₃_disj_B₂ : Disjoint A₃ B₂ :=
    pair_disjoint_of_not_disjoint hG₀ h3s hA₂_0 hB₂_0 hK₂_0 hA₃_0 hnd23
  -- **Stage B: Symmetrise to `G₁ = G₀.genZykovSymm A₇ B₇`.**
  obtain ⟨B₇, hB₇_sub_A₆, hB₇_card, hG₁_all⟩ :=
    exists_genZykovSymm_extremal h2s hG₀ hd67.symm hA₇_0 hA₆_0
  set G₁ : SimpleGraph V := G₀.genZykovSymm (A₇ : Set V) (B₇ : Set V)
  have hG₁ : G₁.IsRamseyTuranExtremal 3 s := hG₁_all
  obtain ⟨_, hind₁, -⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG₁
  have hA₇_disj_B₇ : Disjoint A₇ B₇ := hd67.symm.mono_right hB₇_sub_A₆
  have hB₇_sub_A₁ : B₇ ⊆ A₁ := subset_of_genZykovSymm_disjoint hA₇_disj_B₇ hind₁ hA₁_0 hd17.symm
  have hB₇_sub_A₂ : B₇ ⊆ A₂ := subset_of_genZykovSymm_disjoint hA₇_disj_B₇ hind₁ hA₂_0 hd27.symm
  have hB₇_disj_A₃ : Disjoint B₇ A₃ := hd13.mono_left hB₇_sub_A₁
  have hB₇_disj_A₄ : Disjoint B₇ A₄ := hd14.mono_left hB₇_sub_A₁
  have hB₇_disj_A₅ : Disjoint B₇ A₅ := hd25.mono_left hB₇_sub_A₂
  have hB₇_disj_B₃ : Disjoint B₇ B₃ := hA₂_disj_B₃.mono_left hB₇_sub_A₂
  have hB₇_disj_B₄ : Disjoint B₇ B₄ := hA₆_disj_B₄.mono_left hB₇_sub_A₆
  have hB₇_disj_B₅ : Disjoint B₇ B₅ := hA₁_disj_B₅.mono_left hB₇_sub_A₁
  have hA₁_1 : G₁.IsNIndepSet s A₁ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hA₁_0.1 (Or.inl hd17.symm), hA₁_0.card_eq⟩
  have hA₂_1 : G₁.IsNIndepSet s A₂ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hA₂_0.1 (Or.inl hd27.symm), hA₂_0.card_eq⟩
  have hA₃_1 : G₁.IsNIndepSet s A₃ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hA₃_0.1 (Or.inr hB₇_disj_A₃), hA₃_0.card_eq⟩
  have hA₄_1 : G₁.IsNIndepSet s A₄ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hA₄_0.1 (Or.inr hB₇_disj_A₄), hA₄_0.card_eq⟩
  have hA₅_1 : G₁.IsNIndepSet s A₅ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hA₅_0.1 (Or.inr hB₇_disj_A₅), hA₅_0.card_eq⟩
  have hA₆_1 : G₁.IsNIndepSet s A₆ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hA₆_0.1 (Or.inl hd67.symm), hA₆_0.card_eq⟩
  have hA₇_1 : G₁.IsNIndepSet s A₇ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hA₇_0.1 (Or.inr hA₇_disj_B₇.symm),
      hA₇_0.card_eq⟩
  have hB₁_1 : G₁.IsNIndepSet (3 * s - n) B₁ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hB₁_0.1
      (Or.inr (hA₇_disj_B₇.symm.mono_right hB₁_sub_A₇)), hB₁_0.card_eq⟩
  have hB₂_1 : G₁.IsNIndepSet (3 * s - n) B₂ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hB₂_0.1
      (Or.inr (hA₇_disj_B₇.symm.mono_right hB₂_sub_A₇)), hB₂_0.card_eq⟩
  have hB₃_1 : G₁.IsNIndepSet (3 * s - n) B₃ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hB₃_0.1 (Or.inr hB₇_disj_B₃), hB₃_0.card_eq⟩
  have hB₄_1 : G₁.IsNIndepSet (3 * s - n) B₄ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hB₄_0.1 (Or.inr hB₇_disj_B₄), hB₄_0.card_eq⟩
  have hB₅_1 : G₁.IsNIndepSet (3 * s - n) B₅ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₇_disj_B₇ hB₅_0.1 (Or.inr hB₇_disj_B₅), hB₅_0.card_eq⟩
  have hB₇_1 : G₁.IsNIndepSet (3 * s - n) B₇ :=
    ⟨G₀.isIndepSet_genZykovSymm_right (Finset.disjoint_coe.mpr hA₇_disj_B₇), hB₇_card⟩
  have hK₁_1 : ∀ a ∈ A₁, ∀ b ∈ B₁, G₁.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₇_disj_B₇ hK₁_0 (Or.inr hB₁_sub_A₇)
      (Or.inl (hA₇_disj_B₇.symm.mono_right hB₁_sub_A₇))
  have hK₂_1 : ∀ a ∈ A₂, ∀ b ∈ B₂, G₁.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₇_disj_B₇ hK₂_0 (Or.inr hB₂_sub_A₇)
      (Or.inl (hA₇_disj_B₇.symm.mono_right hB₂_sub_A₇))
  have hK₃_1 : ∀ a ∈ A₃, ∀ b ∈ B₃, G₁.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₇_disj_B₇ hK₃_0 (Or.inl hB₇_disj_A₃) (Or.inl hB₇_disj_B₃)
  have hK₄_1 : ∀ a ∈ A₄, ∀ b ∈ B₄, G₁.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₇_disj_B₇ hK₄_0 (Or.inl hB₇_disj_A₄) (Or.inl hB₇_disj_B₄)
  have hK₅_1 : ∀ a ∈ A₅, ∀ b ∈ B₅, G₁.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₇_disj_B₇ hK₅_0 (Or.inl hB₇_disj_A₅) (Or.inl hB₇_disj_B₅)
  have hK₇_1 : ∀ a ∈ A₇, ∀ b ∈ B₇, G₁.Adj a b := by
    intro a ha b hb
    rw [SimpleGraph.genZykovSymm_adj_of_disjoint (Finset.disjoint_coe.mpr hA₇_disj_B₇)]
    exact Or.inr (Or.inl ⟨ha, hb⟩)
  -- **Stage C: Maximum matching covering `B₁`, and symmetrisations `G₂` and `G₃`.**
  let R : Set V := ((A₆ ∪ A₇ : Finset V) : Set V)ᶜ
  have hR_disj_A₇ : Disjoint R (A₇ : Set V) :=
    disjoint_compl_left.mono_left
      (Set.compl_subset_compl.mpr (by rw [Finset.coe_union]; exact Set.subset_union_right))
  have hB₄_sub_R : (B₄ : Set V) ⊆ R := by
    intro v hv
    simp only [R, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or]
    exact ⟨Finset.disjoint_right.mp hA₆_disj_B₄ hv, Finset.disjoint_right.mp hA₇_disj_B₄ hv⟩
  have hB₁_disj_B₄ : Disjoint (B₁ : Set V) (B₄ : Set V) :=
    hR_disj_A₇.symm.mono (Finset.coe_subset.mpr hB₁_sub_A₇) hB₄_sub_R
  have hmatch_B₁_B₄ : G₁.IsMatchableInto (B₁ : Set V) (B₄ : Set V) :=
    SimpleGraph.isMatchableInto_of_ncard_le_of_forall_adj hB₁_disj_B₄
      (by rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hB₁_1.card_eq, hB₄_1.card_eq])
      (fun a ha b hb ↦ hK₄_1 a (hB₁_sub_A₄ ha) b hb)
  have hmatch_B₁_R : G₁.IsMatchableInto (B₁ : Set V) R :=
    hmatch_B₁_B₄.mono_right hB₄_sub_R (hR_disj_A₇.symm.mono_left (Finset.coe_subset.mpr hB₁_sub_A₇))
  obtain ⟨M_match, hM_max_sym, hB₁_verts⟩ :=
    SimpleGraph.exists_isMaxBipartiteMatchingBetween_subset_verts hR_disj_A₇.symm
      (Finset.coe_subset.mpr hB₁_sub_A₇) hmatch_B₁_R
  have hM_max : M_match.IsMaxBipartiteMatchingBetween R (A₇ : Set V) := hM_max_sym.symm
  obtain ⟨B₆, hB₆_sub_A₇, hB₆_sub_sdiff, hB₆_card⟩ :=
    exists_subset_sdiff_verts_of_matching hd67 hA₆_1.card_eq hA₇_1.card_eq h2s hM_max
  have hB₆_disj_B₁ : Disjoint B₆ B₁ := by
    rw [Finset.disjoint_left]
    intro v hv6 hv1
    exact (hB₆_sub_sdiff hv6).2 (hB₁_verts hv1)
  set G₂ : SimpleGraph V := G₁.genZykovSymm (A₆ : Set V) (B₆ : Set V)
  have hG₂ : G₂.IsRamseyTuranExtremal 3 s :=
    isRamseyTuranExtremal_genZykovSymm_of_matching h2s hG₁ hd67 hA₆_1 hA₇_1 hM_max hB₆_sub_sdiff
  obtain ⟨_, hind₂, -⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG₂
  have hA₆_disj_B₆ : Disjoint A₆ B₆ := hd67.mono_right hB₆_sub_A₇
  have hB₆_sub_A₃ : B₆ ⊆ A₃ := subset_of_genZykovSymm_disjoint hA₆_disj_B₆ hind₂ hA₃_1 hd36.symm
  have hB₆_disj_A₁ : Disjoint B₆ A₁ := hd13.symm.mono_left hB₆_sub_A₃
  have hB₆_disj_A₅ : Disjoint B₆ A₅ := hd35.mono_left hB₆_sub_A₃
  have hB₆_disj_B₂ : Disjoint B₆ B₂ := hA₃_disj_B₂.mono_left hB₆_sub_A₃
  have hB₆_disj_A₂ : Disjoint B₆ A₂ := hd27.symm.mono_left hB₆_sub_A₇
  have hB₆_disj_B₄ : Disjoint B₆ B₄ := hA₇_disj_B₄.mono_left hB₆_sub_A₇
  have hB₆_disj_B₅ : Disjoint B₆ B₅ := hA₇_disj_B₅.mono_left hB₆_sub_A₇
  have hA₁_2 : G₂.IsNIndepSet s A₁ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hA₁_1.1 (Or.inr hB₆_disj_A₁), hA₁_1.card_eq⟩
  have hA₂_2 : G₂.IsNIndepSet s A₂ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hA₂_1.1 (Or.inr hB₆_disj_A₂), hA₂_1.card_eq⟩
  have hA₃_2 : G₂.IsNIndepSet s A₃ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hA₃_1.1 (Or.inl hd36.symm), hA₃_1.card_eq⟩
  have hA₅_2 : G₂.IsNIndepSet s A₅ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hA₅_1.1 (Or.inr hB₆_disj_A₅), hA₅_1.card_eq⟩
  have hA₆_2 : G₂.IsNIndepSet s A₆ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hA₆_1.1 (Or.inr hA₆_disj_B₆.symm),
      hA₆_1.card_eq⟩
  have hA₇_2 : G₂.IsNIndepSet s A₇ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hA₇_1.1 (Or.inl hd67), hA₇_1.card_eq⟩
  have hB₁_2 : G₂.IsNIndepSet (3 * s - n) B₁ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hB₁_1.1 (Or.inr hB₆_disj_B₁), hB₁_1.card_eq⟩
  have hB₂_2 : G₂.IsNIndepSet (3 * s - n) B₂ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hB₂_1.1 (Or.inr hB₆_disj_B₂), hB₂_1.card_eq⟩
  have hB₃_2 : G₂.IsNIndepSet (3 * s - n) B₃ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hB₃_1.1
      (Or.inr (hA₆_disj_B₆.symm.mono_right hB₃_sub_A₆)), hB₃_1.card_eq⟩
  have hB₅_2 : G₂.IsNIndepSet (3 * s - n) B₅ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hB₅_1.1 (Or.inr hB₆_disj_B₅), hB₅_1.card_eq⟩
  have hB₆_2 : G₂.IsNIndepSet (3 * s - n) B₆ :=
    ⟨G₁.isIndepSet_genZykovSymm_right (Finset.disjoint_coe.mpr hA₆_disj_B₆), hB₆_card⟩
  have hB₇_2 : G₂.IsNIndepSet (3 * s - n) B₇ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆ hB₇_1.1
      (Or.inr (hA₆_disj_B₆.symm.mono_right hB₇_sub_A₆)), hB₇_1.card_eq⟩
  have hK₁_2 : ∀ a ∈ A₁, ∀ b ∈ B₁, G₂.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆ hK₁_1 (Or.inl hB₆_disj_A₁) (Or.inl hB₆_disj_B₁)
  have hK₂_2 : ∀ a ∈ A₂, ∀ b ∈ B₂, G₂.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆ hK₂_1 (Or.inl hB₆_disj_A₂) (Or.inl hB₆_disj_B₂)
  have hK₃_2 : ∀ a ∈ A₃, ∀ b ∈ B₃, G₂.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆ hK₃_1 (Or.inr hB₃_sub_A₆)
      (Or.inl (hA₆_disj_B₆.symm.mono_right hB₃_sub_A₆))
  have hK₅_2 : ∀ a ∈ A₅, ∀ b ∈ B₅, G₂.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆ hK₅_1 (Or.inl hB₆_disj_A₅) (Or.inl hB₆_disj_B₅)
  have hK₆_2 : ∀ a ∈ A₆, ∀ b ∈ B₆, G₂.Adj a b := by
    intro a ha b hb
    rw [SimpleGraph.genZykovSymm_adj_of_disjoint (Finset.disjoint_coe.mpr hA₆_disj_B₆)]
    exact Or.inr (Or.inl ⟨ha, hb⟩)
  have hK₇_2 : ∀ a ∈ A₇, ∀ b ∈ B₇, G₂.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆ hK₇_1 (Or.inr hB₇_sub_A₆)
      (Or.inl (hA₆_disj_B₆.symm.mono_right hB₇_sub_A₆))
  let B₆t : Finset V := B₆ \ A₄
  have hB₆t_sub : B₆t ⊆ B₆ := Finset.sdiff_subset
  have hB₆t_sdiff : (B₆t : Set V) ⊆ (A₇ : Set V) \ M_match.verts :=
    (Finset.coe_subset.mpr hB₆t_sub).trans hB₆_sub_sdiff
  set G₃ : SimpleGraph V := G₁.genZykovSymm (A₆ : Set V) (B₆t : Set V)
  have hG₃ : G₃.IsRamseyTuranExtremal 3 s :=
    isRamseyTuranExtremal_genZykovSymm_of_matching h2s hG₁ hd67 hA₆_1 hA₇_1 hM_max hB₆t_sdiff
  have hA₆_disj_B₆t : Disjoint A₆ B₆t := hA₆_disj_B₆.mono_right hB₆t_sub
  have hB₆t_disj_A₁ : Disjoint B₆t A₁ := hB₆_disj_A₁.mono_left hB₆t_sub
  have hB₆t_disj_A₂ : Disjoint B₆t A₂ := hB₆_disj_A₂.mono_left hB₆t_sub
  have hB₆t_disj_A₄ : Disjoint B₆t A₄ := Finset.sdiff_disjoint
  have hB₆t_disj_A₅ : Disjoint B₆t A₅ := hB₆_disj_A₅.mono_left hB₆t_sub
  have hB₆t_disj_B₁ : Disjoint B₆t B₁ := hB₆_disj_B₁.mono_left hB₆t_sub
  have hB₆t_disj_B₂ : Disjoint B₆t B₂ := hB₆_disj_B₂.mono_left hB₆t_sub
  have hB₆t_disj_B₄ : Disjoint B₆t B₄ := hB₆_disj_B₄.mono_left hB₆t_sub
  have hB₆t_disj_B₅ : Disjoint B₆t B₅ := hB₆_disj_B₅.mono_left hB₆t_sub
  have hA₁_3 : G₃.IsNIndepSet s A₁ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hA₁_1.1 (Or.inr hB₆t_disj_A₁), hA₁_1.card_eq⟩
  have hA₂_3 : G₃.IsNIndepSet s A₂ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hA₂_1.1 (Or.inr hB₆t_disj_A₂), hA₂_1.card_eq⟩
  have hA₃_3 : G₃.IsNIndepSet s A₃ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hA₃_1.1 (Or.inl hd36.symm), hA₃_1.card_eq⟩
  have hA₄_3 : G₃.IsNIndepSet s A₄ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hA₄_1.1 (Or.inr hB₆t_disj_A₄), hA₄_1.card_eq⟩
  have hA₅_3 : G₃.IsNIndepSet s A₅ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hA₅_1.1 (Or.inr hB₆t_disj_A₅), hA₅_1.card_eq⟩
  have hA₆_3 : G₃.IsNIndepSet s A₆ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hA₆_1.1 (Or.inr hA₆_disj_B₆t.symm),
      hA₆_1.card_eq⟩
  have hA₇_3 : G₃.IsNIndepSet s A₇ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hA₇_1.1 (Or.inl hd67), hA₇_1.card_eq⟩
  have hB₁_3 : G₃.IsNIndepSet (3 * s - n) B₁ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hB₁_1.1 (Or.inr hB₆t_disj_B₁), hB₁_1.card_eq⟩
  have hB₂_3 : G₃.IsNIndepSet (3 * s - n) B₂ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hB₂_1.1 (Or.inr hB₆t_disj_B₂), hB₂_1.card_eq⟩
  have hB₃_3 : G₃.IsNIndepSet (3 * s - n) B₃ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hB₃_1.1
      (Or.inr (hA₆_disj_B₆t.symm.mono_right hB₃_sub_A₆)), hB₃_1.card_eq⟩
  have hB₄_3 : G₃.IsNIndepSet (3 * s - n) B₄ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hB₄_1.1 (Or.inr hB₆t_disj_B₄), hB₄_1.card_eq⟩
  have hB₅_3 : G₃.IsNIndepSet (3 * s - n) B₅ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hB₅_1.1 (Or.inr hB₆t_disj_B₅), hB₅_1.card_eq⟩
  have hB₇_3 : G₃.IsNIndepSet (3 * s - n) B₇ :=
    ⟨isIndepSet_genZykovSymm_of_disjoint hA₆_disj_B₆t hB₇_1.1
      (Or.inr (hA₆_disj_B₆t.symm.mono_right hB₇_sub_A₆)), hB₇_1.card_eq⟩
  have hK₁_3 : ∀ a ∈ A₁, ∀ b ∈ B₁, G₃.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆t hK₁_1 (Or.inl hB₆t_disj_A₁) (Or.inl hB₆t_disj_B₁)
  have hK₂_3 : ∀ a ∈ A₂, ∀ b ∈ B₂, G₃.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆t hK₂_1 (Or.inl hB₆t_disj_A₂) (Or.inl hB₆t_disj_B₂)
  have hK₃_3 : ∀ a ∈ A₃, ∀ b ∈ B₃, G₃.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆t hK₃_1 (Or.inr hB₃_sub_A₆)
      (Or.inl (hA₆_disj_B₆t.symm.mono_right hB₃_sub_A₆))
  have hK₄_3 : ∀ a ∈ A₄, ∀ b ∈ B₄, G₃.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆t hK₄_1 (Or.inl hB₆t_disj_A₄) (Or.inl hB₆t_disj_B₄)
  have hK₅_3 : ∀ a ∈ A₅, ∀ b ∈ B₅, G₃.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆t hK₅_1 (Or.inl hB₆t_disj_A₅) (Or.inl hB₆t_disj_B₅)
  have hK₇_3 : ∀ a ∈ A₇, ∀ b ∈ B₇, G₃.Adj a b :=
    adj_genZykovSymm_of_forall_adj hA₆_disj_B₆t hK₇_1 (Or.inr hB₇_sub_A₆)
      (Or.inl (hA₆_disj_B₆t.symm.mono_right hB₇_sub_A₆))
  exact false_of_stages_DE hmin hG₂ hG₃ rfl rfl hB₆_sub_A₃ hB₆_sub_A₇ hB₆_card
    hA₁_2 hA₂_2 hA₃_2 hA₅_2 hA₆_2 hA₇_2 hB₁_2 hB₂_2 hB₃_2 hB₅_2 hB₆_2 hB₇_2
    hK₁_2 hK₂_2 hK₃_2 hK₅_2 hK₆_2 hK₇_2
    hA₁_3 hA₂_3 hA₃_3 hA₄_3 hA₅_3 hA₆_3 hA₇_3 hB₁_3 hB₂_3 hB₃_3 hB₄_3 hB₅_3 hB₇_3
    hK₁_3 hK₂_3 hK₃_3 hK₄_3 hK₅_3 hK₇_3
    hd13 hd14 hd17 hd24 hd25 hd27 hd35 hd36 hd67
    hnd12 hnd15 hnd16 hnd23 hnd26 hnd34 hnd37 hnd45 hnd46 hnd47 hnd56 hnd57

end Papers.arxiv_2308_06070
