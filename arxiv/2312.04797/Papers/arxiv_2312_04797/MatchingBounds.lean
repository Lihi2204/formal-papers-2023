module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Distribution of
   signless Laplacian eigenvalues and graph invariants", arXiv:2312.04797,
   https://arxiv.org/abs/2312.04797, DOI: https://doi.org/10.1016/j.laa.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.StarCover
public import PaperLib.Combinatorics.SpectralGraph.SignlessSpectra
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Sum
import Papers.arxiv_2312_04797.EquitableAndDiamThree
import Papers.arxiv_2312_04797.ThetaTwoThreeThree
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Signless Laplacian Eigenvalue Bounds via Matching and Independence Numbers

Formalizes Section 3.1 of `arXiv:2312.04797` under standard Lean axioms, building on
`Papers.arxiv_2312_04797.ThetaTwoThreeThree`.

## Main declarations

* `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_Ico_zero_one_le_maxMatchingSize_sub_one`:
  `m_G([0, 1)) ≤ ν(G) - 1` (`2 ≤ δ(G)`, `G` not a disjoint union of `C_5`).
* `Papers.arxiv_2312_04797.indepNum_le_min_signlessLapEigenvalueCount` and
  `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_le_indepNum_le_of_minDegree_eq_one`:
  `α(G) ≤ min(m_G([δ(G), 2n - 2]), m_G([0, Δ(G)]))` and `m_G([0, 1)) ≤ α(G) ≤ m_G([1, 2n - 2])`
  (`δ(G) = 1`).
* `Papers.arxiv_2312_04797.exists_matchingBounds_sharpness_witnesses`:
  sharpness witnesses on `K_{2, 3}`, `P_6`, and `K_{1, 3}`.

Source: `main.tex` L406–484; see `ThetaTwoThreeThree` for the
`arXiv:2312.04797v2` L424 `Θ(2, 3, 3)` erratum counterexample.
-/

public section

namespace Papers.arxiv_2312_04797

open SimpleGraph Matrix
open scoped Matrix Polynomial Finset

/-! ### 1. Main Matching Bound Theorem for `δ(G) ≥ 2` -/

private lemma le_maxMatchingSize_sub_one_of_spanning_sum
    {V U W : Type*} [Fintype V] [Fintype U]
    {G : SimpleGraph V} {A : SimpleGraph U} {B : SimpleGraph W} (e : U ⊕ W ≃ V)
    (hA_adj : ∀ x y : U, A.Adj x y → G.Adj (e (.inl x)) (e (.inl y)))
    (hB_adj : ∀ x y : W, B.Adj x y → G.Adj (e (.inr x)) (e (.inr y)))
    (hA_cnt : A.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ A.maxMatchingSize - 1)
    (hA_pos : 1 ≤ A.maxMatchingSize) (hB_iso : B.HasNoIsolatedVertices) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize - 1 := by
  have : Finite W := Finite.of_injective (fun w ↦ e (.inr w)) (e.injective.comp Sum.inr_injective)
  have : Fintype W := Fintype.ofFinite W
  let K : SimpleGraph V := (A ⊕g B).map e.toEmbedding
  have hKG : K ≤ G := fun u v huv ↦ by
    rw [map_adj] at huv; obtain ⟨p, q, hpq, rfl, rfl⟩ := huv
    rcases p with x | x <;> rcases q with y | y <;> first
      | exact hA_adj _ _ hpq | exact hB_adj _ _ hpq
      | exact (not_adj_sum_inl_inr _ _ hpq).elim
      | exact (not_adj_sum_inl_inr _ _ hpq.symm).elim
  have hiso : A ⊕g B ≃g K := SimpleGraph.Iso.map e (A ⊕g B)
  have hcnt := (signlessLapEigenvalueCount_Ico_zero_anti hKG 1).trans_eq <|
    (hiso.symm.signlessLapEigenvalueCount_eq _).trans (signlessLapEigenvalueCount_sum A B _)
  have hB_cnt := hB_iso.signlessLapEigenvalueCount_Ico_zero_one_le_maxMatchingSize
  have hmatch := ((maxMatchingSize_sum A B).symm.trans (maxMatchingSize_congr hiso)).trans_le
    (maxMatchingSize_mono hKG)
  omega

private lemma le_maxMatchingSize_sub_one_of_emb
    {V U : Type*} [Fintype V] [Fintype U] {G : SimpleGraph V} {A : SimpleGraph U}
    (f : U → V) (hf : Function.Injective f) (hadj : ∀ x y : U, A.Adj x y → G.Adj (f x) (f y))
    (hA_cnt : A.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ A.maxMatchingSize - 1)
    (hA_pos : 1 ≤ A.maxMatchingSize) (hB_iso : (G.induce (Set.range f)ᶜ).HasNoIsolatedVertices) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize - 1 := by
  classical
  let e : U ⊕ ↥((Set.range f)ᶜ) ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range f))
  exact le_maxMatchingSize_sub_one_of_spanning_sum e
    (fun x y hxy ↦ by simpa [e] using hadj x y hxy) (fun _ _ h ↦ h) hA_cnt hA_pos hB_iso

private noncomputable def compClosedSumIso {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsCompClosed S) : G ≃g (G.induce S ⊕g G.induce Sᶜ) := by
  classical
  exact SimpleGraph.Iso.symm
    { toEquiv := Equiv.Set.sumCompl S
      map_rel_iff' := fun {u v} ↦ by
        rcases u with x | x <;> rcases v with y | y <;>
          simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr,
            sum_adj_inl, sum_adj_inr, induce_adj]
        · exact ⟨fun h ↦ (y.2 (hS x.2 h)).elim, fun h ↦ (not_adj_sum_inl_inr x y h).elim⟩
        · exact ⟨fun h ↦ (x.2 (hS y.2 h.symm)).elim,
            fun h ↦ (not_adj_sum_inl_inr y x h.symm).elim⟩ }

private lemma injective_ifZero {V : Type*} {n : ℕ} {x : V} {g : ℕ → V}
    (hg : ∀ i j, i < n → j < n → g i = g j → i = j) (hx : ∀ i < n, g i ≠ x) :
    Function.Injective (fun r : Fin (n + 1) ↦ if r.val = 0 then x else g (r.val - 1)) := by
  intro a b hab
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp only [ha, hb, ↓reduceIte] at hab
  · exact Fin.ext (by omega)
  · exact absurd hab.symm (hx _ (by omega))
  · exact absurd hab (hx _ (by omega))
  · exact Fin.ext (by have := hg _ _ (by omega) (by omega) hab; omega)

private def cycShift (k : ℕ) (i : Fin k) (s : ℕ) : Fin k := ⟨(i.val + s) % k, Nat.mod_lt _ i.pos⟩

private lemma cycShift_zero {k : ℕ} (i : Fin k) : cycShift k i 0 = i :=
  Fin.ext (by simpa [cycShift] using Nat.mod_eq_of_lt i.isLt)

private lemma cycShift_add {k : ℕ} (i : Fin k) (a b : ℕ) :
    cycShift k (cycShift k i a) b = cycShift k i (a + b) :=
  Fin.ext (by simp [cycShift, add_assoc])

private lemma cycShift_inj {k : ℕ} {i : Fin k} {a b : ℕ} (ha : a < k) (hb : b < k)
    (h : cycShift k i a = cycShift k i b) : a = b := by
  have hv := congrArg Fin.val h; dsimp [cycShift] at hv
  have hm : ∀ s < k, (i.val + s) % k = if i.val + s < k then i.val + s else i.val + s - k :=
    fun s hs ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hm a ha, hm b hb] at hv; split_ifs at hv <;> omega

private def cycDiff (k : ℕ) (a b : Fin k) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else k + b.val - a.val

private lemma cycDiff_lt {k : ℕ} (a b : Fin k) : cycDiff k a b < k := by
  dsimp [cycDiff]; split_ifs <;> omega

private lemma cycShift_cycDiff {k : ℕ} (a b : Fin k) : cycShift k a (cycDiff k a b) = b := by
  apply Fin.ext; dsimp [cycShift, cycDiff]; split_ifs
  · rw [show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
  · rw [show a.val + (k + b.val - a.val) = k + b.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt b.isLt]

private lemma cycDiff_pos_of_ne {k : ℕ} {a b : Fin k} (hab : a ≠ b) : 0 < cycDiff k a b := by
  have : a.val ≠ b.val := fun h ↦ hab (Fin.ext h); dsimp [cycDiff]; split_ifs <;> omega

private lemma cycDiff_add_symm {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    cycDiff k a b + cycDiff k b a = k := by
  have : a.val ≠ b.val := fun h ↦ hab (Fin.ext h); dsimp [cycDiff]; split_ifs <;> omega

private def IsCycleEmb {V : Type*} (G : SimpleGraph V) (k : ℕ) (f : Fin k → V) : Prop :=
  3 ≤ k ∧ Function.Injective f ∧ ∀ i : Fin k, G.Adj (f i) (f (cycShift k i 1))

private lemma IsCycleEmb.adj_shift {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hf : IsCycleEmb G k f) (a : Fin k) (s : ℕ) :
    G.Adj (f (cycShift k a s)) (f (cycShift k a (s + 1))) := by
  rw [← cycShift_add]; exact hf.2.2 _

private lemma IsCycleEmb.adj_cycleGraph {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hf : IsCycleEmb G k f) :
    ∀ i j : Fin k, (cycleGraph k).Adj i j → G.Adj (f i) (f j) := by
  intro i j hij; have hk1 : 1 < k := (by have := hf.1; omega); have : NeZero k := ⟨by omega⟩
  have hstep : ∀ x : Fin k, x + 1 = cycShift k x 1 := fun x ↦
    Fin.ext (by simp [cycShift, Fin.val_add, Nat.mod_eq_of_lt hk1])
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl <;>
    rw [hstep] <;> [exact hf.2.2 _; exact (hf.2.2 _).symm]

private lemma le_maxMatchingSize_sub_one_of_cycleEmb {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} {g : Fin m → V} (hg : IsCycleEmb G m g) (hm5 : m ≠ 5)
    (hB_iso : (G.induce (Set.range g)ᶜ).HasNoIsolatedVertices) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize - 1 :=
  le_maxMatchingSize_sub_one_of_emb g hg.2.1 hg.adj_cycleGraph
    (signlessLapEigenvalueCount_cycleGraph_le_maxMatchingSize_sub_one hg.1 hm5)
    (by rw [maxMatchingSize_cycleGraph]; have := hg.1; omega) hB_iso

private lemma exists_isCycleEmb {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∃ k : ℕ, ∃ f : Fin k → V, IsCycleEmb G k f := by
  have hnot : ¬ G.IsAcyclic := fun h ↦ by
    obtain ⟨v, _⟩ := h.exists_degree_le_one; have := hdeg v; omega
  obtain ⟨_, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot
  refine ⟨c.length, fun i ↦ c.getVert i.val, hc.three_le_length, fun i j hij ↦
    Fin.ext (hc.getVert_injOn' (by simp; omega) (by simp; omega) hij), fun i ↦ ?_⟩
  have hstep := c.adj_getVert_succ i.isLt; dsimp [cycShift]
  by_cases hi : i.val + 1 < c.length
  · rwa [Nat.mod_eq_of_lt hi]
  have heq : i.val + 1 = c.length := by omega
  rw [heq, Nat.mod_self, c.getVert_zero]; rwa [heq, c.getVert_length] at hstep

private def isoVerts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun u ↦ u ∉ S ∧ ∀ v, v ∉ S → ¬ G.Adj u v

private lemma mem_isoVerts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {u : V} :
    u ∈ isoVerts G S ↔ u ∉ S ∧ ∀ v, v ∉ S → ¬ G.Adj u v := by simp [isoVerts]

private lemma hasNoIsolatedVertices_induce_compl_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)ᶜ).HasNoIsolatedVertices ↔ isoVerts G S = ∅ := by
  rw [hasNoIsolatedVertices_iff, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_isoVerts, not_and, not_forall, not_not, Set.mem_compl_iff, Finset.mem_coe,
    Subtype.forall, induce_adj, Subtype.exists]

private lemma card_isoVerts_lt_of {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S S' : Finset V} {w : V} (hw : w ∈ isoVerts G S) (hw' : w ∈ S')
    (hsub : S' ⊆ S ∪ isoVerts G S) (hrep : ∀ u ∈ S, u ∉ S' → ∃ v, v ∉ S' ∧ G.Adj u v) :
    (isoVerts G S').card < (isoVerts G S).card := by
  refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hle ↦ (mem_isoVerts.mp (hle hw)).1 hw'⟩
  rw [mem_isoVerts] at hu ⊢
  have huS : u ∉ S := fun huS ↦ let ⟨v, hv', huv⟩ := hrep u huS hu.1; hu.2 v hv' huv
  refine ⟨huS, fun v hvS huv ↦ hu.2 v (fun hvS' ↦ (mem_isoVerts.mp
    ((Finset.mem_union.mp (hsub hvS')).resolve_left hvS)).2 u huS huv.symm) huv⟩

private lemma k4_aligned_cycle_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : Fin 4 → V} (hf : IsCycleEmb G 4 f)
    (hW1 : ∀ w ∈ isoVerts G (Finset.univ.image f), G.Adj w (f 0) ∧ G.Adj w (f 2)) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize - 1 := by
  let S := Finset.univ.image f; let W := isoVerts G S; let U := Fin 2 ⊕ (Fin 2 ⊕ W)
  let A := completeBipartiteGraph (Fin 2) (Fin 2 ⊕ W)
  let A' := completeBipartiteGraph (Fin 2) (Fin (2 + W.card))
  let g : U → V
    | .inl 0 => f 0 | .inl 1 => f 2
    | .inr (.inl 0) => f 1 | .inr (.inl 1) => f 3 | .inr (.inr w) => w.1
  have hnotW : ∀ i : Fin 4, ∀ x : W, f i ≠ x.1 := fun i x h ↦
    (mem_isoVerts.mp x.2).1 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hg_inj : Function.Injective g := fun u₁ u₂ hu ↦ by
    rcases u₁ with a₁ | (b₁ | w₁) <;> rcases u₂ with a₂ | (b₂ | w₂) <;> first
      | (fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | exact absurd (hf.2.1 hu) (by decide))
      | (fin_cases a₁ <;> fin_cases b₂ <;> exact absurd (hf.2.1 hu) (by decide))
      | (fin_cases a₁ <;> exact (hnotW _ _ hu).elim)
      | (fin_cases b₁ <;> fin_cases a₂ <;> exact absurd (hf.2.1 hu) (by decide))
      | (fin_cases b₁ <;> fin_cases b₂ <;> first | rfl | exact absurd (hf.2.1 hu) (by decide))
      | (fin_cases b₁ <;> exact (hnotW _ _ hu).elim)
      | (fin_cases a₂ <;> exact (hnotW _ _ hu.symm).elim)
      | (fin_cases b₂ <;> exact (hnotW _ _ hu.symm).elim)
      | exact congrArg (fun x : W ↦ (Sum.inr (Sum.inr x) : U)) (Subtype.ext hu)
  have hrange : Set.range g = (S ∪ W : Finset V) := by
    ext v; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_union]; constructor
    · rintro ⟨a | (b | w), rfl⟩ <;> [fin_cases a; fin_cases b; exact Or.inr w.2] <;>
        exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · rintro (hvS | hvW) <;> [skip; exact ⟨.inr (.inr ⟨v, hvW⟩), rfl⟩]
      rcases Finset.mem_image.mp hvS with ⟨i, _, rfl⟩; fin_cases i <;>
        [exact ⟨.inl 0, rfl⟩; exact ⟨.inr (.inl 0), rfl⟩; exact ⟨.inl 1, rfl⟩;
         exact ⟨.inr (.inl 1), rfl⟩]
  have hA_adj : ∀ x y : U, A.Adj x y → G.Adj (g x) (g y) := by
    have hc : ∀ (a : Fin 2) (b : Fin 2 ⊕ W), G.Adj (g (.inl a)) (g (.inr b)) := fun a b ↦ by
      fin_cases a <;> rcases b with b | w
      · fin_cases b <;> [exact hf.2.2 0; exact (hf.2.2 3).symm]
      · exact (hW1 w.1 w.2).1.symm
      · fin_cases b <;> [exact (hf.2.2 1).symm; exact hf.2.2 2]
      · exact (hW1 w.1 w.2).2.symm
    rintro (a | b) (a' | b') hxy <;> [simp [A] at hxy; exact hc a b';
      exact (hc a' b).symm; simp [A] at hxy]
  have hB_iso : (G.induce (Set.range g)ᶜ).HasNoIsolatedVertices := by
    rw [hrange, hasNoIsolatedVertices_iff]; rintro ⟨u, hu⟩
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] at hu
    obtain ⟨v, hvS, huv⟩ : ∃ v, v ∉ S ∧ G.Adj u v := by
      by_contra! h; exact hu.2 (mem_isoVerts.mpr ⟨hu.1, h⟩)
    exact ⟨⟨v, fun hv ↦ (Finset.mem_union.mp hv).elim hvS fun hvW ↦
      (mem_isoVerts.mp hvW).2 u hu.1 huv.symm⟩, huv⟩
  let hA_iso : A ≃g A' := {
    toEquiv := Equiv.sumCongr (Equiv.refl (Fin 2))
      ((Equiv.sumCongr (Equiv.refl (Fin 2)) (W.equivFinOfCardEq rfl)).trans finSumFinEquiv)
    map_rel_iff' := fun {x y} ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> simp [A, A'] }
  have hA_cnt : A.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ A.maxMatchingSize - 1 := by
    rw [hA_iso.signlessLapEigenvalueCount_eq, maxMatchingSize_congr hA_iso]
    dsimp only [A']; rw [show 2 + W.card = 4 + W.card - 2 by omega]
    exact (signlessLapEigenvalueCount_completeBipartiteGraph_fin_two_eq (by omega)).le
  have hA_pos : 1 ≤ A.maxMatchingSize := by
    rw [maxMatchingSize_congr hA_iso, maxMatchingSize_completeBipartiteGraph,
      Fintype.card_fin, Fintype.card_fin]; omega
  exact le_maxMatchingSize_sub_one_of_emb g hg_inj hA_adj hA_cnt hA_pos hB_iso

private lemma w_nonempty_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {k : ℕ} {f : Fin k → V} (hf : IsCycleEmb G k f)
    (hmin : ∀ k' (f' : Fin k' → V), IsCycleEmb G k' f' →
      (isoVerts G (Finset.univ.image f)).card ≤ (isoVerts G (Finset.univ.image f')).card)
    (hW_ne : (isoVerts G (Finset.univ.image f)).Nonempty) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize - 1 := by
  let S : Finset V := Finset.univ.image f; let W : Finset V := isoVerts G S
  have hk3 : 3 ≤ k := hf.1
  have hfS : ∀ i : Fin k, f i ∈ S := fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hne_W : ∀ w ∈ W, ∀ i : Fin k, f i ≠ w :=
    fun w hw i h ↦ (mem_isoVerts.mp hw).1 (h ▸ hfS i)
  have hw_pair : ∀ w ∈ W, ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ G.Adj w (f i₁) ∧ G.Adj w (f i₂) :=
    fun w hw ↦ by
      have hw_sub : G.neighborFinset w ⊆ S := fun y hy ↦ by
        by_contra hyS; exact (mem_isoVerts.mp hw).2 y hyS ((G.mem_neighborFinset _ _).mp hy)
      obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ :=
        Finset.one_lt_card.mp (by rw [G.card_neighborFinset_eq_degree]; exact hdeg w)
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (hw_sub hy₁)
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (hw_sub hy₂)
      exact ⟨i₁, i₂, fun h ↦ hy_ne (congrArg f h),
        (G.mem_neighborFinset _ _).mp hy₁, (G.mem_neighborFinset _ _).mp hy₂⟩
  have hlt_absurd : ∀ {k'} (f' : Fin k' → V), IsCycleEmb G k' f' →
      (∃ w ∈ W, w ∈ Finset.univ.image f') → Finset.univ.image f' ⊆ S ∪ W →
      S ⊆ Finset.univ.image f' → False := fun f' hf' ⟨w, hw, hw'⟩ hsub hsup ↦ by
    have := card_isoVerts_lt_of hw hw' hsub fun u huS huS' ↦ (huS' (hsup huS)).elim
    have := hmin _ f' hf'; dsimp only [W, S] at *; omega
  by_cases hk_eq3 : k = 3
  · subst hk_eq3; obtain ⟨w, hw⟩ := hW_ne; obtain ⟨i₁, i₂, hi_ne, hw1, hw2⟩ := hw_pair w hw
    obtain ⟨i₃, hi31, hi32⟩ : ∃ i₃ : Fin 3, i₃ ≠ i₁ ∧ i₃ ≠ i₂ :=
      (by decide : ∀ p q : Fin 3, p ≠ q → ∃ r : Fin 3, r ≠ p ∧ r ≠ q) i₁ i₂ hi_ne
    have hc_adj : ∀ a b : Fin 3, a ≠ b → G.Adj (f a) (f b) := fun a b hab ↦ by
      have hcyc : ∀ p q : Fin 3, p ≠ q → q = cycShift 3 p 1 ∨ p = cycShift 3 q 1 := by decide
      rcases hcyc a b hab with rfl | rfl <;> [exact hf.2.2 a; exact (hf.2.2 b).symm]
    let f' : Fin 4 → V := ![w, f i₁, f i₃, f i₂]
    have hm : ∀ r : Fin 4, f' r ∈ Finset.univ.image f' := fun r ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hf'_inj : Function.Injective f' := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp only [f'] at hab <;> first
        | rfl | exact absurd hab (hne_W w hw _).symm | exact absurd hab (hne_W w hw _)
        | exact absurd (hf.2.1 hab) hi31.symm | exact absurd (hf.2.1 hab) hi_ne
        | exact absurd (hf.2.1 hab) hi31 | exact absurd (hf.2.1 hab) hi32
        | exact absurd (hf.2.1 hab) hi_ne.symm | exact absurd (hf.2.1 hab) hi32.symm
    have hf'_emb : IsCycleEmb G 4 f' := ⟨by omega, hf'_inj, fun r ↦ by
      fin_cases r <;> first
        | exact hw1 | exact hc_adj i₁ i₃ hi31.symm | exact hc_adj i₃ i₂ hi32 | exact hw2.symm⟩
    refine False.elim (hlt_absurd f' hf'_emb ⟨w, hw, hm 0⟩
      (Finset.image_subset_iff.mpr fun a _ ↦ by
        fin_cases a <;> first
          | exact Finset.mem_union_right _ hw | exact Finset.mem_union_left _ (hfS _))
      (Finset.image_subset_iff.mpr fun a _ ↦ by
        rcases (by decide : ∀ p q r : Fin 3, p ≠ q → r ≠ p → r ≠ q →
          ∀ x : Fin 3, x = p ∨ x = r ∨ x = q) i₁ i₂ i₃ hi_ne hi31 hi32 a with
          rfl | rfl | rfl <;> [exact hm 1; exact hm 2; exact hm 3]))
  have hshorter_cycle : ∀ w ∈ W, ∀ (a : Fin k) (d : ℕ), 1 ≤ d → d + 3 ≤ k →
      G.Adj w (f a) → G.Adj w (f (cycShift k a d)) → False := by
    intro w hw a d hd1 hd3 hwa hwb; let k' := d + 2
    let f' : Fin k' → V := fun r ↦ if r.val = 0 then w else f (cycShift k a (r.val - 1))
    have hf'_inj : Function.Injective f' := injective_ifZero
      (fun i j hi hj h ↦ cycShift_inj (by omega) (by omega) (hf.2.1 h))
      fun i _ h ↦ hne_W w hw _ h
    have hf'_emb : IsCycleEmb G k' f' := ⟨by omega, hf'_inj, fun r ↦ by
      by_cases hr0 : r.val = 0
      · have hr_eq : r = 0 := Fin.ext hr0; subst hr_eq; have h1k : 1 < k' := by omega
        rw [show cycShift k' 0 1 = ⟨1, h1k⟩ from
          Fin.ext (by simp [cycShift, Nat.mod_eq_of_lt h1k])]
        simpa [f', Nat.mod_eq_of_lt h1k, cycShift_zero] using hwa
      · have hr0' : r ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
        by_cases hrd : r.val = d + 1
        · rw [show cycShift k' r 1 = 0 from Fin.ext (by simp [cycShift, k', hrd])]
          simpa [f', hr0', hrd] using hwb.symm
        · rw [show cycShift k' r 1 = ⟨r.val + 1, by omega⟩ from
            Fin.ext (by simp [cycShift, Nat.mod_eq_of_lt (show r.val + 1 < k' by omega)])]
          have hstep := hf.adj_shift a (r.val - 1)
          rw [show r.val - 1 + 1 = r.val by omega] at hstep; simpa [f', hr0'] using hstep⟩
    have hlt : (isoVerts G (Finset.univ.image f')).card < W.card := by
      refine card_isoVerts_lt_of hw (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f']⟩)
        (Finset.image_subset_iff.mpr fun r _ ↦ by
          by_cases hr0 : r.val = 0 <;> simp only [f', hr0, ↓reduceIte] <;>
            [exact Finset.mem_union_right S hw; exact Finset.mem_union_left W (hfS _)])
        fun u huS huS' ↦ ?_
      rcases Finset.mem_image.mp huS with ⟨j, _, rfl⟩
      let t := cycDiff k a j; have ht_lt := cycDiff_lt a j
      have hj_eq : j = cycShift k a t := (cycShift_cycDiff a j).symm
      have ht_gt : d < t := Nat.lt_of_not_le fun htle ↦ huS'
        (Finset.mem_image.mpr ⟨⟨t + 1, by omega⟩, Finset.mem_univ _, by simp [f', hj_eq]⟩)
      have hnotS' : ∀ {s : ℕ}, d + 1 ≤ s → s < k →
          f (cycShift k a s) ∉ Finset.univ.image f' := fun {s} hs1 hs2 hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
        by_cases hr0 : r.val = 0 <;> simp only [f', hr0, ↓reduceIte] at hr
        · exact hne_W w hw _ hr.symm
        · have := cycShift_inj (by omega) hs2 (hf.2.1 hr); omega
      by_cases htk : t + 1 < k
      · exact ⟨f (cycShift k a (t + 1)), hnotS' (by omega) htk, hj_eq ▸ hf.adj_shift a t⟩
      · exact ⟨f (cycShift k a (t - 1)), hnotS' (by omega) (by omega),
          by rw [hj_eq, show t = t - 1 + 1 by omega]; exact (hf.adj_shift a (t - 1)).symm⟩
    have := hmin k' f' hf'_emb; dsimp only [W, S] at hlt; omega
  by_cases hk5 : 5 ≤ k
  · obtain ⟨w, hw⟩ := hW_ne; obtain ⟨i₁, i₂, hi_ne, hw1, hw2⟩ := hw_pair w hw
    have hsum := cycDiff_add_symm hi_ne
    by_cases hc1 : cycDiff k i₁ i₂ + 3 ≤ k
    · exact (hshorter_cycle w hw i₁ (cycDiff k i₁ i₂) (cycDiff_pos_of_ne hi_ne) hc1 hw1
        (by rwa [cycShift_cycDiff])).elim
    · exact (hshorter_cycle w hw i₂ (cycDiff k i₂ i₁) (cycDiff_pos_of_ne hi_ne.symm)
        (by omega) hw2 (by rwa [cycShift_cycDiff])).elim
  obtain rfl : k = 4 := by omega
  have hno_c : ∀ w ∈ W, ∀ i : Fin 4, ¬ (G.Adj w (f i) ∧ G.Adj w (f (cycShift 4 i 1))) :=
    fun w hw i ⟨h1, h2⟩ ↦ hshorter_cycle w hw i 1 le_rfl (by omega) h1 h2
  have hfin4 : ∀ a b : Fin 4, a ≠ b → b ≠ cycShift 4 a 1 → a ≠ cycShift 4 b 1 →
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by decide
  have hclass : ∀ w ∈ W,
      (G.Adj w (f 0) ∧ G.Adj w (f 2) ∧ ¬ G.Adj w (f 1) ∧ ¬ G.Adj w (f 3)) ∨
      (G.Adj w (f 1) ∧ G.Adj w (f 3) ∧ ¬ G.Adj w (f 0) ∧ ¬ G.Adj w (f 2)) := fun w hw ↦ by
    obtain ⟨i₁, i₂, hi_ne, hw1, hw2⟩ := hw_pair w hw
    have hn0 : G.Adj w (f 0) → ¬ G.Adj w (f 1) ∧ ¬ G.Adj w (f 3) :=
      fun h0 ↦ ⟨fun h1 ↦ hno_c w hw 0 ⟨h0, h1⟩, fun h3 ↦ hno_c w hw 3 ⟨h3, h0⟩⟩
    have hn1 : G.Adj w (f 1) → ¬ G.Adj w (f 0) ∧ ¬ G.Adj w (f 2) :=
      fun h1 ↦ ⟨fun h0 ↦ hno_c w hw 0 ⟨h0, h1⟩, fun h2 ↦ hno_c w hw 1 ⟨h1, h2⟩⟩
    rcases hfin4 i₁ i₂ hi_ne (fun h ↦ hno_c w hw i₁ ⟨hw1, h ▸ hw2⟩)
      (fun h ↦ hno_c w hw i₂ ⟨hw2, h ▸ hw1⟩) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
        | exact Or.inl ⟨hw1, hw2, hn0 hw1⟩ | exact Or.inl ⟨hw2, hw1, hn0 hw2⟩
        | exact Or.inr ⟨hw1, hw2, hn1 hw1⟩ | exact Or.inr ⟨hw2, hw1, hn1 hw2⟩
  let W₁ := W.filter fun w ↦ G.Adj w (f 0); let W₂ := W.filter fun w ↦ G.Adj w (f 1)
  by_cases hW1_ne : W₁.Nonempty
  · by_cases hW2_ne : W₂.Nonempty
    · obtain ⟨w₁, hw₁⟩ := hW1_ne; obtain ⟨w₂, hw₂⟩ := hW2_ne
      have hw₁W := (Finset.mem_filter.mp hw₁).1; have hw₂W := (Finset.mem_filter.mp hw₂).1
      have hw₁_p := (hclass w₁ hw₁W).resolve_right fun h ↦ h.2.2.1 (Finset.mem_filter.mp hw₁).2
      have hw₂_p := (hclass w₂ hw₂W).resolve_left fun h ↦ h.2.2.1 (Finset.mem_filter.mp hw₂).2
      have hw12_ne : w₁ ≠ w₂ := fun h ↦ hw₂_p.2.2.1 (h ▸ hw₁_p.1)
      let f' : Fin 6 → V := ![f 0, f 1, w₂, f 3, f 2, w₁]
      have hm' : ∀ r : Fin 6, f' r ∈ Finset.univ.image f' := fun r ↦
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hf'_inj : Function.Injective f' := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp only [f'] at hab <;> first
          | rfl | exact absurd hab (hne_W w₁ hw₁W _) | exact absurd hab.symm (hne_W w₁ hw₁W _)
          | exact absurd hab (hne_W w₂ hw₂W _) | exact absurd hab.symm (hne_W w₂ hw₂W _)
          | exact absurd hab hw12_ne | exact absurd hab hw12_ne.symm
          | exact absurd (hf.2.1 hab) (by decide)
      have hf'_emb : IsCycleEmb G 6 f' := ⟨by omega, hf'_inj, fun a ↦ by
        fin_cases a <;> first
          | exact hf.2.2 0 | exact hw₂_p.1.symm | exact hw₂_p.2.1
          | exact (hf.2.2 2).symm | exact hw₁_p.2.1.symm | exact hw₁_p.1⟩
      refine False.elim (hlt_absurd f' hf'_emb ⟨w₁, hw₁W, hm' 5⟩
        (Finset.image_subset_iff.mpr fun a _ ↦ by
          fin_cases a <;> first
            | exact Finset.mem_union_right _ hw₁W | exact Finset.mem_union_right _ hw₂W
            | exact Finset.mem_union_left _ (hfS _))
        (Finset.image_subset_iff.mpr fun a _ ↦ by
          fin_cases a <;> first | exact hm' 0 | exact hm' 1 | exact hm' 4 | exact hm' 3))
    · rw [Finset.not_nonempty_iff_eq_empty] at hW2_ne
      refine k4_aligned_cycle_bound hf fun w hw ↦ (hclass w hw).elim (fun h ↦ ⟨h.1, h.2.1⟩)
        fun h ↦ absurd (show w ∈ W₂ from Finset.mem_filter.mpr ⟨hw, h.1⟩) (by simp [hW2_ne])
  · rw [Finset.not_nonempty_iff_eq_empty] at hW1_ne
    let f_rot : Fin 4 → V := ![f 1, f 2, f 3, f 0]
    have hf_rot : IsCycleEmb G 4 f_rot := ⟨by omega, fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp only [f_rot] at hab <;> first
        | rfl | exact absurd (hf.2.1 hab) (by decide),
      fun i ↦ by fin_cases i <;> exact hf.2.2 _⟩
    have hS_rot : Finset.univ.image f_rot = S := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> exact ⟨_, hi⟩, fun ⟨i, hi⟩ ↦ by
        fin_cases i <;> [exact ⟨3, hi⟩; exact ⟨0, hi⟩; exact ⟨1, hi⟩; exact ⟨2, hi⟩]⟩
    refine k4_aligned_cycle_bound hf_rot fun w hw ↦ ?_
    have hwW : w ∈ W := by simpa only [W, hS_rot] using hw
    rcases hclass w hwW with h | h
    · exact absurd (show w ∈ W₁ from Finset.mem_filter.mpr ⟨hwW, h.1⟩) (by simp [hW1_ne])
    · exact ⟨h.1, h.2.1⟩

private lemma hasNoIsolated_compl_of_comp {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S A : Finset V}
    (hcomp_noiso : (G.induce (S : Set V)ᶜ).HasNoIsolatedVertices)
    (c_H : (G.induce (S : Set V)ᶜ).ConnectedComponent) (hAS : ∀ x ∈ A, x ∉ S)
    (hAH : ∀ (x : V) (hx : x ∈ A), (⟨x, hAS x hx⟩ : ↥((S : Set V)ᶜ)) ∈ c_H.supp)
    (hH_noiso : (((G.induce (S : Set V)ᶜ).induce c_H.supp).induce
      {z : c_H.supp | z.1.1 ∉ A}).HasNoIsolatedVertices) :
    (G.induce ((A ∪ S : Finset V) : Set V)ᶜ).HasNoIsolatedVertices := by
  let G_R := G.induce (S : Set V)ᶜ; have hcH_closed := G_R.isCompClosed_supp c_H
  rw [hasNoIsolatedVertices_iff]; rintro ⟨x, hx⟩
  simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] at hx
  by_cases hxH : (⟨x, hx.2⟩ : ↥((S : Set V)ᶜ)) ∈ c_H.supp
  · obtain ⟨⟨yH, hyA⟩, hxy⟩ := (hasNoIsolatedVertices_iff.mp hH_noiso) ⟨⟨⟨x, hx.2⟩, hxH⟩, hx.1⟩
    exact ⟨⟨yH.1.1, fun h ↦ (Finset.mem_union.mp h).elim hyA yH.1.2⟩, hxy⟩
  · obtain ⟨yR, hyR⟩ := (hasNoIsolatedVertices_iff.mp hcomp_noiso) ⟨x, hx.2⟩
    exact ⟨⟨yR.1, fun h ↦ (Finset.mem_union.mp h).elim
      (fun hyA ↦ hxH (hcH_closed (Subtype.eta yR yR.2 ▸ hAH yR.1 hyA) hyR.symm)) yR.2⟩, hyR⟩

private lemma c5_chord_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Fin 5 → V} (hf : IsCycleEmb G 5 f) (hcard5 : Fintype.card V = 5)
    (hnotC5 : IsEmpty (G ≃g cycleGraph 5)) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize - 1 := by
  classical
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf.2.1, by rw [Fintype.card_fin, hcard5]⟩
  have hex_chord : ∃ i j : Fin 5, G.Adj (f i) (f j) ∧ ¬ (cycleGraph 5).Adj i j := by
    by_contra! hno; let e5 : Fin 5 ≃ V := Equiv.ofBijective f hf_bij
    exact hnotC5.false { toEquiv := e5.symm, map_rel_iff' := (fun {u v} ↦ by
      obtain ⟨i, rfl⟩ := e5.surjective u; obtain ⟨j, rfl⟩ := e5.surjective v
      simp only [Equiv.symm_apply_apply]; exact ⟨hf.adj_cycleGraph i j, hno i j⟩) }
  obtain ⟨i, j, hij_adj, hij_notC⟩ := hex_chord
  have hdiag_all : ∀ a b : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
      cycShift 5 a 2 = b ∨ cycShift 5 b 2 = a := by decide
  obtain ⟨a, ha_adj⟩ : ∃ a : Fin 5, G.Adj (f a) (f (cycShift 5 a 2)) := by
    rcases hdiag_all i j (fun h ↦ G.ne_of_adj hij_adj (congrArg f h)) hij_notC with
      rfl | rfl <;> [exact ⟨i, hij_adj⟩; exact ⟨j, hij_adj.symm⟩]
  let g3 : Fin 3 → V := fun t ↦ f (cycShift 5 a t.val)
  have hg3_inj : Function.Injective g3 :=
    hf.2.1.comp fun _ _ h ↦ Fin.ext (cycShift_inj (by omega) (by omega) h)
  have hg3_emb : IsCycleEmb G 3 g3 := ⟨le_rfl, hg3_inj, fun t ↦ by
    fin_cases t <;> first
      | simpa [g3, cycShift] using hf.adj_shift a 0
      | simpa [g3, cycShift] using hf.adj_shift a 1
      | simpa [g3, cycShift, Nat.mod_eq_of_lt a.isLt] using ha_adj.symm⟩
  have h3_noiso : (G.induce (Set.range g3)ᶜ).HasNoIsolatedVertices := by
    rw [hasNoIsolatedVertices_iff]; rintro ⟨x, hx⟩; obtain ⟨b, rfl⟩ := hf_bij.surjective x
    have hne : ∀ t : Fin 3, b ≠ cycShift 5 a t.val := fun t h ↦ hx ⟨t, by simp [g3, h]⟩
    have hfin5 : ∀ p q : Fin 5, q ≠ cycShift 5 p 0 → q ≠ cycShift 5 p 1 →
        q ≠ cycShift 5 p 2 → q = cycShift 5 p 3 ∨ q = cycShift 5 p 4 := by decide
    have hnot3 : ∀ {s : ℕ}, 3 ≤ s → s < 5 → f (cycShift 5 a s) ∉ Set.range g3 := by
      rintro s hs3 hs5 ⟨t, ht⟩; have := cycShift_inj (by omega) hs5 (hf.2.1 ht); omega
    rcases hfin5 a b (hne 0) (hne 1) (hne 2) with rfl | rfl
    · exact ⟨⟨f (cycShift 5 a 4), hnot3 (by omega) (by omega)⟩, hf.adj_shift a 3⟩
    · exact ⟨⟨f (cycShift 5 a 3), hnot3 (by omega) (by omega)⟩, (hf.adj_shift a 3).symm⟩
  exact le_maxMatchingSize_sub_one_of_cycleEmb hg3_emb (by decide) h3_noiso

private lemma c5_dist_cases_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f : Fin 5 → V} (hf : IsCycleEmb G 5 f)
    {a b : V} (ha : a ∉ Finset.univ.image f) (hb : b ∉ Finset.univ.image f) (hab : G.Adj a b)
    {ia ib : Fin 5} (hia : G.Adj a (f ia)) (hib : G.Adj b (f ib))
    (hno : (G.induce ((insert a (insert b (Finset.univ.image f)) : Finset V) :
      Set V)ᶜ).HasNoIsolatedVertices) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize - 1 := by
  classical
  wlog hle2 : cycDiff 5 ia ib ≤ 2 generalizing a b ia ib
  · have hne12 : ia ≠ ib := by rintro rfl; simp [cycDiff] at hle2
    have hsum := cycDiff_add_symm hne12; rw [Finset.insert_comm a b] at hno
    exact this hb ha hab.symm hib hia hno (by omega)
  let S : Finset V := Finset.univ.image f; have hab_ne : a ≠ b := G.ne_of_adj hab
  have hfS : ∀ r : Fin 5, f r ∈ S := fun r ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ha_ne : ∀ r : Fin 5, f r ≠ a := fun r h ↦ ha (h ▸ hfS r)
  have hb_ne : ∀ r : Fin 5, f r ≠ b := fun r h ↦ hb (h ▸ hfS r)
  have hdiff : cycDiff 5 ia ib = 0 ∨ cycDiff 5 ia ib = 1 ∨ cycDiff 5 ia ib = 2 := by omega
  rcases hdiff with h0 | h1 | h2
  · have hib_eq : ib = ia := by rw [← cycShift_cycDiff ia ib, h0, cycShift_zero]
    rw [hib_eq] at hib; let g3 : Fin 3 → V := ![a, b, f ia]
    have hg3_inj : Function.Injective g3 := fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> dsimp only [g3] at hpq <;> first
        | rfl | exact absurd hpq hab_ne | exact absurd hpq hab_ne.symm
        | exact absurd hpq.symm (ha_ne _) | exact absurd hpq (ha_ne _)
        | exact absurd hpq.symm (hb_ne _) | exact absurd hpq (hb_ne _)
    have hg3_emb : IsCycleEmb G 3 g3 := ⟨le_rfl, hg3_inj, fun t ↦ by
      fin_cases t <;> first
        | simpa [g3, cycShift] using hab | simpa [g3, cycShift] using hib
        | simpa [g3, cycShift] using hia.symm⟩
    have h3_noiso : (G.induce (Set.range g3)ᶜ).HasNoIsolatedVertices := by
      rw [hasNoIsolatedVertices_iff]; rintro ⟨x, hx⟩
      have hxab : x ≠ a ∧ x ≠ b :=
        ⟨fun h ↦ hx ⟨0, by simp [g3, h]⟩, fun h ↦ hx ⟨1, by simp [g3, h]⟩⟩
      by_cases hxS : x ∈ S
      · rcases Finset.mem_image.mp hxS with ⟨j, _, rfl⟩
        have hj_ne : j ≠ ia := fun h ↦ hx ⟨2, by simp [g3, h]⟩
        have hstep4 : cycShift 5 (cycShift 5 j 4) 1 = j := by
          rw [cycShift_add]; exact Fin.ext (by simp [cycShift, Nat.mod_eq_of_lt j.isLt])
        have hnot : ∀ j' : Fin 5, j' ≠ ia → f j' ∉ Set.range g3 := fun j' hj' ⟨r, hr⟩ ↦ by
          fin_cases r <;> dsimp only [g3] at hr <;> first
            | exact ha_ne _ hr.symm | exact hb_ne _ hr.symm | exact hj' (hf.2.1 hr.symm)
        by_cases h1 : cycShift 5 j 1 = ia
        · refine ⟨⟨f (cycShift 5 j 4), hnot _ fun h4 ↦ ?_⟩,
              hstep4 ▸ (hf.2.2 (cycShift 5 j 4)).symm⟩
          exact absurd (cycShift_inj (by omega) (by omega) (h1.trans h4.symm)) (by omega)
        · exact ⟨⟨f (cycShift 5 j 1), hnot _ h1⟩, hf.2.2 j⟩
      · obtain ⟨⟨y, hy⟩, hxy⟩ :=
          (hasNoIsolatedVertices_iff.mp hno) ⟨x, by simpa [S, hxab.1, hxab.2] using hxS⟩
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, not_or] at hy
        exact ⟨⟨y, fun ⟨r, hr⟩ ↦ by fin_cases r <;> dsimp only [g3] at hr <;> subst hr <;>
          first | exact hy.1 rfl | exact hy.2.1 rfl | exact hy.2.2 (hfS _)⟩, hxy⟩
    exact le_maxMatchingSize_sub_one_of_cycleEmb hg3_emb (by decide) h3_noiso
  · have hib_eq : ib = cycShift 5 ia 1 := by rw [← cycShift_cycDiff ia ib, h1]
    rw [hib_eq] at hib
    let g7 : Fin 7 → V := fun t ↦
      if t.val = 0 then a else if t.val = 1 then b
      else f (cycShift 5 (cycShift 5 ia 1) (t.val - 2))
    have hg7_inj : Function.Injective g7 := fun p q hpq ↦ by
      by_cases hp0 : p.val = 0 <;> by_cases hq0 : q.val = 0 <;>
        by_cases hp1 : p.val = 1 <;> by_cases hq1 : q.val = 1 <;>
        simp only [g7, hp0, hq0, hp1, hq1, ↓reduceIte] at hpq <;> first
        | exact Fin.ext (by omega) | exact absurd hpq hab_ne | exact absurd hpq.symm hab_ne
        | exact absurd hpq.symm (ha_ne _) | exact absurd hpq (ha_ne _)
        | exact absurd hpq.symm (hb_ne _) | exact absurd hpq (hb_ne _)
        | exact Fin.ext (by have := cycShift_inj (by omega) (by omega) (hf.2.1 hpq); omega)
    have h5ia : cycShift 5 ia 5 = ia := Fin.ext (by simp [cycShift, Nat.mod_eq_of_lt ia.isLt])
    have h6v : g7 ⟨6, by omega⟩ = f ia := by
      dsimp only [g7]; simp [cycShift_add, show (1 : ℕ) + 4 = 5 from rfl, h5ia]
    have hg7_emb : IsCycleEmb G 7 g7 := ⟨by omega, hg7_inj, fun t ↦ by
      fin_cases t <;> first
        | simpa [g7, cycShift] using hab | simpa [g7, cycShift, cycShift_zero] using hib
        | simpa [g7, cycShift, cycShift_add] using hf.adj_shift ia 1
        | simpa [g7, cycShift, cycShift_add] using hf.adj_shift ia 2
        | simpa [g7, cycShift, cycShift_add] using hf.adj_shift ia 3
        | (have h5v : g7 ⟨5, by omega⟩ = f (cycShift 5 ia 4) := by
             dsimp only [g7]; simp [cycShift_add, show (1 : ℕ) + 3 = 4 from rfl]
           rw [show cycShift 7 ⟨5, by omega⟩ 1 = ⟨6, by omega⟩ from rfl, h5v, h6v]
           simpa [cycShift, Nat.mod_eq_of_lt ia.isLt] using hf.adj_shift ia 4)
        | (rw [show cycShift 7 ⟨6, by omega⟩ 1 = ⟨0, by omega⟩ from
             Fin.ext (by simp [cycShift]), h6v]; exact hia.symm)⟩
    have hrange7 : Set.range g7 = ((insert a (insert b S) : Finset V) : Set V) := by
      ext x; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert]; constructor
      · rintro ⟨t, rfl⟩; fin_cases t <;> first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (hfS _))
      · rintro (rfl | rfl | hxS) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; skip]
        rcases Finset.mem_image.mp hxS with ⟨j, _, rfl⟩
        let d := cycDiff 5 ia j; have hd := cycDiff_lt ia j
        by_cases hd0 : d = 0
        · exact ⟨⟨6, by omega⟩,
            by rw [h6v, ← cycShift_cycDiff ia j, show cycDiff 5 ia j = 0 from hd0, cycShift_zero]⟩
        · exact ⟨⟨d + 1, by omega⟩, by
            dsimp only [g7]
            split_ifs <;> first | contradiction | exact False.elim (by omega) |
              rw [cycShift_add, show 1 + (d + 1 - 2) = d by omega, cycShift_cycDiff]⟩
    exact le_maxMatchingSize_sub_one_of_cycleEmb hg7_emb (by decide) (by rw [hrange7]; exact hno)
  · have hib_eq : ib = cycShift 5 ia 2 := by rw [← cycShift_cycDiff ia ib, h2]
    rw [hib_eq] at hib
    let gθ : Fin 7 → V := fun t ↦
      if h : t.val < 5 then f (cycShift 5 ia t.val) else if t.val = 5 then a else b
    have hgθ_inj : Function.Injective gθ := fun p q hpq ↦ by
      by_cases hp5 : p.val < 5 <;> by_cases hq5 : q.val < 5 <;>
        simp only [gθ, hp5, hq5, ↓reduceDIte] at hpq
      · exact Fin.ext (cycShift_inj hp5 hq5 (hf.2.1 hpq))
      · split_ifs at hpq <;> [exact absurd hpq (ha_ne _); exact absurd hpq (hb_ne _)]
      · split_ifs at hpq <;> [exact absurd hpq.symm (ha_ne _); exact absurd hpq.symm (hb_ne _)]
      · by_cases hp5' : p.val = 5 <;> by_cases hq5' : q.val = 5 <;>
          simp only [hp5', hq5', ↓reduceIte] at hpq <;> first
          | exact Fin.ext (by omega) | exact absurd hpq hab_ne | exact absurd hpq.symm hab_ne
    have hθ_adj : ∀ x y : Fin 7, thetaTwoThreeThreeGraph.Adj x y → G.Adj (gθ x) (gθ y) := by
      have hfwd : ∀ p q : Fin 7,
          ((p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 2) ∨ (p.val = 2 ∧ q.val = 3) ∨
           (p.val = 3 ∧ q.val = 4) ∨ (p.val = 4 ∧ q.val = 0) ∨ (p.val = 0 ∧ q.val = 5) ∨
           (p.val = 5 ∧ q.val = 6) ∨ (p.val = 6 ∧ q.val = 2)) → G.Adj (gθ p) (gθ q) := by
        rintro ⟨p, hp7⟩ ⟨q, hq7⟩ h; dsimp only at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
          | simpa [gθ, cycShift_zero] using hf.adj_shift ia 0
          | simpa [gθ] using hf.adj_shift ia 1 | simpa [gθ] using hf.adj_shift ia 2
          | simpa [gθ] using hf.adj_shift ia 3
          | (simpa [gθ, cycShift, cycShift_zero, Nat.mod_eq_of_lt ia.isLt]
              using hf.adj_shift ia 4)
          | simpa [gθ, cycShift_zero] using hia.symm | simpa [gθ] using hab
          | simpa [gθ] using hib
      intro x y hxy; rw [thetaTwoThreeThreeGraph_adj] at hxy
      exact hxy.elim (hfwd x y) fun h ↦ (hfwd y x h).symm
    have hrangeθ : Set.range gθ = ((insert a (insert b S) : Finset V) : Set V) := by
      ext x; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert]; constructor
      · rintro ⟨t, rfl⟩; fin_cases t <;> simp only [gθ] <;> first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (hfS _))
      · rintro (rfl | rfl | hxS) <;> [exact ⟨5, by simp [gθ]⟩; exact ⟨6, by simp [gθ]⟩; skip]
        rcases Finset.mem_image.mp hxS with ⟨j, _, rfl⟩
        exact ⟨⟨cycDiff 5 ia j, by have := cycDiff_lt ia j; omega⟩,
          by simp [gθ, cycDiff_lt ia j, cycShift_cycDiff]⟩
    exact le_maxMatchingSize_sub_one_of_emb gθ hgθ_inj hθ_adj
      (by rw [signlessLapEigenvalueCount_thetaTwoThreeThreeGraph,
        maxMatchingSize_thetaTwoThreeThreeGraph])
      (by rw [maxMatchingSize_thetaTwoThreeThreeGraph]; omega) (by rw [hrangeθ]; exact hno)

private lemma connected_signlessLapEigenvalueCount_le_maxMatchingSize_sub_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hnotC5 : IsEmpty (G ≃g cycleGraph 5)) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize - 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  have hex : ∃ m : ℕ, ∃ (k : ℕ) (f : Fin k → V),
      IsCycleEmb G k f ∧ (isoVerts G (Finset.univ.image f)).card = m :=
    let ⟨k, f, hf⟩ := exists_isCycleEmb hdeg; ⟨_, k, f, hf, rfl⟩
  obtain ⟨k, f, hf, hm⟩ := Nat.find_spec hex
  have hmin : ∀ k' (f' : Fin k' → V), IsCycleEmb G k' f' →
      (isoVerts G (Finset.univ.image f)).card ≤ (isoVerts G (Finset.univ.image f')).card :=
    fun k' f' hf' ↦ hm ▸ Nat.find_min' hex ⟨k', f', hf', rfl⟩
  let S : Finset V := Finset.univ.image f; let W : Finset V := isoVerts G S
  by_cases hW_empty : W = ∅
  · have hS_card : S.card = k :=
      (Finset.card_image_of_injective Finset.univ hf.2.1).trans (Fintype.card_fin k)
    have hk_le : k ≤ Fintype.card V := hS_card ▸ Finset.card_le_univ S
    have hcomp_noiso : (G.induce (S : Set V)ᶜ).HasNoIsolatedVertices :=
      (hasNoIsolatedVertices_induce_compl_iff S).mpr hW_empty
    have hS_eq_range : (S : Set V) = Set.range f := by ext x; simp [S]
    by_cases hk5 : k ≠ 5
    · exact le_maxMatchingSize_sub_one_of_cycleEmb hf hk5 (by rwa [← hS_eq_range])
    · push Not at hk5; subst hk5
      by_cases hcard5 : Fintype.card V = 5
      · exact c5_chord_bound hf hcard5 hnotC5
      · have hcard6 : 6 ≤ Fintype.card V := by omega
        have hex_edge : ∃ u₀ ∈ S, ∃ v₀ ∈ (S : Set V)ᶜ, G.Adj u₀ v₀ := by
          by_contra! hno; obtain ⟨x₀, hx₀⟩ :=
            Finset.card_pos.mp (by rw [Finset.card_compl]; omega : 0 < Sᶜ.card)
          exact (Finset.mem_compl.mp hx₀) ((show G.IsCompClosed (S : Set V) from
            fun u v hu huv ↦ by by_contra hv; exact hno u hu v hv huv).reachable_mem
              (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) (hconn.preconnected (f 0) x₀))
        obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hex_edge
        let G_R := G.induce (S : Set V)ᶜ; let c_H := G_R.connectedComponentMk ⟨v₀, hv₀⟩
        let H := G_R.induce c_H.supp; have hcH_closed := G_R.isCompClosed_supp c_H
        have hH_deg : ∀ x : c_H.supp, 1 ≤ H.degree x := fun x ↦ by
          obtain ⟨y, hy⟩ := (hasNoIsolatedVertices_iff.mp hcomp_noiso) x.1
          rw [← H.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨⟨y, hcH_closed x.2 hy⟩, (H.mem_neighborFinset x _).mpr hy⟩
        let cand : Finset c_H.supp := Finset.univ.filter fun x : c_H.supp ↦ ∃ u ∈ S, G.Adj x.1.1 u
        have hcand_ne : cand.Nonempty :=
          ⟨⟨⟨v₀, hv₀⟩, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀, huv₀.symm⟩⟩
        obtain ⟨v, hv_cand, hv_min⟩ := Finset.exists_min_image cand (fun x ↦ H.degree x) hcand_ne
        obtain ⟨u₁, hu₁S, hvu₁⟩ := (Finset.mem_filter.mp hv_cand).2
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu₁S
        by_cases hHv_noiso : (H.induce ({v}ᶜ : Set c_H.supp)).HasNoIsolatedVertices
        · let g6 : Fin 6 → V :=
            fun t ↦ if t.val = 0 then v.1.1 else f (cycShift 5 i₁ (t.val - 1))
          have hg6_inj : Function.Injective g6 := injective_ifZero
            (fun a b ha hb h ↦ cycShift_inj ha hb (hf.2.1 h))
            fun t _ h ↦ v.1.2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hg6_adj : ∀ x y : Fin 6, (pathGraph 6).Adj x y → G.Adj (g6 x) (g6 y) := by
            have hstep : ∀ t : Fin 5, G.Adj (g6 t.castSucc) (g6 t.succ) := fun t ↦ by
              fin_cases t <;> first
                | simpa [g6, cycShift_zero] using hvu₁ | simpa [g6] using hf.adj_shift i₁ 0
                | simpa [g6] using hf.adj_shift i₁ 1 | simpa [g6] using hf.adj_shift i₁ 2
                | simpa [g6] using hf.adj_shift i₁ 3
            intro x y hxy; rw [pathGraph_adj] at hxy; rcases hxy with h | h <;>
              [rw [← (Fin.ext h : (⟨x.val, by omega⟩ : Fin 5).succ = y)];
               rw [← (Fin.ext h : (⟨y.val, by omega⟩ : Fin 5).succ = x)]]
            · exact hstep ⟨x.val, by omega⟩
            · exact (hstep ⟨y.val, by omega⟩).symm
          have hrange6 : Set.range g6 = (({v.1.1} ∪ S : Finset V) : Set V) := by
            ext x; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_union,
              Finset.mem_singleton]
            constructor
            · rintro ⟨t, rfl⟩; by_cases ht0 : t.val = 0 <;> dsimp only [g6] <;>
                simp only [ht0, ↓reduceIte]
              · exact Or.inl trivial
              · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            rintro (rfl | hxS)
            · exact ⟨0, by simp [g6]⟩
            · rcases Finset.mem_image.mp hxS with ⟨j, _, rfl⟩
              exact ⟨⟨cycDiff 5 i₁ j + 1, by have := cycDiff_lt i₁ j; omega⟩,
                by simp [g6, cycShift_cycDiff]⟩
          have hB_noiso : (G.induce (Set.range g6)ᶜ).HasNoIsolatedVertices := by
            rw [hrange6]; refine hasNoIsolated_compl_of_comp hcomp_noiso c_H
              (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact v.1.2)
              (fun x hx ↦ by obtain rfl := Finset.mem_singleton.mp hx; exact v.2) ?_
            rw [hasNoIsolatedVertices_iff]; rintro ⟨z, hz⟩
            obtain ⟨⟨y, hy⟩, hzy⟩ := (hasNoIsolatedVertices_iff.mp hHv_noiso) ⟨z, fun h' ↦ hz
              (Finset.mem_singleton.mpr (congrArg (fun q : c_H.supp ↦ q.1.1)
                (Set.mem_singleton_iff.mp h')))⟩
            exact ⟨⟨y, fun h' ↦ hy (Set.mem_singleton_iff.mpr
              (Subtype.ext (Subtype.ext (Finset.mem_singleton.mp h'))))⟩, hzy⟩
          exact le_maxMatchingSize_sub_one_of_emb g6 hg6_inj hg6_adj
            signlessLapEigenvalueCount_pathGraph_six_eq.le
            (by rw [maxMatchingSize_pathGraph]; omega) hB_noiso
        · rw [hasNoIsolatedVertices_iff] at hHv_noiso; push Not at hHv_noiso
          obtain ⟨v', hv'_iso⟩ := hHv_noiso
          have hv'_adj_v : H.Adj v'.1 v := by
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (hH_deg v'.1)
            by_cases hyv : y = v
            · subst hyv; exact (H.mem_neighborFinset _ _).mp hy
            · exact (hv'_iso ⟨y, hyv⟩ ((H.mem_neighborFinset _ _).mp hy)).elim
          have hv'_S : ∃ u ∈ S, G.Adj v'.1.1.1 u := by
            by_contra! hnoS
            have hsub : G.neighborFinset v'.1.1.1 ⊆ {v.1.1} := fun y hy ↦ by
              rw [Finset.mem_singleton]; by_contra hyv
              have hy_adj : G.Adj v'.1.1.1 y := (G.mem_neighborFinset _ _).mp hy
              exact hv'_iso ⟨⟨⟨y, fun hyS ↦ hnoS y hyS hy_adj⟩, hcH_closed v'.1.2 hy_adj⟩,
                fun h ↦ hyv (congrArg (fun z : c_H.supp ↦ z.1.1) h)⟩ hy_adj
            have hle1 := (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton _))
            rw [G.card_neighborFinset_eq_degree] at hle1; have := hdeg v'.1.1.1; omega
          obtain ⟨u₂, hu₂S, hv'u₂⟩ := hv'_S; obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hu₂S
          have hv'_deg1 : H.degree v'.1 = 1 := by
            have hsubH : H.neighborFinset v'.1 ⊆ {v} := fun y hy ↦ by
              rw [Finset.mem_singleton]; by_contra hyv
              exact hv'_iso ⟨y, hyv⟩ ((H.mem_neighborFinset _ _).mp hy)
            have hle1 := (Finset.card_le_card hsubH).trans (le_of_eq (Finset.card_singleton _))
            rw [H.card_neighborFinset_eq_degree] at hle1; have := hH_deg v'.1; omega
          have hv_deg1 : H.degree v = 1 := by
            have := hv_min v'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f i₂, hu₂S, hv'u₂⟩)
            have := hH_deg v; omega
          have h_uniq : ∀ p q : c_H.supp, H.degree p = 1 → H.Adj p q →
              ∀ y, H.Adj p y → y = q := fun p q hp1 hpq y hpy ↦ by
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rw [H.card_neighborFinset_eq_degree, hp1])
            exact (Finset.mem_singleton.mp (hz ▸ (H.mem_neighborFinset _ _).mpr hpy)).trans
              (Finset.mem_singleton.mp (hz ▸ (H.mem_neighborFinset _ _).mpr hpq)).symm
          have hS7_noiso : (G.induce ((insert v.1.1 (insert v'.1.1.1 S) : Finset V) :
              Set V)ᶜ).HasNoIsolatedVertices := by
            rw [show (insert v.1.1 (insert v'.1.1.1 S) : Finset V) = {v.1.1, v'.1.1.1} ∪ S by
              ext z; simp [Finset.mem_insert]]
            refine hasNoIsolated_compl_of_comp hcomp_noiso c_H
              (fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ v.1.2)
                (fun h ↦ Finset.mem_singleton.mp h ▸ v'.1.1.2))
              (fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ by subst h; exact v.2)
                (fun h ↦ by have h' := Finset.mem_singleton.mp h; subst h'; exact v'.1.2)) ?_
            rw [hasNoIsolatedVertices_iff]; rintro ⟨xH, hxH⟩
            simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, not_or] at hxH
            obtain ⟨yH, hyH⟩ := Finset.card_pos.mp (hH_deg xH)
            have hyH_adj : H.Adj xH yH := (H.mem_neighborFinset _ _).mp hyH
            have hy_nev : yH.1.1 ≠ v.1.1 := fun h ↦ hxH.2 (congrArg
              (fun z : c_H.supp ↦ z.1.1) (h_uniq v v'.1 hv_deg1 hv'_adj_v.symm xH
                (Subtype.ext (Subtype.ext h) ▸ hyH_adj.symm)))
            have hy_nev' : yH.1.1 ≠ v'.1.1.1 := fun h ↦ hxH.1 (congrArg
              (fun z : c_H.supp ↦ z.1.1) (h_uniq v'.1 v hv'_deg1 hv'_adj_v xH
                (Subtype.ext (Subtype.ext h) ▸ hyH_adj.symm)))
            exact ⟨⟨yH, by simp [hy_nev, hy_nev']⟩, hyH_adj⟩
          exact c5_dist_cases_bound hf v.1.2 v'.1.1.2 hv'_adj_v.symm hvu₁ hv'u₂ hS7_noiso
  · exact w_nonempty_contradiction hdeg hf hmin (Finset.nonempty_iff_ne_empty.mpr hW_empty)

private noncomputable def componentToInduceIso {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : c.toSimpleGraph ≃g G.induce c.supp where
  toFun x := ⟨x.1, x.2⟩; invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := c.toSimpleGraph_adj _ _

/-- Theorem `\label{delta2}`: if `G` is a finite simple graph with `δ(G) ≥ 2` and `G` is not
isomorphic to a disjoint union of `5`-cycles (`k C_5`, `k ≥ 1`), then
`m_G([0, 1)) ≤ ν(G) - 1`. -/
theorem signlessLapEigenvalueCount_Ico_zero_one_le_maxMatchingSize_sub_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree)
    (hnot : ¬∃ k : ℕ, 0 < k ∧
      Nonempty (G ≃g SimpleGraph.sigmaGraph fun _ : Fin k ↦ SimpleGraph.cycleGraph 5)) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize - 1 := by
  classical
  have hneV : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
    rw [G.minDegree_of_subsingleton] at hδ; omega
  have hdeg_all : ∀ v : V, 2 ≤ G.degree v := fun v ↦ hδ.trans (G.minDegree_le_degree v)
  have hex_comp : ∃ c : G.ConnectedComponent, IsEmpty (G.induce c.supp ≃g cycleGraph 5) := by
    by_contra! hall; let k := Fintype.card G.ConnectedComponent
    have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
    exact hnot ⟨k, hk, ⟨G.connectedComponentSigmaIso.trans (sigmaGraphCongrIso
      (Fintype.equivFin G.ConnectedComponent) fun c ↦
      (componentToInduceIso c).trans (Classical.choice (hall c)))⟩⟩
  obtain ⟨c, hc_notC5⟩ := hex_comp; have hc_closed := G.isCompClosed_supp c
  let G₀ := G.induce c.supp; let G₁ := G.induce (c.supp)ᶜ
  have hG_iso : G ≃g G₀ ⊕g G₁ := compClosedSumIso hc_closed
  have hG₀_conn : G₀.Connected :=
    (componentToInduceIso c).connected_iff.mp c.connected_toSimpleGraph
  have hG₀_deg : ∀ u : c.supp, 2 ≤ G₀.degree u := fun u ↦ (hdeg_all u.1).trans_eq <| by
    rw [← G.card_neighborFinset_eq_degree, ← G₀.card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun y hy ↦ ⟨y, hc_closed u.2 ((G.mem_neighborFinset _ _).mp hy)⟩)
      (fun y hy ↦ (G₀.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y hy ↦ ⟨y.1, (G.mem_neighborFinset _ _).mpr ((G₀.mem_neighborFinset _ _).mp hy),
        Subtype.ext rfl⟩)
  have hG₀_bound :=
    connected_signlessLapEigenvalueCount_le_maxMatchingSize_sub_one hG₀_conn hG₀_deg hc_notC5
  have hG₀_match : 1 ≤ G₀.maxMatchingSize := by
    obtain ⟨u₀⟩ := hG₀_conn.nonempty
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp
      (by rw [G₀.card_neighborFinset_eq_degree u₀]; have := hG₀_deg u₀; omega)
    simpa using (show G₀.IsMatchingSet (({s(u₀, v₀)} : Finset (Sym2 c.supp)) : Set _) from by
      simpa using (isMatchingSet_singleton_iff G₀ s(u₀, v₀)).mpr
        (G₀.mem_edgeSet.mpr ((G₀.mem_neighborFinset _ _).mp hv₀))).card_le_maxMatchingSize
  have hG₁_noiso : G₁.HasNoIsolatedVertices := hasNoIsolatedVertices_iff.mpr fun u ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (by rw [G.card_neighborFinset_eq_degree u.1]; have := hdeg_all u.1; omega)
    have hv_adj : G.Adj u.1 v := (G.mem_neighborFinset _ _).mp hv
    exact ⟨⟨v, hc_closed.compl u.2 hv_adj⟩, hv_adj⟩
  have hG₁_bound := hG₁_noiso.signlessLapEigenvalueCount_Ico_zero_one_le_maxMatchingSize
  rw [hG_iso.signlessLapEigenvalueCount_eq _, signlessLapEigenvalueCount_sum,
    maxMatchingSize_congr hG_iso, maxMatchingSize_sum]; omega

/-! ### 2. Independence Number Eigenvalue Bounds (Theorem L471–473 & Consequence L482–483) -/

/-- For any finite simple graph `G`,
`α(G) ≤ min(m_G([δ(G), 2n - 2]), m_G([0, Δ(G)]))`. -/
theorem indepNum_le_min_signlessLapEigenvalueCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepNum ≤
      min (G.signlessLapEigenvalueCount
          (Set.Icc (G.minDegree : ℝ) (2 * (Fintype.card V : ℝ) - 2)))
        (G.signlessLapEigenvalueCount (Set.Icc 0 (G.maxDegree : ℝ))) := by
  classical
  by_cases hk0 : G.indepNum = 0
  · simp [hk0]
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum; let k := G.indepNum
  have heS_card : Fintype.card {x : V // x ∈ S} = k := by simp [hS.card_eq, k]
  let f : {x : V // x ∈ S} ↪ V := Function.Embedding.subtype _
  let Q := G.signlessLapMatrix ℝ; have hQ := G.isHermitian_signlessLapMatrix ℝ
  let B := Q.submatrix f f; have hB := hQ.submatrix f
  have hB_diag : B = Matrix.diagonal fun u : {x : V // x ∈ S} ↦ (G.degree u.1 : ℝ) := by
    ext u v; by_cases huv : u = v
    · subst huv; simp [B, Q, f, signlessLapMatrix_apply_eq]
    · have hnot : ¬ G.Adj u.1 v.1 := hS.isIndepSet u.2 v.2 (fun h ↦ huv (Subtype.ext h))
      simp [B, Q, f, huv, hnot]
  have hB_bounds : ∀ i : Fin (Fintype.card {x : V // x ∈ S}),
      (G.minDegree : ℝ) ≤ hB.eigenvalues₀ i ∧ hB.eigenvalues₀ i ≤ (G.maxDegree : ℝ) := fun i ↦ by
    have hmem : hB.eigenvalues₀ i ∈ Multiset.map RCLike.re B.charpoly.roots := by
      rw [← Multiset.mem_sort (r := (· ≥ ·)), hB.sort_roots_charpoly_eq_eigenvalues₀]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hmem
    have hroot : B.charpoly.IsRoot (hB.eigenvalues₀ i) :=
      (Polynomial.mem_roots (charpoly_monic B).ne_zero).mp hr
    rw [congrArg charpoly hB_diag, charpoly_diagonal, Polynomial.IsRoot, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hroot
    obtain ⟨u, _, hu⟩ := hroot; simp only [Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hu; rw [hu]
    exact ⟨Nat.cast_le.mpr (G.minDegree_le_degree u.1),
      Nat.cast_le.mpr (G.degree_le_maxDegree u.1)⟩
  have hcnt : ∀ {I : Set ℝ} (emb : Fin (Fintype.card {x : V // x ∈ S}) ↪ Fin (Fintype.card V)),
      (∀ i, G.signlessLapEigenvalues (emb i) ∈ I) → k ≤ G.signlessLapEigenvalueCount I := by
    intro I emb hmem; rw [signlessLapEigenvalueCount_def]
    calc k = (Finset.univ.map emb).card := by rw [Finset.card_map, Finset.card_fin, heS_card]
      _ ≤ _ := Finset.card_le_card fun j hj ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem i⟩
  refine le_min
    (hcnt ⟨Fin.castLE (Fintype.card_le_of_embedding f), Fin.castLE_injective _⟩ fun i ↦
      ⟨(G.signlessLapEigenvalues_apply _).symm ▸
        (hB_bounds i).1.trans (cauchy_interlacing hQ f i).2,
        G.signlessLapEigenvalues_le_two_mul_card_sub_two _⟩)
    (hcnt ⟨fun i ↦ ⟨Fintype.card V - Fintype.card {x : V // x ∈ S} + i.val, by
        have := Fintype.card_le_of_embedding f; omega⟩,
      fun i₁ i₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩ fun i ↦
      ⟨G.signlessLapEigenvalues_nonneg _, (G.signlessLapEigenvalues_apply _).symm ▸
        (cauchy_interlacing hQ f i).1.trans (hB_bounds i).2⟩)

/-- Consequence (`L482–483`): if `G` is a finite simple graph with `δ(G) = 1`, then
`m_G([0, 1)) ≤ α(G) ≤ m_G([1, 2n - 2])`. -/
theorem signlessLapEigenvalueCount_le_indepNum_le_of_minDegree_eq_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : G.minDegree = 1) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.indepNum ∧
      G.indepNum ≤
        G.signlessLapEigenvalueCount (Set.Icc 1 (2 * (Fintype.card V : ℝ) - 2)) := by
  have hno : G.HasNoIsolatedVertices := hasNoIsolatedVertices_iff.mpr fun v ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [G.card_neighborFinset_eq_degree v]; have := G.minDegree_le_degree v; omega)
    exact ⟨w, (G.mem_neighborFinset _ _).mp hw⟩
  have h2 := (le_min_iff.mp (indepNum_le_min_signlessLapEigenvalueCount G)).1
  rw [hδ, Nat.cast_one] at h2
  exact ⟨hno.signlessLapEigenvalueCount_Ico_zero_one_le_dominationNumber.trans
    G.dominationNumber_le_indepNum_of_fintype, h2⟩

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

/-- Sharpness and non-vacuity witnesses for `\label{delta2}` and L482–483: `K_{2, 3}`
(`m([0, 1)) = 1 = ν - 1`, `δ ≥ 2`), `P_6` (`δ = 1`, `m([0, 1)) = 2 = ν - 1`), and `K_{1, 3}`
(`δ = 1`, `α = 3 = m([1, 2n - 2])`). -/
theorem exists_matchingBounds_sharpness_witnesses :
    ((∀ [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj],
        2 ≤ (completeBipartiteGraph (Fin 2) (Fin 3)).minDegree) ∧
      (¬∃ k : ℕ, 0 < k ∧ Nonempty (completeBipartiteGraph (Fin 2) (Fin 3) ≃g
        SimpleGraph.sigmaGraph fun _ : Fin k ↦ SimpleGraph.cycleGraph 5)) ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).signlessLapEigenvalueCount (Set.Ico 0 1) = 1 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).maxMatchingSize = 2) ∧
    ((SimpleGraph.pathGraph 6).minDegree = 1 ∧
      (SimpleGraph.pathGraph 6).signlessLapEigenvalueCount (Set.Ico 0 1) = 2 ∧
      (SimpleGraph.pathGraph 6).maxMatchingSize = 3) ∧
    ((SimpleGraph.starGraph (0 : Fin 4)).minDegree = 1 ∧
      (SimpleGraph.starGraph (0 : Fin 4)).signlessLapEigenvalueCount (Set.Ico 0 1) = 1 ∧
      (SimpleGraph.starGraph (0 : Fin 4)).indepNum = 3 ∧
      (SimpleGraph.starGraph (0 : Fin 4)).signlessLapEigenvalueCount
        (Set.Icc 1 (2 * (Fintype.card (Fin 4) : ℝ) - 2)) = 3) := by
  have hk23_deg : ∀ [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj],
      2 ≤ (completeBipartiteGraph (Fin 2) (Fin 3)).minDegree := fun [_] ↦
    (completeBipartiteGraph (Fin 2) (Fin 3)).le_minDegree_of_forall_le_degree 2 fun v ↦ by
      rw [← card_neighborFinset_eq_degree]; rcases v with _ | _ <;>
        [exact (by decide : 2 ≤ ({.inr 0, .inr 1} : Finset (Fin 2 ⊕ Fin 3)).card).trans
          (Finset.card_le_card (by simp [Finset.insert_subset_iff]));
         exact (by decide : 2 ≤ ({.inl 0, .inl 1} : Finset (Fin 2 ⊕ Fin 3)).card).trans
          (Finset.card_le_card (by simp [Finset.insert_subset_iff]))]
  have hk23_not : ¬∃ k : ℕ, 0 < k ∧ Nonempty (completeBipartiteGraph (Fin 2) (Fin 3) ≃g
      sigmaGraph fun _ : Fin k ↦ cycleGraph 5) := by
    rintro ⟨k, hk, ⟨e⟩⟩; have hcard := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hcard
    obtain rfl : k = 1 := by omega
    rcases hu0 : e (.inl 0) with ⟨i0, j0⟩; fin_cases i0
    have hadj : ∀ b : Fin 3, (cycleGraph 5).Adj j0 (e (.inr b)).2 := fun b ↦ by
      have h := e.map_rel_iff.mpr
        (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) (.inr b))
      rw [hu0, sigmaGraph_adj_iff] at h; rcases hb : e (.inr b) with ⟨ib, jb⟩
      rw [hb] at h; fin_cases ib; exact h.2
    have h3le := Finset.card_le_card ((Finset.image_subset_iff (s := Finset.univ)).mpr
      fun b _ ↦ ((cycleGraph 5).mem_neighborFinset _ _).mpr (hadj b))
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ hb ↦ Sum.inr.inj (e.injective
      (Sigma.ext (Subsingleton.elim _ _) (by simp [hb])))), Finset.card_univ,
      Fintype.card_fin, card_neighborFinset_eq_degree] at h3le
    have := (by decide : ∀ v : Fin 5, (cycleGraph 5).degree v = 2) j0; omega
  have hp6_min : (pathGraph 6).minDegree = 1 := le_antisymm
    ((pathGraph 6).minDegree_le_degree 0 |>.trans_eq (by decide))
    ((pathGraph 6).le_minDegree_of_forall_le_degree 1 fun v ↦ by fin_cases v <;> decide)
  have hs4_min : (starGraph (0 : Fin 4)).minDegree = 1 := le_antisymm
    ((starGraph (0 : Fin 4)).minDegree_le_degree 1 |>.trans_eq (by decide))
    ((starGraph (0 : Fin 4)).le_minDegree_of_forall_le_degree 1 fun v ↦ by fin_cases v <;> decide)
  have hs4_ind : (starGraph (0 : Fin 4)).indepNum = 3 := by
    classical
    have hle : (starGraph (0 : Fin 4)).indepNum ≤ 3 := by
      obtain ⟨S, hS⟩ := (starGraph (0 : Fin 4)).exists_isNIndepSet_indepNum; by_contra! h4
      have hU := Finset.eq_univ_of_card S (by
        have := hS.card_eq; have := S.card_le_univ; simp at *; omega)
      exact hS.isIndepSet (hU ▸ Finset.mem_univ 0) (hU ▸ Finset.mem_univ 1) (by decide) (by simp)
    have hge : 3 ≤ (starGraph (0 : Fin 4)).indepNum :=
      (by decide : 3 ≤ ({1, 2, 3} : Finset (Fin 4)).card).trans
        (show (starGraph (0 : Fin 4)).IsIndepSet ({1, 2, 3} : Finset (Fin 4)) from
          fun x _ y _ _ ↦ by fin_cases x <;> fin_cases y <;> simp_all).card_le_indepNum
    omega
  have hs4_cnt1 : (starGraph (0 : Fin 4)).signlessLapEigenvalueCount
      (Set.Icc 1 (2 * (Fintype.card (Fin 4) : ℝ) - 2)) = 3 := by
    classical
    rw [signlessLapEigenvalueCount_eq_countP,
      roots_charpoly_signlessLapMatrix_starGraph (s := 3) (by decide), Multiset.countP_add,
      show Multiset.replicate (3 - 1) (1 : ℝ) = (1 : ℝ) ::ₘ (1 : ℝ) ::ₘ 0 from rfl]
    simp only [Nat.cast_ofNat]
    rw [show ({(3 : ℝ) + 1, 0} : Multiset ℝ) = ((3 : ℝ) + 1) ::ₘ 0 ::ₘ 0 from rfl,
      Multiset.countP_cons_of_pos _ (by simp; norm_num), Multiset.countP_cons_of_neg _ (by simp),
      Multiset.countP_cons_of_pos _ (by simp; norm_num),
      Multiset.countP_cons_of_pos _ (by simp; norm_num), Multiset.countP_zero]
  exact ⟨⟨hk23_deg, hk23_not,
      signlessLapEigenvalueCount_completeBipartiteGraph_fin_two_Ico_zero_one (by decide),
      by rw [maxMatchingSize_completeBipartiteGraph]; decide⟩,
    ⟨hp6_min, signlessLapEigenvalueCount_pathGraph_six_Ico_zero_one,
      by rw [maxMatchingSize_pathGraph]⟩, ⟨hs4_min,
    signlessLapEigenvalueCount_starGraph_Ico_zero_one (s := 3) (by decide), hs4_ind, hs4_cnt1⟩⟩

end Papers.arxiv_2312_04797
