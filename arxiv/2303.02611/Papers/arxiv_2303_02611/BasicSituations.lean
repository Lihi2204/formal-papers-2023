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

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeightColoring
public import Papers.arxiv_2303_02611.Preparations
import PaperLib.Combinatorics.SimpleGraph.EdgeLabelingGlue
import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic
import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2303_02611.BipartiteWeighting
import Papers.arxiv_2303_02611.DesignatedWeighting

/-!
# Basic Situations for Vertex-Coloring 3-Edge-Weightings

Formalizes the first two basic situations from Ralph Keusch, *A Solution to the 1-2-3 Conjecture*
(`arXiv:2303.02611`), Section 3, under standard Lean axioms:

1. **Good `R`-`B`-partition (`exists_edgeWeighting_of_isGoodRBPartition`,
   `hasVertexColoringWeighting_of_isGoodRBPartition`)**: every finite simple graph `G`
   admitting a good `R`-`B`-partition `(R, B)` admits a vertex-coloring `3`-edge-weighting `ω`
   whose induced vertex weights satisfy `Even (G.inducedWeight ω v) ↔ v ∈ R`.
2. **Remaining vertex with at least two red neighbors (`exists_edgeWeighting_of_remaining_vertex`,
   `exists_edgeWeighting_of_remaining_vertex_induce`)**: if `G[V \ {v₀}]` admits a good
   `R`-`B`-partition `(R, B)` such that `v₀` has at least `2` neighbors in `R` and either evenly
   many neighbors in `R` or at least one neighbor in `B`, then `G` admits a vertex-coloring
   `3`-edge-weighting.
3. **Concrete `[Nontrivial]` witnesses**: positive witnesses on `pathGraph 3` and
   `completeBipartiteGraph (Fin 2) (Fin 3)`.
-/

public section

namespace Papers.arxiv_2303_02611

open SimpleGraph

/-! ### 1. Private Combinatorial Helpers -/

section Helpers

variable {V : Type*}

private lemma one_le_ncard_neighborSet_of_connected [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {x y : V} (hxy : x ≠ y) (v : V) :
    1 ≤ (G.neighborSet v).ncard := by
  classical
  have ⟨u, huv⟩ : ∃ u : V, u ≠ v :=
    if hvx : v = x then ⟨y, hvx ▸ hxy.symm⟩ else ⟨x, Ne.symm hvx⟩
  obtain ⟨p⟩ := hG v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hvw _ => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hvw⟩

private lemma ncard_preimage_coe {W s : Set V} (hs : s ⊆ W) :
    (Subtype.val ⁻¹' s : Set W).ncard = s.ncard := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' s : Set W) = s := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hs]
  conv_rhs => rw [← himg]
  exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm

private lemma sum_mod_two_eq_card_filter_odd {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (∑ x ∈ s, g x) % 2 = (s.filter fun x ↦ Odd (g x)).card % 2 := by
  rw [Finset.sum_nat_mod, Finset.card_filter, Finset.sum_nat_mod]
  refine congrArg (· % 2) (Finset.sum_congr rfl fun x _ ↦ ?_)
  by_cases hodd : Odd (g x)
  · simp [hodd, Nat.odd_iff.mp hodd]
  · simp [hodd, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)]

private lemma card_filter_ge_fin {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ m ≤ i.val).card = k - m := by
  have hbij : (Finset.univ.filter fun i : Fin k ↦ m ≤ i.val) =
      (Finset.univ : Finset (Fin (k - m))).image (fun j : Fin (k - m) ↦ ⟨m + j.val, by omega⟩) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val - m, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨j, hj⟩ ↦ by subst hj; dsimp; omega⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)), Finset.card_fin]

private lemma monotone_eq_arith_of_surj {k s₀ : ℕ} {a : Fin k → ℕ} (hmono : Monotone a)
    (hsurj : ∀ y : Fin k, ∃ i : Fin k, a i = s₀ + 2 * y.val) :
    ∀ i : Fin k, a i = s₀ + 2 * i.val := by
  classical
  let g : Fin k → ℕ := fun y ↦ s₀ + 2 * y.val
  have hsub : Finset.univ.image g ⊆ Finset.univ.image a := fun z hz ↦ by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i, hi⟩ := hsurj y; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hcard_g : (Finset.univ.image g).card = k := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (by dsimp only [g] at h; omega)),
      Finset.card_fin]
  have hcard_le := Finset.card_le_card hsub
  have hcard_a_le : (Finset.univ.image a).card ≤ k := Finset.card_image_le.trans (by simp)
  have himg_eq : Finset.univ.image g = Finset.univ.image a :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have ha_strict : StrictMono a := hmono.strictMono_of_injective fun x y hxy ↦
    Finset.card_image_iff.mp (by simpa using (by omega : (Finset.univ.image a).card = k))
      (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hmem : ∀ i : Fin k, ∃ y : Fin k, a i = s₀ + 2 * y.val := fun i ↦ by
    have hi : a i ∈ Finset.univ.image g := himg_eq ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hi; exact ⟨y, hy.symm⟩
  have hstep : ∀ d : ℕ, ∀ i : Fin k, ∀ h : i.val + d < k, a i + 2 * d ≤ a ⟨i.val + d, h⟩ := by
    intro d; induction d with
    | zero => intro i h; simp
    | succ d ih =>
      intro i h; have h1 := ih i (by omega)
      have hlt := ha_strict (Fin.lt_def.mpr (show i.val + d < i.val + (d + 1) by omega) :
        (⟨i.val + d, by omega⟩ : Fin k) < ⟨i.val + (d + 1), h⟩)
      obtain ⟨y₁, hy₁⟩ := hmem ⟨i.val + d, by omega⟩
      obtain ⟨y₂, hy₂⟩ := hmem ⟨i.val + (d + 1), h⟩; omega
  intro i
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  obtain ⟨y₀, hy₀⟩ := hmem ⟨0, hk0⟩; obtain ⟨yk, hyk⟩ := hmem ⟨k - 1, by omega⟩
  have hlo : a ⟨0, hk0⟩ + 2 * i.val ≤ a i := by
    convert hstep i.val ⟨0, hk0⟩ (by dsimp; omega) using 2; exact Fin.ext (by simp)
  have hhi : a i + 2 * (k - 1 - i.val) ≤ a ⟨k - 1, by omega⟩ := by
    convert hstep (k - 1 - i.val) i (by omega) using 2; exact Fin.ext (by dsimp; omega)
  have := yk.isLt; omega

/-- Pure combinatorial conflict-resolution lemma corresponding to the end of Keusch's Lemma 8. -/
private lemma exists_shift_subset_avoiding {k : ℕ} (hk : 2 ≤ k) (s₀ : ℕ) (a : Fin k → ℕ) :
    ∃ T : Finset (Fin k), ∀ i : Fin k, a i + (if i ∈ T then 2 else 0) ≠ s₀ + 2 * T.card := by
  classical
  suffices hmono_case : ∀ b : Fin k → ℕ, Monotone b →
      ∃ T : Finset (Fin k), ∀ i : Fin k, b i + (if i ∈ T then 2 else 0) ≠ s₀ + 2 * T.card by
    let e : Equiv.Perm (Fin k) := Tuple.sort a
    obtain ⟨T', hT'⟩ := hmono_case (a ∘ e) (Tuple.monotone_sort a)
    refine ⟨T'.map e.toEmbedding, fun i ↦ ?_⟩
    have hi : i ∈ T'.map e.toEmbedding ↔ e.symm i ∈ T' := by simp
    have hspec := hT' (e.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Finset.card_map] at hspec ⊢
    simpa only [hi] using hspec
  intro b hmono
  by_cases hfree : ∀ i : Fin k, b i ≠ s₀
  · exact ⟨∅, fun i ↦ by simpa using hfree i⟩
  push Not at hfree; obtain ⟨i₀, hi₀⟩ := hfree
  have hx_ex : ∃ x : ℕ, 1 ≤ x ∧ x ≤ k ∧ ∀ i : Fin k, b i ≠ s₀ + 2 * x := by
    by_contra hall; push Not at hall
    have hsub : (Finset.range (k + 1)).image (fun y ↦ s₀ + 2 * y) ⊆ Finset.univ.image b := by
      intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; rw [Finset.mem_range] at hy
      by_cases hy0 : y = 0
      · exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, by simpa [hy0] using hi₀⟩
      · obtain ⟨i, hi⟩ := hall y (by omega) (by omega)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    have h1 : ((Finset.range (k + 1)).image (fun y ↦ s₀ + 2 * y)).card = k + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
    have h2 : (Finset.univ.image b).card ≤ k := Finset.card_image_le.trans (by simp)
    have := Finset.card_le_card hsub; omega
  let x : ℕ := Nat.find hx_ex
  have ⟨hx_pos, hx_le, hx_avoid⟩ := Nat.find_spec hx_ex
  have hx_min : ∀ y : ℕ, y < x → ∃ i : Fin k, b i = s₀ + 2 * y := fun y hy ↦ by
    by_cases hy0 : y = 0
    · exact ⟨i₀, by simpa [hy0] using hi₀⟩
    · have hnot := Nat.find_min hx_ex hy; push Not at hnot; exact hnot (by omega) (by omega)
  by_cases hxk : x = k
  · have hb_eq := monotone_eq_arith_of_surj hmono fun y : Fin k ↦ hx_min y.val (by omega)
    let i₁ : Fin k := ⟨1, by omega⟩
    refine ⟨{i₁}, fun i ↦ ?_⟩
    rw [Finset.card_singleton, hb_eq i]
    by_cases hi1 : i = i₁
    · subst hi1; simp [i₁]
    · have hne : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
      simp only [Finset.mem_singleton, hi1, ↓reduceIte, add_zero]; omega
  · have hx_lt : x < k := lt_of_le_of_ne hx_le hxk
    let I : Finset (Fin k) := Finset.univ.filter fun i ↦ b i < s₀ + 2 * x
    have hI_ne : I.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by omega⟩⟩
    let i' : Fin k := I.max' hI_ne
    have hi'_lt : b i' < s₀ + 2 * x := (Finset.mem_filter.mp (Finset.max'_mem I hI_ne)).2
    by_cases hcase : i'.val < k - x
    · let T : Finset (Fin k) := Finset.univ.filter fun i ↦ k - x ≤ i.val
      refine ⟨T, fun i ↦ ?_⟩
      rw [show T.card = x by rw [card_filter_ge_fin (Nat.sub_le k x)]; omega]
      by_cases hiT : i ∈ T
      · simp only [hiT, ↓reduceIte]
        have hi_ge : k - x ≤ i.val := (Finset.mem_filter.mp hiT).2
        have hnot : i ∉ I :=
          fun hm ↦ not_lt_of_ge (Finset.le_max' I i hm) (Fin.lt_def.mpr (by omega))
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have := hx_avoid i; omega
      · simp only [hiT, ↓reduceIte, add_zero]; exact hx_avoid i
    · let T : Finset (Fin k) := Finset.univ.filter fun i ↦ k - x - 1 ≤ i.val
      refine ⟨T, fun i ↦ ?_⟩
      rw [show T.card = x + 1 by rw [card_filter_ge_fin (by omega)]; omega]
      by_cases hiT : i ∈ T
      · simp only [hiT, ↓reduceIte]; have := hx_avoid i; omega
      · simp only [hiT, ↓reduceIte, add_zero]
        have hi_lt : i.val < k - x - 1 := by
          have := mt (fun hle ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩) hiT; omega
        have := lt_of_le_of_lt (hmono (show i ≤ i' from Fin.le_def.mpr (by omega))) hi'_lt; omega

private lemma mem_of_mem_edgeSet_between_singleton {G : SimpleGraph V} {v₀ : V}
    {e : Sym2 V} (he : e ∈ (G.between {v₀} ({v₀}ᶜ : Set V)).edgeSet) : v₀ ∈ e := by
  induction e using Sym2.ind with
  | _ x y => rw [mem_edgeSet, between_adj] at he; rcases he.2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp

private lemma between_singleton_adj_iff {G : SimpleGraph V} {v₀ u v : V} :
    (G.between {v₀} ({v₀}ᶜ : Set V)).Adj u v ↔ G.Adj u v ∧ (u = v₀ ∨ v = v₀) := by
  simp only [between_adj, Set.mem_singleton_iff, Set.mem_compl_iff]
  refine ⟨fun ⟨huv, h⟩ ↦ ?_, fun ⟨huv, h⟩ ↦ ?_⟩
  · rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact ⟨huv, Or.inl rfl⟩; exact ⟨huv, Or.inr rfl⟩]
  · rcases h with rfl | rfl <;>
      [exact ⟨huv, Or.inl ⟨rfl, huv.ne.symm⟩⟩; exact ⟨huv, Or.inr ⟨huv.ne, rfl⟩⟩]

private noncomputable def starLabeling (G : SimpleGraph V) (v₀ : V) (val : V → ℕ) :
    (G.between {v₀} ({v₀}ᶜ : Set V)).EdgeLabeling ℕ :=
  fun e ↦ val (Sym2.Mem.other (mem_of_mem_edgeSet_between_singleton e.2))

private lemma starLabeling_apply_mk {G : SimpleGraph V} {v₀ w : V} (val : V → ℕ)
    (hw : (G.between {v₀} ({v₀}ᶜ : Set V)).Adj v₀ w) :
    starLabeling G v₀ val ⟨s(v₀, w), (G.between {v₀} ({v₀}ᶜ : Set V)).mem_edgeSet.mpr hw⟩ =
      val w := by
  dsimp only [starLabeling]
  have hspec := Sym2.other_spec
    (mem_of_mem_edgeSet_between_singleton ((G.between {v₀} ({v₀}ᶜ : Set V)).mem_edgeSet.mpr hw))
  rw [Sym2.eq_iff] at hspec; rw [(hspec.resolve_right fun h ↦ hw.ne h.1).2]

private lemma isKWeighting_starLabeling {G : SimpleGraph V} {v₀ : V} {k : ℕ}
    {val : V → ℕ} (hval : ∀ w ∈ G.neighborSet v₀, 1 ≤ val w ∧ val w ≤ k) :
    (starLabeling G v₀ val).IsKWeighting k := by
  rw [EdgeLabeling.isKWeighting_iff]; intro e
  have hv₀ : v₀ ∈ e.1 := mem_of_mem_edgeSet_between_singleton e.2
  have hadj : (G.between {v₀} ({v₀}ᶜ : Set V)).Adj v₀ (Sym2.Mem.other hv₀) :=
    (G.between {v₀} ({v₀}ᶜ : Set V)).mem_edgeSet.mp ((Sym2.other_spec hv₀).symm ▸ e.2)
  exact hval (Sym2.Mem.other hv₀) (between_singleton_adj_iff.mp hadj).1

private lemma inducedWeight_starLabeling_self [Finite V] (G : SimpleGraph V) (v₀ : V)
    (val : V → ℕ) :
    (G.between {v₀} ({v₀}ᶜ : Set V)).inducedWeight (starLabeling G v₀ val) v₀ =
      ∑ w ∈ (Set.toFinite (G.neighborSet v₀)).toFinset, val w := by
  classical
  let G₃ := G.between {v₀} ({v₀}ᶜ : Set V)
  let _ : Fintype (G₃.neighborSet v₀) := Fintype.ofFinite _
  rw [inducedWeight_eq_sum_neighborFinset]
  have hfin : G₃.neighborFinset v₀ = (Set.toFinite (G.neighborSet v₀)).toFinset := by
    ext w; simp [G₃, mem_neighborFinset, between_singleton_adj_iff, mem_neighborSet]
  rw [Finset.sum_congr rfl fun w _ ↦
    starLabeling_apply_mk val ((mem_neighborFinset G₃ v₀ w.1).mp w.2),
    Finset.sum_attach (G₃.neighborFinset v₀) val, hfin]

private lemma inducedWeight_starLabeling_of_adj [Finite V] (G : SimpleGraph V) {v₀ w : V}
    (hadj : G.Adj v₀ w) (val : V → ℕ) :
    (G.between {v₀} ({v₀}ᶜ : Set V)).inducedWeight (starLabeling G v₀ val) w = val w := by
  classical
  let G₃ := G.between {v₀} ({v₀}ᶜ : Set V)
  have h3 : G₃.Adj v₀ w := between_singleton_adj_iff.mpr ⟨hadj, Or.inl rfl⟩
  let e₀ : G₃.edgeSet := ⟨s(v₀, w), G₃.mem_edgeSet.mpr h3⟩
  have hsing : (Set.toFinite {e : G₃.edgeSet | e.1 ∈ G₃.incidenceSet w}).toFinset = {e₀} := by
    ext ⟨e, he⟩; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    refine ⟨fun hw ↦ Subtype.ext ?_, fun h ↦ ?_⟩
    · have hv₀ : v₀ ∈ e := mem_of_mem_edgeSet_between_singleton he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hv₀ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw.2 with rfl | rfl
        · exact absurd rfl hadj.ne
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hadj.ne
    · have heq : e = s(v₀, w) := congrArg Subtype.val h
      exact heq ▸ ⟨G₃.mem_edgeSet.mpr h3, Sym2.mem_mk_right v₀ w⟩
  rw [inducedWeight_def]
  let f : G₃.edgeSet → ℕ := starLabeling G v₀ val
  change ∑ e ∈ _, f e = val w
  rw [hsing, Finset.sum_singleton]; exact starLabeling_apply_mk val h3

private lemma inducedWeight_starLabeling_of_not_adj [Finite V] (G : SimpleGraph V) {v₀ w : V}
    (hw : w ≠ v₀) (hnadj : ¬ G.Adj v₀ w) (val : V → ℕ) :
    (G.between {v₀} ({v₀}ᶜ : Set V)).inducedWeight (starLabeling G v₀ val) w = 0 :=
  inducedWeight_eq_zero_of_forall_not_adj _ fun _ hu ↦ by
    obtain ⟨hwu, rfl | rfl⟩ := between_singleton_adj_iff.mp hu
    · exact hw rfl
    · exact hnadj hwu.symm

end Helpers

/-! ### 2. Basic Situation 1: Good R-B-Partition (Lemma 7) -/

section BasicSituationOne

/-- **Vertex-coloring `3`-edge-weighting from a good `R`-`B`-partition.**
If `(R, B)` is a good `R`-`B`-partition of a finite simple graph `G`, then there exists a
vertex-coloring `3`-edge-weighting `ω : G.EdgeLabeling ℕ` whose induced vertex weights are even
precisely on `R`. -/
theorem exists_edgeWeighting_of_isGoodRBPartition {V : Type*} [Finite V]
    {G : SimpleGraph V} {R B : Set V} (hRB : IsGoodRBPartition G R B) :
    ∃ ω : G.EdgeLabeling ℕ,
      ω.IsKWeighting 3 ∧
      (∀ ⦃u v : V⦄, G.Adj u v → G.inducedWeight ω u ≠ G.inducedWeight ω v) ∧
      ∀ v : V, Even (G.inducedWeight ω v) ↔ v ∈ R := by
  classical
  obtain rfl : B = Rᶜ := hRB.eq_compl_left
  by_cases hB : (Rᶜ : Set V) = ∅
  · have hR : R = Set.univ := by rw [← compl_compl R, hB, Set.compl_empty]
    have hno : ∀ u v : V, ¬ G.Adj u v := fun u v huv ↦
      hRB.isIndepSet (hR ▸ Set.mem_univ u) (hR ▸ Set.mem_univ v) huv.ne huv
    refine ⟨(fun _ ↦ 1 : G.EdgeLabeling ℕ),
      EdgeLabeling.isKWeighting_const (by omega) (by omega),
      fun u v huv ↦ False.elim (hno u v huv), fun v ↦ ?_⟩
    rw [inducedWeight_eq_zero_of_forall_not_adj (fun _ ↦ 1 : G.EdgeLabeling ℕ) (fun w ↦ hno v w),
      hR]; simp
  · have hB_two : 2 ≤ (Rᶜ : Set V).ncard := by
      have := (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr hB)
      obtain ⟨k, hk⟩ := hRB.even_ncard; omega
    obtain ⟨x, -, y, -, hxy⟩ :=
      Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (Rᶜ : Set V).ncard)
    have hdeg_pos : ∀ v : V, 1 ≤ ((G.between R Rᶜ).neighborSet v).ncard :=
      one_le_ncard_neighborSet_of_connected hRB.between_connected hxy
    let h : (Rᶜ : Set V) → ℕ := fun v ↦ 2 * ((G.between R Rᶜ).neighborSet v.1).ncard
    obtain ⟨ω₁, f, hω₁, hf_odd, hf_adj, hf_diff⟩ :=
      exists_odd_designated_coloring_and_edgeWeighting (G.induce Rᶜ) h (fun v ↦ even_two_mul _)
    let α : V → ℕ := fun v ↦
      if hv : v ∈ (Rᶜ : Set V) then f ⟨v, hv⟩ - (G.induce Rᶜ).inducedWeight ω₁ ⟨v, hv⟩ else 0
    have hα_info : ∀ (v : V) (hv : v ∈ (Rᶜ : Set V)),
        (G.induce Rᶜ).inducedWeight ω₁ ⟨v, hv⟩ + α v = f ⟨v, hv⟩ ∧
        ((α v : ℤ) ∈ ({2 * (((G.between R Rᶜ).neighborSet v).ncard : ℤ) - 1,
          2 * (((G.between R Rᶜ).neighborSet v).ncard : ℤ),
          2 * (((G.between R Rᶜ).neighborSet v).ncard : ℤ) + 1} : Set ℤ)) ∧
        Odd (α v) := fun v hv ↦ by
      have hd := hdeg_pos v; have hdiff := hf_diff ⟨v, hv⟩; dsimp only [h] at hdiff
      have hα_eq : α v = f ⟨v, hv⟩ - (G.induce Rᶜ).inducedWeight ω₁ ⟨v, hv⟩ := by
        simp only [α, hv, ↓reduceDIte]
      rcases eq_or_eq_neg_of_abs_eq hdiff with h1 | h2
      · exact ⟨by omega, Or.inl (by omega), Nat.odd_iff.mpr (by omega)⟩
      · exact ⟨by omega, Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by omega))),
          Nat.odd_iff.mpr (by omega)⟩
    have heven_sum :
        Even ((∅ : Set V).ncard + ∑ v ∈ (Set.toFinite (Rᶜ : Set V)).toFinset, α v) := by
      rw [Set.ncard_empty, zero_add, Nat.even_iff, sum_mod_two_eq_card_filter_odd,
        Finset.filter_eq_self.mpr fun v hv ↦ (hα_info v ((Set.Finite.mem_toFinset _).mp hv)).2.2,
        ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      exact Nat.even_iff.mp hRB.even_ncard
    obtain ⟨ω₂, hω₂_bd, hω₂_R, -, hω₂_B⟩ :=
      exists_bipartite_target_edgeWeighting hRB.between_connected hRB.isBipartiteWith_between
        (fun v hv ↦ (hα_info v hv).2.1) (Set.empty_subset R) heven_sum
    let ω : G.EdgeLabeling ℕ := EdgeLabeling.glue (eq_spanningCoe_induce_sup_between hRB.isIndepSet)
      (disjoint_edgeSet_spanningCoe_induce_between G R) ω₁.liftSpanningCoe ω₂
    have hω_bd : ω.IsKWeighting 3 := by
      rw [EdgeLabeling.isKWeighting_glue_iff, EdgeLabeling.isKWeighting_liftSpanningCoe_iff]
      exact ⟨EdgeLabeling.isKWeighting_iff.mpr hω₁, hω₂_bd⟩
    have hω_B : ∀ (v : V) (hv : v ∈ (Rᶜ : Set V)), G.inducedWeight ω v = f ⟨v, hv⟩ := fun v hv ↦ by
      rw [inducedWeight_glue, inducedWeight_liftSpanningCoe_of_mem ω₁ hv, hω₂_B v hv]
      exact (hα_info v hv).1
    have hω_R : ∀ v ∈ R, Even (G.inducedWeight ω v) := fun v hv ↦ by
      rw [inducedWeight_glue, inducedWeight_liftSpanningCoe_of_notMem ω₁ (fun h ↦ h hv), zero_add]
      exact hω₂_R v ⟨hv, Set.notMem_empty v⟩
    have hpar : ∀ v : V, Even (G.inducedWeight ω v) ↔ v ∈ R := fun v ↦
      ⟨fun hev ↦ by_contra fun hvR ↦
        (Nat.not_even_iff_odd.mpr (hω_B v hvR ▸ hf_odd ⟨v, hvR⟩)) hev, hω_R v⟩
    refine ⟨ω, hω_bd, fun u v huv ↦ ?_, hpar⟩
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
    · exact False.elim (hRB.isIndepSet hu hv huv.ne huv)
    · exact fun heq ↦ (Nat.not_even_iff_odd.mpr (hω_B v hv ▸ hf_odd ⟨v, hv⟩)) (heq ▸ hω_R u hu)
    · exact fun heq ↦ (Nat.not_even_iff_odd.mpr (hω_B u hu ▸ hf_odd ⟨u, hu⟩)) (heq.symm ▸ hω_R v hv)
    · rw [hω_B u hu, hω_B v hv]; exact hf_adj huv

/-- Immediate corollary of `exists_edgeWeighting_of_isGoodRBPartition`: any finite simple graph
admitting a good `R`-`B`-partition admits a vertex-coloring `3`-edge-weighting. -/
theorem hasVertexColoringWeighting_of_isGoodRBPartition {V : Type*} [Finite V]
    {G : SimpleGraph V} {R B : Set V} (hRB : IsGoodRBPartition G R B) :
    G.HasVertexColoringWeighting 3 := by
  obtain ⟨ω, hbdd, hcol, -⟩ := exists_edgeWeighting_of_isGoodRBPartition hRB
  exact hasVertexColoringWeighting_iff_inducedWeight.mpr ⟨ω, hbdd, hcol⟩

end BasicSituationOne

/-! ### 3. Basic Situation 2: Remaining Vertex with ≥ 2 Red Neighbors (Lemma 8) -/

section BasicSituationTwo

/-- **Vertex-coloring `3`-edge-weighting with one remaining vertex (ambient-subset form).**
If `R ∪ B ⊆ {v₀}ᶜ` forms a good `R`-`B`-partition of `G[V \ {v₀}]`, `v₀` has at least `2`
neighbors in `R`, and either `|N(v₀) ∩ R|` is even or `v₀` has a neighbor in `B`, then `G` admits
a vertex-coloring `3`-edge-weighting. -/
theorem exists_edgeWeighting_of_remaining_vertex {V : Type*} [Finite V]
    {G : SimpleGraph V} {v₀ : V} {R B : Set V}
    (hRB_sub : R ∪ B ⊆ ({v₀}ᶜ : Set V))
    (hRB : IsGoodRBPartition (G.induce ({v₀}ᶜ : Set V))
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B))
    (hdegR : 2 ≤ (G.neighborSet v₀ ∩ R).ncard)
    (hpar : Even (G.neighborSet v₀ ∩ R).ncard ∨ 1 ≤ (G.neighborSet v₀ ∩ B).ncard) :
    G.HasVertexColoringWeighting 3 := by
  classical
  let W : Set V := ({v₀}ᶜ : Set V)
  have hRW : R ⊆ W := Set.subset_union_left.trans hRB_sub
  have hBW : B ⊆ W := Set.subset_union_right.trans hRB_sub
  obtain ⟨hdisjRB, hunionRB, hRindep, hconn, hBeven⟩ :=
    (isGoodRBPartition_induce_iff hRW hBW).mp hRB
  have hmemRB : ∀ {x : V}, x ≠ v₀ → x ∈ R ∨ x ∈ B := fun hx ↦ by rwa [← Set.mem_union, hunionRB]
  let H₂ : SimpleGraph W := (G.between R B).induce W
  let B_W : Set W := Subtype.val ⁻¹' B
  let R_W : Set W := Subtype.val ⁻¹' R
  let R' : Set V := G.neighborSet v₀ ∩ R
  let R'_W : Set W := Subtype.val ⁻¹' R'
  have hR'_two : 2 ≤ R'.ncard := hdegR
  have hR'_sub_W : R' ⊆ W := Set.inter_subset_right.trans hRW
  have hdeg_H₂_eq : ∀ (v : V) (hvB : v ∈ B),
      (H₂.neighborSet ⟨v, hBW hvB⟩).ncard = (G.neighborSet v ∩ R).ncard := fun v hvB ↦ by
    have himg : Subtype.val '' (H₂.neighborSet ⟨v, hBW hvB⟩) = G.neighborSet v ∩ R := by
      ext u
      simp only [Set.mem_image, mem_neighborSet, H₂, induce_adj, between_adj, Set.mem_inter_iff]
      refine ⟨?_, fun ⟨hvu, huR⟩ ↦ ⟨⟨u, hRW huR⟩, ⟨hvu, Or.inr ⟨hvB, huR⟩⟩, rfl⟩⟩
      rintro ⟨⟨u', _⟩, h, rfl⟩
      rcases h.2 with ⟨hvR, _⟩ | ⟨_, hu'R⟩
      · exact absurd hvB (Set.disjoint_left.mp hdisjRB hvR)
      · exact ⟨h.1, hu'R⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hdeg_pos : ∀ (v : V) (hvB : v ∈ B), 1 ≤ (G.neighborSet v ∩ R).ncard := by
    obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ :=
      Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < R'.ncard)
    intro v hvB; rw [← hdeg_H₂_eq v hvB]
    exact one_le_ncard_neighborSet_of_connected hconn
      (fun h ↦ hrne (congrArg Subtype.val h) : (⟨r₁, hR'_sub_W hr₁⟩ : W) ≠ ⟨r₂, hR'_sub_W hr₂⟩)
      ⟨v, hBW hvB⟩
  -- Step 1: odd designated coloring on `G[B]` with `h(v) = 2 |N_G(v) \ B|`.
  let h : B → ℕ := fun v ↦ 2 * ((G.neighborSet v.1 ∩ R).ncard + if G.Adj v₀ v.1 then 1 else 0)
  obtain ⟨ω₁, f, hω₁, hf_odd, hf_adj, hf_diff⟩ :=
    exists_odd_designated_coloring_and_edgeWeighting (G.induce B) h (fun v ↦ even_two_mul _)
  have hf_nat : ∀ (v : V) (hvB : v ∈ B),
      let δ := if G.Adj v₀ v then 2 else 0
      f ⟨v, hvB⟩ = (G.induce B).inducedWeight ω₁ ⟨v, hvB⟩ + 2 * (G.neighborSet v ∩ R).ncard +
        δ - 1 ∨
      f ⟨v, hvB⟩ = (G.induce B).inducedWeight ω₁ ⟨v, hvB⟩ + 2 * (G.neighborSet v ∩ R).ncard +
        δ + 1 := fun v hvB ↦ by
    have hd := hdeg_pos v hvB; have hdiff := hf_diff ⟨v, hvB⟩; dsimp only [h] at hdiff
    by_cases hadj : G.Adj v₀ v
    · simp only [hadj, ↓reduceIte] at hdiff ⊢
      rcases eq_or_eq_neg_of_abs_eq hdiff with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · simp only [hadj, ↓reduceIte] at hdiff ⊢
      rcases eq_or_eq_neg_of_abs_eq hdiff with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  -- Step 2: construct bipartite targets `α` on `B` and `v₀`-`B` edge weights `val₀`.
  have htargets : ∃ (α val₀ : V → ℕ),
      (∀ v ∈ B, (α v : ℤ) ∈ ({2 * ((G.neighborSet v ∩ R).ncard : ℤ) - 1,
        2 * ((G.neighborSet v ∩ R).ncard : ℤ),
        2 * ((G.neighborSet v ∩ R).ncard : ℤ) + 1} : Set ℤ)) ∧
      (∀ (v : V) (hvB : v ∈ B),
        (G.induce B).inducedWeight ω₁ ⟨v, hvB⟩ + α v + (if G.Adj v₀ v then val₀ v else 0) =
          f ⟨v, hvB⟩) ∧
      (∀ v ∈ G.neighborSet v₀ ∩ B, 1 ≤ val₀ v ∧ val₀ v ≤ 3) ∧
      Even (R'_W.ncard + ∑ w ∈ (Set.toFinite B_W).toFinset, α w.1) ∧
      Even (R'.ncard + ∑ w ∈ (Set.toFinite (G.neighborSet v₀ ∩ B)).toFinset, val₀ w) := by
    let α₀ : V → ℕ := fun v ↦
      if hvB : v ∈ B then
        f ⟨v, hvB⟩ - (G.induce B).inducedWeight ω₁ ⟨v, hvB⟩ - (if G.Adj v₀ v then 2 else 0)
      else 0
    have hα₀_spec : ∀ (v : V) (hvB : v ∈ B),
        (α₀ v : ℤ) ∈ ({2 * ((G.neighborSet v ∩ R).ncard : ℤ) - 1,
          2 * ((G.neighborSet v ∩ R).ncard : ℤ),
          2 * ((G.neighborSet v ∩ R).ncard : ℤ) + 1} : Set ℤ) ∧
        Odd (α₀ v) ∧
        (G.induce B).inducedWeight ω₁ ⟨v, hvB⟩ + α₀ v + (if G.Adj v₀ v then 2 else 0) =
          f ⟨v, hvB⟩ := fun v hvB ↦ by
      have hd := hdeg_pos v hvB; have hf := hf_nat v hvB
      have hαv : α₀ v = f ⟨v, hvB⟩ - (G.induce B).inducedWeight ω₁ ⟨v, hvB⟩ -
          (if G.Adj v₀ v then 2 else 0) := by simp only [α₀, hvB, ↓reduceDIte]
      by_cases hadj : G.Adj v₀ v <;> simp only [hadj, ↓reduceIte] at hf hαv ⊢ <;>
        rcases hf with h1 | h2
      · exact ⟨Or.inl (by omega), Nat.odd_iff.mpr (by omega), by omega⟩
      · exact ⟨Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by omega))),
          Nat.odd_iff.mpr (by omega), by omega⟩
      · exact ⟨Or.inl (by omega), Nat.odd_iff.mpr (by omega), by omega⟩
      · exact ⟨Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by omega))),
          Nat.odd_iff.mpr (by omega), by omega⟩
    by_cases hR'_ev : Even R'.ncard
    · refine ⟨α₀, fun _ ↦ 2, fun v hv ↦ (hα₀_spec v hv).1, fun v hv ↦ (hα₀_spec v hv).2.2,
        fun _ _ ↦ by dsimp; omega, ?_, ?_⟩
      · rw [Nat.even_iff, Nat.add_mod, sum_mod_two_eq_card_filter_odd, ncard_preimage_coe hR'_sub_W,
          Finset.filter_eq_self.mpr fun w hw ↦
            (hα₀_spec w.1 ((Set.Finite.mem_toFinset (Set.toFinite B_W)).mp hw)).2.1,
          ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ncard_preimage_coe hBW,
          Nat.even_iff.mp hR'_ev, Nat.even_iff.mp hBeven]
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact hR'_ev.add (even_two_mul _)
    · have hNB_pos : 0 < (G.neighborSet v₀ ∩ B).ncard := by
        rcases hpar with hev | h1 <;> [exact absurd hev hR'_ev; omega]
      obtain ⟨u₀, hu₀N, hu₀B⟩ := (Set.ncard_pos (Set.toFinite _)).mp hNB_pos
      have hu₀_adj : G.Adj v₀ u₀ := hu₀N
      let c₀ : ℕ := f ⟨u₀, hu₀B⟩ - (G.induce B).inducedWeight ω₁ ⟨u₀, hu₀B⟩ -
        2 * (G.neighborSet u₀ ∩ R).ncard
      have hc₀_or : (c₀ = 1 ∨ c₀ = 3) ∧
          (G.induce B).inducedWeight ω₁ ⟨u₀, hu₀B⟩ + 2 * (G.neighborSet u₀ ∩ R).ncard + c₀ =
            f ⟨u₀, hu₀B⟩ := by
        have hd := hdeg_pos u₀ hu₀B; have hf := hf_nat u₀ hu₀B
        simp only [hu₀_adj, ↓reduceIte] at hf
        rcases hf with h1 | h2 <;> [exact ⟨Or.inl (by omega), by omega⟩;
          exact ⟨Or.inr (by omega), by omega⟩]
      let α : V → ℕ := fun v ↦ if v = u₀ then 2 * (G.neighborSet u₀ ∩ R).ncard else α₀ v
      let val₀ : V → ℕ := fun v ↦ if v = u₀ then c₀ else 2
      refine ⟨α, val₀, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v _ ↦ ?_, ?_, ?_⟩
      · by_cases hv0 : v = u₀
        · subst hv0; exact Or.inr (Or.inl (by simp [α]))
        · simp only [α, hv0, ↓reduceIte]; exact (hα₀_spec v hv).1
      · by_cases hv0 : v = u₀
        · subst hv0; simp only [α, val₀, hu₀_adj, ↓reduceIte]; exact hc₀_or.2
        · simp only [α, val₀, hv0, ↓reduceIte]; exact (hα₀_spec v hv).2.2
      · by_cases hv0 : v = u₀
        · subst hv0; simp only [val₀, ↓reduceIte]; rcases hc₀_or.1 with h1 | h3 <;> omega
        · simp only [val₀, hv0, ↓reduceIte]; omega
      · rw [Nat.even_iff, Nat.add_mod, sum_mod_two_eq_card_filter_odd, ncard_preimage_coe hR'_sub_W]
        let u₀W : W := ⟨u₀, hBW hu₀B⟩
        have hu₀W_mem : u₀W ∈ (Set.toFinite B_W).toFinset := (Set.Finite.mem_toFinset _).mpr hu₀B
        have hfilt : ((Set.toFinite B_W).toFinset.filter fun w ↦ Odd (α w.1)) =
            (Set.toFinite B_W).toFinset.erase u₀W := by
          ext w; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_erase]
          refine ⟨fun ⟨hwB, hodd⟩ ↦ ⟨fun heq ↦ (Nat.not_even_iff_odd.mpr hodd)
            (by rw [heq]; simp [α, u₀W]), hwB⟩, fun ⟨hne, hwB⟩ ↦ ⟨hwB, ?_⟩⟩
          have hne' : w.1 ≠ u₀ := fun h ↦ hne (Subtype.ext h)
          simp only [α, hne', ↓reduceIte]; exact (hα₀_spec w.1 hwB).2.1
        rw [hfilt, Finset.card_erase_of_mem hu₀W_mem]
        have hcardB : (Set.toFinite B_W).toFinset.card = B.ncard := by
          rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ncard_preimage_coe hBW]
        have hposB : 1 ≤ B.ncard := hcardB ▸ Finset.card_pos.mpr ⟨u₀W, hu₀W_mem⟩
        rw [hcardB]; have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hR'_ev)
        have := Nat.even_iff.mp hBeven; omega
      · rw [Nat.even_iff, Nat.add_mod, sum_mod_two_eq_card_filter_odd]
        have hfilt : ((Set.toFinite (G.neighborSet v₀ ∩ B)).toFinset.filter fun w ↦ Odd (val₀ w)) =
            {u₀} := by
          ext w; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_singleton]
          refine ⟨fun ⟨_, hodd⟩ ↦ by_contra fun hne ↦ by
            simp only [val₀, hne, ↓reduceIte] at hodd; exact absurd hodd (by decide),
            fun h ↦ h ▸ ⟨⟨hu₀N, hu₀B⟩, by
              simp only [val₀, ↓reduceIte]
              rcases hc₀_or.1 with h1 | h3 <;> [exact h1 ▸ ⟨0, rfl⟩; exact h3 ▸ ⟨1, rfl⟩]⟩⟩
        rw [hfilt, Finset.card_singleton]
        have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hR'_ev); omega
  obtain ⟨α, val₀, hα_mem, hsum_B, hval₀_bd, heven_H₂, heven_v₀⟩ := htargets
  -- Step 3: bipartite target edge-weighting on `H₂ = (G.between R B)[V \ {v₀}]`.
  have hH₂_eq : H₂ = (G.induce W).between R_W B_W := by ext a b; simp [H₂, R_W, B_W, between_adj]
  have hBip_H₂ : H₂.IsBipartiteWith B_W R_W := hH₂_eq ▸ hRB.isBipartiteWith_between
  obtain ⟨ω₂, hω₂_bd, hω₂_R, hω₂_R', hω₂_B⟩ :=
    exists_bipartite_target_edgeWeighting hconn hBip_H₂
      (fun ⟨v, _⟩ hvB ↦ by change (α v : ℤ) ∈ _; rw [hdeg_H₂_eq v hvB]; exact hα_mem v hvB)
      (Set.preimage_mono Set.inter_subset_right) heven_H₂
  -- Step 4: glue `ω₁`, `ω₂`, and `ω₃(S)` on `G = (G[B] ⊔ H₂) ⊔ G₃`.
  let G₁ := (G.induce B).spanningCoe; let G₂ := H₂.spanningCoe
  let G₁₂ := G₁ ⊔ G₂; let G₃ := G.between {v₀} W
  have hdisj₁₂ : Disjoint G₁.edgeSet G₂.edgeSet := Set.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, map_adj] at h1 h2
      obtain ⟨u₁, v₁, -, hu₁, hv₁⟩ := h1; obtain ⟨u₂, v₂, h2a, hu₂, hv₂⟩ := h2
      rcases h2a.2 with ⟨h, _⟩ | ⟨_, h⟩ <;>
        [exact Set.disjoint_left.mp hdisjRB (hu₂ ▸ h) (hu₁ ▸ u₁.2);
         exact Set.disjoint_left.mp hdisjRB (hv₂ ▸ h) (hv₁ ▸ v₁.2)]
  have hdisj₁₂₃ : Disjoint G₁₂.edgeSet G₃.edgeSet := Set.disjoint_left.mpr fun e h12 h3 ↦ by
    have hv₀ : v₀ ∈ e := mem_of_mem_edgeSet_between_singleton h3
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, sup_adj] at h12
      have hmemW : u ∈ W ∧ v ∈ W := by
        rcases h12 with h1 | h2 <;> rw [map_adj] at *
        · obtain ⟨u', v', -, rfl, rfl⟩ := h1; exact ⟨hBW u'.2, hBW v'.2⟩
        · obtain ⟨u', v', -, rfl, rfl⟩ := h2; exact ⟨u'.2, v'.2⟩
      rcases Sym2.mem_iff.mp hv₀ with rfl | rfl <;> [exact hmemW.1 rfl; exact hmemW.2 rfl]
  have hsup : G = G₁₂ ⊔ G₃ := by
    ext u v
    simp only [G₁₂, G₁, G₂, G₃, H₂, sup_adj, map_adj, Function.Embedding.coe_subtype,
      Subtype.exists, comap_adj, between_adj]
    refine ⟨fun huv ↦ ?_, by rintro ((⟨_, _, _, _, h, rfl, rfl⟩ | ⟨_, _, _, _, ⟨h, _⟩, rfl, rfl⟩) |
      ⟨h, _⟩) <;> exact h⟩
    by_cases hu0 : u = v₀
    · exact Or.inr ⟨huv, Or.inl ⟨hu0, fun h ↦ huv.ne (hu0.trans h.symm)⟩⟩
    · by_cases hv0 : v = v₀
      · exact Or.inr ⟨huv, Or.inr ⟨fun h ↦ huv.ne (h.trans hv0.symm), hv0⟩⟩
      · have huRB : u ∈ R ∨ u ∈ B := by rwa [← Set.mem_union, hunionRB]
        have hvRB : v ∈ R ∨ v ∈ B := by rwa [← Set.mem_union, hunionRB]
        rcases huRB with huR | huB <;> rcases hvRB with hvR | hvB
        · exact absurd huv (hRindep huR hvR huv.ne)
        · exact Or.inl (Or.inr ⟨u, hu0, v, hv0, ⟨huv, Or.inl ⟨huR, hvB⟩⟩, rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨u, hu0, v, hv0, ⟨huv, Or.inr ⟨huB, hvR⟩⟩, rfl, rfl⟩)
        · exact Or.inl (Or.inl ⟨u, huB, v, hvB, huv, rfl, rfl⟩)
  let ω₁₂ := EdgeLabeling.glue (rfl : G₁₂ = G₁ ⊔ G₂) hdisj₁₂ ω₁.liftSpanningCoe ω₂.liftSpanningCoe
  let val (S : Set V) (w : V) : ℕ := if w ∈ R then (if w ∈ S then 3 else 1) else val₀ w
  let ω (S : Set V) : G.EdgeLabeling ℕ :=
    EdgeLabeling.glue hsup hdisj₁₂₃ ω₁₂ (starLabeling G v₀ (val S))
  have hω_bd : ∀ S : Set V, (ω S).IsKWeighting 3 := fun S ↦ by
    rw [EdgeLabeling.isKWeighting_glue_iff, EdgeLabeling.isKWeighting_glue_iff,
      EdgeLabeling.isKWeighting_liftSpanningCoe_iff, EdgeLabeling.isKWeighting_liftSpanningCoe_iff]
    refine ⟨⟨EdgeLabeling.isKWeighting_iff.mpr hω₁, hω₂_bd⟩,
      isKWeighting_starLabeling fun w hwN ↦ ?_⟩
    by_cases hwR : w ∈ R
    · simp only [val, hwR, ↓reduceIte]; split_ifs <;> omega
    · have hw_adj : G.Adj v₀ w := hwN
      simp only [val, hwR, ↓reduceIte]
      exact hval₀_bd w ⟨hwN, (hmemRB hw_adj.ne.symm).resolve_left hwR⟩
  have hω_val_v₀ : ∀ S : Set V,
      G.inducedWeight (ω S) v₀ = ∑ w ∈ (Set.toFinite (G.neighborSet v₀)).toFinset, val S w :=
    fun S ↦ by
      rw [inducedWeight_glue, inducedWeight_glue,
        inducedWeight_liftSpanningCoe_of_notMem ω₁ (fun h ↦ hBW h rfl),
        inducedWeight_liftSpanningCoe_of_notMem ω₂ (fun h ↦ h rfl), zero_add, zero_add,
        inducedWeight_starLabeling_self]
  have hω_val_R : ∀ (S : Set V) (v : V) (hvR : v ∈ R),
      G.inducedWeight (ω S) v =
        H₂.inducedWeight ω₂ ⟨v, hRW hvR⟩ + (if G.Adj v₀ v then val S v else 0) := fun S v hvR ↦ by
    rw [inducedWeight_glue, inducedWeight_glue,
      inducedWeight_liftSpanningCoe_of_notMem ω₁ (fun h ↦ Set.disjoint_left.mp hdisjRB hvR h),
      zero_add, inducedWeight_liftSpanningCoe_of_mem ω₂ (hRW hvR)]
    by_cases hadj : G.Adj v₀ v
    · rw [inducedWeight_starLabeling_of_adj G hadj]; simp only [hadj, ↓reduceIte]; rfl
    · rw [inducedWeight_starLabeling_of_not_adj G (hRW hvR) hadj]; simp only [hadj, ↓reduceIte]; rfl
  have hω_B : ∀ (S : Set V) (v : V) (hvB : v ∈ B), G.inducedWeight (ω S) v = f ⟨v, hvB⟩ :=
    fun S v hvB ↦ by
      have hvR : v ∉ R := fun h ↦ Set.disjoint_left.mp hdisjRB h hvB
      rw [inducedWeight_glue, inducedWeight_glue, inducedWeight_liftSpanningCoe_of_mem ω₁ hvB,
        inducedWeight_liftSpanningCoe_of_mem ω₂ (hBW hvB), hω₂_B ⟨v, hBW hvB⟩ hvB]
      by_cases hadj : G.Adj v₀ v
      · rw [inducedWeight_starLabeling_of_adj G hadj]
        simpa only [val, hvR, hadj, ↓reduceIte] using hsum_B v hvB
      · rw [inducedWeight_starLabeling_of_not_adj G (hBW hvB) hadj]
        simpa only [hadj, ↓reduceIte] using hsum_B v hvB
  have hω_R_even : ∀ (S : Set V) (v : V) (hvR : v ∈ R), Even (G.inducedWeight (ω S) v) :=
    fun S v hvR ↦ by
      rw [hω_val_R S v hvR]
      by_cases hadj : G.Adj v₀ v
      · simp only [hadj, ↓reduceIte, val, hvR]
        have hodd : Odd (H₂.inducedWeight ω₂ ⟨v, hRW hvR⟩) := hω₂_R' ⟨v, hRW hvR⟩ ⟨hadj, hvR⟩
        split_ifs <;> [exact hodd.add_odd ⟨1, rfl⟩; exact hodd.add_odd ⟨0, rfl⟩]
      · simp only [hadj, ↓reduceIte, add_zero]
        exact hω₂_R ⟨v, hRW hvR⟩ ⟨hvR, fun hmem ↦ hadj hmem.1⟩
  have hω_v₀_eq : ∀ S : Set V, S ⊆ R' →
      G.inducedWeight (ω S) v₀ = G.inducedWeight (ω ∅) v₀ + 2 * S.ncard := fun S hSR' ↦ by
    rw [hω_val_v₀ S, hω_val_v₀ ∅]
    have hpt : ∀ w ∈ (Set.toFinite (G.neighborSet v₀)).toFinset,
        val S w = val ∅ w + (if w ∈ S then 2 else 0) := fun w _ ↦ by
      by_cases hwS : w ∈ S <;> [simp [val, (hSR' hwS).2, hwS]; simp [val, hwS]]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]; congr 1
    have hfilt : ((Set.toFinite (G.neighborSet v₀)).toFinset.filter fun w ↦ w ∈ S) =
        (Set.toFinite S).toFinset := by
      ext w; simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hSR' h).1, h⟩⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
      hfilt, Set.ncard_eq_toFinset_card S (Set.toFinite S)]
  have hω_v₀_even : ∀ S : Set V, S ⊆ R' → Even (G.inducedWeight (ω S) v₀) := fun S hSR' ↦ by
    rw [hω_v₀_eq S hSR']; refine Even.add ?_ (even_two_mul S.ncard); rw [hω_val_v₀ ∅]
    have hunion_N : (Set.toFinite (G.neighborSet v₀)).toFinset =
        (Set.toFinite R').toFinset ∪ (Set.toFinite (G.neighborSet v₀ ∩ B)).toFinset := by
      ext w; simp only [Set.Finite.mem_toFinset, Finset.mem_union, R', Set.mem_inter_iff]
      refine ⟨fun hwN ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have hw_adj : G.Adj v₀ w := hwN
      rcases hmemRB hw_adj.ne.symm with hR | hB <;> [exact Or.inl ⟨hwN, hR⟩; exact Or.inr ⟨hwN, hB⟩]
    have hdisj_N : Disjoint (Set.toFinite R').toFinset
        (Set.toFinite (G.neighborSet v₀ ∩ B)).toFinset :=
      Finset.disjoint_left.mpr fun w h1 h2 ↦ Set.disjoint_left.mp hdisjRB
        ((Set.Finite.mem_toFinset _).mp h1).2 ((Set.Finite.mem_toFinset _).mp h2).2
    rw [hunion_N, Finset.sum_union hdisj_N,
      Finset.sum_congr rfl fun w hw ↦
        (by simp [val, ((Set.Finite.mem_toFinset _).mp hw).2] : val ∅ w = 1),
      Finset.sum_congr rfl fun w hw ↦ (by
        have hnotR : w ∉ R := fun hR ↦
          Set.disjoint_left.mp hdisjRB hR ((Set.Finite.mem_toFinset _).mp hw).2
        simp [val, hnotR] : val ∅ w = val₀ w),
      Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card R' (Set.toFinite R')]
    exact heven_v₀
  -- Step 5: resolve conflicts between `v₀` and `R' = N(v₀) ∩ R`.
  let R'_fin : Finset V := (Set.toFinite R').toFinset
  have hR'_card : R'_fin.card = R'.ncard := (Set.ncard_eq_toFinset_card R' (Set.toFinite R')).symm
  let eR' : Fin R'_fin.card ≃ R'_fin := (Fintype.equivFinOfCardEq (Fintype.card_coe R'_fin)).symm
  obtain ⟨T, hT⟩ := exists_shift_subset_avoiding (by omega : 2 ≤ R'_fin.card)
    (G.inducedWeight (ω ∅) v₀) (fun i ↦ G.inducedWeight (ω ∅) (eR' i).1)
  let S : Set V := (Subtype.val ∘ eR') '' (T : Set (Fin R'_fin.card))
  have hS_sub : S ⊆ R' := by rintro v ⟨i, -, rfl⟩; exact (Set.Finite.mem_toFinset _).mp (eR' i).2
  have hS_ncard : S.ncard = T.card := by
    rw [Set.ncard_image_of_injective _ (Subtype.val_injective.comp eR'.injective),
      Set.ncard_coe_finset]
  have hno_conflict : ∀ v ∈ R', G.inducedWeight (ω S) v ≠ G.inducedWeight (ω S) v₀ :=
    fun v hvR' ↦ by
      let i : Fin R'_fin.card := eR'.symm ⟨v, (Set.Finite.mem_toFinset _).mpr hvR'⟩
      have hv_eq : (eR' i).1 = v := by simp [i]
      have hi_mem : v ∈ S ↔ i ∈ T :=
        ⟨fun ⟨j, hjT, hjv⟩ ↦ (eR'.injective (Subtype.ext (hjv.trans hv_eq.symm))) ▸ hjT,
         fun hiT ↦ ⟨i, hiT, hv_eq⟩⟩
      have hshift : G.inducedWeight (ω S) v =
          G.inducedWeight (ω ∅) v + (if v ∈ S then 2 else 0) := by
        rw [hω_val_R S v hvR'.2, hω_val_R ∅ v hvR'.2]
        have hadj : G.Adj v₀ v := hvR'.1
        simp only [hadj, ↓reduceIte, val, hvR'.2, Set.mem_empty_iff_false]; split_ifs <;> omega
      rw [hshift, hω_v₀_eq S hS_sub, hS_ncard]
      by_cases hiT : i ∈ T <;> simpa [hv_eq, hiT, hi_mem] using hT i
  -- Step 6: verify `ω S` is a vertex-coloring `3`-edge-weighting of `G`.
  have hcol_even : ∀ {x y : V}, G.Adj x y → (x = v₀ ∨ x ∈ R) →
      G.inducedWeight (ω S) x ≠ G.inducedWeight (ω S) y := fun {x y} hxy hx ↦ by
    have hx_ev : Even (G.inducedWeight (ω S) x) :=
      hx.elim (fun h ↦ h ▸ hω_v₀_even S hS_sub) (hω_R_even S x)
    by_cases hy0 : y = v₀
    · subst hy0; rcases hx with rfl | hxR
      · exact absurd rfl hxy.ne
      · exact hno_conflict x ⟨hxy.symm, hxR⟩
    · rcases hmemRB hy0 with hyR | hyB
      · rcases hx with rfl | hxR
        · exact (hno_conflict y ⟨hxy, hyR⟩).symm
        · exact absurd hxy (hRindep hxR hyR hxy.ne)
      · exact fun heq ↦ (Nat.not_even_iff_odd.mpr (hω_B S y hyB ▸ hf_odd ⟨y, hyB⟩)) (heq ▸ hx_ev)
  refine hasVertexColoringWeighting_iff_inducedWeight.mpr ⟨ω S, hω_bd S, fun u v huv ↦ ?_⟩
  by_cases hu : u = v₀ ∨ u ∈ R
  · exact hcol_even huv hu
  · by_cases hv : v = v₀ ∨ v ∈ R
    · exact (hcol_even huv.symm hv).symm
    · have huB : u ∈ B := (hmemRB fun h ↦ hu (Or.inl h)).resolve_left fun h ↦ hu (Or.inr h)
      have hvB : v ∈ B := (hmemRB fun h ↦ hv (Or.inl h)).resolve_left fun h ↦ hv (Or.inr h)
      rw [hω_B S u huB, hω_B S v hvB]; exact hf_adj huv

/-- **Vertex-coloring `3`-edge-weighting with one remaining vertex (subtype-induced form).**
Direct subtype formulation matching a good `R`-`B`-partition `(R, B)` on `G.induce ({v₀}ᶜ : Set V)`.
-/
theorem exists_edgeWeighting_of_remaining_vertex_induce {V : Type*} [Finite V]
    {G : SimpleGraph V} {v₀ : V} {R B : Set ({v₀}ᶜ : Set V)}
    (hRB : IsGoodRBPartition (G.induce ({v₀}ᶜ : Set V)) R B)
    (hdegR : 2 ≤ (G.neighborSet v₀ ∩ (Subtype.val '' R)).ncard)
    (hpar : Even (G.neighborSet v₀ ∩ (Subtype.val '' R)).ncard ∨
      1 ≤ (G.neighborSet v₀ ∩ (Subtype.val '' B)).ncard) :
    G.HasVertexColoringWeighting 3 := by
  refine exists_edgeWeighting_of_remaining_vertex
    (R := Subtype.val '' R) (B := Subtype.val '' B)
    (Set.union_subset (Subtype.coe_image_subset _ R) (Subtype.coe_image_subset _ B))
    ?_ hdegR hpar
  rwa [Set.preimage_image_eq R Subtype.val_injective,
    Set.preimage_image_eq B Subtype.val_injective]

end BasicSituationTwo

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for `exists_edgeWeighting_of_isGoodRBPartition` on
`pathGraph 3` with `R = {1}` and `B = {0, 2}`. -/
theorem exists_edgeWeighting_of_isGoodRBPartition_pathGraph_three :
    ∃ ω : (pathGraph 3).EdgeLabeling ℕ,
      ω.IsKWeighting 3 ∧
      (∀ ⦃u v : Fin 3⦄, (pathGraph 3).Adj u v →
        (pathGraph 3).inducedWeight ω u ≠ (pathGraph 3).inducedWeight ω v) ∧
      ∀ v : Fin 3, Even ((pathGraph 3).inducedWeight ω v) ↔ v ∈ ({1} : Set (Fin 3)) :=
  exists_edgeWeighting_of_isGoodRBPartition isGoodRBPartition_pathGraph_three

/-- Concrete `[Nontrivial]` witness for `exists_edgeWeighting_of_remaining_vertex` on
`completeBipartiteGraph (Fin 2) (Fin 3)` (the minimal `5`-vertex order satisfying `2 ≤ |R|` and
nonempty even `|B|`), taking `v₀ = Sum.inr 2`, `R = {Sum.inl 0, Sum.inl 1}`, and
`B = {Sum.inr 0, Sum.inr 1}`. -/
theorem hasVertexColoringWeighting_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).HasVertexColoringWeighting 3 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  let v₀ : Fin 2 ⊕ Fin 3 := Sum.inr 2
  let R : Set (Fin 2 ⊕ Fin 3) := {Sum.inl 0, Sum.inl 1}
  let B : Set (Fin 2 ⊕ Fin 3) := {Sum.inr 0, Sum.inr 1}
  have hRW : R ⊆ ({v₀}ᶜ : Set (Fin 2 ⊕ Fin 3)) := by rintro x (rfl | rfl) <;> simp [v₀]
  have hBW : B ⊆ ({v₀}ᶜ : Set (Fin 2 ⊕ Fin 3)) := by rintro x (rfl | rfl) <;> simp [v₀]
  have hRB : IsGoodRBPartition (G.induce ({v₀}ᶜ : Set (Fin 2 ⊕ Fin 3)))
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B) := by
    rw [isGoodRBPartition_induce_iff hRW hBW]
    refine ⟨Set.disjoint_left.mpr (by rintro x (rfl | rfl) (h | h) <;> cases h), ?_,
      by rw [isIndepSet_iff]; rintro x (rfl | rfl) y (rfl | rfl) _ <;> simp [G],
      Connected.mk fun x y ↦ ?_,
      by rw [Set.ncard_pair (by decide : (Sum.inr 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inr 1)]; exact ⟨1, rfl⟩⟩
    · ext (a | b) <;> [fin_cases a; fin_cases b] <;> simp [R, B, v₀]
    · have hreach : ∀ z : ({v₀}ᶜ : Set (Fin 2 ⊕ Fin 3)),
          ((G.between R B).induce ({v₀}ᶜ : Set (Fin 2 ⊕ Fin 3))).Reachable
            ⟨Sum.inl 0, hRW (Or.inl rfl)⟩ z := by
        rintro ⟨a | b, hz⟩
        · fin_cases a
          · exact Reachable.refl _
          · exact (show ((G.between R B).induce _).Adj ⟨Sum.inl 0, hRW (Or.inl rfl)⟩
              ⟨Sum.inr 0, hBW (Or.inl rfl)⟩ by simp [G, R, B, between_adj]).reachable.trans
              (show ((G.between R B).induce _).Adj ⟨Sum.inr 0, hBW (Or.inl rfl)⟩
                ⟨Sum.inl 1, hz⟩ by simp [G, R, B, between_adj]).reachable
        · fin_cases b
          · exact (show ((G.between R B).induce _).Adj ⟨Sum.inl 0, hRW (Or.inl rfl)⟩
              ⟨Sum.inr 0, hz⟩ by simp [G, R, B, between_adj]).reachable
          · exact (show ((G.between R B).induce _).Adj ⟨Sum.inl 0, hRW (Or.inl rfl)⟩
              ⟨Sum.inr 1, hz⟩ by simp [G, R, B, between_adj]).reachable
          · exact absurd rfl hz
      exact (hreach x).symm.trans (hreach y)
  have hinter : G.neighborSet v₀ ∩ R = R := by
    ext x; simp only [Set.mem_inter_iff, mem_neighborSet, and_iff_right_iff_imp]
    rintro (rfl | rfl) <;> simp [G, v₀]
  have hcardR : (G.neighborSet v₀ ∩ R).ncard = 2 := by
    rw [hinter, Set.ncard_pair (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1)]
  exact exists_edgeWeighting_of_remaining_vertex (Set.union_subset hRW hBW) hRB
    (show 2 ≤ (G.neighborSet v₀ ∩ R).ncard by omega) (Or.inl (by rw [hcardR]; exact ⟨1, rfl⟩))

end Witnesses

end Papers.arxiv_2303_02611
