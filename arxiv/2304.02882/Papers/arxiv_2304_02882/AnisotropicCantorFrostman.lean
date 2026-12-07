module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882v1 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02882.AnisotropicBoxes

import Papers.arxiv_2304_02882.AnisotropicCantorTree
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Exact Anisotropic Frostman Lemma on `[0, 1)^d` via Cantor-Space Residual Capacity

This module develops Choquet/Davies upward continuity for tree capacities `treeContent`,
constructs exact unit-constant Frostman measures on compact and `G_δ` subsets of `AnisoCantor n`
by discrete push-down, weak-* compactness, and residual-capacity exhaustion, and pushes forward to
`[0, 1)^d`.

## Main declarations

- `Papers.arxiv_2304_02882.exists_aniso_frostman_unitCube`: for every compact set `K₀` and `0 ≤ s`,
  produces a finite Borel measure `ν` supported on `K₀ ∩ halfOpenUnitCube d` with
  `anisoContent n s (K₀ ∩ halfOpenUnitCube d) ≤ ν Set.univ` and
  `ν (Q.toSet n) ≤ ENNReal.ofReal (Q.length ^ s)` for every `Q` contained in `halfOpenUnitCube d`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_02882

/-! ### 1. Tree capacities, Choquet upward continuity, and compact extraction -/

section TreeContent

private noncomputable def treeContent {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞)
    (A : Set (AnisoCantor n)) : ℝ≥0∞ :=
  ⨅ (𝒰 : Set (CantorNode n)) (_ : A ⊆ ⋃ v ∈ 𝒰, v.toSet), ∑' v : 𝒰, c v.1

private lemma treeContent_mono {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞)
    {A B : Set (AnisoCantor n)} (hAB : A ⊆ B) : treeContent c A ≤ treeContent c B :=
  le_iInf₂ fun 𝒰 h𝒰 ↦ iInf₂_le 𝒰 (hAB.trans h𝒰)

private lemma treeContent_empty {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞) :
    treeContent c ∅ = 0 := by
  refine le_antisymm ?_ zero_le
  calc treeContent c ∅
      ≤ ∑' v : (∅ : Set (CantorNode n)), c v.1 :=
        iInf_le_of_le (∅ : Set (CantorNode n)) (iInf_le_of_le (empty_subset _) le_rfl)
    _ = 0 := by
        have : IsEmpty (∅ : Set (CantorNode n)) := Set.isEmpty_coe_sort.mpr rfl
        simp

private lemma treeContent_le_node {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞)
    {A : Set (AnisoCantor n)} {v : CantorNode n} (hAv : A ⊆ v.toSet) :
    treeContent c A ≤ c v := by
  refine (iInf₂_le ({v} : Set (CantorNode n)) ?_).trans ?_
  · simpa using hAv
  · rw [tsum_fintype]; simp

private lemma treeContent_le_root {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞)
    (A : Set (AnisoCantor n)) : treeContent c A ≤ c (CantorNode.root n) :=
  treeContent_le_node c (by rw [CantorNode.root_toSet]; exact subset_univ _)

private lemma tsum_le_tsum_of_surjective {α β : Type*} (f : α → β) (hf : Function.Surjective f)
    (g : β → ℝ≥0∞) : (∑' b : β, g b) ≤ ∑' a : α, g (f a) := by
  classical
  let inv : β → α := fun b ↦ Classical.choose (hf b)
  have hinv_eq : ∀ b, f (inv b) = b := fun b ↦ Classical.choose_spec (hf b)
  have hinv_inj : Function.Injective inv := fun b₁ b₂ h ↦ by
    rw [← hinv_eq b₁, ← hinv_eq b₂, h]
  calc (∑' b : β, g b) = ∑' b : β, g (f (inv b)) := by simp_rw [hinv_eq]
    _ ≤ ∑' a : α, g (f a) := tsum_comp_le_tsum_of_injective hinv_inj (fun a ↦ g (f a))

private lemma treeContent_iUnion_le {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞)
    (A : ℕ → Set (AnisoCantor n)) :
    treeContent c (⋃ k : ℕ, A k) ≤ ∑' k : ℕ, treeContent c (A k) := by
  classical
  by_cases htop : (∑' k : ℕ, treeContent c (A k)) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : ∀ k : ℕ, treeContent c (A k) < treeContent c (A k) +
      (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := fun k ↦ by
    have hfin : treeContent c (A k) ≠ ⊤ :=
      ne_top_of_le_ne_top htop (le_tsum (fun m ↦ treeContent c (A m)) k)
    have hpos : (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) ≠ 0 :=
      mul_ne_zero (ENNReal.coe_pos.mpr hε).ne'
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
    exact ENNReal.lt_add_right hfin hpos
  have hex : ∀ k : ℕ, ∃ 𝒰 : Set (CantorNode n), (A k ⊆ ⋃ v ∈ 𝒰, v.toSet) ∧
      ∑' v : 𝒰, c v.1 < treeContent c (A k) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
    intro k
    obtain ⟨𝒰, h𝒰⟩ := iInf_lt_iff.mp (hlt k)
    obtain ⟨hcov, hsum⟩ := iInf_lt_iff.mp h𝒰
    exact ⟨𝒰, hcov, hsum⟩
  choose 𝒰 h𝒰cov h𝒰sum using hex
  let 𝒰all : Set (CantorNode n) := ⋃ k : ℕ, 𝒰 k
  have hcov : (⋃ k : ℕ, A k) ⊆ ⋃ v ∈ 𝒰all, v.toSet := fun x hx ↦ by
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    obtain ⟨v, hv𝒰, hxv⟩ := mem_iUnion₂.mp (h𝒰cov k hxk)
    exact mem_iUnion₂.mpr ⟨v, mem_iUnion.mpr ⟨k, hv𝒰⟩, hxv⟩
  let f : (Σ k : ℕ, 𝒰 k) → 𝒰all := fun ⟨k, ⟨v, hv⟩⟩ ↦ ⟨v, mem_iUnion.mpr ⟨k, hv⟩⟩
  have hf : Function.Surjective f := fun ⟨v, hv⟩ ↦ by
    obtain ⟨k, hvk⟩ := mem_iUnion.mp hv
    exact ⟨⟨k, ⟨v, hvk⟩⟩, rfl⟩
  calc treeContent c (⋃ k : ℕ, A k)
      ≤ ∑' v : 𝒰all, c v.1 := iInf₂_le 𝒰all hcov
    _ ≤ ∑' p : (Σ k : ℕ, 𝒰 k), c (f p).1 := tsum_le_tsum_of_surjective f hf (fun v ↦ c v.1)
    _ = ∑' k : ℕ, ∑' v : 𝒰 k, c v.1 := tsum_sigma' _
    _ ≤ ∑' k : ℕ, (treeContent c (A k) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) :=
        tsum_le_tsum fun k ↦ (h𝒰sum k).le
    _ = (∑' k : ℕ, treeContent c (A k)) +
          ∑' k : ℕ, (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := tsum_add
    _ ≤ (∑' k : ℕ, treeContent c (A k)) + (ε : ℝ≥0∞) := by
        refine add_le_add le_rfl ?_
        have hgeom : (∑' k : ℕ, (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) = (ε : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_left]
          have hsum : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) = 1 := by
            simp_rw [pow_succ']
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
              show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from
                ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          rw [hsum, mul_one]
        exact hgeom.le

private lemma treeContent_biUnion_countable_le {d : ℕ} {n : Fin d → ℕ} {ι : Type*}
    (c : CantorNode n → ℝ≥0∞) (S : Set ι) [Countable S] (A : ι → Set (AnisoCantor n)) :
    treeContent c (⋃ i ∈ S, A i) ≤ ∑' i : S, treeContent c (A i.1) := by
  classical
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat S
  let E : ℕ → Set (AnisoCantor n) := fun k ↦
    if h : ∃ i : S, emb i = k then A (Classical.choose h).1 else ∅
  have hsub : (⋃ i ∈ S, A i) ⊆ ⋃ k : ℕ, E k := fun x hx ↦ by
    obtain ⟨i, hiS, hxi⟩ := mem_iUnion₂.mp hx
    let p : S := ⟨i, hiS⟩
    refine mem_iUnion.mpr ⟨emb p, ?_⟩
    have hex : ∃ q : S, emb q = emb p := ⟨p, rfl⟩
    dsimp only [E]; rw [dite_eq_left hex, hemb (Classical.choose_spec hex)]; exact hxi
  have htsum : (∑' k : ℕ, treeContent c (E k)) = ∑' i : S, treeContent c (A i.1) := by
    have hsupp : Function.support (fun k ↦ treeContent c (E k)) ⊆ range emb := fun k hk ↦ by
      rw [Function.mem_support] at hk
      by_contra hnot
      have hEk : E k = ∅ := by dsimp only [E]; exact dite_eq_right fun h ↦ hnot h
      exact hk (by rw [hEk, treeContent_empty])
    rw [← Function.Injective.tsum_eq hemb hsupp]
    refine tsum_congr fun i ↦ ?_
    have hex : ∃ q : S, emb q = emb i := ⟨i, rfl⟩
    dsimp only [E]; rw [dite_eq_left hex, hemb (Classical.choose_spec hex)]
  exact (treeContent_mono c hsub).trans ((treeContent_iUnion_le c E).trans_eq htsum)

private lemma treeContent_biUnion_finset_le {d : ℕ} {n : Fin d → ℕ} {ι : Type*}
    (c : CantorNode n → ℝ≥0∞) (s : Finset ι) (A : ι → Set (AnisoCantor n)) :
    treeContent c (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, treeContent c (A i) := by
  have h := treeContent_biUnion_countable_le c (s : Set ι) A
  simpa [tsum_fintype, ← Finset.sum_attach s (fun i ↦ treeContent c (A i))] using h

private lemma c_le_of_toSet_subset {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    {c : CantorNode n → ℝ≥0∞} (hc_anti : ∀ v a, c (v.child a) ≤ c v)
    {u v : CantorNode n} (hsub : u.toSet ⊆ v.toSet) : c u ≤ c v := by
  have hle : v.level ≤ u.level := CantorNode.level_le_of_toSet_subset hd hn hsub
  obtain ⟨y, hyu⟩ := u.nonempty_toSet
  have hyv : y ∈ v.toSet := hsub hyu
  have heq_anc : v = u.ancestor hle :=
    CantorNode.eq_of_level_eq_of_mem rfl hyv (u.toSet_subset_ancestor hle hyu)
  rw [heq_anc]
  clear hsub hyv heq_anc
  have hmain : ∀ (k : ℕ) (u : CantorNode n) (hle : v.level ≤ u.level),
      u.level - v.level = k → c u ≤ c (u.ancestor hle) := by
    intro k
    induction k with
    | zero =>
      intro u hle hdiff
      have hl : v.level = u.level := by omega
      obtain ⟨z, hz⟩ := u.nonempty_toSet
      have heq : u.ancestor hle = u := CantorNode.eq_of_level_eq_of_mem
        (by rw [u.ancestor_level, hl]) (u.toSet_subset_ancestor hle hz) hz
      rw [heq]
    | succ k ih =>
      intro u hle hdiff
      rcases u with ⟨m, p⟩
      dsimp only at hle hdiff
      cases m with
      | zero => omega
      | succ m =>
        let u' : CantorNode n := ⟨m, fun j ↦ p j.castSucc⟩
        have hu_eq : (⟨m + 1, p⟩ : CantorNode n) = u'.child (p (Fin.last m)) :=
          CantorNode.eq_child_of_succ m p
        have hle' : v.level ≤ u'.level := by dsimp only [u']; omega
        have hanc_eq : (⟨m + 1, p⟩ : CantorNode n).ancestor hle = u'.ancestor hle' :=
          CantorNode.ext rfl (heq_of_eq (funext fun _ ↦ rfl))
        rw [hanc_eq]
        exact (hu_eq ▸ hc_anti u' (p (Fin.last m))).trans
          (ih u' hle' (by dsimp only [u']; omega))
  exact hmain (u.level - v.level) u hle rfl

private lemma treeContent_inter_node_eq_min {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {c : CantorNode n → ℝ≥0∞}
    (hc_anti : ∀ v a, c (v.child a) ≤ c v)
    (B : Set (AnisoCantor n)) (u : CantorNode n) :
    treeContent c (B ∩ u.toSet) =
      min (c u) (∑ a : AnisoDigit n, treeContent c (B ∩ (u.child a).toSet)) := by
  classical
  apply le_antisymm
  · refine le_min (treeContent_le_node c inter_subset_right) ?_
    have hunion : B ∩ u.toSet = ⋃ a ∈ (Finset.univ : Finset (AnisoDigit n)),
        (B ∩ (u.child a).toSet) := by
      ext y; simp [← u.biUnion_child_toSet]
    rw [hunion]
    exact treeContent_biUnion_finset_le c Finset.univ _
  · refine le_iInf₂ fun 𝒰 h𝒰 ↦ ?_
    by_cases hanc : ∃ v ∈ 𝒰, u.toSet ⊆ v.toSet
    · obtain ⟨v, hv𝒰, huv⟩ := hanc
      calc min (c u) (∑ a : AnisoDigit n, treeContent c (B ∩ (u.child a).toSet))
          ≤ c u := min_le_left _ _
        _ ≤ c v := c_le_of_toSet_subset hd hn hc_anti huv
        _ ≤ ∑' w : 𝒰, c w.1 := le_tsum (fun w : 𝒰 ↦ c w.1) ⟨v, hv𝒰⟩
    · push Not at hanc
      let 𝒰_a : AnisoDigit n → Set (CantorNode n) := fun a ↦
        {v ∈ 𝒰 | v.toSet ⊆ (u.child a).toSet}
      have hcov_a : ∀ a : AnisoDigit n,
          B ∩ (u.child a).toSet ⊆ ⋃ v ∈ 𝒰_a a, v.toSet := fun a x ⟨hxB, hxa⟩ ↦ by
        obtain ⟨v, hv𝒰, hxv⟩ := mem_iUnion₂.mp (h𝒰 ⟨hxB, u.child_toSet_subset a hxa⟩)
        refine mem_iUnion₂.mpr ⟨v, ⟨hv𝒰, ?_⟩, hxv⟩
        rcases CantorNode.dichotomy u v with hdisj | huv | hvu
        · exact absurd hxv (Set.disjoint_left.mp hdisj (u.child_toSet_subset a hxa))
        · exact absurd huv (hanc v hv𝒰)
        · have hle : u.level ≤ v.level := CantorNode.level_le_of_toSet_subset hd hn hvu
          have hlt : u.level < v.level := by
            rcases eq_or_lt_of_le hle with heq_l | hlt
            · obtain ⟨y, hyv⟩ := v.nonempty_toSet
              have heq_uv := CantorNode.eq_of_level_eq_of_mem heq_l (hvu hyv) hyv
              exact absurd (by rw [heq_uv]) (hanc v hv𝒰)
            · exact hlt
          have hsub_child := CantorNode.subset_child_of_subset_of_lt hvu hlt
          by_cases ha_eq : v.pref ⟨u.level, hlt⟩ = a
          · rwa [ha_eq] at hsub_child
          · exact absurd (hsub_child hxv)
              (Set.disjoint_left.mp (u.child_toSet_disjoint (Ne.symm ha_eq)) hxa)
      have hdisj_𝒰 : Pairwise (fun a₁ a₂ ↦ Disjoint (𝒰_a a₁) (𝒰_a a₂)) := fun a₁ a₂ hne ↦ by
        dsimp only; rw [Set.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨y, hyv⟩ := v.nonempty_toSet
        exact Set.disjoint_left.mp (u.child_toSet_disjoint hne) (hv₁.2 hyv) (hv₂.2 hyv)
      let g : (Σ a : AnisoDigit n, 𝒰_a a) → 𝒰 := fun ⟨_, ⟨v, hv⟩⟩ ↦ ⟨v, hv.1⟩
      have hg_inj : Function.Injective g := fun ⟨a₁, ⟨v₁, hv₁⟩⟩ ⟨a₂, ⟨v₂, hv₂⟩⟩ heq ↦ by
        have hv_eq : v₁ = v₂ := congrArg Subtype.val heq
        subst hv_eq
        have ha_eq : a₁ = a₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj_𝒰 hne) hv₁ hv₂
        subst ha_eq; rfl
      calc min (c u) (∑ a : AnisoDigit n, treeContent c (B ∩ (u.child a).toSet))
          ≤ ∑ a : AnisoDigit n, treeContent c (B ∩ (u.child a).toSet) := min_le_right _ _
        _ ≤ ∑ a : AnisoDigit n, ∑' v : 𝒰_a a, c v.1 :=
            Finset.sum_le_sum fun a _ ↦ iInf₂_le (𝒰_a a) (hcov_a a)
        _ = ∑' p : (Σ a : AnisoDigit n, 𝒰_a a), c (g p).1 := by
            rw [tsum_sigma']; simp [tsum_fintype, g]
        _ ≤ ∑' w : 𝒰, c w.1 := tsum_comp_le_tsum_of_injective hg_inj (fun w : 𝒰 ↦ c w.1)

private lemma ennreal_iSup_add (A B : ℕ → ℝ≥0∞) (hA : Monotone A) (hB : Monotone B) :
    (⨆ k : ℕ, A k + B k) = (⨆ k : ℕ, A k) + (⨆ k : ℕ, B k) := by
  refine le_antisymm (iSup_le fun k ↦ add_le_add (le_iSup _ k) (le_iSup _ k)) ?_
  exact le_of_tendsto ((tendsto_atTop_iSup hA).add (tendsto_atTop_iSup hB))
    (Eventually.of_forall fun k ↦ le_iSup (fun m ↦ A m + B m) k)

private lemma ennreal_iSup_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ≥0∞)
    (hg : ∀ i, Monotone (g i)) :
    (⨆ k : ℕ, ∑ i ∈ s, g i k) = ∑ i ∈ s, ⨆ k : ℕ, g i k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ennreal_iSup_add (fun k ↦ g a k) (fun k ↦ ∑ i ∈ s, g i k) (hg a)
      (fun _ _ h ↦ Finset.sum_le_sum fun i _ ↦ hg i h), ih]

private lemma treeContent_union_le {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞)
    (A B : Set (AnisoCantor n)) :
    treeContent c (A ∪ B) ≤ treeContent c A + treeContent c B := by
  let E : ℕ → Set (AnisoCantor n) := fun k ↦ if k = 0 then A else if k = 1 then B else ∅
  have hsub : A ∪ B ⊆ ⋃ k : ℕ, E k := by
    intro y hy
    rcases hy with hy | hy
    · exact mem_iUnion.mpr ⟨0, by simpa [E] using hy⟩
    · exact mem_iUnion.mpr ⟨1, by simpa [E] using hy⟩
  have hsum : (∑' k : ℕ, treeContent c (E k)) = treeContent c A + treeContent c B := by
    have hfin : ∀ k, k ∉ ({0, 1} : Finset ℕ) → treeContent c (E k) = 0 := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [E, hk.1, hk.2, treeContent_empty]
    rw [tsum_eq_sum hfin, Finset.sum_pair (by decide)]
    simp [E]
  exact (treeContent_mono c hsub).trans ((treeContent_iUnion_le c E).trans_eq hsum)

private lemma treeContent_cut_finset_le {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {c : CantorNode n → ℝ≥0∞} (hc_anti : ∀ v a, c (v.child a) ≤ c v)
    {B : ℕ → Set (AnisoCantor n)} (hB : Monotone B) {r : ℝ≥0∞} (hr_lt1 : r < 1)
    (S : Finset (CantorNode n))
    (hS : (S : Set (CantorNode n)) ⊆ {v | r * c v ≤ (⨆ k, treeContent c (B k ∩ v.toSet)) ∧
      ∀ (l : ℕ) (hl : l < v.level), (⨆ k, treeContent c (B k ∩ (v.ancestor hl.le).toSet)) <
        r * c (v.ancestor hl.le)}) :
    r * ∑ v ∈ S, c v ≤ ⨆ k : ℕ, treeContent c (B k) := by
  classical
  let f_k : ℕ → CantorNode n → ℝ≥0∞ := fun k v ↦ treeContent c (B k ∩ v.toSet)
  let f : CantorNode n → ℝ≥0∞ := fun v ↦ ⨆ k : ℕ, f_k k v
  let 𝒰_star : Set (CantorNode n) := {v | r * c v ≤ f v ∧ ∀ (l : ℕ) (hl : l < v.level),
    f (v.ancestor hl.le) < r * c (v.ancestor hl.le)}
  have hf_k_mono : ∀ v, Monotone (fun k ↦ f_k k v) := fun v _ _ h ↦
    treeContent_mono c (inter_subset_inter_left _ (hB h))
  let M : ℕ := S.sup CantorNode.level
  have hrec : ∀ (t : ℕ) (u : CantorNode n), u.level ≤ M → M - u.level ≤ t →
      r * ∑ v ∈ S.filter (fun v ↦ v.toSet ⊆ u.toSet), c v ≤ f u := by
    intro t
    induction t with
    | zero =>
      intro u huM htu
      by_cases hu_star : u ∈ 𝒰_star
      · have hsub_filt : S.filter (fun v ↦ v.toSet ⊆ u.toSet) ⊆ {u} := by
          intro v hv
          rw [Finset.mem_filter] at hv; rw [Finset.mem_singleton]
          by_contra hne
          have hle := CantorNode.level_le_of_toSet_subset hd hn hv.2
          have hlt : u.level < v.level := by
            rcases eq_or_lt_of_le hle with hl | hl
            · obtain ⟨y, hyv⟩ := v.nonempty_toSet
              exact absurd (CantorNode.eq_of_level_eq_of_mem hl (hv.2 hyv) hyv).symm hne
            · exact hl
          have hvM : v.level ≤ M := Finset.le_sup (f := CantorNode.level) hv.1
          omega
        calc r * ∑ v ∈ S.filter (fun v ↦ v.toSet ⊆ u.toSet), c v
            ≤ r * ∑ v ∈ ({u} : Finset (CantorNode n)), c v :=
              mul_le_mul_right (Finset.sum_le_sum_of_subset hsub_filt) _
          _ = r * c u := by simp
          _ ≤ f u := hu_star.1
      · have hfilt_empty : S.filter (fun v ↦ v.toSet ⊆ u.toSet) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v hv hsub
          have hvM : v.level ≤ M := Finset.le_sup (f := CantorNode.level) hv
          have hle := CantorNode.level_le_of_toSet_subset hd hn hsub
          have hl : v.level = u.level := by omega
          obtain ⟨y, hyv⟩ := v.nonempty_toSet
          have heq := CantorNode.eq_of_level_eq_of_mem hl hyv (hsub hyv)
          exact hu_star (heq ▸ hS hv)
        simp [hfilt_empty]
    | succ t ih =>
      intro u huM htu
      by_cases hu_star : u ∈ 𝒰_star
      · have hsub_filt : S.filter (fun v ↦ v.toSet ⊆ u.toSet) ⊆ {u} := by
          intro v hv
          rw [Finset.mem_filter] at hv; rw [Finset.mem_singleton]
          by_contra hne
          have hle := CantorNode.level_le_of_toSet_subset hd hn hv.2
          have hlt : u.level < v.level := by
            rcases eq_or_lt_of_le hle with hl | hl
            · obtain ⟨y, hyv⟩ := v.nonempty_toSet
              exact absurd (CantorNode.eq_of_level_eq_of_mem hl (hv.2 hyv) hyv).symm hne
            · exact hl
          have heq_anc : u = v.ancestor hlt.le := by
            obtain ⟨y, hyv⟩ := v.nonempty_toSet
            exact CantorNode.eq_of_level_eq_of_mem rfl (hv.2 hyv)
              (v.toSet_subset_ancestor hlt.le hyv)
          have hlt_anc := (hS hv.1).2 u.level hlt
          rw [← heq_anc] at hlt_anc
          exact (not_le_of_gt hlt_anc) hu_star.1
        calc r * ∑ v ∈ S.filter (fun v ↦ v.toSet ⊆ u.toSet), c v
            ≤ r * ∑ v ∈ ({u} : Finset (CantorNode n)), c v :=
              mul_le_mul_right (Finset.sum_le_sum_of_subset hsub_filt) _
          _ = r * c u := by simp
          _ ≤ f u := hu_star.1
      · by_cases hne_filt : (S.filter (fun v ↦ v.toSet ⊆ u.toSet)).Nonempty
        · obtain ⟨v₀, hv₀⟩ := hne_filt
          rw [Finset.mem_filter] at hv₀
          have hv₀_ne : v₀ ≠ u := fun heq ↦ hu_star (heq ▸ hS hv₀.1)
          have hle₀ := CantorNode.level_le_of_toSet_subset hd hn hv₀.2
          have hlt₀ : u.level < v₀.level := by
            rcases eq_or_lt_of_le hle₀ with hl | hl
            · obtain ⟨y, hyv⟩ := v₀.nonempty_toSet
              exact absurd (CantorNode.eq_of_level_eq_of_mem hl (hv₀.2 hyv) hyv).symm hv₀_ne
            · exact hl
          have hv₀M : v₀.level ≤ M := Finset.le_sup (f := CantorNode.level) hv₀.1
          have heq_anc₀ : u = v₀.ancestor hlt₀.le := by
            obtain ⟨y, hyv⟩ := v₀.nonempty_toSet
            exact CantorNode.eq_of_level_eq_of_mem rfl (hv₀.2 hyv)
              (v₀.toSet_subset_ancestor hlt₀.le hyv)
          have hfu_lt : f u < r * c u := by
            have := (hS hv₀.1).2 u.level hlt₀
            rwa [← heq_anc₀] at this
          have hrc_le : r * c u ≤ c u :=
            (mul_le_mul_of_nonneg_right hr_lt1.le zero_le).trans_eq (one_mul _)
          have hfu_lt_c : f u < c u := hfu_lt.trans_le hrc_le
          have hfk_eq : ∀ k : ℕ, f_k k u = ∑ a : AnisoDigit n, f_k k (u.child a) := fun k ↦ by
            have hmin := treeContent_inter_node_eq_min hd hn hc_anti (B k) u
            change f_k k u = min (c u) (∑ a : AnisoDigit n, f_k k (u.child a)) at hmin
            have hfk_lt : f_k k u < c u := (le_iSup (fun m ↦ f_k m u) k).trans_lt hfu_lt_c
            by_cases hsum_le : ∑ a : AnisoDigit n, f_k k (u.child a) ≤ c u
            · rwa [min_eq_right hsum_le] at hmin
            · push Not at hsum_le
              rw [min_eq_left hsum_le.le] at hmin
              exact absurd (hmin ▸ hfk_lt) (lt_irrefl _)
          have hfu_eq : f u = ∑ a : AnisoDigit n, f (u.child a) := by
            dsimp only [f]; simp_rw [hfk_eq]
            exact ennreal_iSup_sum Finset.univ (fun a k ↦ f_k k (u.child a))
              (fun a ↦ hf_k_mono (u.child a))
          let S_a : AnisoDigit n → Finset (CantorNode n) := fun a ↦
            S.filter (fun v ↦ v.toSet ⊆ (u.child a).toSet)
          have hpart : S.filter (fun v ↦ v.toSet ⊆ u.toSet) = Finset.univ.biUnion S_a := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, S_a]
            constructor
            · intro ⟨hvS, hvsub⟩
              have hv_ne : v ≠ u := fun heq ↦ hu_star (heq ▸ hS hvS)
              have hv_le := CantorNode.level_le_of_toSet_subset hd hn hvsub
              have hv_lt : u.level < v.level := by
                rcases eq_or_lt_of_le hv_le with hl | hl
                · obtain ⟨y, hyv⟩ := v.nonempty_toSet
                  exact absurd (CantorNode.eq_of_level_eq_of_mem hl (hvsub hyv) hyv).symm hv_ne
                · exact hl
              exact ⟨v.pref ⟨u.level, hv_lt⟩, hvS,
                CantorNode.subset_child_of_subset_of_lt hvsub hv_lt⟩
            · intro ⟨a, hvS, hva⟩
              exact ⟨hvS, hva.trans (u.child_toSet_subset a)⟩
          have hdisj_Sa :
              ((Finset.univ : Finset (AnisoDigit n)) :
                Set (AnisoDigit n)).PairwiseDisjoint S_a := by
            intro a₁ _ a₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro v hv₁ hv₂
            rw [Finset.mem_filter] at hv₁ hv₂
            obtain ⟨y, hyv⟩ := v.nonempty_toSet
            exact Set.disjoint_left.mp (u.child_toSet_disjoint hne) (hv₁.2 hyv) (hv₂.2 hyv)
          rw [hpart, Finset.sum_biUnion hdisj_Sa, Finset.mul_sum, hfu_eq]
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hchild_lev : (u.child a).level = u.level + 1 := u.child_level a
          exact ih (u.child a) (by omega) (by omega)
        · rw [Finset.not_nonempty_iff_eq_empty] at hne_filt
          simp [hne_filt]
  have hroot := hrec M (CantorNode.root n) (Nat.zero_le M) (Nat.sub_le M 0)
  have hfilt_root : S.filter (fun v ↦ v.toSet ⊆ (CantorNode.root n).toSet) = S := by
    rw [CantorNode.root_toSet]; ext v; simp
  have hf_root : f (CantorNode.root n) = ⨆ k : ℕ, treeContent c (B k) := by
    dsimp only [f, f_k]; simp [CantorNode.root_toSet]
  rwa [hfilt_root, hf_root] at hroot

private lemma treeContent_iUnion_of_monotone {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {c : CantorNode n → ℝ≥0∞}
    (hc_fin : ∀ v, c v ≠ ⊤) (hc_anti : ∀ v a, c (v.child a) ≤ c v)
    {B : ℕ → Set (AnisoCantor n)} (hB : Monotone B) :
    treeContent c (⋃ k : ℕ, B k) = ⨆ k : ℕ, treeContent c (B k) := by
  classical
  refine le_antisymm ?_ (iSup_le fun k ↦ treeContent_mono c (subset_iUnion B k))
  let L : ℝ≥0∞ := ⨆ k : ℕ, treeContent c (B k)
  by_cases hL : L = ⊤
  · change treeContent c (⋃ k, B k) ≤ L; rw [hL]; exact le_top
  have hratio : ∀ r : ℝ≥0∞, 0 < r → r < 1 → r * treeContent c (⋃ k : ℕ, B k) ≤ L := by
    intro r hr_pos hr_lt1
    let f_k : ℕ → CantorNode n → ℝ≥0∞ := fun k v ↦ treeContent c (B k ∩ v.toSet)
    let f : CantorNode n → ℝ≥0∞ := fun v ↦ ⨆ k : ℕ, f_k k v
    let 𝒰_star : Set (CantorNode n) :=
      {v | r * c v ≤ f v ∧ ∀ (l : ℕ) (hl : l < v.level),
        f (v.ancestor hl.le) < r * c (v.ancestor hl.le)}
    have hcut_tsum : r * ∑' v : 𝒰_star, c v.1 ≤ L := by
      rw [tsum_eq_iSup_sum, ENNReal.mul_iSup]
      refine iSup_le fun S ↦ ?_
      have hinj : Function.Injective (Subtype.val : 𝒰_star → CantorNode n) := Subtype.val_injective
      have hsubS : ((S.image Subtype.val : Finset (CantorNode n)) :
          Set (CantorNode n)) ⊆ 𝒰_star := by
        intro v hv
        rw [Finset.mem_coe, Finset.mem_image] at hv
        obtain ⟨a, _, rfl⟩ := hv
        exact a.2
      calc r * ∑ v ∈ S, c v.1
          = r * ∑ v ∈ S.image Subtype.val, c v := by rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        _ ≤ L := treeContent_cut_finset_le hd hn hc_anti hB hr_lt1 (S.image Subtype.val) hsubS
    have hrem_zero : ∀ k : ℕ, treeContent c (B k \ ⋃ v ∈ 𝒰_star, v.toSet) = 0 := fun k ↦ by
      let R_k := B k \ ⋃ v ∈ 𝒰_star, v.toSet
      have hcov_le : ∀ 𝒰 : Set (CantorNode n), R_k ⊆ ⋃ u ∈ 𝒰, u.toSet →
          r⁻¹ * treeContent c R_k ≤ ∑' u : 𝒰, c u.1 := fun 𝒰 h𝒰 ↦ by
        let 𝒰' : Set (CantorNode n) := {u ∈ 𝒰 | (u.toSet ∩ R_k).Nonempty}
        have hcov' : R_k ⊆ ⋃ u ∈ 𝒰', (R_k ∩ u.toSet) := fun y hy ↦ by
          obtain ⟨u, hu𝒰, hyu⟩ := mem_iUnion₂.mp (h𝒰 hy)
          exact mem_iUnion₂.mpr ⟨u, ⟨hu𝒰, y, hyu, hy⟩, hy, hyu⟩
        have hnode_lt : ∀ u ∈ 𝒰', treeContent c (R_k ∩ u.toSet) ≤ r * c u := fun u hu' ↦ by
          obtain ⟨y, hyu, _, hy_not⟩ := hu'.2
          have hnot_cut : ¬ (r * c u ≤ f u) := by
            intro hle
            let P : ℕ → Prop := fun l ↦
              ∃ hl : l ≤ u.level, r * c (u.ancestor hl) ≤ f (u.ancestor hl)
            have hP_nonempty : ∃ l, P l :=
              ⟨u.level, le_rfl, by simpa [CantorNode.ancestor_self] using hle⟩
            let l₀ := Nat.find (p := P) hP_nonempty
            have hl₀_spec := Nat.find_spec (p := P) hP_nonempty
            let w := u.ancestor hl₀_spec.1
            have hw_star : w ∈ 𝒰_star := by
              refine ⟨hl₀_spec.2, fun m hm ↦ ?_⟩
              by_contra hcon; push Not at hcon
              have hml : m < l₀ := by
                have hwl : w.level = l₀ := u.ancestor_level hl₀_spec.1
                omega
              have hm_le : m ≤ u.level := hml.le.trans hl₀_spec.1
              have heq_w : w.ancestor (k := m) hm.le = u.ancestor hm_le :=
                u.ancestor_ancestor hml.le hl₀_spec.1
              rw [heq_w] at hcon
              exact Nat.find_min (p := P) hP_nonempty hml ⟨hm_le, hcon⟩
            have hyw : y ∈ w.toSet := u.toSet_subset_ancestor hl₀_spec.1 hyu
            exact hy_not (mem_iUnion₂.mpr ⟨w, hw_star, hyw⟩)
          have hlt : f u < r * c u := lt_of_not_ge hnot_cut
          calc treeContent c (R_k ∩ u.toSet)
              ≤ f_k k u := treeContent_mono c (inter_subset_inter_left _ Set.sdiff_subset)
            _ ≤ f u := le_iSup (fun m ↦ f_k m u) k
            _ ≤ r * c u := hlt.le
        have hstep1 : treeContent c R_k ≤ r * ∑' u : 𝒰, c u.1 := by
          calc treeContent c R_k
              ≤ treeContent c (⋃ u ∈ 𝒰', (R_k ∩ u.toSet)) := treeContent_mono c hcov'
            _ ≤ ∑' u : 𝒰', treeContent c (R_k ∩ u.1.toSet) :=
                treeContent_biUnion_countable_le c 𝒰' (fun u ↦ R_k ∩ u.toSet)
            _ ≤ ∑' u : 𝒰', r * c u.1 := tsum_le_tsum fun u ↦ hnode_lt u.1 u.2
            _ = r * ∑' u : 𝒰', c u.1 := ENNReal.tsum_mul_left
            _ ≤ r * ∑' u : 𝒰, c u.1 := mul_le_mul_right
                (tsum_comp_le_tsum_of_injective (f := fun u : 𝒰' ↦ (⟨u.1, u.2.1⟩ : 𝒰))
                  (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : 𝒰 → CantorNode n) h))
                  (fun u : 𝒰 ↦ c u.1)) _
        calc r⁻¹ * treeContent c R_k
            ≤ r⁻¹ * (r * ∑' u : 𝒰, c u.1) := mul_le_mul_right hstep1 _
          _ = (r⁻¹ * r) * ∑' u : 𝒰, c u.1 := (mul_assoc _ _ _).symm
          _ = ∑' u : 𝒰, c u.1 := by
              rw [ENNReal.inv_mul_cancel hr_pos.ne' hr_lt1.ne_top, one_mul]
      have hself : treeContent c R_k ≤ r * treeContent c R_k := by
        have hinv : r⁻¹ * treeContent c R_k ≤ treeContent c R_k :=
          le_iInf₂ fun 𝒰 h𝒰 ↦ hcov_le 𝒰 h𝒰
        calc treeContent c R_k
            = r * (r⁻¹ * treeContent c R_k) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hr_pos.ne' hr_lt1.ne_top, one_mul]
          _ ≤ r * treeContent c R_k := mul_le_mul_right hinv _
      have hfin : treeContent c R_k ≠ ⊤ :=
        ne_top_of_le_ne_top (hc_fin (CantorNode.root n)) (treeContent_le_root c R_k)
      by_contra hpos
      have hlt_self : r * treeContent c R_k < 1 * treeContent c R_k := by
        simpa [mul_comm] using ENNReal.mul_lt_mul_right hpos hfin hr_lt1
      rw [one_mul] at hlt_self
      exact (not_le_of_gt hlt_self) hself
    have hunion_sub : (⋃ k : ℕ, B k) ⊆
        (⋃ v ∈ 𝒰_star, v.toSet) ∪ ⋃ k : ℕ, (B k \ ⋃ v ∈ 𝒰_star, v.toSet) := by
      intro y hy
      by_cases hcut : y ∈ ⋃ v ∈ 𝒰_star, v.toSet
      · exact Or.inl hcut
      · obtain ⟨k, hyk⟩ := mem_iUnion.mp hy
        exact Or.inr (mem_iUnion.mpr ⟨k, hyk, hcut⟩)
    have hcov_star : treeContent c (⋃ v ∈ 𝒰_star, v.toSet) ≤ ∑' v : 𝒰_star, c v.1 := by
      dsimp only [treeContent]
      exact iInf₂_le 𝒰_star (Subset.rfl : (⋃ v ∈ 𝒰_star, v.toSet) ⊆ ⋃ v ∈ 𝒰_star, v.toSet)
    have hrem_tsum : (∑' k : ℕ, treeContent c (B k \ ⋃ v ∈ 𝒰_star, v.toSet)) = 0 := by
      rw [tsum_congr hrem_zero, tsum_zero]
    calc r * treeContent c (⋃ k : ℕ, B k)
        ≤ r * (treeContent c (⋃ v ∈ 𝒰_star, v.toSet) +
            treeContent c (⋃ k : ℕ, (B k \ ⋃ v ∈ 𝒰_star, v.toSet))) :=
          mul_le_mul_right ((treeContent_mono c hunion_sub).trans (treeContent_union_le c _ _)) _
      _ ≤ r * ((∑' v : 𝒰_star, c v.1) +
            ∑' k : ℕ, treeContent c (B k \ ⋃ v ∈ 𝒰_star, v.toSet)) :=
          mul_le_mul_right (add_le_add hcov_star (treeContent_iUnion_le c _)) _
      _ = r * ∑' v : 𝒰_star, c v.1 := by rw [hrem_tsum, add_zero]
      _ ≤ L := hcut_tsum
  let r_seq : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((m + 1 : ℝ) / (m + 2 : ℝ))
  have hr_tendsto : Tendsto r_seq atTop (𝓝 (1 : ℝ≥0∞)) := by
    have hreal : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      have heq : (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) =
          fun m : ℕ ↦ 1 - ((m : ℝ) + 2)⁻¹ := by
        ext m; have : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [r_seq, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  have hmul_tendsto : Tendsto (fun m : ℕ ↦ r_seq m * treeContent c (⋃ k : ℕ, B k)) atTop
      (𝓝 ((1 : ℝ≥0∞) * treeContent c (⋃ k : ℕ, B k))) :=
    ENNReal.Tendsto.mul_const hr_tendsto (Or.inl (by norm_num))
  have hbound : ∀ m : ℕ, r_seq m * treeContent c (⋃ k : ℕ, B k) ≤ L := fun m ↦ by
    refine hratio (r_seq m) ?_ ?_
    · exact ENNReal.ofReal_pos.mpr (by positivity)
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (by rw [div_lt_one (by positivity)]; linarith)
  simpa using le_of_tendsto hmul_tendsto (Eventually.of_forall hbound)

private lemma treeContent_iInter_of_isCompact {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞)
    {K : ℕ → Set (AnisoCantor n)} (hK_anti : Antitone K) (hK_comp : ∀ m, IsCompact (K m)) :
    treeContent c (⋂ m : ℕ, K m) = ⨅ m : ℕ, treeContent c (K m) := by
  refine le_antisymm (le_iInf fun m ↦ treeContent_mono c (iInter_subset K m)) ?_
  refine le_iInf₂ fun 𝒰 h𝒰 ↦ ?_
  let U : Set (AnisoCantor n) := ⋃ v ∈ 𝒰, v.toSet
  have hU_open : IsOpen U := isOpen_biUnion fun v _ ↦ v.isOpen_toSet
  have hinter_empty : (⋂ m : ℕ, (K m ∩ Uᶜ)) = ∅ := by
    rw [← iInter_inter]
    exact Set.sdiff_eq_empty.mpr h𝒰
  have hF_closed : ∀ m : ℕ, IsClosed (K m ∩ Uᶜ) := fun m ↦
    (hK_comp m).isClosed.inter hU_open.isClosed_compl
  obtain ⟨s, hs⟩ := (hK_comp 0).elim_finite_subfamily_closed (fun m ↦ K m ∩ Uᶜ) hF_closed
    (Set.disjoint_left.mpr fun y _ hy ↦ by rw [hinter_empty] at hy; exact hy)
  let m₀ : ℕ := s.sup id
  have hm₀ : K m₀ ∩ Uᶜ = ∅ := by
    ext y
    refine ⟨fun ⟨hyK, hyU⟩ ↦ ?_, fun h ↦ h.elim⟩
    have hy0 : y ∈ K 0 := hK_anti (Nat.zero_le m₀) hyK
    have hy_all : y ∈ ⋂ m ∈ s, (K m ∩ Uᶜ) := mem_iInter₂.mpr fun m hm ↦
      ⟨hK_anti (Finset.le_sup (f := id) hm) hyK, hyU⟩
    exact Set.disjoint_left.mp hs hy0 hy_all
  have hcov : K m₀ ⊆ U := Set.sdiff_eq_empty.mp hm₀
  exact (iInf_le (fun m ↦ treeContent c (K m)) m₀).trans (iInf₂_le 𝒰 hcov)

private lemma exists_isCompact_subset_treeContent_ge {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {c : CantorNode n → ℝ≥0∞}
    (hc_fin : ∀ v, c v ≠ ⊤) (hc_anti : ∀ v a, c (v.child a) ≤ c v)
    {U : ℕ → Set (AnisoCantor n)} (hU : ∀ k, IsOpen (U k))
    {t : ℝ≥0∞} (ht : t < treeContent c (⋂ k : ℕ, U k)) :
    ∃ F : Set (AnisoCantor n), IsCompact F ∧ F ⊆ ⋂ k : ℕ, U k ∧ t ≤ treeContent c F := by
  classical
  let A : Set (AnisoCantor n) := ⋂ k : ℕ, U k
  obtain ⟨t₀, htt₀, ht₀A⟩ := exists_between ht
  let levelNodes : ℕ → Finset (CantorNode n) := fun m ↦
    (Finset.univ : Finset (Fin m → AnisoDigit n)).image (fun p ↦ ⟨m, p⟩)
  let approx : Set (AnisoCantor n) → ℕ → Set (AnisoCantor n) := fun V m ↦
    ⋃ v ∈ levelNodes m, if v.toSet ⊆ V then v.toSet else ∅
  have happrox_compact : ∀ V m, IsCompact (approx V m) := fun V m ↦
    (levelNodes m).isCompact_biUnion fun v _ ↦ by
      split_ifs
      · exact v.isClosed_toSet.isCompact
      · exact isCompact_empty
  have happrox_sub : ∀ V m, approx V m ⊆ V := fun V m y hy ↦ by
    obtain ⟨v, _, hyv⟩ := mem_iUnion₂.mp hy
    split_ifs at hyv with hv
    · exact hv hyv
    · simp at hyv
  have happrox_mono : ∀ V, Monotone (approx V) := fun V m₁ m₂ hm y hy ↦ by
    obtain ⟨v, hv_mem, hyv⟩ := mem_iUnion₂.mp hy
    split_ifs at hyv with hv
    · rw [Finset.mem_image] at hv_mem
      obtain ⟨p, _, rfl⟩ := hv_mem
      let w := CantorNode.ofPoint n m₂ y
      have hw_mem : w ∈ levelNodes m₂ :=
        Finset.mem_image.mpr ⟨fun k ↦ y k.1, Finset.mem_univ _, rfl⟩
      have hw_sub_v : w.toSet ⊆ (⟨m₁, p⟩ : CantorNode n).toSet := by
        have hwv : w.ancestor (by rw [CantorNode.ofPoint_level n m₂ y]; exact hm :
            m₁ ≤ w.level) = ⟨m₁, p⟩ :=
          CantorNode.eq_of_level_eq_of_mem rfl
            (w.toSet_subset_ancestor _ (CantorNode.mem_ofPoint n m₂ y)) hyv
        exact hwv ▸ w.toSet_subset_ancestor _
      refine mem_iUnion₂.mpr ⟨w, hw_mem, ?_⟩
      rw [ite_eq_left (hw_sub_v.trans hv)]
      exact CantorNode.mem_ofPoint n m₂ y
    · simp at hyv
  have happrox_iUnion : ∀ V, IsOpen V → (⋃ m : ℕ, approx V m) = V := fun V hV ↦ by
    apply Subset.antisymm (iUnion_subset fun m ↦ happrox_sub V m)
    intro y hyV
    obtain ⟨m, hm⟩ := CantorNode.exists_isOpen_basis_of_isOpen hV hyV
    refine mem_iUnion.mpr ⟨m, mem_iUnion₂.mpr
      ⟨CantorNode.ofPoint n m y, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩⟩
    rw [ite_eq_left hm]
    exact CantorNode.mem_ofPoint n m y
  let step : ℕ → Set (AnisoCantor n) → Set (AnisoCantor n) := fun k S ↦
    if h : ∃ m : ℕ, t₀ < treeContent c (A ∩ (S ∩ approx (U k) m)) then
      S ∩ approx (U k) (Classical.choose h)
    else S ∩ approx (U k) 0
  let S : ℕ → Set (AnisoCantor n) := Nat.rec Set.univ step
  have hS_prop : ∀ k : ℕ,
      IsCompact (S k) ∧ t₀ < treeContent c (A ∩ S k) ∧ (∀ j < k, S k ⊆ U j) := by
    intro k
    induction k with
    | zero =>
      refine ⟨isCompact_univ, ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      simpa [S] using ht₀A
    | succ k ih =>
      obtain ⟨ih_comp, ih_t₀, ih_sub⟩ := ih
      have hunion : A ∩ S k = ⋃ m : ℕ, (A ∩ (S k ∩ approx (U k) m)) := by
        calc A ∩ S k = (A ∩ S k) ∩ U k := by
              ext y; exact ⟨fun ⟨hyA, hyS⟩ ↦ ⟨⟨hyA, hyS⟩, mem_iInter.mp hyA k⟩, fun ⟨h, _⟩ ↦ h⟩
          _ = (A ∩ S k) ∩ ⋃ m : ℕ, approx (U k) m := by rw [happrox_iUnion (U k) (hU k)]
          _ = ⋃ m : ℕ, (A ∩ (S k ∩ approx (U k) m)) := by ext y; simp [and_assoc]
      have hmono : Monotone (fun m : ℕ ↦ A ∩ (S k ∩ approx (U k) m)) := fun m₁ m₂ hm ↦
        inter_subset_inter_right _ (inter_subset_inter_right _ (happrox_mono (U k) hm))
      have hsup : t₀ < ⨆ m : ℕ, treeContent c (A ∩ (S k ∩ approx (U k) m)) := by
        rw [← treeContent_iUnion_of_monotone hd hn hc_fin hc_anti hmono, ← hunion]
        exact ih_t₀
      obtain ⟨m₀, hm₀⟩ := lt_iSup_iff.mp hsup
      have hex : ∃ m : ℕ, t₀ < treeContent c (A ∩ (S k ∩ approx (U k) m)) := ⟨m₀, hm₀⟩
      have hSk1 : S (k + 1) = S k ∩ approx (U k) (Classical.choose hex) := by
        change step k (S k) = _
        dsimp only [step]
        exact dite_eq_left hex
      rw [hSk1]
      refine ⟨ih_comp.inter (happrox_compact (U k) _), Classical.choose_spec hex, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact inter_subset_left.trans (ih_sub j hj)
      · exact inter_subset_right.trans (happrox_sub (U j) _)
  have hS_anti : Antitone S := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    change step k (S k) ⊆ S k
    dsimp only [step]
    split_ifs <;> exact inter_subset_left
  let F : Set (AnisoCantor n) := ⋂ k : ℕ, S k
  refine ⟨F, (isClosed_iInter fun k ↦ (hS_prop k).1.isClosed).isCompact,
    fun y hy ↦ mem_iInter.mpr fun k ↦
      (hS_prop (k + 1)).2.2 k (Nat.lt_succ_self k) (mem_iInter.mp hy (k + 1)), ?_⟩
  have hF_eq : treeContent c F = ⨅ k : ℕ, treeContent c (S k) :=
    treeContent_iInter_of_isCompact c hS_anti fun k ↦ (hS_prop k).1
  rw [hF_eq]
  refine htt₀.le.trans (le_iInf fun k ↦ ?_)
  exact ((hS_prop k).2.1.le).trans (treeContent_mono c inter_subset_right)

end TreeContent

/-! ### 2. Exact Frostman measures on compact and `G_δ` subsets of `AnisoCantor n` -/

section CantorFrostman

private def levelNodes {d : ℕ} (n : Fin d → ℕ) (m : ℕ) : Finset (CantorNode n) :=
  (Finset.univ : Finset (Fin m → AnisoDigit n)).image (fun p ↦ ⟨m, p⟩)

private lemma level_of_mem_levelNodes {d : ℕ} {n : Fin d → ℕ} {m : ℕ} {v : CantorNode n}
    (hv : v ∈ levelNodes n m) : v.level = m := by
  rw [levelNodes, Finset.mem_image] at hv
  obtain ⟨_, _, rfl⟩ := hv
  rfl

private lemma mem_levelNodes_ofPoint {d : ℕ} (n : Fin d → ℕ) (m : ℕ) (y : AnisoCantor n) :
    CantorNode.ofPoint n m y ∈ levelNodes n m :=
  Finset.mem_image.mpr ⟨fun k ↦ y k.1, Finset.mem_univ _, rfl⟩

private noncomputable def subtreeNodes {d : ℕ} (n : Fin d → ℕ) (m : ℕ)
    (u : CantorNode n) : Finset (CantorNode n) := by
  classical exact (levelNodes n m).filter (fun v ↦ v.toSet ⊆ u.toSet)
private lemma mem_subtreeNodes_iff {d : ℕ} {n : Fin d → ℕ} {m : ℕ} {u v : CantorNode n} :
    v ∈ subtreeNodes n m u ↔ v ∈ levelNodes n m ∧ v.toSet ⊆ u.toSet := by
  dsimp only [subtreeNodes]; simp only [Finset.mem_filter]
private noncomputable def subtreeSum {d : ℕ} (n : Fin d → ℕ) (m : ℕ)
    (w : CantorNode n → ℝ≥0∞) (u : CantorNode n) : ℝ≥0∞ :=
  ∑ v ∈ subtreeNodes n m u, w v
private noncomputable def rescaleAtLevel {d : ℕ} (n : Fin d → ℕ) (m l : ℕ)
    (c : CantorNode n → ℝ≥0∞) (w : CantorNode n → ℝ≥0∞) (v : CantorNode n) : ℝ≥0∞ :=
  if h : l ≤ v.level then
    let u := v.ancestor h; let S := subtreeSum n m w u
    if S ≤ c u then w v else (c u / S) * w v
  else w v
private noncomputable def pushDownStep {d : ℕ} (n : Fin d → ℕ) (m : ℕ)
    (c : CantorNode n → ℝ≥0∞) (t : ℕ) (w : CantorNode n → ℝ≥0∞) : CantorNode n → ℝ≥0∞ :=
  rescaleAtLevel n m (m - (t + 1)) c w
private noncomputable def pushDown {d : ℕ} (n : Fin d → ℕ) (m : ℕ)
    (c : CantorNode n → ℝ≥0∞) (w₀ : CantorNode n → ℝ≥0∞) : ℕ → CantorNode n → ℝ≥0∞ :=
  Nat.rec w₀ (pushDownStep n m c)
private lemma rescaleAtLevel_le {d : ℕ} (n : Fin d → ℕ) (m l : ℕ)
    (c : CantorNode n → ℝ≥0∞) (w : CantorNode n → ℝ≥0∞) (v : CantorNode n) :
    rescaleAtLevel n m l c w v ≤ w v := by
  dsimp only [rescaleAtLevel]; split_ifs with h hle
  · rfl
  · exact mul_le_of_le_one_left' (ENNReal.div_le_of_le_mul (by simpa using (not_le.mp hle).le))
  · rfl
private lemma rescaleAtLevel_eq_zero {d : ℕ} (n : Fin d → ℕ) (m l : ℕ)
    (c : CantorNode n → ℝ≥0∞) (w : CantorNode n → ℝ≥0∞) {v : CantorNode n} (hv : w v = 0) :
    rescaleAtLevel n m l c w v = 0 := by dsimp only [rescaleAtLevel]; split_ifs <;> simp [hv]
private lemma pushDown_le {d : ℕ} (n : Fin d → ℕ) (m : ℕ) (c : CantorNode n → ℝ≥0∞)
    (w₀ : CantorNode n → ℝ≥0∞) : ∀ t v, pushDown n m c w₀ t v ≤ w₀ v := fun t ↦ by
  induction t with
  | zero => intro v; rfl
  | succ t ih => intro v; exact (rescaleAtLevel_le n m (m - (t + 1)) c _ v).trans (ih v)
private lemma pushDown_eq_zero {d : ℕ} (n : Fin d → ℕ) (m : ℕ) (c : CantorNode n → ℝ≥0∞)
    (w₀ : CantorNode n → ℝ≥0∞) {v : CantorNode n} (hv : w₀ v = 0) :
    ∀ t, pushDown n m c w₀ t v = 0 := fun t ↦ by
  induction t with
  | zero => exact hv
  | succ t ih => exact rescaleAtLevel_eq_zero n m (m - (t + 1)) c _ ih

private lemma subtreeSum_rescaleAtLevel_eq_min {d : ℕ} (n : Fin d → ℕ) (m l : ℕ)
    (hl : l ≤ m) (c : CantorNode n → ℝ≥0∞) (w : CantorNode n → ℝ≥0∞)
    (hw_fin : ∀ v, w v ≠ ⊤) {u : CantorNode n} (hu : u.level = l) :
    subtreeSum n m (rescaleAtLevel n m l c w) u = min (c u) (subtreeSum n m w u) := by
  let A := subtreeNodes n m u
  have hanc_eq : ∀ v ∈ A, ∃ h : l ≤ v.level, v.ancestor h = u := fun v hv ↦ by
    rw [mem_subtreeNodes_iff] at hv
    have hvl : v.level = m := level_of_mem_levelNodes hv.1
    have hl' : l ≤ v.level := by omega
    obtain ⟨y, hyv⟩ := v.nonempty_toSet
    exact ⟨hl', CantorNode.eq_of_level_eq_of_mem (by rw [v.ancestor_level, hu])
      (v.toSet_subset_ancestor hl' hyv) (hv.2 hyv)⟩
  have hsum_eq : subtreeSum n m (rescaleAtLevel n m l c w) u =
      ∑ v ∈ A, (if subtreeSum n m w u ≤ c u then w v else (c u / subtreeSum n m w u) * w v) := by
    change (∑ v ∈ A, rescaleAtLevel n m l c w v) = _
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨h, heq⟩ := hanc_eq v hv
    dsimp only [rescaleAtLevel]
    rw [dite_eq_left h]
    have hanc' : v.ancestor h = u := heq
    simp [hanc']
  rw [hsum_eq]
  by_cases hS : subtreeSum n m w u ≤ c u
  · have hsum_ite : (∑ v ∈ A,
        if subtreeSum n m w u ≤ c u then w v else (c u / subtreeSum n m w u) * w v) =
        ∑ v ∈ A, w v := Finset.sum_congr rfl fun _ _ ↦ ite_eq_left hS
    rw [hsum_ite, min_eq_right hS]; rfl
  · have hsum_ite : (∑ v ∈ A,
        if subtreeSum n m w u ≤ c u then w v else (c u / subtreeSum n m w u) * w v) =
        ∑ v ∈ A, (c u / subtreeSum n m w u) * w v :=
      Finset.sum_congr rfl fun _ _ ↦ ite_eq_right hS
    rw [hsum_ite, min_eq_left (not_le.mp hS).le, ← Finset.mul_sum]
    have hA_sum : (∑ v ∈ A, w v) = subtreeSum n m w u := rfl
    rw [hA_sum]
    have hpos : subtreeSum n m w u ≠ 0 := by
      intro h0
      rw [h0] at hS
      exact hS zero_le
    have htop : subtreeSum n m w u ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun v _ ↦ (hw_fin v).lt_top).ne
    exact ENNReal.div_mul_cancel hpos htop

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma exists_cantor_measure_le_of_isCompact {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {c : CantorNode n → ℝ≥0∞}
    (hc_fin : ∀ v, c v ≠ ⊤) (_hc_anti : ∀ v a, c (v.child a) ≤ c v)
    {F : Set (AnisoCantor n)} (hF : IsCompact F) :
    ∃ μ : Measure (AnisoCantor n),
      IsFiniteMeasure μ ∧ μ Fᶜ = 0 ∧ treeContent c F ≤ μ Set.univ ∧
      (∀ v : CantorNode n, μ v.toSet ≤ c v) := by
  classical
  let w₀ : ℕ → CantorNode n → ℝ≥0∞ := fun m v ↦
    if v.level = m ∧ (F ∩ v.toSet).Nonempty then c v else 0
  let W_fin : ℕ → CantorNode n → ℝ≥0∞ := fun m ↦ pushDown n m c (w₀ m) m
  have hw₀_fin : ∀ m v, w₀ m v ≠ ⊤ := fun m v ↦ by
    dsimp only [w₀]; split_ifs
    · exact hc_fin v
    · simp
  have hW_fin_le : ∀ m v, W_fin m v ≤ w₀ m v := fun m v ↦ pushDown_le n m c (w₀ m) m v
  have hW_stage : ∀ m (l : ℕ), l ≤ m → ∀ u : CantorNode n, u.level = l →
      subtreeSum n m (pushDown n m c (w₀ m) (m - l)) u ≤ c u := by
    intro m l hl
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hl
    induction t generalizing l with
    | zero =>
      intro u hu
      have hlm : l = m := by omega
      rw [hlm, Nat.sub_self]
      dsimp only [pushDown, subtreeSum]
      have hsub : subtreeNodes n m u ⊆ {u} := fun v hv ↦ by
        rw [mem_subtreeNodes_iff] at hv
        rw [Finset.mem_singleton]
        have hvl := level_of_mem_levelNodes hv.1
        obtain ⟨y, hyv⟩ := v.nonempty_toSet
        exact CantorNode.eq_of_level_eq_of_mem (hvl.trans (hu.trans hlm).symm) hyv (hv.2 hyv)
      calc ∑ v ∈ subtreeNodes n m u, w₀ m v
          ≤ ∑ v ∈ ({u} : Finset (CantorNode n)), w₀ m v := Finset.sum_le_sum_of_subset hsub
        _ = w₀ m u := Finset.sum_singleton _ _
        _ ≤ c u := by dsimp only [w₀]; split_ifs <;> simp
    | succ t ih =>
      intro u hu
      have hl1 : l + 1 ≤ m := by omega
      have hstep : m - l = (m - (l + 1)) + 1 := by omega
      have hsub_eq : m - (m - (l + 1) + 1) = l := by omega
      have hpd : pushDown n m c (w₀ m) (m - l) =
          rescaleAtLevel n m l c (pushDown n m c (w₀ m) (m - (l + 1))) := by
        rw [hstep]
        change pushDownStep n m c (m - (l + 1)) (pushDown n m c (w₀ m) (m - (l + 1))) = _
        dsimp only [pushDownStep]
        rw [hsub_eq]
      rw [hpd, subtreeSum_rescaleAtLevel_eq_min n m l hl c _
        (fun v ↦ ne_top_of_le_ne_top (hw₀_fin m v) (pushDown_le n m c (w₀ m) _ v)) hu]
      exact min_le_left _ _
  have hW_fin_node : ∀ m (u : CantorNode n), u.level ≤ m →
      subtreeSum n m (W_fin m) u ≤ c u := fun m u hu ↦ by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hu
    have hrec : ∀ s : ℕ, ∀ t₀ : ℕ, t₀ ≤ s →
        subtreeSum n m (pushDown n m c (w₀ m) (m - (u.level - t₀))) u ≤ c u := fun s ↦ by
      induction s with
      | zero =>
        intro t₀ ht₀
        have ht0 : t₀ = 0 := by omega
        subst ht0
        simpa using hW_stage m u.level hu u rfl
      | succ s ihs =>
        intro t₀ ht₀
        rcases eq_or_lt_of_le ht₀ with rfl | hlt
        · have hsub : subtreeSum n m (pushDown n m c (w₀ m) (m - (u.level - (s + 1)))) u ≤
              subtreeSum n m (pushDown n m c (w₀ m) (m - (u.level - s))) u := by
            by_cases hpos : u.level - s = 0
            · have : u.level - (s + 1) = u.level - s := by omega
              rw [this]
            · have heq : m - (u.level - (s + 1)) = (m - (u.level - s)) + 1 := by omega
              rw [heq]
              refine Finset.sum_le_sum fun v _ ↦
                rescaleAtLevel_le n m _ c (pushDown n m c (w₀ m) (m - (u.level - s))) v
          exact hsub.trans (ihs s le_rfl)
        · exact ihs t₀ (Nat.lt_succ_iff.mp hlt)
    have hsub_u : u.level - u.level = 0 := Nat.sub_self u.level
    simpa [W_fin, hsub_u] using hrec u.level u.level le_rfl
  have hsat : ∀ m, ∀ y ∈ F, ∃ u : CantorNode n, u.level ≤ m ∧ y ∈ u.toSet ∧
      subtreeSum n m (W_fin m) u = c u := fun m y hyF ↦ by
    let v_y := CantorNode.ofPoint n m y
    have hvy_lev : v_y.level = m := CantorNode.ofPoint_level n m y
    let P : ℕ → Prop := fun l ↦ ∃ hl : l ≤ v_y.level,
      subtreeSum n m (pushDown n m c (w₀ m) (m - l)) (v_y.ancestor hl) = c (v_y.ancestor hl)
    have hPm : ∃ l, P l := by
      refine ⟨m, hvy_lev.ge, ?_⟩
      rw [Nat.sub_self]
      dsimp only [pushDown, subtreeSum]
      have hanc_vy : v_y.ancestor hvy_lev.ge = v_y :=
        CantorNode.eq_of_level_eq_of_mem (by rw [CantorNode.ancestor_level, hvy_lev])
          (v_y.toSet_subset_ancestor hvy_lev.ge (CantorNode.mem_ofPoint n m y))
          (CantorNode.mem_ofPoint n m y)
      have hfilt : subtreeNodes n m v_y = {v_y} := by
        ext v
        simp only [mem_subtreeNodes_iff, Finset.mem_singleton]
        constructor
        · intro ⟨hv, hsub⟩
          obtain ⟨z, hz⟩ := v.nonempty_toSet
          exact CantorNode.eq_of_level_eq_of_mem
            ((level_of_mem_levelNodes hv).trans hvy_lev.symm) hz (hsub hz)
        · rintro rfl
          exact ⟨mem_levelNodes_ofPoint n m y, Subset.rfl⟩
      rw [hanc_vy, hfilt, Finset.sum_singleton]
      change w₀ m v_y = c v_y
      dsimp only [w₀]
      rw [ite_eq_left ⟨hvy_lev, y, hyF, CantorNode.mem_ofPoint n m y⟩]
    let l₀ := Nat.find hPm
    have hl₀_spec := Nat.find_spec hPm
    let u := v_y.ancestor hl₀_spec.1
    have hu_lev : u.level = l₀ := CantorNode.ancestor_level v_y hl₀_spec.1
    have hl₀_le_m : l₀ ≤ m := hvy_lev ▸ hl₀_spec.1
    have hfreeze : ∀ l ≤ l₀, ∀ v ∈ levelNodes n m, v.toSet ⊆ u.toSet →
        pushDown n m c (w₀ m) (m - l) v = pushDown n m c (w₀ m) (m - l₀) v := fun l hl_le ↦ by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hl_le
      induction k generalizing l with
      | zero =>
        intro v _ _
        have heq : l = l₀ := by omega
        rw [heq]
      | succ k ih =>
        intro v hv_mem hv_sub
        have hl_lt : l < l₀ := by omega
        have hl1_le : l + 1 ≤ l₀ := hl_lt
        have hm_lt : l < m := hl_lt.trans_le hl₀_le_m
        have hstep : m - l = (m - (l + 1)) + 1 := by omega
        have hsub_eq : m - (m - (l + 1) + 1) = l := by omega
        have hpd_fn : pushDown n m c (w₀ m) (m - l) =
            rescaleAtLevel n m l c (pushDown n m c (w₀ m) (m - (l + 1))) := by
          rw [hstep]
          dsimp only [pushDown, pushDownStep]
          rw [hsub_eq]
        have hvl : v.level = m := level_of_mem_levelNodes hv_mem
        have hl_le_v : l ≤ v.level := by omega
        let w := v.ancestor hl_le_v
        have hw_eq : w = v_y.ancestor (hl_lt.le.trans hl₀_spec.1) := by
          obtain ⟨z, hz⟩ := v.nonempty_toSet
          have hzu := hv_sub hz
          have hzw := v.toSet_subset_ancestor hl_le_v hz
          have hl_le_u : l ≤ u.level := by omega
          have hwy_eq : v_y.ancestor (hl_lt.le.trans hl₀_spec.1) = u.ancestor hl_le_u := rfl
          rw [hwy_eq]
          exact CantorNode.eq_of_level_eq_of_mem
            (by rw [CantorNode.ancestor_level, CantorNode.ancestor_level])
            hzw (u.toSet_subset_ancestor hl_le_u hzu)
        have hw_not_sat : subtreeSum n m (pushDown n m c (w₀ m) (m - l)) w ≠ c w := by
          intro hsat_w
          rw [hw_eq] at hsat_w
          exact Nat.find_min hPm hl_lt ⟨hl_lt.le.trans hl₀_spec.1, hsat_w⟩
        have hw_eq_min := subtreeSum_rescaleAtLevel_eq_min n m l hm_lt.le c
          (pushDown n m c (w₀ m) (m - (l + 1)))
          (fun x ↦ ne_top_of_le_ne_top (hw₀_fin m x) (pushDown_le n m c (w₀ m) _ x))
          (v.ancestor_level hl_le_v)
        rw [← hpd_fn] at hw_eq_min
        have hS_le : subtreeSum n m (pushDown n m c (w₀ m) (m - (l + 1))) w ≤ c w := by
          by_contra hnot
          rw [min_eq_left (not_le.mp hnot).le] at hw_eq_min
          exact hw_not_sat hw_eq_min
        have hv_eq : pushDown n m c (w₀ m) (m - l) v =
            pushDown n m c (w₀ m) (m - (l + 1)) v := by
          rw [hpd_fn]
          dsimp only [rescaleAtLevel]
          rw [dite_eq_left hl_le_v, ite_eq_left hS_le]
        rw [hv_eq]
        exact ih (l + 1) hl1_le (by omega) v hv_mem hv_sub
    have hsum_eq : subtreeSum n m (W_fin m) u =
        subtreeSum n m (pushDown n m c (w₀ m) (m - l₀)) u := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [mem_subtreeNodes_iff] at hv
      exact hfreeze 0 (Nat.zero_le l₀) v hv.1 hv.2
    refine ⟨u, hl₀_le_m, v_y.toSet_subset_ancestor hl₀_spec.1 (CantorNode.mem_ofPoint n m y), ?_⟩
    rw [hsum_eq]
    exact hl₀_spec.2
  let pt : CantorNode n → AnisoCantor n := fun v ↦
    if h : (F ∩ v.toSet).Nonempty then Classical.choose h else v.nonempty_toSet.some
  have hpt_mem : ∀ v, pt v ∈ v.toSet := fun v ↦ by
    dsimp only [pt]; split_ifs with h
    · exact (Classical.choose_spec h).2
    · exact v.nonempty_toSet.some_mem
  have hpt_F : ∀ m v, W_fin m v ≠ 0 → pt v ∈ F := fun m v hne ↦ by
    have hw₀_ne : w₀ m v ≠ 0 := fun h0 ↦ hne (pushDown_eq_zero n m c (w₀ m) h0 m)
    have hnonempty : (F ∩ v.toSet).Nonempty := by
      by_contra hno
      dsimp only [w₀] at hw₀_ne
      simp [hno] at hw₀_ne
    dsimp only [pt]
    rw [dite_eq_left hnonempty]
    exact (Classical.choose_spec hnonempty).1
  let μ_m : ℕ → Measure (AnisoCantor n) := fun m ↦
    ∑ v ∈ levelNodes n m, W_fin m v • Measure.dirac (pt v)
  have hμ_compl : ∀ m, μ_m m Fᶜ = 0 := fun m ↦ by
    dsimp only [μ_m]
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    by_cases h0 : W_fin m v = 0
    · simp [h0]
    · have hpt := hpt_F m v h0
      simp [hpt]
  have hμ_node : ∀ m (w : CantorNode n), w.level ≤ m →
      μ_m m w.toSet = subtreeSum n m (W_fin m) w := fun m w hw ↦ by
    dsimp only [μ_m, subtreeSum, subtreeNodes]
    rw [finset_sum_measure_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvl := level_of_mem_levelNodes hv
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ w.measurableSet_toSet]
    rcases CantorNode.disjoint_or_subset (v₁ := w) (v₂ := v) (by omega) with hdisj | hsub
    · have hnot : pt v ∉ w.toSet := Set.disjoint_right.mp hdisj (hpt_mem v)
      have hnot_sub : ¬ (v.toSet ⊆ w.toSet) := fun hsub ↦ hnot (hsub (hpt_mem v))
      simp [hnot, hnot_sub]
    · have hmem : pt v ∈ w.toSet := hsub (hpt_mem v)
      simp [hmem, hsub]
  have hμ_univ : ∀ m, μ_m m Set.univ ≤ c (CantorNode.root n) := fun m ↦ by
    rw [← CantorNode.root_toSet n, hμ_node m (CantorNode.root n) (Nat.zero_le m)]
    exact hW_fin_node m (CantorNode.root n) (Nat.zero_le m)
  have hμ_ge : ∀ m, treeContent c F ≤ μ_m m Set.univ := fun m ↦ by
    let allNodes : Finset (CantorNode n) := (Finset.range (m + 1)).biUnion (levelNodes n)
    let 𝒰_fin : Finset (CantorNode n) := allNodes.filter fun u ↦
      u.level ≤ m ∧ (F ∩ u.toSet).Nonempty ∧ subtreeSum n m (W_fin m) u = c u
    let ℳ_fin : Finset (CantorNode n) := 𝒰_fin.filter fun u ↦
      ∀ u' ∈ 𝒰_fin, u.toSet ⊆ u'.toSet → u' = u
    have hcov : F ⊆ ⋃ u ∈ (ℳ_fin : Set (CantorNode n)), u.toSet := fun y hyF ↦ by
      obtain ⟨u₀, hu₀_lev, hyu₀, hu₀_sat⟩ := hsat m y hyF
      have hu₀_mem : u₀ ∈ 𝒰_fin := by
        rw [Finset.mem_filter, Finset.mem_biUnion]
        refine ⟨⟨u₀.level, Finset.mem_range.mpr (by omega), ?_⟩, hu₀_lev, ⟨y, hyF, hyu₀⟩, hu₀_sat⟩
        rcases u₀ with ⟨l₀, p₀⟩
        exact Finset.mem_image.mpr ⟨p₀, Finset.mem_univ _, rfl⟩
      let S : Set ℕ := {l : ℕ | ∃ u ∈ 𝒰_fin, u.level = l ∧ u₀.toSet ⊆ u.toSet}
      have hS_ne : S.Nonempty := ⟨u₀.level, u₀, hu₀_mem, rfl, Subset.rfl⟩
      obtain ⟨u, hu_mem, _, hu₀u⟩ := Nat.find_spec hS_ne
      refine mem_iUnion₂.mpr ⟨u, ?_, hu₀u hyu₀⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hu_mem, fun u' hu'_mem huu' ↦ ?_⟩
      have hle_lev := CantorNode.level_le_of_toSet_subset hd hn huu'
      have hmin := Nat.find_min' hS_ne ⟨u', hu'_mem, rfl, hu₀u.trans huu'⟩
      obtain ⟨z, hzu⟩ := u.nonempty_toSet
      exact CantorNode.eq_of_level_eq_of_mem (by omega) (huu' hzu) hzu
    have hℳ_disj : (ℳ_fin : Set (CantorNode n)).PairwiseDisjoint
        (fun u ↦ subtreeNodes n m u) := by
      intro u₁ hu₁ u₂ hu₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
      rw [mem_subtreeNodes_iff] at hv₁ hv₂
      obtain ⟨z, hz⟩ := v.nonempty_toSet
      rcases CantorNode.dichotomy u₁ u₂ with hdisj | h12 | h21
      · exact Set.disjoint_left.mp hdisj (hv₁.2 hz) (hv₂.2 hz)
      · exact hne (hu₁.2 u₂ hu₂.1 h12).symm
      · exact hne (hu₂.2 u₁ hu₁.1 h21)
    calc treeContent c F
        ≤ ∑' u : (ℳ_fin : Set (CantorNode n)), c u.1 := iInf₂_le (ℳ_fin : Set (CantorNode n)) hcov
      _ = ∑ u ∈ ℳ_fin, c u := by
          rw [tsum_fintype, ← Finset.sum_attach ℳ_fin c]; simp
      _ = ∑ u ∈ ℳ_fin, subtreeSum n m (W_fin m) u := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Finset.mem_filter] at hu
          have hu₁ := hu.1
          rw [Finset.mem_filter] at hu₁
          exact hu₁.2.2.2.symm
      _ = ∑ v ∈ ℳ_fin.biUnion (fun u ↦ subtreeNodes n m u), W_fin m v := by
          dsimp only [subtreeSum]
          exact (Finset.sum_biUnion hℳ_disj).symm
      _ ≤ ∑ v ∈ levelNodes n m, W_fin m v :=
          Finset.sum_le_sum_of_subset (Finset.biUnion_subset.mpr fun _ _ v hv ↦
            (mem_subtreeNodes_iff.mp hv).1)
      _ = subtreeSum n m (W_fin m) (CantorNode.root n) := by
          dsimp only [subtreeSum, subtreeNodes]; rw [CantorNode.root_toSet]
          congr 1; ext v; simp
      _ = μ_m m Set.univ := by
          rw [← CantorNode.root_toSet n, hμ_node m (CantorNode.root n) (Nat.zero_le m)]
  let M₀ : ℝ≥0 := ⟨(c (CantorNode.root n)).toNNReal, NNReal.coe_nonneg _⟩
  have hM₀_coe : (M₀ : ℝ≥0∞) = c (CantorNode.root n) :=
    ENNReal.coe_toNNReal (hc_fin (CantorNode.root n))
  have hfin_m : ∀ m, IsFiniteMeasure (μ_m m) := fun m ↦
    ⟨(hμ_univ m).trans_lt (hc_fin (CantorNode.root n)).lt_top⟩
  let ν : ℕ → FiniteMeasure (AnisoCantor n) := fun m ↦ ⟨μ_m m, hfin_m m⟩
  let S : Set (FiniteMeasure (AnisoCantor n)) := {μ | μ.mass ≤ M₀ ∧ μ Fᶜ = 0}
  have hν_mem : ∀ m, ν m ∈ S := fun m ↦ by
    refine ⟨ENNReal.coe_le_coe.mp ?_, ?_⟩
    · rw [FiniteMeasure.ennreal_mass, hM₀_coe]; exact hμ_univ m
    · change (μ_m m Fᶜ).toNNReal = 0; simp [hμ_compl m]
  obtain ⟨μ_fin, hμ_mem, _⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_isCompact M₀ hF).exists_mapClusterPt_of_frequently
      (l := atTop) (Filter.Frequently.of_forall hν_mem)
  let L : Filter ℕ := atTop ⊓ comap ν (𝓝 μ_fin)
  have hL_neBot : L.NeBot := by
    have hmap' : (map ν atTop ⊓ 𝓝 μ_fin).NeBot := by rwa [inf_comm]
    rw [Filter.neBot_iff]; intro hbot
    exact hmap'.ne ((by dsimp only [L]; rw [Filter.push_pull] : map ν L = _).symm.trans
      (by rw [hbot, Filter.map_bot]))
  have hL_tendsto : Tendsto ν L (𝓝 μ_fin) := tendsto_comap.mono_left inf_le_right
  let μ : Measure (AnisoCantor n) := μ_fin
  have hμ_compl_lim : μ Fᶜ = 0 := (FiniteMeasure.null_iff_toMeasure_null μ_fin Fᶜ).mp hμ_mem.2
  have huniv_lim : Tendsto (fun m ↦ μ_m m Set.univ) L (𝓝 (μ Set.univ)) := by
    have h1 : Tendsto (fun m ↦ ((ν m).mass : ℝ≥0∞)) L (𝓝 (μ_fin.mass : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp hL_tendsto.mass
    have hfun : (fun m ↦ ((ν m).mass : ℝ≥0∞)) = fun m ↦ μ_m m Set.univ :=
      funext fun m ↦ FiniteMeasure.ennreal_mass (μ := ν m)
    rwa [hfun, FiniteMeasure.ennreal_mass] at h1
  have hportmanteau : ∀ {U : Set (AnisoCantor n)} {B : ℝ≥0∞},
      IsOpen U → (∀ᶠ m : ℕ in L, μ_m m U ≤ B) → μ U ≤ B := fun {U B} hU hevU ↦ by
    have hlimsup := FiniteMeasure.limsup_measure_closed_le_of_tendsto hL_tendsto
      (isClosed_compl_iff.mpr hU)
    have hev_le : ∀ᶠ m : ℕ in L, μ_m m Set.univ ≤ B + μ_m m Uᶜ := by
      filter_upwards [hevU] with m hm
      rw [← measure_add_measure_compl (μ := μ_m m) hU.measurableSet]; exact add_le_add_left hm _
    have hμ_univ_le : μ Set.univ ≤ B + μ Uᶜ := by
      have hmono : Monotone (fun t : ℝ≥0∞ ↦ B + t) := fun _ _ h ↦ add_le_add_right h B
      calc μ Set.univ = L.limsup (fun m ↦ μ_m m Set.univ) := huniv_lim.limsup_eq.symm
        _ ≤ L.limsup (fun m ↦ B + μ_m m Uᶜ) := limsup_le_limsup hev_le
        _ = B + L.limsup (fun m ↦ μ_m m Uᶜ) := (hmono.map_limsup_of_continuousAt (F := L) _
              (continuous_const.add continuous_id).continuousAt).symm
        _ ≤ B + μ Uᶜ := add_le_add_right hlimsup B
    rw [← measure_add_measure_compl (μ := μ) hU.measurableSet] at hμ_univ_le
    exact (ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp hμ_univ_le
  refine ⟨μ, μ_fin.prop, hμ_compl_lim, ge_of_tendsto huniv_lim (Eventually.of_forall hμ_ge), ?_⟩
  intro v
  refine hportmanteau v.isOpen_toSet ?_
  have hev : ∀ᶠ m : ℕ in L, v.level ≤ m :=
    (Filter.tendsto_atTop.mp tendsto_id v.level).filter_mono inf_le_left
  filter_upwards [hev] with m hm
  rw [hμ_node m v hm]
  exact hW_fin_node m v hm

private noncomputable def resCap {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞)
    (S : Measure (AnisoCantor n)) (v : CantorNode n) : ℝ≥0∞ :=
  ⨅ (l : ℕ) (hl : l ≤ v.level), (c (v.ancestor hl) - S (v.ancestor hl).toSet)

private lemma resCap_le_self {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞)
    (S : Measure (AnisoCantor n)) (v : CantorNode n) :
    resCap c S v ≤ c v - S v.toSet :=
  iInf_le_of_le v.level (iInf_le_of_le le_rfl (by rw [CantorNode.ancestor_self]))

private lemma resCap_ne_top {d : ℕ} {n : Fin d → ℕ} {c : CantorNode n → ℝ≥0∞}
    (hc_fin : ∀ v, c v ≠ ⊤) (S : Measure (AnisoCantor n)) (v : CantorNode n) :
    resCap c S v ≠ ⊤ :=
  ne_top_of_le_ne_top (hc_fin v) ((resCap_le_self c S v).trans tsub_le_self)

private lemma resCap_anti {d : ℕ} {n : Fin d → ℕ} (c : CantorNode n → ℝ≥0∞)
    (S : Measure (AnisoCantor n)) (v : CantorNode n) (a : AnisoDigit n) :
    resCap c S (v.child a) ≤ resCap c S v := by
  refine le_iInf₂ fun l hl ↦ ?_
  have hl' : l ≤ (v.child a).level := hl.trans (by rw [v.child_level a]; exact Nat.le_succ _)
  have hanc : (v.child a).ancestor hl' = v.ancestor hl := by
    obtain ⟨y, hy⟩ := (v.child a).nonempty_toSet
    exact CantorNode.eq_of_level_eq_of_mem
      (by rw [CantorNode.ancestor_level, CantorNode.ancestor_level])
      ((v.child a).toSet_subset_ancestor hl' hy)
      (v.toSet_subset_ancestor hl (v.child_toSet_subset a hy))
  exact (iInf₂_le l hl').trans (by rw [hanc])

private lemma add_resCap_le {d : ℕ} {n : Fin d → ℕ} {c : CantorNode n → ℝ≥0∞}
    {S : Measure (AnisoCantor n)} {v : CantorNode n} (hSv : S v.toSet ≤ c v) :
    S v.toSet + resCap c S v ≤ c v :=
  (add_le_add le_rfl (resCap_le_self c S v)).trans (add_tsub_cancel_of_le hSv).le

private lemma treeContent_le_univ_add_resCap {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {c : CantorNode n → ℝ≥0∞}
    (S : Measure (AnisoCantor n)) (hS : ∀ v, S v.toSet ≤ c v) (A : Set (AnisoCantor n)) :
    treeContent c A ≤ S Set.univ + treeContent (resCap c S) A := by
  classical
  have htsub : treeContent c A - S Set.univ ≤ treeContent (resCap c S) A := by
    refine le_iInf₂ fun 𝒰 h𝒰 ↦ tsub_le_iff_left.mpr ?_
    have hex_min : ∀ v : CantorNode n, ∃ (hl : ℕ) (hle : hl ≤ v.level),
        resCap c S v = c (v.ancestor hle) - S (v.ancestor hle).toSet := fun v ↦ by
      let s : Finset ℕ := Finset.Iic v.level
      let g : ℕ → ℝ≥0∞ := fun l ↦
        if h : l ≤ v.level then c (v.ancestor h) - S (v.ancestor h).toSet else ⊤
      have hs : s.Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
      obtain ⟨l₀, hl₀s, hl₀_min⟩ := s.exists_min_image g hs
      have hl₀ : l₀ ≤ v.level := Finset.mem_Iic.mp hl₀s
      refine ⟨l₀, hl₀, le_antisymm (iInf₂_le l₀ hl₀) (le_iInf₂ fun l hl ↦ ?_)⟩
      have h1 := hl₀_min l (Finset.mem_Iic.mpr hl)
      simpa [g, hl₀, hl] using h1
    choose lvl hle_lvl hres_eq using hex_min
    let w_of : CantorNode n → CantorNode n := fun v ↦ v.ancestor (hle_lvl v)
    let 𝒲 : Set (CantorNode n) := w_of '' 𝒰
    let 𝒲_max : Set (CantorNode n) := {w ∈ 𝒲 | ∀ w' ∈ 𝒲, w.toSet ⊆ w'.toSet → w' = w}
    have hcov_max : A ⊆ ⋃ w ∈ 𝒲_max, w.toSet := fun y hyA ↦ by
      obtain ⟨v, hv𝒰, hyv⟩ := mem_iUnion₂.mp (h𝒰 hyA)
      let w₀ := w_of v
      have hw₀_𝒲 : w₀ ∈ 𝒲 := ⟨v, hv𝒰, rfl⟩
      have hyw₀ : y ∈ w₀.toSet := v.toSet_subset_ancestor (hle_lvl v) hyv
      let P : Set ℕ := {l : ℕ | ∃ w ∈ 𝒲, w.level = l ∧ w₀.toSet ⊆ w.toSet}
      have hP_ne : P.Nonempty := ⟨w₀.level, w₀, hw₀_𝒲, rfl, Subset.rfl⟩
      obtain ⟨w, hw𝒲, _, hw₀w⟩ := Nat.find_spec hP_ne
      refine mem_iUnion₂.mpr ⟨w, ⟨hw𝒲, fun w' hw'𝒲 hww' ↦ ?_⟩, hw₀w hyw₀⟩
      have hle_l := CantorNode.level_le_of_toSet_subset hd hn hww'
      have hmin := Nat.find_min' hP_ne ⟨w', hw'𝒲, rfl, hw₀w.trans hww'⟩
      obtain ⟨z, hzw⟩ := w.nonempty_toSet
      exact CantorNode.eq_of_level_eq_of_mem (by omega) (hww' hzw) hzw
    have hdisj_max : Pairwise (fun w₁ w₂ : 𝒲_max ↦ Disjoint w₁.1.toSet w₂.1.toSet) := by
      intro w₁ w₂ hne
      rcases CantorNode.dichotomy w₁.1 w₂.1 with hdisj | h12 | h21
      · exact hdisj
      · exact absurd (Subtype.ext (w₁.2.2 w₂.1 w₂.2.1 h12).symm) hne
      · exact absurd (Subtype.ext (w₂.2.2 w₁.1 w₁.2.1 h21)) hne
    have hS_sum : (∑' w : 𝒲_max, S w.1.toSet) ≤ S Set.univ := by
      rw [← measure_iUnion hdisj_max (fun w : 𝒲_max ↦ w.1.measurableSet_toSet)]
      exact measure_mono (subset_univ _)
    have hex_pre : ∀ w : 𝒲_max, ∃ v : 𝒰, w_of v.1 = w.1 := fun w ↦ by
      obtain ⟨v, hv𝒰, hv_eq⟩ := w.2.1
      exact ⟨⟨v, hv𝒰⟩, hv_eq⟩
    choose v_of hv_of_eq using hex_pre
    have hv_inj : Function.Injective v_of := fun w₁ w₂ heq ↦ by
      have := congrArg (fun v : 𝒰 ↦ w_of v.1) heq
      rw [hv_of_eq w₁, hv_of_eq w₂] at this
      exact Subtype.ext this
    calc treeContent c A
        ≤ ∑' w : 𝒲_max, c w.1 := iInf₂_le 𝒲_max hcov_max
      _ = ∑' w : 𝒲_max, (S w.1.toSet + resCap c S (v_of w).1) := by
          refine tsum_congr fun w ↦ ?_
          rw [← hv_of_eq w, hres_eq (v_of w).1, add_tsub_cancel_of_le (hS (w_of (v_of w).1))]
      _ = (∑' w : 𝒲_max, S w.1.toSet) + ∑' w : 𝒲_max, resCap c S (v_of w).1 := tsum_add
      _ ≤ S Set.univ + ∑' v : 𝒰, resCap c S v.1 :=
          add_le_add hS_sum (tsum_comp_le_tsum_of_injective hv_inj (fun v : 𝒰 ↦ resCap c S v.1))
  exact tsub_le_iff_left.mp htsub

private lemma exists_cantor_measure_le_of_isGdelta {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {c : CantorNode n → ℝ≥0∞}
    (hc_fin : ∀ v, c v ≠ ⊤) (_hc_anti : ∀ v a, c (v.child a) ≤ c v)
    {U : ℕ → Set (AnisoCantor n)} (hU : ∀ k, IsOpen (U k)) :
    ∃ μ : Measure (AnisoCantor n),
      IsFiniteMeasure μ ∧ μ (⋂ k : ℕ, U k)ᶜ = 0 ∧
      treeContent c (⋂ k : ℕ, U k) ≤ μ Set.univ ∧
      (∀ v : CantorNode n, μ v.toSet ≤ c v) := by
  classical
  let A : Set (AnisoCantor n) := ⋂ k : ℕ, U k
  have hA_meas : MeasurableSet A := MeasurableSet.iInter fun k ↦ (hU k).measurableSet
  have hstep_ex : ∀ S : Measure (AnisoCantor n), 0 < treeContent (resCap c S) A →
      ∃ μ : Measure (AnisoCantor n), IsFiniteMeasure μ ∧ μ Aᶜ = 0 ∧
        (2 : ℝ≥0∞)⁻¹ * treeContent (resCap c S) A ≤ μ Set.univ ∧
        (∀ v : CantorNode n, μ v.toSet ≤ resCap c S v) := fun S hpos ↦ by
    let c' := resCap c S
    have hc'_fin : ∀ v, c' v ≠ ⊤ := resCap_ne_top hc_fin S
    have hc'_anti : ∀ v a, c' (v.child a) ≤ c' v := resCap_anti c S
    have hfin : treeContent c' A ≠ ⊤ :=
      ne_top_of_le_ne_top (hc'_fin (CantorNode.root n)) (treeContent_le_root c' A)
    have ht_lt : (2 : ℝ≥0∞)⁻¹ * treeContent c' A < treeContent c' A := by
      simpa [mul_comm] using
        ENNReal.mul_lt_mul_right hpos.ne' hfin (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)
    obtain ⟨F, hF_comp, hFA, hFc⟩ :=
      exists_isCompact_subset_treeContent_ge hd hn hc'_fin hc'_anti hU ht_lt
    obtain ⟨μ, hμ_fin, hμ_Fc, hμ_ge, hμ_node⟩ :=
      exists_cantor_measure_le_of_isCompact hd hn hc'_fin hc'_anti hF_comp
    exact ⟨μ, hμ_fin, measure_mono_null (compl_subset_compl.mpr hFA) hμ_Fc,
      hFc.trans hμ_ge, hμ_node⟩
  let stepM : Measure (AnisoCantor n) → Measure (AnisoCantor n) := fun S ↦
    if h : (∀ v, S v.toSet ≤ c v) ∧ 0 < treeContent (resCap c S) A then
      Classical.choose (hstep_ex S h.2)
    else 0
  let S_seq : ℕ → Measure (AnisoCantor n) := Nat.rec 0 fun _ S ↦ S + stepM S
  let ν_seq : ℕ → Measure (AnisoCantor n) := fun k ↦ stepM (S_seq k)
  have hstep_Ac : ∀ S, stepM S Aᶜ = 0 := fun S ↦ by
    dsimp only [stepM]
    split_ifs with h
    · exact (Classical.choose_spec (hstep_ex S h.2)).2.1
    · simp
  have hS_inv : ∀ k : ℕ,
      (∀ v, S_seq k v.toSet ≤ c v) ∧ S_seq k Aᶜ = 0 ∧
      treeContent c A - S_seq k Set.univ ≤ ((2 : ℝ≥0∞)⁻¹) ^ k * c (CantorNode.root n) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ zero_le, by simp [S_seq], ?_⟩
      simp only [pow_zero, one_mul, S_seq]
      exact tsub_le_self.trans (treeContent_le_root c A)
    | succ k ih =>
      obtain ⟨ih_le, ih_Ac, ih_D⟩ := ih
      have hstep_prop : (∀ v, ν_seq k v.toSet ≤ resCap c (S_seq k) v) ∧
          (2 : ℝ≥0∞)⁻¹ * (treeContent c A - S_seq k Set.univ) ≤ ν_seq k Set.univ := by
        dsimp only [ν_seq, stepM]
        split_ifs with h
        · have hspec := Classical.choose_spec (hstep_ex (S_seq k) h.2)
          refine ⟨hspec.2.2.2, ?_⟩
          have hgap := treeContent_le_univ_add_resCap hd hn (S_seq k) ih_le A
          have hsub_le : treeContent c A - S_seq k Set.univ ≤ treeContent (resCap c (S_seq k)) A :=
            tsub_le_iff_left.mpr hgap
          exact (mul_le_mul_right hsub_le _).trans hspec.2.2.1
        · have hzero : treeContent (resCap c (S_seq k)) A = 0 := by
            by_contra hpos
            exact h ⟨ih_le, pos_iff_ne_zero.mpr hpos⟩
          have hgap := treeContent_le_univ_add_resCap hd hn (S_seq k) ih_le A
          rw [hzero, add_zero] at hgap
          have hD0 : treeContent c A - S_seq k Set.univ = 0 := tsub_eq_zero_of_le hgap
          simp [hD0]
      have hS1_eq : S_seq (k + 1) = S_seq k + ν_seq k := rfl
      refine ⟨fun v ↦ ?_, ?_, ?_⟩
      · rw [hS1_eq, add_apply]
        exact (add_le_add le_rfl (hstep_prop.1 v)).trans (add_resCap_le (ih_le v))
      · rw [hS1_eq, add_apply, ih_Ac, hstep_Ac (S_seq k), zero_add]
      · rw [hS1_eq, add_apply, tsub_add_eq_tsub_tsub]
        let D := treeContent c A - S_seq k Set.univ
        have hD_fin : D ≠ ⊤ := ne_top_of_le_ne_top (hc_fin (CantorNode.root n))
          (tsub_le_self.trans (treeContent_le_root c A))
        have hstep_le : D - ν_seq k Set.univ ≤ (2 : ℝ≥0∞)⁻¹ * D := by
          refine (tsub_le_tsub_left hstep_prop.2 D).trans_eq ?_
          calc D - (2 : ℝ≥0∞)⁻¹ * D
              = 1 * D - (2 : ℝ≥0∞)⁻¹ * D := by rw [one_mul]
            _ = (1 - (2 : ℝ≥0∞)⁻¹) * D := (ENNReal.sub_mul (fun _ _ ↦ hD_fin)).symm
            _ = (2 : ℝ≥0∞)⁻¹ * D := by
                rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from
                  ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm]
        calc D - ν_seq k Set.univ
            ≤ (2 : ℝ≥0∞)⁻¹ * D := hstep_le
          _ ≤ (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹) ^ k * c (CantorNode.root n)) :=
              mul_le_mul_right ih_D _
          _ = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * c (CantorNode.root n) := by
              rw [pow_succ', mul_assoc]
  have hS_sum : ∀ (k : ℕ) (E : Set (AnisoCantor n)),
      S_seq k E = ∑ j ∈ Finset.range k, ν_seq j E := fun k E ↦ by
    induction k with
    | zero => simp [S_seq]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      change (S_seq k + ν_seq k) E = _
      rw [add_apply]
  let μ : Measure (AnisoCantor n) := Measure.sum ν_seq
  have hμ_node : ∀ v : CantorNode n, μ v.toSet ≤ c v := fun v ↦ by
    rw [Measure.sum_apply _ v.measurableSet_toSet, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun k ↦ ?_
    rw [← hS_sum k v.toSet]
    exact (hS_inv k).1 v
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [← CantorNode.root_toSet n]
    exact (hμ_node (CantorNode.root n)).trans_lt (hc_fin (CantorNode.root n)).lt_top
  have hμ_Ac : μ Aᶜ = 0 := by
    rw [Measure.sum_apply _ hA_meas.compl]
    simp [ν_seq, hstep_Ac]
  have hμ_ge : treeContent c A ≤ μ Set.univ := by
    have hle_k : ∀ k : ℕ, treeContent c A ≤
        μ Set.univ + ((2 : ℝ≥0∞)⁻¹) ^ k * c (CantorNode.root n) := fun k ↦ by
      have hS_le : S_seq k Set.univ ≤ μ Set.univ := by
        rw [hS_sum k Set.univ, Measure.sum_apply _ MeasurableSet.univ]
        exact sum_le_tsum (Finset.range k)
      calc treeContent c A
          ≤ S_seq k Set.univ + (treeContent c A - S_seq k Set.univ) := le_add_tsub
        _ ≤ μ Set.univ + ((2 : ℝ≥0∞)⁻¹) ^ k * c (CantorNode.root n) :=
            add_le_add hS_le (hS_inv k).2.2
    have hpow_lim : Tendsto (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ k * c (CantorNode.root n))
        atTop (𝓝 (0 * c (CantorNode.root n))) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
        (Or.inr (hc_fin (CantorNode.root n)))
    have hadd_lim : Tendsto (fun k : ℕ ↦ μ Set.univ + ((2 : ℝ≥0∞)⁻¹) ^ k * c (CantorNode.root n))
        atTop (𝓝 (μ Set.univ + 0)) := by
      simpa using Tendsto.const_add (μ Set.univ) hpow_lim
    simpa using ge_of_tendsto hadd_lim (Eventually.of_forall hle_k)
  exact ⟨μ, hμ_fin, hμ_Ac, hμ_ge, hμ_node⟩

end CantorFrostman

/-! ### 3. Exact anisotropic Frostman measure on `[0, 1)^d` -/

section UnitCubeFrostman

/-- **Exact anisotropic Frostman measure on `[0, 1)^d`**: for `1 ≤ d`, `∀ i, 1 ≤ n i`, `0 ≤ s`,
and any compact `K₀ ⊆ EuclideanSpace ℝ (Fin d)`, there exists a finite Borel measure `ν` supported
on `K₀ ∩ halfOpenUnitCube d` such that `anisoContent n s (K₀ ∩ halfOpenUnitCube d) ≤ ν Set.univ`
and `ν (Q.toSet n) ≤ ENNReal.ofReal (Q.length ^ s)` for every `Q` with
`Q.toSet n ⊆ halfOpenUnitCube d`. -/
theorem exists_aniso_frostman_unitCube {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {s : ℝ} (hs : 0 ≤ s) {K₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hK₀ : IsCompact K₀) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d)),
      IsFiniteMeasure ν ∧
      ν (K₀ ∩ halfOpenUnitCube d)ᶜ = 0 ∧
      anisoContent n s (K₀ ∩ halfOpenUnitCube d) ≤ ν Set.univ ∧
      (∀ Q : AnisoBox d, Q.toSet n ⊆ halfOpenUnitCube d →
        ν (Q.toSet n) ≤ ENNReal.ofReal (Q.length ^ s)) := by
  classical
  let E₁ : Set (EuclideanSpace ℝ (Fin d)) := K₀ ∩ halfOpenUnitCube d
  have hunit_meas : MeasurableSet (halfOpenUnitCube d) := by
    let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
    have heq : halfOpenUnitCube d = e ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Ico (0 : ℝ) 1) := by
      ext x; simp [halfOpenUnitCube, e]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage e.continuous.measurable
  have hE₁_meas : MeasurableSet E₁ := hK₀.isClosed.measurableSet.inter hunit_meas
  let C : Set (AnisoCantor n) := (cantorEval n) ⁻¹' K₀
  have hC_closed : IsClosed C := hK₀.isClosed.preimage (continuous_cantorEval hn)
  obtain ⟨U, hU_open, hA_eq⟩ := exists_countable_isOpen_inter_goodSet_inter_closed hC_closed
  let A : Set (AnisoCantor n) := goodSet n ∩ C
  let c₀ : CantorNode n → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (v.toAnisoBox.length ^ s)
  have hc₀_fin : ∀ v, c₀ v ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hc₀_anti : ∀ v a, c₀ (v.child a) ≤ c₀ v := fun v a ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (AnisoBox.length_pos _).le ?_ hs)
    rw [(v.child a).toAnisoBox_length, v.toAnisoBox_length, v.child_level a]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hcontent_le : anisoContent n s E₁ ≤ treeContent c₀ A := by
    refine le_iInf₂ fun 𝒰 h𝒰 ↦ ?_
    let ℬ : Set (AnisoBox d) := CantorNode.toAnisoBox '' 𝒰
    have hE₁_cov : E₁ ⊆ ⋃ Q ∈ ℬ, Q.toSet n := fun x ⟨hxK, hxU⟩ ↦ by
      let y := cantorSection n x
      have hy_good : y ∈ goodSet n := cantorSection_mem_goodSet hn hxU
      have hy_C : y ∈ C := by
        change cantorEval n y ∈ K₀
        rwa [cantorEval_cantorSection hn hxU]
      obtain ⟨v, hv𝒰, hyv⟩ := mem_iUnion₂.mp (h𝒰 ⟨hy_good, hy_C⟩)
      exact mem_iUnion₂.mpr ⟨v.toAnisoBox, ⟨v, hv𝒰, rfl⟩, (cantorSection_mem_iff n v hxU).mp hyv⟩
    let f : 𝒰 → ℬ := fun ⟨v, hv⟩ ↦ ⟨v.toAnisoBox, v, hv, rfl⟩
    have hf : Function.Surjective f := fun ⟨Q, v, hv, hQ⟩ ↦ ⟨⟨v, hv⟩, Subtype.ext hQ⟩
    calc anisoContent n s E₁
        ≤ ∑' Q : ℬ, ENNReal.ofReal (Q.1.length ^ s) := iInf₂_le ℬ hE₁_cov
      _ ≤ ∑' v : 𝒰, c₀ v.1 :=
          tsum_le_tsum_of_surjective f hf (fun Q : ℬ ↦ ENNReal.ofReal (Q.1.length ^ s))
  obtain ⟨μ, hμ_fin, hμ_Ac, hμ_ge, hμ_node⟩ :=
    exists_cantor_measure_le_of_isGdelta hd hn hc₀_fin hc₀_anti hU_open
  rw [← hA_eq] at hμ_Ac hμ_ge
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.map (cantorEval n)
  have hcont : Measurable (cantorEval n) := (continuous_cantorEval hn).measurable
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.map_apply hcont MeasurableSet.univ, preimage_univ]
    exact measure_lt_top μ Set.univ⟩
  have hν_compl : ν E₁ᶜ = 0 := by
    rw [Measure.map_apply hcont hE₁_meas.compl]
    have hsub : (cantorEval n) ⁻¹' E₁ᶜ ⊆ Aᶜ := fun y hy ↦ by
      intro ⟨hy_good, hy_C⟩
      exact hy ⟨hy_C, cantorEval_mem_halfOpenUnitCube_of_mem_goodSet hn hy_good⟩
    exact measure_mono_null hsub hμ_Ac
  have hν_ge : anisoContent n s E₁ ≤ ν Set.univ := by
    rw [Measure.map_apply hcont MeasurableSet.univ, preimage_univ]
    exact hcontent_le.trans hμ_ge
  have hν_box : ∀ Q : AnisoBox d, Q.toSet n ⊆ halfOpenUnitCube d →
      ν (Q.toSet n) ≤ ENNReal.ofReal (Q.length ^ s) := fun Q hQ ↦ by
    obtain ⟨v, rfl⟩ := CantorNode.exists_toAnisoBox_eq_of_subset hd hn hQ
    rw [Measure.map_apply hcont (v.toAnisoBox.measurableSet_toSet n)]
    have hpre : (cantorEval n) ⁻¹' v.toAnisoBox.toSet n ⊆ v.toSet ∪ Aᶜ := fun y hy ↦ by
      by_cases hyA : y ∈ A
      · exact Or.inl ((cantorEval_mem_toSet_iff_of_mem_goodSet hn v hyA.1).mp hy)
      · exact Or.inr hyA
    calc μ ((cantorEval n) ⁻¹' v.toAnisoBox.toSet n)
        ≤ μ (v.toSet ∪ Aᶜ) := measure_mono hpre
      _ ≤ μ v.toSet + μ Aᶜ := measure_union_le _ _
      _ = μ v.toSet := by rw [hμ_Ac, add_zero]
      _ ≤ c₀ v := hμ_node v
  exact ⟨ν, hν_fin, hν_compl, hν_ge, hν_box⟩

end UnitCubeFrostman

end Papers.arxiv_2304_02882
