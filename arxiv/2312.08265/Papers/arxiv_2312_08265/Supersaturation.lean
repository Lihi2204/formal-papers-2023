module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, and Sam Spiro, "Clique Supersaturation",
arXiv:2312.08265 (2023), https://arxiv.org/abs/2312.08265, published in SIAM J. Discrete Math.
(2025), DOI https://doi.org/10.1137/24m1642172. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2312_08265.Defs
public import Papers.arxiv_2312_08265.Preliminaries

import PaperLib.Combinatorics.Hypergraph.MinDegreeCore
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Common Neighbors and Tree Clique Supersaturation (`arXiv:2312.08265`)

This module formalizes the common-neighbor lemma and tree clique supersaturation in Section 2 of
Dubroff–Gunby–Narayanan–Spiro, *Clique Supersaturation*
(`Temp_Clique_Supersaturation.tex`, `arXiv:2312.08265`,
SIAM J. Discrete Math. 2025) under standard Lean axioms inside
`namespace Papers.arxiv_2312_08265`:

- `common_neighbors_lower_bound` (`\label{lem:commonNeighbors}`, lines 254–260): any set `S`
  contained in `ℓ` cliques of size `r > #S` has at least `ℓ ^ (1 / (r - #S))` common neighbors.
- `tree_clique_supersaturation_lower` and `tree_clique_supersaturation_upper`
  (`\label{prop:trees}`, lines 223–227 and 271–285): for any finite tree `F` and `2 ≤ r < v(F)`,
  `k * n` copies of `K_r` (`k ≥ k₀`) force `Ω(k ^ ((v(F) - 1) / (r - 1)) * n)` copies of `F`,
  matched up to constants by disjoint unions of cliques of size `Θ(k ^ (1 / (r - 1)))` (`v(F) ≥ 3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08265

open Filter Finset SimpleGraph
open scoped Topology Asymptotics

/-! ### 1. Common Neighbors of Clique-Heavy Vertex Sets -/

section CommonNeighbors

private lemma rpow_natCast_rpow_inv {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    (x ^ d) ^ ((1 : ℝ) / (d : ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]

private lemma rpow_inv_rpow_natCast {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    (x ^ ((1 : ℝ) / (d : ℝ))) ^ d = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]

/-- **Common neighbors of a clique-heavy set**: if `S` is a set of
vertices in a finite simple graph `G` contained in at least `ℓ` cliques of size `r > #S`, then
there are at least `ℓ ^ (1 / (r - #S))` vertices adjacent to every vertex of `S`. -/
theorem common_neighbors_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {r ℓ : ℕ}
    (hr : S.card < r) (hℓ : ℓ ≤ ((G.cliqueFinset r).filter fun T ↦ S ⊆ T).card) :
    (ℓ : ℝ) ^ ((1 : ℝ) / ((r - S.card : ℕ) : ℝ)) ≤
      ((Finset.univ.filter fun v : V ↦ ∀ u ∈ S, G.Adj u v).card : ℝ) := by
  let N : Finset V := Finset.univ.filter fun v : V ↦ ∀ u ∈ S, G.Adj u v
  let ℱ : Finset (Finset V) := (G.cliqueFinset r).filter fun T ↦ S ⊆ T
  let d : ℕ := r - S.card
  have hd_pos : 0 < d := by omega
  have hsub_pow : ℱ.image (fun T ↦ T \ S) ⊆ N.powersetCard d := by
    intro R hR
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨hTclq, hST⟩ := Finset.mem_filter.mp hT
    have hTN := G.mem_cliqueFinset_iff.mp hTclq
    rw [Finset.mem_powersetCard]
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · obtain ⟨hvT, hvS⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun u hu ↦
        hTN.1 (hST hu) hvT fun heq ↦ hvS (heq ▸ hu)⟩
    · rw [Finset.card_sdiff_of_subset hST, hTN.2]
  have hinj : Set.InjOn (fun T : Finset V ↦ T \ S) (ℱ : Set (Finset V)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have hST₁ : S ⊆ T₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₁)).2
    have hST₂ : S ⊆ T₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₂)).2
    calc T₁ = T₁ \ S ∪ S := (Finset.sdiff_union_of_subset hST₁).symm
      _ = T₂ \ S ∪ S := by rw [heq]
      _ = T₂ := Finset.sdiff_union_of_subset hST₂
  have hcard_le : ℓ ≤ N.card.choose d := by
    calc ℓ ≤ ℱ.card := hℓ
      _ = (ℱ.image (fun T ↦ T \ S)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (N.powersetCard d).card := Finset.card_le_card hsub_pow
      _ = N.card.choose d := Finset.card_powersetCard d N
  have hchoose_le_pow : N.card.choose d ≤ N.card ^ d :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)).trans
      ((Nat.descFactorial_eq_factorial_mul_choose _ _).symm.trans_le (Nat.descFactorial_le_pow _ _))
  have hℓ_pow_real : (ℓ : ℝ) ≤ (N.card : ℝ) ^ d := by
    exact_mod_cast hcard_le.trans hchoose_le_pow
  calc (ℓ : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      ≤ ((N.card : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg ℓ) hℓ_pow_real (by positivity)
    _ = (N.card : ℝ) := rpow_natCast_rpow_inv (Nat.cast_nonneg N.card) hd_pos

private lemma degree_ge_rpow_of_mem_clique_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {r ℓ : ℕ} (hr : 2 ≤ r)
    (hℓ : ℓ ≤ ((G.cliqueFinset r).filter fun T ↦ ({v} : Finset V) ⊆ T).card) :
    (ℓ : ℝ) ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ (G.degree v : ℝ) := by
  have h := common_neighbors_lower_bound G {v} (by simp; omega) hℓ
  simp only [Finset.card_singleton] at h
  have hneigh :
      (Finset.univ.filter fun w : V ↦ ∀ u ∈ ({v} : Finset V), G.Adj u w) =
        G.neighborFinset v := by
    ext w; simp [SimpleGraph.mem_neighborFinset]
  rwa [hneigh, SimpleGraph.card_neighborFinset_eq_degree] at h

end CommonNeighbors

/-! ### 2. Clique Supersaturation for Trees -/

section TreeSupersaturation

private lemma exists_tree_peeling_equiv :
    ∀ (m : ℕ) {W : Type*} [Fintype W] (F : SimpleGraph W),
      F.IsTree → Fintype.card W = m →
      ∃ e : Fin m ≃ W,
        ∀ i : Fin m, 0 < i.val →
          ∃! j : Fin m, j.val < i.val ∧ F.Adj (e j) (e i)
  | 0, W, _, F, hF, hm => by
      have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hF.connected.nonempty
      omega
  | 1, W, _, F, _, hm => by
      refine ⟨(Fintype.equivFinOfCardEq hm).symm, fun i hi ↦ ?_⟩
      omega
  | m' + 2, W, _, F, hF, hm => by
      have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      classical
      obtain ⟨v, hdeg⟩ := hF.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, huv_adj, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
      have huv_ne : u ≠ v := huv_adj.symm.ne
      let F' : SimpleGraph ({v}ᶜ : Set W) := F.induce {v}ᶜ
      have hF' : F'.IsTree :=
        ⟨hF.connected.induce_compl_singleton_of_degree_eq_one hdeg, hF.isAcyclic.induce {v}ᶜ⟩
      have hcard' : Fintype.card ({v}ᶜ : Set W) = m' + 1 := by
        rw [Fintype.card_compl_set, hm]
        simp
      obtain ⟨e', he'⟩ := exists_tree_peeling_equiv (m' + 1) F' hF' hcard'
      let e : Fin (m' + 2) ≃ W :=
        { toFun := Fin.lastCases v (fun i ↦ (e' i).1)
          invFun := fun w ↦ if h : w = v then Fin.last (m' + 1) else (e'.symm ⟨w, h⟩).castSucc
          left_inv := Fin.lastCases (by simp) (fun i ↦ by
            have hne : (e' i).1 ≠ v := (e' i).2
            simp [hne])
          right_inv := fun w ↦ by
            by_cases h : w = v <;> simp [h] }
      refine ⟨e, fun i ↦ ?_⟩
      refine Fin.lastCases (fun _ ↦ ?_) (fun i' hi ↦ ?_) i
      · let j₀ : Fin (m' + 1) := e'.symm ⟨u, huv_ne⟩
        refine ⟨j₀.castSucc, ⟨j₀.isLt, ?_⟩, ?_⟩
        · have hej : e j₀.castSucc = u := by
            simp only [e, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
            exact congrArg Subtype.val (e'.apply_symm_apply ⟨u, huv_ne⟩)
          have hei : e (Fin.last (m' + 1)) = v := by simp [e]
          rw [hej, hei]; exact huv_adj.symm
        · refine Fin.lastCases (fun ⟨hlt, _⟩ ↦ absurd hlt (lt_irrefl _)) (fun j' ⟨_, hj'_adj⟩ ↦ ?_)
          simp only [e, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.lastCases_last] at hj'_adj
          have heq_u : (e' j').1 = u := hu_uniq _ hj'_adj.symm
          have heq_j₀ : e' j' = e' j₀ :=
            Subtype.ext (heq_u.trans (congrArg Subtype.val (e'.apply_symm_apply ⟨u, huv_ne⟩)).symm)
          exact congrArg Fin.castSucc (e'.injective heq_j₀)
      · have hi' : 0 < i'.val := hi
        obtain ⟨j₀, ⟨hj₀_lt, hj₀_adj⟩, hj₀_uniq⟩ := he' i' hi'
        refine ⟨j₀.castSucc, ⟨hj₀_lt, ?_⟩, ?_⟩
        · simp only [e, Equiv.coe_fn_mk, Fin.lastCases_castSucc]; exact hj₀_adj
        · refine Fin.lastCases ?_ (fun j' ⟨hj'_lt, hj'_adj⟩ ↦ ?_)
          · rintro ⟨hlt, _⟩; have := i'.isLt; simp at hlt; omega
          · simp only [e, Equiv.coe_fn_mk, Fin.lastCases_castSucc] at hj'_adj
            exact congrArg Fin.castSucc (hj₀_uniq j' ⟨hj'_lt, hj'_adj⟩)

private def PartialTreeEmb {W U : Type*} (F : SimpleGraph W) {m : ℕ} (e : Fin m ≃ W)
    (G' : SimpleGraph U) (k : ℕ) : Type _ :=
  {f : Fin k → U // Function.Injective f ∧
    ∀ (a b : Fin k) (ha : a.val < m) (hb : b.val < m),
      F.Adj (e ⟨a.val, ha⟩) (e ⟨b.val, hb⟩) → G'.Adj (f a) (f b)}

private lemma finite_partialTreeEmb {W U : Type*} [Finite U] (F : SimpleGraph W) {m : ℕ}
    (e : Fin m ≃ W) (G' : SimpleGraph U) (k : ℕ) : Finite (PartialTreeEmb F e G' k) :=
  Finite.of_injective (fun f : PartialTreeEmb F e G' k ↦ f.1) Subtype.val_injective

private lemma card_partialTreeEmb_ge {W U : Type*} [Fintype U]
    (F : SimpleGraph W) {m : ℕ} (e : Fin m ≃ W)
    (hpeel : ∀ i : Fin m, 0 < i.val → ∃! j : Fin m, j.val < i.val ∧ F.Adj (e j) (e i))
    (G' : SimpleGraph U) [DecidableRel G'.Adj] {D : ℕ} (hmD : m ≤ D)
    (hdeg : ∀ u : U, D ≤ G'.degree u) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      Fintype.card U * (D - m) ^ (k - 1) ≤ Nat.card (PartialTreeEmb F e G' k)
  | 0, hk1, _ => by omega
  | 1, _, h1m => by
      classical
      have heqv : PartialTreeEmb F e G' 1 ≃ U :=
        { toFun := fun f ↦ f.1 0
          invFun := fun u ↦ ⟨fun _ ↦ u, fun a b _ ↦ Subsingleton.elim a b,
            fun a b _ _ hadj ↦ by
              have hab : a = b := Subsingleton.elim a b; subst hab
              exact absurd hadj (F.loopless.irrefl _)⟩
          left_inv := fun f ↦ Subtype.ext (funext fun a ↦ by rw [Subsingleton.elim a 0])
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Nat.sub_self, pow_zero, mul_one]
  | k + 2, _, hk2m => by
      classical
      have ih := card_partialTreeEmb_ge F e hpeel G' hmD hdeg (k + 1) (by omega) (by omega)
      rw [show k + 1 - 1 = k by omega] at ih
      obtain ⟨j₀, ⟨hj₀_lt, hj₀_adj⟩, hj₀_uniq⟩ := hpeel ⟨k + 1, hk2m⟩ (by dsimp; omega)
      have hj₀_lt' : j₀.val < k + 1 := hj₀_lt
      let ExtSet (f : PartialTreeEmb F e G' (k + 1)) : Finset U :=
        G'.neighborFinset (f.1 ⟨j₀.val, hj₀_lt'⟩) \ Finset.univ.image f.1
      let step :
          (Σ f : PartialTreeEmb F e G' (k + 1), ExtSet f) → PartialTreeEmb F e G' (k + 2) :=
        fun ⟨f, y⟩ ↦
          ⟨Fin.snoc f.1 y.1,
            ⟨fun a b hab ↦ by
              induction a using Fin.lastCases with
              | last =>
                  induction b using Fin.lastCases with
                  | last => rfl
                  | cast b' =>
                      rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
                      exact absurd (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hab.symm⟩)
                        (Finset.mem_sdiff.mp y.2).2
              | cast a' =>
                  induction b using Fin.lastCases with
                  | last =>
                      rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
                      exact absurd (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, hab⟩)
                        (Finset.mem_sdiff.mp y.2).2
                  | cast b' =>
                      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
                      exact congrArg Fin.castSucc (f.2.1 hab),
            fun a b ha hb hadj ↦ by
              induction a using Fin.lastCases with
              | last =>
                  induction b using Fin.lastCases with
                  | last => exact absurd hadj (F.loopless.irrefl _)
                  | cast b' =>
                      rw [Fin.snoc_last, Fin.snoc_castSucc]
                      have hbeq : (⟨b'.val, hb⟩ : Fin m) = j₀ := hj₀_uniq _ ⟨b'.isLt, hadj.symm⟩
                      have hj_eq : (⟨j₀.val, hj₀_lt'⟩ : Fin (k + 1)) = b' :=
                        Fin.ext (congrArg Fin.val hbeq).symm
                      have hy_mem : y.1 ∈ G'.neighborFinset (f.1 b') := by
                        convert (Finset.mem_sdiff.mp y.2).1 using 2; exact congrArg f.1 hj_eq.symm
                      exact ((G'.mem_neighborFinset _ _).mp hy_mem).symm
              | cast a' =>
                  induction b using Fin.lastCases with
                  | last =>
                      rw [Fin.snoc_castSucc, Fin.snoc_last]
                      have haeq : (⟨a'.val, ha⟩ : Fin m) = j₀ := hj₀_uniq _ ⟨a'.isLt, hadj⟩
                      have hj_eq : (⟨j₀.val, hj₀_lt'⟩ : Fin (k + 1)) = a' :=
                        Fin.ext (congrArg Fin.val haeq).symm
                      have hy_mem : y.1 ∈ G'.neighborFinset (f.1 a') := by
                        convert (Finset.mem_sdiff.mp y.2).1 using 2; exact congrArg f.1 hj_eq.symm
                      exact (G'.mem_neighborFinset _ _).mp hy_mem
                  | cast b' =>
                      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                      exact f.2.2 a' b' ha hb hadj⟩⟩
      have hstep_inj : Function.Injective step := by
        rintro ⟨f₁, y₁⟩ ⟨f₂, y₂⟩ heq
        have hfun : (Fin.snoc f₁.1 y₁.1 : Fin (k + 2) → U) = Fin.snoc f₂.1 y₂.1 := by
          simpa only [step] using congrArg (fun z : PartialTreeEmb F e G' (k + 2) ↦ z.1) heq
        have hy_eq : y₁.1 = y₂.1 := by
          simpa only [Fin.snoc_last] using congrFun hfun (Fin.last (k + 1))
        have hf_eq : f₁ = f₂ := Subtype.ext (funext fun a ↦ by
          simpa only [Fin.snoc_castSucc] using congrFun hfun a.castSucc)
        subst hf_eq; exact congrArg (Sigma.mk f₁) (Subtype.ext hy_eq)
      have hext_card : ∀ f : PartialTreeEmb F e G' (k + 1), D - m ≤ (ExtSet f).card := by
        intro f
        have h1 : (G'.neighborFinset (f.1 ⟨j₀.val, hj₀_lt'⟩)).card -
            (Finset.univ.image f.1).card ≤ (ExtSet f).card := Finset.le_card_sdiff _ _
        have h2 : D ≤ (G'.neighborFinset (f.1 ⟨j₀.val, hj₀_lt'⟩)).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _
        have h3 : (Finset.univ.image f.1).card ≤ k + 1 := (Finset.card_image_le).trans (by simp)
        have hkD : k + 1 ≤ D := (by omega : k + 1 ≤ m).trans hmD
        omega
      have _ : Finite (PartialTreeEmb F e G' (k + 1)) := finite_partialTreeEmb F e G' (k + 1)
      have _ : Finite (PartialTreeEmb F e G' (k + 2)) := finite_partialTreeEmb F e G' (k + 2)
      let _ : Fintype (PartialTreeEmb F e G' (k + 1)) := Fintype.ofFinite _
      have hsig_card :
          Fintype.card U * (D - m) ^ (k + 1) ≤
            Nat.card (Σ f : PartialTreeEmb F e G' (k + 1), ExtSet f) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        calc Fintype.card U * (D - m) ^ (k + 1)
            = Fintype.card U * (D - m) ^ k * (D - m) := by ring
          _ ≤ Nat.card (PartialTreeEmb F e G' (k + 1)) * (D - m) := Nat.mul_le_mul_right _ ih
          _ = ∑ _f : PartialTreeEmb F e G' (k + 1), (D - m) := by
                rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ ∑ f : PartialTreeEmb F e G' (k + 1), Fintype.card (ExtSet f) :=
                Finset.sum_le_sum fun f _ ↦ (Fintype.card_coe _).symm ▸ hext_card f
      rw [show k + 2 - 1 = k + 1 by omega]
      exact hsig_card.trans (Nat.card_le_card_of_injective step hstep_inj)

private lemma card_injective_hom_ge_of_minDegree {W U : Type*} [Fintype W] [Fintype U]
    (F : SimpleGraph W) (hF : F.IsTree) (G' : SimpleGraph U)
    [DecidableRel G'.Adj] {D : ℕ} (hFD : Fintype.card W ≤ D)
    (hdeg : ∀ u : U, D ≤ G'.degree u) :
    Fintype.card U * (D - Fintype.card W) ^ (Fintype.card W - 1) ≤
      Nat.card {φ : F →g G' // Function.Injective φ} := by
  let m := Fintype.card W
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr hF.connected.nonempty
  obtain ⟨e, hpeel⟩ := exists_tree_peeling_equiv m F hF rfl
  have heqv : {φ : F →g G' // Function.Injective φ} ≃ PartialTreeEmb F e G' m :=
    { toFun := fun φ ↦
        ⟨fun i ↦ φ.1 (e i),
          ⟨φ.2.comp e.injective, fun a b _ _ hadj ↦ φ.1.map_rel hadj⟩⟩
      invFun := fun f ↦
        ⟨⟨fun w ↦ f.1 (e.symm w), fun {w₁ w₂} hadj ↦ by
            have hadj' : F.Adj (e ⟨(e.symm w₁).val, (e.symm w₁).isLt⟩)
                (e ⟨(e.symm w₂).val, (e.symm w₂).isLt⟩) := by
              simpa only [Fin.eta, Equiv.apply_symm_apply] using hadj
            exact f.2.2 _ _ _ _ hadj'⟩,
          f.2.1.comp e.symm.injective⟩
      left_inv := fun φ ↦ by ext w; simp
      right_inv := fun f ↦ by apply Subtype.ext; ext i; simp }
  rw [Nat.card_congr heqv]
  exact card_partialTreeEmb_ge F e hpeel G' hFD hdeg m hm_pos le_rfl

private lemma copyCount_induce_le {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) [Fintype S] (F : SimpleGraph W) :
    (G.induce S).copyCount F ≤ G.copyCount F := by
  classical
  let ι : G.induce S ↪g G := SimpleGraph.Embedding.induce (G := G) S
  let mapSub : (G.induce S).Subgraph → G.Subgraph := fun H ↦ H.map ι.toHom
  refine Finset.card_le_card_of_injOn mapSub (fun H hH ↦ ?_) (fun H₁ _ H₂ _ heq ↦ ?_)
  · obtain ⟨_, ⟨φ⟩⟩ := Finset.mem_filter.mp hH
    have hiso : H.coe ≃g (mapSub H).coe :=
      { toFun := fun x ↦ ⟨ι x.1, Set.mem_image_of_mem _ x.2⟩
        invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
        left_inv := fun x ↦
          Subtype.ext (ι.injective (Set.mem_image_of_mem (⇑ι.toHom) x.2).choose_spec.2)
        right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
        map_rel_iff' := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          simp only [Subgraph.coe_adj, Equiv.coe_fn_mk, Subgraph.map_adj, mapSub]
          exact ⟨fun ⟨a', b', hab, ha', hb'⟩ ↦ ι.injective ha' ▸ ι.injective hb' ▸ hab,
            fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩ }
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨φ.trans hiso⟩⟩
  · have hv : ∀ (A B : (G.induce S).Subgraph),
        mapSub A = mapSub B → ∀ u, u ∈ A.verts → u ∈ B.verts := fun A B hAB u hu ↦ by
      have hx : ι u ∈ (mapSub A).verts := ⟨u, hu, rfl⟩
      rw [hAB] at hx; obtain ⟨a, ha, h⟩ := hx; exact ι.injective h ▸ ha
    have ha : ∀ (A B : (G.induce S).Subgraph),
        mapSub A = mapSub B → ∀ u v, A.Adj u v → B.Adj u v := fun A B hAB u v huv ↦ by
      have hadj : (mapSub A).Adj (ι u) (ι v) := ⟨u, v, huv, rfl, rfl⟩
      rw [hAB] at hadj; obtain ⟨a, b, hab, ha', hb'⟩ := hadj
      exact ι.injective ha' ▸ ι.injective hb' ▸ hab
    ext u v
    · exact ⟨hv _ _ heq u, hv _ _ heq.symm u⟩
    · exact ⟨ha _ _ heq u v, ha _ _ heq.symm u v⟩

/-- **Tree clique supersaturation lower bound** (`\label{prop:trees}`, lower bound): for every
finite tree `F` and integer `r` with `2 ≤ r < v(F)`, there exist `k₀ > 0` and `c > 0` such that
every `n`-vertex graph `G` with `k * n` copies of `K_r` (`k ≥ k₀`) contains at least
`c * k ^ ((v(F) - 1) / (r - 1)) * n` unlabelled copies of `F`. -/
theorem tree_clique_supersaturation_lower {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hF : F.IsTree) {r : ℕ} (hr : 2 ≤ r) (hFr : r < Fintype.card W) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℝ),
        k₀ ≤ k →
        (cliqueCount G r : ℝ) = k * (n : ℝ) →
        c * k ^ (((Fintype.card W - 1 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) * (n : ℝ) ≤
          (G.copyCount F : ℝ) := by
  let m : ℕ := Fintype.card W
  have hm3 : 3 ≤ m := by omega
  let b : ℝ := ((m - 1 : ℕ) : ℝ) / ((m - r : ℕ) : ℝ)
  have hmr_pos : (0 : ℝ) < ((m - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - r)
  have hb_ge1 : 1 ≤ b := (one_le_div hmr_pos).mpr (by exact_mod_cast (by omega : m - r ≤ m - 1))
  have hb_pos : 0 < b := zero_lt_one.trans_le hb_ge1
  let p : ℝ := ((m - 1 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)
  let k₀ : ℝ := (2 : ℝ) ^ b * (2 * (m : ℝ)) ^ (r - 1)
  have hk₀_pos : 0 < k₀ := by positivity
  let c : ℝ := (m.factorial : ℝ)⁻¹ * (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (-b)) ^ p
  have hc_pos : 0 < c := by positivity
  refine ⟨k₀, hk₀_pos, c, hc_pos, fun n G k hk hclq ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  classical
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hk_pos : 0 < k := lt_of_lt_of_le hk₀_pos hk
  let H : Hypergraph (Fin n) :=
    { vertexSet := Set.univ
      edgeSet := (↑) '' (G.cliqueFinset r : Set (Finset (Fin n)))
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hH_ord : H.order = n := by rw [Hypergraph.order_def, Set.ncard_univ, Nat.card_fin]
  have hH_sz : H.size = cliqueCount G r := by
    rw [Hypergraph.size_def, Set.ncard_image_of_injective _ Finset.coe_injective,
      Set.ncard_coe_finset, cliqueCount_eq_card_cliqueFinset]
  have hH_ne : H.vertexSet.Nonempty := ⟨⟨0, hn_pos⟩, Set.mem_univ _⟩
  have hH_em : H.HasNonemptyEdges := by
    rintro _ ⟨T, hT, rfl⟩
    have hTcard : T.card = r := (G.mem_cliqueFinset_iff.mp (Finset.mem_coe.mp hT)).2
    exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  obtain ⟨S, -, hS_ne, hS_min⟩ := H.exists_induce_minDegree_ge hH_ne hH_em hb_ge1
  let S_fin : Finset (Fin n) := S.toFinset
  have hS_coe : (S_fin : Set (Fin n)) = S := Set.coe_toFinset S
  let s : ℕ := S_fin.card
  have hs_pos : 0 < s := Finset.card_pos.mpr (Finset.coe_nonempty.mp (hS_coe.symm ▸ hS_ne))
  have hs_le_n : s ≤ n := (Finset.card_le_univ S_fin).trans_eq (Fintype.card_fin n)
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hsR_le_nR : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n
  have hS_ord : (H.induce S).order = s := by
    rw [Hypergraph.order_def, Hypergraph.induce_vertexSet,
      Set.inter_eq_right.mpr (Set.subset_univ S), ← hS_coe, Set.ncard_coe_finset]
  let ℓ : ℝ := (2 : ℝ) ^ (-b) * ((s : ℝ) / (n : ℝ)) ^ (1 / b) * ((k * (n : ℝ)) / (s : ℝ))
  have hℓ_pos : 0 < ℓ := by positivity
  have hℓ_le_minDeg : ℓ ≤ ((H.induce S).minDegree : ℝ) := by
    rw [hS_ord, hH_ord, hH_sz, hclq] at hS_min; exact hS_min
  let G' : SimpleGraph S_fin := G.induce (S_fin : Set (Fin n))
  have hdeg_clq : ∀ v : S_fin,
      (H.induce S).minDegree ≤
        ((G'.cliqueFinset r).filter fun T' ↦ ({v} : Finset S_fin) ⊆ T').card := by
    intro v
    have hmin_le : (H.induce S).minDegree ≤ (H.induce S).degree v.1 :=
      (H.induce S).minDegree_le_degree ⟨Set.mem_univ _, Set.mem_toFinset.mp v.2⟩
    let incFin : Finset (Finset (Fin n)) :=
      (G.cliqueFinset r).filter fun T ↦ (T : Set (Fin n)) ⊆ S ∧ v.1 ∈ T
    have hdeg_eq : (H.induce S).degree v.1 = incFin.card := by
      rw [Hypergraph.degree_def, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective
        (incFin : Set (Finset (Fin n))) Finset.coe_injective]
      congr 1; ext e
      simp only [Hypergraph.mem_incEdges_iff, Hypergraph.mem_induce_edgeSet_iff, H,
        Set.mem_image, Finset.mem_coe, Finset.mem_filter, incFin]
      constructor
      · rintro ⟨⟨⟨T, hTr, hTe⟩, heS⟩, hv⟩
        subst hTe; exact ⟨T, ⟨hTr, heS, hv⟩, rfl⟩
      · rintro ⟨T, ⟨hTr, hTS, hvT⟩, rfl⟩
        exact ⟨⟨⟨T, hTr, rfl⟩, hTS⟩, hvT⟩
    let toSub : Finset (Fin n) → Finset S_fin := fun T ↦ Finset.univ.filter fun x : S_fin ↦ x.1 ∈ T
    have hsub_clq :
        incFin.image toSub ⊆ (G'.cliqueFinset r).filter fun T' ↦ ({v} : Finset S_fin) ⊆ T' := by
      intro T' hT'
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
      obtain ⟨hTr, hTS, hvT⟩ := Finset.mem_filter.mp hT
      have hTN := G.mem_cliqueFinset_iff.mp hTr
      rw [Finset.mem_filter, mem_cliqueFinset_iff, isNClique_iff]
      refine ⟨⟨fun x hx y hy hxy ↦ ?_, ?_⟩, ?_⟩
      · simp only [toSub, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact hTN.1 hx hy (Subtype.coe_ne_coe.mpr hxy)
      · have himg_eq : (toSub T).image Subtype.val = T := by
          ext z; simp only [toSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx,
            fun hz ↦ ⟨⟨z, Set.mem_toFinset.mpr (hTS hz)⟩, hz, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg_eq, hTN.2]
      · intro x hx; rw [Finset.mem_singleton] at hx; subst hx; simp [toSub, hvT]
    have hinj_sub : Set.InjOn toSub (incFin : Set (Finset (Fin n))) := by
      intro T₁ hT₁ T₂ hT₂ heq
      ext z; constructor
      · intro hz
        have hmem :
            (⟨z, Set.mem_toFinset.mpr ((Finset.mem_filter.mp hT₁).2.1 hz)⟩ : S_fin) ∈
              toSub T₁ := by simp [toSub, hz]
        rw [heq] at hmem; simpa [toSub] using hmem
      · intro hz
        have hmem :
            (⟨z, Set.mem_toFinset.mpr ((Finset.mem_filter.mp hT₂).2.1 hz)⟩ : S_fin) ∈
              toSub T₂ := by simp [toSub, hz]
        rw [← heq] at hmem; simpa [toSub] using hmem
    calc (H.induce S).minDegree ≤ (H.induce S).degree v.1 := hmin_le
      _ = incFin.card := hdeg_eq
      _ = (incFin.image toSub).card := (Finset.card_image_of_injOn hinj_sub).symm
      _ ≤ ((G'.cliqueFinset r).filter fun T' ↦ ({v} : Finset S_fin) ⊆ T').card :=
            Finset.card_le_card hsub_clq
  have h1b_eq : 1 / b = ((m - r : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := one_div_div _ _
  have hℓ_ge_2bk : (2 : ℝ) ^ (-b) * k ≤ ℓ := by
    have hrpow_ge1 : 1 ≤ ((s : ℝ) / (n : ℝ)) ^ (1 / b - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hsR_pos hnR_pos)
        ((div_le_one hnR_pos).mpr hsR_le_nR) (sub_nonpos.mpr (div_le_one_of_le₀ hb_ge1 hb_pos.le))
    have hsplit : ((s : ℝ) / (n : ℝ)) ^ (1 / b) * ((k * (n : ℝ)) / (s : ℝ)) =
        k * ((s : ℝ) / (n : ℝ)) ^ (1 / b - 1) := by
      rw [div_eq_mul_inv (k * (n : ℝ)) (s : ℝ), mul_comm (k * (n : ℝ)) _, ← mul_assoc,
        mul_assoc (((s : ℝ) / (n : ℝ)) ^ (1 / b)), mul_left_comm (s : ℝ)⁻¹ k (n : ℝ),
        mul_left_comm (((s : ℝ) / (n : ℝ)) ^ (1 / b)) k _]
      congr 1
      have hinv : (s : ℝ)⁻¹ * (n : ℝ) = ((s : ℝ) / (n : ℝ)) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, inv_div]; ring
      rw [hinv, ← Real.rpow_add (div_pos hsR_pos hnR_pos), sub_eq_add_neg]
    dsimp only [ℓ]; rw [mul_assoc, hsplit]
    calc (2 : ℝ) ^ (-b) * k = (2 : ℝ) ^ (-b) * (k * 1) := by ring
      _ ≤ (2 : ℝ) ^ (-b) * (k * ((s : ℝ) / (n : ℝ)) ^ (1 / b - 1)) := by gcongr
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hℓ_rpow_ge_2m : 2 * (m : ℝ) ≤ ℓ ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
    have h2b_cancel : (2 : ℝ) ^ (-b) * (2 : ℝ) ^ b = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    have hℓ_ge_pow : (2 * (m : ℝ)) ^ (r - 1) ≤ ℓ := by
      calc (2 * (m : ℝ)) ^ (r - 1) = (2 : ℝ) ^ (-b) * ((2 : ℝ) ^ b * (2 * (m : ℝ)) ^ (r - 1)) := by
            rw [← mul_assoc, h2b_cancel, one_mul]
        _ ≤ (2 : ℝ) ^ (-b) * k := by gcongr
        _ ≤ ℓ := hℓ_ge_2bk
    calc 2 * (m : ℝ) = ((2 * (m : ℝ)) ^ (r - 1)) ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) :=
          (rpow_natCast_rpow_inv (by positivity) (by omega : 0 < r - 1)).symm
      _ ≤ ℓ ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hℓ_ge_pow (by positivity)
  let D : ℕ := ⌈ℓ ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ))⌉₊
  have hD_ge_rpow : ℓ ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ (D : ℝ) := Nat.le_ceil _
  have hD_ge_2m : 2 * (m : ℝ) ≤ (D : ℝ) := hℓ_rpow_ge_2m.trans hD_ge_rpow
  have hm_le_D : m ≤ D := by
    have : (m : ℝ) ≤ (D : ℝ) := by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    exact_mod_cast this
  have hdeg_G' : ∀ v : S_fin, D ≤ G'.degree v := fun v ↦ Nat.ceil_le.mpr <|
    (Real.rpow_le_rpow hℓ_pos.le (hℓ_le_minDeg.trans (Nat.cast_le.mpr (hdeg_clq v)))
      (by positivity)).trans (degree_ge_rpow_of_mem_clique_filter G' v hr le_rfl)
  have hlab_ge : s * (D - m) ^ (m - 1) ≤ G'.labelledCopyCount F := by
    change S_fin.card * (D - m) ^ (m - 1) ≤ G'.labelledCopyCount F
    rw [← card_injective_hom_eq_labelledCopyCount, ← Fintype.card_coe S_fin]
    exact card_injective_hom_ge_of_minDegree F hF G' hm_le_D hdeg_G'
  have haut_le : Nat.card (F ≃g F) ≤ m.factorial := by
    let toPerm : (F ≃g F) → Equiv.Perm W := fun e ↦ e.toEquiv
    calc Nat.card (F ≃g F) ≤ Nat.card (Equiv.Perm W) :=
          Nat.card_le_card_of_injective toPerm fun _ _ h ↦ RelIso.ext (Equiv.congr_fun h)
      _ = m.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  have hcopy_nat : s * (D - m) ^ (m - 1) ≤ m.factorial * G.copyCount F := by
    calc s * (D - m) ^ (m - 1) ≤ G'.labelledCopyCount F := hlab_ge
      _ = Nat.card (F ≃g F) * G'.copyCount F := labelledCopyCount_eq_card_iso_mul_copyCount G' F
      _ ≤ m.factorial * G.copyCount F :=
            Nat.mul_le_mul haut_le (copyCount_induce_le G (S_fin : Set (Fin n)) F)
  have hcopy_real :
      (s : ℝ) * (((D : ℝ) - (m : ℝ)) ^ (m - 1)) ≤ (m.factorial : ℝ) * (G.copyCount F : ℝ) := by
    have hcast : ((s * (D - m) ^ (m - 1) : ℕ) : ℝ) ≤ ((m.factorial * G.copyCount F : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcopy_nat
    push_cast [Nat.cast_sub hm_le_D] at hcast; exact hcast
  have hDm_pow :
      (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ)) * ℓ ^ p ≤ ((D : ℝ) - (m : ℝ)) ^ (m - 1) := by
    have h1 : (ℓ ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) / 2) ^ (m - 1) ≤ ((D : ℝ) - (m : ℝ)) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (m - 1)
    have h2 : (ℓ ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) / 2) ^ (m - 1) =
        (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ)) * ℓ ^ p := by
      have hexp_p : ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) * ((m - 1 : ℕ) : ℝ) = p := by dsimp only [p]; ring
      rw [div_pow, ← Real.rpow_natCast (ℓ ^ _), ← Real.rpow_mul hℓ_pos.le, hexp_p,
        ← Real.rpow_natCast (2 : ℝ) (m - 1), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    exact h2 ▸ h1
  have h_final :
      (m.factorial : ℝ) * (c * k ^ p * (n : ℝ)) ≤ (m.factorial : ℝ) * (G.copyCount F : ℝ) := by
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
    have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
    have hsub_cast : ((m - r : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - ((r - 1 : ℕ) : ℝ) := by
      have hcast_eq : ((m - r + (r - 1) : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m - r + (r - 1) = m - 1)
      push_cast at hcast_eq; linarith
    have hexp_s : 1 + (1 / b) * p - p = 0 := by
      rw [h1b_eq, hsub_cast]; dsimp only [p]; field_simp; ring
    have hexp_n : p - (1 / b) * p = 1 := by
      rw [h1b_eq, hsub_cast]; dsimp only [p]; field_simp; ring
    have hs_all : (s : ℝ) * ℓ ^ p = ((2 : ℝ) ^ (-b)) ^ p * k ^ p * (n : ℝ) := by
      dsimp only [ℓ]
      have hsn_p :
          (((s : ℝ) / (n : ℝ)) ^ (1 / b)) ^ p =
            (s : ℝ) ^ ((1 / b) * p) * (n : ℝ) ^ (-((1 / b) * p)) := by
        rw [← Real.rpow_mul (by positivity), Real.div_rpow hsR_pos.le hnR_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hnR_pos.le]
      have hsp_inv :
          (k ^ p * (n : ℝ) ^ p) / (s : ℝ) ^ p = k ^ p * (n : ℝ) ^ p * (s : ℝ) ^ (-p) := by
        rw [div_eq_mul_inv, Real.rpow_neg hsR_pos.le]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), hsn_p,
        Real.div_rpow (by positivity) hsR_pos.le,
        Real.mul_rpow hk_pos.le hnR_pos.le, hsp_inv]
      have hs1 : (s : ℝ) * ((s : ℝ) ^ ((1 / b) * p) * (s : ℝ) ^ (-p)) =
          (s : ℝ) ^ (1 + (1 / b) * p - p) := by
        nth_rw 1 [← Real.rpow_one (s : ℝ)]
        rw [← Real.rpow_add hsR_pos, ← Real.rpow_add hsR_pos]; congr 1; ring
      have hn1 : (n : ℝ) ^ (-((1 / b) * p)) * (n : ℝ) ^ p = (n : ℝ) ^ (p - (1 / b) * p) := by
        rw [← Real.rpow_add hnR_pos]; congr 1; ring
      calc (s : ℝ) * (((2 : ℝ) ^ (-b)) ^ p *
              ((s : ℝ) ^ ((1 / b) * p) * (n : ℝ) ^ (-((1 / b) * p))) *
              (k ^ p * (n : ℝ) ^ p * (s : ℝ) ^ (-p)))
          = ((2 : ℝ) ^ (-b)) ^ p * k ^ p *
              ((s : ℝ) * ((s : ℝ) ^ ((1 / b) * p) * (s : ℝ) ^ (-p))) *
              ((n : ℝ) ^ (-((1 / b) * p)) * (n : ℝ) ^ p) := by ring
        _ = ((2 : ℝ) ^ (-b)) ^ p * k ^ p * (n : ℝ) := by
              rw [hs1, hn1, hexp_s, hexp_n, Real.rpow_zero, Real.rpow_one, mul_one]
    have hm_fac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    calc (m.factorial : ℝ) * (c * k ^ p * (n : ℝ))
        = (2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ)) * (((2 : ℝ) ^ (-b)) ^ p * k ^ p * (n : ℝ)) := by
            dsimp only [c]; field_simp [hm_fac_ne]
      _ = (s : ℝ) * ((2 : ℝ) ^ (-((m - 1 : ℕ) : ℝ)) * ℓ ^ p) := by rw [← hs_all]; ring
      _ ≤ (s : ℝ) * (((D : ℝ) - (m : ℝ)) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left hDm_pow hsR_pos.le
      _ ≤ (m.factorial : ℝ) * (G.copyCount F : ℝ) := hcopy_real
  exact le_of_mul_le_mul_left h_final (Nat.cast_pos.mpr (Nat.factorial_pos m))

private def disjointCliques (n m : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val / m = j.val / m ∧ i.val / m < n / m
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def cliqueBlock (n m q : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val / m = q

private lemma card_cliqueBlock {n m q : ℕ} (hm : 0 < m) (hq : q < n / m) :
    (cliqueBlock n m q).card = m := by
  have hqm_le : q * m + m ≤ n :=
    ((show q * m + m = (q + 1) * m by ring).trans_le (Nat.mul_le_mul_right m hq)).trans
      (Nat.div_mul_le_self n m)
  let emb : Fin m ↪ Fin n :=
    ⟨fun j ↦ ⟨q * m + j.val, by omega⟩, fun a b h ↦ by
      ext; have := congrArg Fin.val h; dsimp at this; omega⟩
  have hbij : cliqueBlock n m q = Finset.univ.map emb := by
    ext i
    simp only [cliqueBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.ext_iff]
    refine ⟨fun hi ↦ ⟨⟨i.val % m, Nat.mod_lt _ hm⟩, ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    · change q * m + i.val % m = i.val
      have hdiv := Nat.div_add_mod i.val m
      have hcomm : q * m = m * q := Nat.mul_comm q m
      rw [hi] at hdiv; omega
    · have hval : q * m + j.val = i.val := hj
      rw [← hval, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma cliqueCount_disjointCliques {n m r : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    cliqueCount (disjointCliques n m) r = (n / m) * m.choose r := by
  classical
  rw [cliqueCount_eq_card_cliqueFinset]
  have hpart :
      (disjointCliques n m).cliqueFinset r =
        (Finset.range (n / m)).biUnion fun q ↦ (cliqueBlock n m q).powersetCard r := by
    ext T; rw [mem_cliqueFinset_iff, isNClique_iff, Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨hclq, hcard⟩
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨x₁, hx₁, hx₁₀⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) x₀
      have hadj01 : (disjointCliques n m).Adj x₀ x₁ := hclq hx₀ hx₁ hx₁₀.symm
      refine ⟨x₀.val / m, Finset.mem_range.mpr hadj01.2.2, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩⟩
      intro y hy
      by_cases hyx₀ : y = x₀
      · subst hyx₀; simp [cliqueBlock]
      · have hadj := hclq hx₀ hy (Ne.symm hyx₀); simp [cliqueBlock, hadj.2.1.symm]
    · rintro ⟨q, hq, hT⟩
      rw [Finset.mem_range] at hq
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
      refine ⟨fun x hx y hy hxy ↦ ?_, hcard⟩
      have hxq : x.val / m = q := (Finset.mem_filter.mp (hsub hx)).2
      have hyq : y.val / m = q := (Finset.mem_filter.mp (hsub hy)).2
      exact ⟨hxy, hxq.trans hyq.symm, hxq ▸ hq⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.range (n / m) : Set ℕ)
        fun q ↦ (cliqueBlock n m q).powersetCard r := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT₁ hT₂
    obtain ⟨hsub₁, hcard⟩ := Finset.mem_powersetCard.mp hT₁
    obtain ⟨hsub₂, _⟩ := Finset.mem_powersetCard.mp hT₂
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    exact hne (((Finset.mem_filter.mp (hsub₁ hx)).2).symm.trans (Finset.mem_filter.mp (hsub₂ hx)).2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ q ∈ Finset.range (n / m), ((cliqueBlock n m q).powersetCard r).card = m.choose r :=
    fun q hq ↦ by rw [Finset.card_powersetCard, card_cliqueBlock hm (Finset.mem_range.mp hq)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma reachable_disjointCliques_eq_block {n m : ℕ} {x y : Fin n}
    (hr : (disjointCliques n m).Reachable x y) (hxy : x ≠ y) :
    x.val / m = y.val / m ∧ x.val / m < n / m := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact absurd rfl hxy
  | @cons u v z hadj rest ih =>
      by_cases hvz : v = z
      · subst hvz; exact ⟨hadj.2.1, hadj.2.2⟩
      · obtain ⟨hdiv, hlt⟩ := ih hvz; exact ⟨hadj.2.1.trans hdiv, hadj.2.2⟩

private lemma copyCount_disjointCliques_le {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hF : F.IsTree) (hW : 2 ≤ Fintype.card W) {n m : ℕ} (hm : 0 < m) :
    (disjointCliques n m).copyCount F ≤ (n / m) * m ^ Fintype.card W := by
  classical
  have hcopy_le_lab :
      (disjointCliques n m).copyCount F ≤ (disjointCliques n m).labelledCopyCount F := by
    rw [labelledCopyCount_eq_card_iso_mul_copyCount]
    have hfin : Finite (F ≃g F) :=
      Finite.of_injective (fun e : F ≃g F ↦ (e : W → W)) DFunLike.coe_injective
    exact Nat.le_mul_of_pos_left _ (Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, hfin⟩)
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₀, w₁, hw₀₁⟩ := exists_pair_ne W
  let toSigma :
      {φ : F →g disjointCliques n m // Function.Injective φ} →
        Σ q : Fin (n / m), (W → cliqueBlock n m q.1) := fun φ ↦
    have hb0 := reachable_disjointCliques_eq_block
      ((hF.connected w₀ w₁).map φ.1) (fun h ↦ hw₀₁ (φ.2 h))
    ⟨⟨(φ.1 w₀).val / m, hb0.2⟩, fun w ↦
      ⟨φ.1 w, by
        by_cases hww₀ : w = w₀
        · subst hww₀; simp [cliqueBlock]
        · have hbw := reachable_disjointCliques_eq_block
            ((hF.connected w₀ w).map φ.1) (Ne.symm fun h ↦ hww₀ (φ.2 h))
          simp [cliqueBlock, hbw.1.symm]⟩⟩
  have hinj : Function.Injective toSigma := fun φ₁ φ₂ heq ↦
    Subtype.ext (RelHom.ext fun w ↦
      congrArg (fun g : Σ q : Fin (n / m), (W → cliqueBlock n m q.1) ↦ (g.2 w).val) heq)
  have hlab_le :
      (disjointCliques n m).labelledCopyCount F ≤ (n / m) * m ^ Fintype.card W := by
    rw [← card_injective_hom_eq_labelledCopyCount]
    refine (Nat.card_le_card_of_injective toSigma hinj).trans_eq ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hterm : ∀ q : Fin (n / m),
        Fintype.card (W → cliqueBlock n m q.1) = m ^ Fintype.card W := fun q ↦ by
      rw [Fintype.card_fun, Fintype.card_coe, card_cliqueBlock hm q.isLt]
    simp [hterm]
  exact hcopy_le_lab.trans hlab_le

private lemma factorial_le_pow_pred {r : ℕ} (hr : 1 ≤ r) : r.factorial ≤ r ^ (r - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, r = d + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  subst hd; clear hr
  rw [Nat.add_sub_cancel]
  induction d with
  | zero => simp
  | succ d ih =>
      cases d with
      | zero => simp
      | succ d' =>
          rw [Nat.factorial_succ, pow_succ']
          exact Nat.mul_le_mul (by omega : d' + 2 + 1 ≤ d' + 1 + 1 + 1)
            (ih.trans (Nat.pow_le_pow_left (by omega) (d' + 1)))

/-- **Tightness construction for tree clique supersaturation** (`\label{prop:trees}`, upper bound):
for every finite tree `F` with `3 ≤ v(F)` and integer `2 ≤ r`, there exist `c₁ > 0` and `c₂ > 0`
such that for all `k ≥ 1` and `n` with `r ^ (r - 1) * k ≤ n ^ (r - 1)`, a disjoint union of
`⌊n / m⌋` cliques of size `m = Θ(k ^ (1 / (r - 1)))` satisfies `N(K_r, G) ≥ c₁ * k * n` and
`N(F, G) ≤ c₂ * k ^ ((v(F) - 1) / (r - 1)) * n`. -/
theorem tree_clique_supersaturation_upper {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hF : F.IsTree) (hW : 3 ≤ Fintype.card W) {r : ℕ} (hr : 2 ≤ r) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (k : ℝ) (n : ℕ),
        1 ≤ k →
        (r : ℝ) ^ (r - 1) * k ≤ (n : ℝ) ^ (r - 1) →
        ∃ G : SimpleGraph (Fin n),
          c₁ * k * (n : ℝ) ≤ (cliqueCount G r : ℝ) ∧
          (G.copyCount F : ℝ) ≤
            c₂ * k ^ (((Fintype.card W - 1 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) * (n : ℝ) := by
  let vF : ℕ := Fintype.card W
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  let c₁ : ℝ := 1 / (2 * (r : ℝ) ^ r)
  have hc₁_pos : 0 < c₁ := by positivity
  let c₂ : ℝ := ((r + 2 : ℝ) * (r.factorial : ℝ) ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ))) ^ (vF - 1)
  have hc₂_pos : 0 < c₂ := by positivity
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun k n hk hkn ↦ ?_⟩
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  let x : ℝ := ((r.factorial : ℝ) * k) ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ))
  have hx_ge1 : 1 ≤ x := by
    have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    exact Real.one_le_rpow (by nlinarith) (by positivity)
  let m : ℕ := max r ⌈x⌉₊
  have hr_le_m : r ≤ m := le_max_left r ⌈x⌉₊
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_le_n : m ≤ n := by
    refine max_le ?_ ?_
    · have hr_pow_le : (r : ℝ) ^ (r - 1) ≤ (n : ℝ) ^ (r - 1) :=
        ((mul_one _).symm.trans_le (by gcongr)).trans hkn
      have hr_le_nR : (r : ℝ) ≤ (n : ℝ) := by
        rw [← rpow_natCast_rpow_inv (by positivity : (0 : ℝ) ≤ r) (by omega : 0 < r - 1),
          ← rpow_natCast_rpow_inv (Nat.cast_nonneg n) (by omega : 0 < r - 1)]
        exact Real.rpow_le_rpow (by positivity) hr_pow_le (by positivity)
      exact_mod_cast hr_le_nR
    · refine Nat.ceil_le.mpr ?_
      have hfac_real : (r.factorial : ℝ) ≤ (r : ℝ) ^ (r - 1) := by
        exact_mod_cast factorial_le_pow_pred (by omega)
      have hfk_le : (r.factorial : ℝ) * k ≤ (n : ℝ) ^ (r - 1) :=
        (mul_le_mul_of_nonneg_right hfac_real hk_pos.le).trans hkn
      rw [← rpow_natCast_rpow_inv (Nat.cast_nonneg n) (by omega : 0 < r - 1)]
      exact Real.rpow_le_rpow (by positivity) hfk_le (by positivity)
  have hn_pos : 0 < n := lt_of_lt_of_le hm_pos hm_le_n
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hdiv_ge1 : 1 ≤ n / m := Nat.div_pos hm_le_n hm_pos
  have hdiv_lower : (n : ℝ) / (2 * (m : ℝ)) ≤ ((n / m : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n / m) * m := by
      have hlt := Nat.lt_mul_div_succ n hm_pos
      have : n / m + 1 ≤ 2 * (n / m) := by omega
      nlinarith
    have hcast : (n : ℝ) ≤ 2 * ((n / m : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]; linarith
  have hm_pow_ge : (r.factorial : ℝ) * k ≤ (m : ℝ) ^ (r - 1) := by
    rw [← rpow_inv_rpow_natCast (by positivity : (0 : ℝ) ≤ (r.factorial : ℝ) * k)
      (by omega : 0 < r - 1)]
    exact pow_le_pow_left₀ (by positivity)
      ((Nat.le_ceil x).trans (Nat.cast_le.mpr (le_max_right r ⌈x⌉₊))) (r - 1)
  have hm_le_rx : (m : ℝ) ≤ (r + 2 : ℝ) * x := by
    have hceil_le : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
      have h1 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      linarith
    have hr_le_rx : (r : ℝ) ≤ (r : ℝ) * x := by nlinarith
    have hmax : (m : ℝ) = max (r : ℝ) (⌈x⌉₊ : ℝ) := by dsimp only [m]; exact Nat.cast_max r ⌈x⌉₊
    rw [hmax]; exact max_le (by linarith) (by linarith)
  refine ⟨disjointCliques n m, ?_, ?_⟩
  · have hchoose_ge : (m : ℝ) ^ r ≤ ((r : ℝ) ^ r * (r.factorial : ℝ)) * (m.choose r : ℝ) := by
      have hprod : m ^ r ≤ r ^ r * m.descFactorial r := by
        have hm_pow : m ^ r = ∏ _j ∈ Finset.range r, m := by
          rw [Finset.prod_const, Finset.card_range]
        have hr_pow : r ^ r = ∏ _j ∈ Finset.range r, r := by
          rw [Finset.prod_const, Finset.card_range]
        rw [Nat.descFactorial_eq_prod_range, hm_pow, hr_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod fun j hj ↦ ?_
        have hjlt : j < r := Finset.mem_range.mp hj
        have hsub : m - j + j = m := Nat.sub_add_cancel (by omega)
        nlinarith
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
      have hcast : (m : ℝ) ^ r ≤ (r : ℝ) ^ r * ((r.factorial : ℝ) * (m.choose r : ℝ)) := by
        exact_mod_cast hprod
      linarith
    have hclq_eq : (cliqueCount (disjointCliques n m) r : ℝ) =
        ((n / m : ℕ) : ℝ) * (m.choose r : ℝ) := by
      rw [cliqueCount_disjointCliques hr hm_pos, Nat.cast_mul]
    rw [hclq_eq]
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have hden_pos : (0 : ℝ) < 2 * (r : ℝ) ^ r * (r.factorial : ℝ) := by positivity
    have h1 : (m : ℝ) ^ r / ((r : ℝ) ^ r * (r.factorial : ℝ)) ≤ (m.choose r : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : (m : ℝ) ^ r = (m : ℝ) * (m : ℝ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    calc c₁ * k * (n : ℝ)
        = (((r.factorial : ℝ) * k) * (n : ℝ)) / (2 * (r : ℝ) ^ r * (r.factorial : ℝ)) := by
            dsimp only [c₁]; field_simp [hfac_pos.ne']
      _ ≤ ((m : ℝ) ^ (r - 1) * (n : ℝ)) / (2 * (r : ℝ) ^ r * (r.factorial : ℝ)) := by gcongr
      _ = ((n : ℝ) / (2 * (m : ℝ))) * ((m : ℝ) ^ r / ((r : ℝ) ^ r * (r.factorial : ℝ))) := by
            rw [h2]; field_simp [hmR_pos.ne', hden_pos.ne']
      _ ≤ ((n / m : ℕ) : ℝ) * (m.choose r : ℝ) :=
            mul_le_mul hdiv_lower h1 (by positivity) (by positivity)
  · have hcopy_le : ((disjointCliques n m).copyCount F : ℝ) ≤
        ((n / m : ℕ) : ℝ) * (m : ℝ) ^ vF := by
      exact_mod_cast copyCount_disjointCliques_le F hF (by omega) hm_pos
    have hdiv_upper : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmR_pos]; exact_mod_cast Nat.div_mul_le_self n m
    have hpow_split : (m : ℝ) ^ vF = (m : ℝ) * (m : ℝ) ^ (vF - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ vF)]
    have hmvF : (m : ℝ) ^ (vF - 1) ≤
        c₂ * k ^ (((vF - 1 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
      calc (m : ℝ) ^ (vF - 1) ≤ ((r + 2 : ℝ) * x) ^ (vF - 1) :=
            pow_le_pow_left₀ hmR_pos.le hm_le_rx (vF - 1)
        _ = c₂ * k ^ (((vF - 1 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
            dsimp only [c₂, x]
            rw [Real.mul_rpow (by positivity) hk_pos.le, ← mul_assoc, mul_pow,
              ← Real.rpow_natCast (k ^ _), ← Real.rpow_mul hk_pos.le]
            congr 2; ring
    calc ((disjointCliques n m).copyCount F : ℝ)
        ≤ ((n / m : ℕ) : ℝ) * (m : ℝ) ^ vF := hcopy_le
      _ ≤ ((n : ℝ) / (m : ℝ)) * (m : ℝ) ^ vF := by gcongr
      _ = (m : ℝ) ^ (vF - 1) * (n : ℝ) := by rw [hpow_split]; field_simp [hmR_pos.ne']
      _ ≤ (c₂ * k ^ (((vF - 1 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ))) * (n : ℝ) := by gcongr

end TreeSupersaturation

end Papers.arxiv_2312_08265
