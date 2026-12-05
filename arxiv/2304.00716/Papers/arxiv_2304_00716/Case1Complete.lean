module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs", arXiv:2304.00716v2,
   https://arxiv.org/abs/2304.00716, DOI: https://doi.org/10.37236/12009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.ForbiddenL3
public import Papers.arxiv_2304_00716.LocalStructure
import Mathlib.Tactic.FinCases
import Papers.arxiv_2304_00716.CaseHelpers
import Papers.arxiv_2304_00716.ExtremalBounds
import Papers.arxiv_2304_00716.ExtremalPoly

/-!
# Section 4, Subcase 1.1(a): Complete Attachment Between $V_1$ and $N_{0,2}$

This module handles Subcase 1.1(a) of Section 4 in `arXiv:2304.00716v2`: when $N_{1,3} =
\varnothing$ and $Z_1$ is nonempty and joined completely to $N_{0,2}$, mixed attachments
$Z_0 \cup Z_2$ are ruled out via `adjSpectralRadius_subcase11Mixed_lt_sqrt`, $|Z_1| = 3$ is ruled
out via $\rho(G_6) < \rho(L_m)$, and $|Z_1| = 1$ yields $m \equiv 0 \pmod{3}$ and
$\mathrm{nonIsolatedInduce}\; G \simeq_g Y_m$.

## Source correspondence

* Section 4, Subcase 1.1 (`2023-11-29-non-bipartite_triangle-free.tex`, lines 1236–1267):
  `case1_subcase1_complete`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

/-- In the one-sided `5`-cycle partition around `f₀` (`N₁₃ = ∅`), if `Z₁` is nonempty and
completely joined to `N₀₂`, then `m % 3 = 0` and `nonIsolatedInduce G` is isomorphic to `graphYm m`
(and the remaining residue classes are impossible). -/
theorem case1_subcase1_complete {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G)
    (f₀ : SimpleGraph.cycleGraph 5 ↪g nonIsolatedInduce G)
    {N₀₂ Z₀ Z₁ Z₂ : Finset (nonIsolatedSet G)}
    (hN02_ne : N₀₂.Nonempty) (hZ1_ne : Z₁.Nonempty)
    (hZ1_le3 : Z₁.card ≤ 3) (hZ0_le3 : Z₀.card ≤ 3) (hZ2_le3 : Z₂.card ≤ 3)
    (hdis_fX : ∀ i : Fin 5, f₀ i ∉ N₀₂) (hdis_fZ0 : ∀ i : Fin 5, f₀ i ∉ Z₀)
    (hdis_fZ1 : ∀ i : Fin 5, f₀ i ∉ Z₁) (hdis_fZ2 : ∀ i : Fin 5, f₀ i ∉ Z₂)
    (hdis_XZ1 : Disjoint N₀₂ Z₁) (hdis_XZ0 : Disjoint N₀₂ Z₀) (hdis_XZ2 : Disjoint N₀₂ Z₂)
    (hdis_Z10 : Disjoint Z₁ Z₀) (hdis_Z12 : Disjoint Z₁ Z₂) (hdis_Z02 : Disjoint Z₀ Z₂)
    (hcov11 : ∀ w : nonIsolatedSet G,
      (∃ i : Fin 5, f₀ i = w) ∨ w ∈ N₀₂ ∨ w ∈ Z₁ ∨ w ∈ Z₀ ∨ w ∈ Z₂)
    (hX_S : ∀ x ∈ N₀₂, ∀ i : Fin 5, (nonIsolatedInduce G).Adj x (f₀ i) ↔ i = 0 ∨ i = 2)
    (hZ0_S : ∀ z ∈ Z₀, ∀ i : Fin 5, (nonIsolatedInduce G).Adj z (f₀ i) ↔ i = 0)
    (hZ1_S : ∀ z ∈ Z₁, ∀ i : Fin 5, (nonIsolatedInduce G).Adj z (f₀ i) ↔ i = 1)
    (hZ2_S : ∀ z ∈ Z₂, ∀ i : Fin 5, (nonIsolatedInduce G).Adj z (f₀ i) ↔ i = 2)
    (hXX : ∀ x₁ ∈ N₀₂, ∀ x₂ ∈ N₀₂, ¬ (nonIsolatedInduce G).Adj x₁ x₂)
    (hXZ1 : ∀ x ∈ N₀₂, ∀ z ∈ Z₁, (nonIsolatedInduce G).Adj x z)
    (hXZ0 : ∀ x ∈ N₀₂, ∀ z ∈ Z₀, ¬ (nonIsolatedInduce G).Adj x z)
    (hXZ2 : ∀ x ∈ N₀₂, ∀ z ∈ Z₂, ¬ (nonIsolatedInduce G).Adj x z)
    (hV1_indep : ∀ {x y : nonIsolatedSet G} {kx ky : Fin 5},
      (∀ i : Fin 5, f₀ i ≠ x) → (∀ i : Fin 5, f₀ i ≠ y) →
      (∀ i : Fin 5, (nonIsolatedInduce G).Adj x (f₀ i) ↔ i = kx) →
      (∀ i : Fin 5, (nonIsolatedInduce G).Adj y (f₀ i) ↔ i = ky) →
      ¬ (nonIsolatedInduce G).Adj x y) :
    (m % 3 = 0 → Nonempty (nonIsolatedInduce G ≃g graphYm m)) ∧
      (m % 3 = 1 → Nonempty (nonIsolatedInduce G ≃g graphTm m)) ∧
      (m % 3 = 2 → Nonempty (nonIsolatedInduce G ≃g graphLm m)) := by
  classical
  let H := nonIsolatedInduce G
  have hH_ext : IsSpectralExtremal m H := (isSpectralExtremal_nonIsolatedInduce_iff G m).mpr hG
  have hH_conn : H.Connected :=
    nonIsolatedInduce_connected_of_isSpectralExtremal hm_even (by omega) hG
  rcases (isTriangleFreeNonBipartiteOfSize_iff m H).mp
    ((isSpectralExtremal_iff m H).mp hH_ext).1 with ⟨hcf, _, hm_eq⟩
  have hZ1_ind : ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₁, ¬ H.Adj z₁ z₂ := fun z₁ h1 z₂ h2 ↦
    hV1_indep (fun i h ↦ hdis_fZ1 i (h ▸ h1)) (fun i h ↦ hdis_fZ1 i (h ▸ h2))
      (hZ1_S z₁ h1) (hZ1_S z₂ h2)
  have hZ0_ind : ∀ z₁ ∈ Z₀, ∀ z₂ ∈ Z₀, ¬ H.Adj z₁ z₂ := fun z₁ h1 z₂ h2 ↦
    hV1_indep (fun i h ↦ hdis_fZ0 i (h ▸ h1)) (fun i h ↦ hdis_fZ0 i (h ▸ h2))
      (hZ0_S z₁ h1) (hZ0_S z₂ h2)
  have hZ2_ind : ∀ z₁ ∈ Z₂, ∀ z₂ ∈ Z₂, ¬ H.Adj z₁ z₂ := fun z₁ h1 z₂ h2 ↦
    hV1_indep (fun i h ↦ hdis_fZ2 i (h ▸ h1)) (fun i h ↦ hdis_fZ2 i (h ▸ h2))
      (hZ2_S z₁ h1) (hZ2_S z₂ h2)
  have hZ10_no : ∀ z₁ ∈ Z₁, ∀ z₀ ∈ Z₀, ¬ H.Adj z₁ z₀ := fun z₁ h1 z₀ h0 ↦
    hV1_indep (fun i h ↦ hdis_fZ1 i (h ▸ h1)) (fun i h ↦ hdis_fZ0 i (h ▸ h0))
      (hZ1_S z₁ h1) (hZ0_S z₀ h0)
  have hZ12_no : ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₂, ¬ H.Adj z₁ z₂ := fun z₁ h1 z₂ h2 ↦
    hV1_indep (fun i h ↦ hdis_fZ1 i (h ▸ h1)) (fun i h ↦ hdis_fZ2 i (h ▸ h2))
      (hZ1_S z₁ h1) (hZ2_S z₂ h2)
  have hZ02_no : ∀ z₀ ∈ Z₀, ∀ z₂ ∈ Z₂, ¬ H.Adj z₀ z₂ := fun z₀ h0 z₂ h2 ↦
    hV1_indep (fun i h ↦ hdis_fZ0 i (h ▸ h0)) (fun i h ↦ hdis_fZ2 i (h ▸ h2))
      (hZ0_S z₀ h0) (hZ2_S z₂ h2)
  have hZ02_empty : Z₀ = ∅ ∧ Z₂ = ∅ := by
    by_contra hne
    have hk02 : 1 ≤ Z₀.card + Z₂.card := by
      by_contra! h0
      exact hne ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
    have hm_mix : m = (2 + Z₁.card) * (N₀₂.card + 1) + 3 + Z₀.card + Z₂.card := by
      have h2m := H.sum_degrees_eq_twice_card_edges
      let U : Finset (nonIsolatedSet G) := Finset.univ.image f₀
      have hU_dis : ∀ T : Finset (nonIsolatedSet G), (∀ i, f₀ i ∉ T) → Disjoint U T :=
        fun T hT ↦ Finset.disjoint_left.mpr fun w hw ↦ by
          rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩; exact hT i
      have huniv : (Finset.univ : Finset (nonIsolatedSet G)) = U ∪ (N₀₂ ∪ (Z₁ ∪ (Z₀ ∪ Z₂))) := by
        ext w; simp only [Finset.mem_univ, Finset.mem_union, true_iff, U, Finset.mem_image]
        rcases hcov11 w with ⟨i, rfl⟩ | h | h | h | h
        · exact .inl ⟨i, trivial, rfl⟩
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
      rw [huniv,
        Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hU_dis _ hdis_fX,
          Finset.disjoint_union_right.mpr ⟨hU_dis _ hdis_fZ1,
            Finset.disjoint_union_right.mpr ⟨hU_dis _ hdis_fZ0, hU_dis _ hdis_fZ2⟩⟩⟩),
        Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdis_XZ1,
          Finset.disjoint_union_right.mpr ⟨hdis_XZ0, hdis_XZ2⟩⟩),
        Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdis_Z10, hdis_Z12⟩),
        Finset.sum_union hdis_Z02, Finset.sum_image (fun _ _ _ _ h ↦ f₀.injective h)] at h2m
      have hdeg_X : ∀ x ∈ N₀₂, H.degree x = 2 + Z₁.card := fun x hx ↦ by
        rw [← H.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset x = insert (f₀ 0) (insert (f₀ 2) Z₁) := by
          ext w; simp only [H.mem_neighborFinset, Finset.mem_insert]; constructor
          · intro hw; rcases hcov11 w with ⟨i, rfl⟩ | hwX | hw1 | hw0 | hw2
            · rcases (hX_S x hx i).mp hw with rfl | rfl; exacts [.inl rfl, .inr (.inl rfl)]
            · exact absurd hw (hXX x hx w hwX)
            · exact .inr (.inr hw1)
            · exact absurd hw (hXZ0 x hx w hw0)
            · exact absurd hw (hXZ2 x hx w hw2)
          · rintro (rfl | rfl | hw1)
            · exact (hX_S x hx 0).mpr (.inl rfl)
            · exact (hX_S x hx 2).mpr (.inr rfl)
            · exact hXZ1 x hx w hw1
        rw [hset, Finset.card_insert_of_notMem
            (by simp [f₀.injective.ne (by decide : (0 : Fin 5) ≠ 2), hdis_fZ1 0]),
          Finset.card_insert_of_notMem (hdis_fZ1 2)]; omega
      have hdeg_Z1 : ∀ z ∈ Z₁, H.degree z = 1 + N₀₂.card := fun z hz ↦ by
        rw [← H.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset z = insert (f₀ 1) N₀₂ := by
          ext w; simp only [H.mem_neighborFinset, Finset.mem_insert]; constructor
          · intro hw; rcases hcov11 w with ⟨i, rfl⟩ | hwX | hw1 | hw0 | hw2
            · exact .inl (congrArg f₀ ((hZ1_S z hz i).mp hw))
            · exact .inr hwX
            · exact absurd hw (hZ1_ind z hz w hw1)
            · exact absurd hw (hZ10_no z hz w hw0)
            · exact absurd hw (hZ12_no z hz w hw2)
          · rintro (rfl | hwX)
            · exact (hZ1_S z hz 1).mpr rfl
            · exact (hXZ1 w hwX z hz).symm
        rw [hset, Finset.card_insert_of_notMem (hdis_fX 1)]; omega
      have hdeg_Z0 : ∀ z ∈ Z₀, H.degree z = 1 := fun z hz ↦ by
        rw [← H.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset z = {f₀ 0} := by
          ext w; simp only [H.mem_neighborFinset, Finset.mem_singleton]; constructor
          · intro hw; rcases hcov11 w with ⟨i, rfl⟩ | hwX | hw1 | hw0 | hw2
            · exact congrArg f₀ ((hZ0_S z hz i).mp hw)
            · exact absurd hw.symm (hXZ0 w hwX z hz)
            · exact absurd hw.symm (hZ10_no w hw1 z hz)
            · exact absurd hw (hZ0_ind z hz w hw0)
            · exact absurd hw (hZ02_no z hz w hw2)
          · rintro rfl; exact (hZ0_S z hz 0).mpr rfl
        rw [hset, Finset.card_singleton]
      have hdeg_Z2 : ∀ z ∈ Z₂, H.degree z = 1 := fun z hz ↦ by
        rw [← H.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset z = {f₀ 2} := by
          ext w; simp only [H.mem_neighborFinset, Finset.mem_singleton]; constructor
          · intro hw; rcases hcov11 w with ⟨i, rfl⟩ | hwX | hw1 | hw0 | hw2
            · exact congrArg f₀ ((hZ2_S z hz i).mp hw)
            · exact absurd hw.symm (hXZ2 w hwX z hz)
            · exact absurd hw.symm (hZ12_no w hw1 z hz)
            · exact absurd hw.symm (hZ02_no w hw0 z hz)
            · exact absurd hw (hZ2_ind z hz w hw2)
          · rintro rfl; exact (hZ2_S z hz 2).mpr rfl
        rw [hset, Finset.card_singleton]
      have hdeg_f0 : H.degree (f₀ 0) = 2 + N₀₂.card + Z₀.card := by
        rw [← H.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset (f₀ 0) = ({f₀ 1, f₀ 4} ∪ (N₀₂ ∪ Z₀)) := by
          ext w; simp only [H.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]; constructor
          · intro hw; rcases hcov11 w with ⟨i, rfl⟩ | hwX | hw1 | hw0 | hw2
            · fin_cases i <;> first
                | exact absurd (f₀.map_rel_iff.mp hw) (by decide)
                | exact .inl (.inl rfl) | exact .inl (.inr rfl)
            · exact .inr (.inl hwX)
            · exact absurd ((hZ1_S w hw1 0).mp hw.symm) (by decide)
            · exact .inr (.inr hw0)
            · exact absurd ((hZ2_S w hw2 0).mp hw.symm) (by decide)
          · rintro ((rfl | rfl) | (hwX | hw0))
            · exact f₀.map_rel_iff.mpr (by decide)
            · exact f₀.map_rel_iff.mpr (by decide)
            · exact ((hX_S w hwX 0).mpr (.inl rfl)).symm
            · exact ((hZ0_S w hw0 0).mpr rfl).symm
        rw [hset, Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_left]; intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> simp [hdis_fX, hdis_fZ0]),
          Finset.card_union_of_disjoint hdis_XZ0,
          Finset.card_pair (f₀.injective.ne (by decide))]; omega
      have hdeg_f1 : H.degree (f₀ 1) = 2 + Z₁.card := by
        rw [← H.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset (f₀ 1) = ({f₀ 0, f₀ 2} ∪ Z₁) := by
          ext w; simp only [H.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]; constructor
          · intro hw; rcases hcov11 w with ⟨i, rfl⟩ | hwX | hw1 | hw0 | hw2
            · fin_cases i <;> first
                | exact absurd (f₀.map_rel_iff.mp hw) (by decide)
                | exact .inl (.inl rfl) | exact .inl (.inr rfl)
            · exact absurd ((hX_S w hwX 1).mp hw.symm) (by decide)
            · exact .inr hw1
            · exact absurd ((hZ0_S w hw0 1).mp hw.symm) (by decide)
            · exact absurd ((hZ2_S w hw2 1).mp hw.symm) (by decide)
          · rintro ((rfl | rfl) | hw1)
            · exact f₀.map_rel_iff.mpr (by decide)
            · exact f₀.map_rel_iff.mpr (by decide)
            · exact ((hZ1_S w hw1 1).mpr rfl).symm
        rw [hset, Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_left]; intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> simp [hdis_fZ1]),
          Finset.card_pair (f₀.injective.ne (by decide))]
      have hdeg_f2 : H.degree (f₀ 2) = 2 + N₀₂.card + Z₂.card := by
        rw [← H.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset (f₀ 2) = ({f₀ 1, f₀ 3} ∪ (N₀₂ ∪ Z₂)) := by
          ext w; simp only [H.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]; constructor
          · intro hw; rcases hcov11 w with ⟨i, rfl⟩ | hwX | hw1 | hw0 | hw2
            · fin_cases i <;> first
                | exact absurd (f₀.map_rel_iff.mp hw) (by decide)
                | exact .inl (.inl rfl) | exact .inl (.inr rfl)
            · exact .inr (.inl hwX)
            · exact absurd ((hZ1_S w hw1 2).mp hw.symm) (by decide)
            · exact absurd ((hZ0_S w hw0 2).mp hw.symm) (by decide)
            · exact .inr (.inr hw2)
          · rintro ((rfl | rfl) | (hwX | hw2))
            · exact f₀.map_rel_iff.mpr (by decide)
            · exact f₀.map_rel_iff.mpr (by decide)
            · exact ((hX_S w hwX 2).mpr (.inr rfl)).symm
            · exact ((hZ2_S w hw2 2).mpr rfl).symm
        rw [hset, Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_left]; intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> simp [hdis_fX, hdis_fZ2]),
          Finset.card_union_of_disjoint hdis_XZ2,
          Finset.card_pair (f₀.injective.ne (by decide))]; omega
      have hdeg_f3 : H.degree (f₀ 3) = 2 := by
        rw [← H.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset (f₀ 3) = {f₀ 2, f₀ 4} := by
          ext w; simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hw; rcases hcov11 w with ⟨i, rfl⟩ | hwX | hw1 | hw0 | hw2
            · fin_cases i <;> first
                | exact absurd (f₀.map_rel_iff.mp hw) (by decide)
                | exact .inl rfl | exact .inr rfl
            · exact absurd ((hX_S w hwX 3).mp hw.symm) (by decide)
            · exact absurd ((hZ1_S w hw1 3).mp hw.symm) (by decide)
            · exact absurd ((hZ0_S w hw0 3).mp hw.symm) (by decide)
            · exact absurd ((hZ2_S w hw2 3).mp hw.symm) (by decide)
          · rintro (rfl | rfl) <;> exact f₀.map_rel_iff.mpr (by decide)
        rw [hset, Finset.card_pair (f₀.injective.ne (by decide))]
      have hdeg_f4 : H.degree (f₀ 4) = 2 := by
        rw [← H.card_neighborFinset_eq_degree]
        have hset : H.neighborFinset (f₀ 4) = {f₀ 3, f₀ 0} := by
          ext w; simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hw; rcases hcov11 w with ⟨i, rfl⟩ | hwX | hw1 | hw0 | hw2
            · fin_cases i <;> first
                | exact absurd (f₀.map_rel_iff.mp hw) (by decide)
                | exact .inl rfl | exact .inr rfl
            · exact absurd ((hX_S w hwX 4).mp hw.symm) (by decide)
            · exact absurd ((hZ1_S w hw1 4).mp hw.symm) (by decide)
            · exact absurd ((hZ0_S w hw0 4).mp hw.symm) (by decide)
            · exact absurd ((hZ2_S w hw2 4).mp hw.symm) (by decide)
          · rintro (rfl | rfl) <;> exact f₀.map_rel_iff.mpr (by decide)
        rw [hset, Finset.card_pair (f₀.injective.ne (by decide))]
      rw [Fin.sum_univ_five, hdeg_f0, hdeg_f1, hdeg_f2, hdeg_f3, hdeg_f4,
        Finset.sum_congr rfl hdeg_X, Finset.sum_congr rfl hdeg_Z1,
        Finset.sum_congr rfl hdeg_Z0, Finset.sum_congr rfl hdeg_Z2,
        Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const, hm_eq] at h2m
      simp only [smul_eq_mul] at h2m
      nlinarith
    have hlt := adjSpectralRadius_subcase11Mixed_lt_sqrt hH_conn f₀ f₀.injective
      (Finset.card_pos.mpr hN02_ne) (Finset.card_pos.mpr hZ1_ne) hZ1_le3 hZ0_le3 hZ2_le3 hk02
      (fun i w hw ↦ fun h ↦ hdis_fX i (h ▸ hw)) (fun i w hw ↦ fun h ↦ hdis_fZ1 i (h ▸ hw))
      (fun i w hw ↦ fun h ↦ hdis_fZ0 i (h ▸ hw)) (fun i w hw ↦ fun h ↦ hdis_fZ2 i (h ▸ hw))
      hdis_XZ1 hdis_XZ0 hdis_XZ2 hdis_Z10 hdis_Z12 hdis_Z02 hcov11
      (fun i j ↦ f₀.map_rel_iff) hX_S hZ1_S hZ0_S hZ2_S hXX hXZ1 hXZ0 hXZ2
      hZ1_ind hZ10_no hZ12_no hZ0_ind hZ02_no hZ2_ind hm_mix hm
    exact hlt.not_gt (isSpectralExtremal_spectral_window hm_even hm hH_ext).1
  obtain ⟨hZ0_e, hZ2_e⟩ := hZ02_empty
  let u : Fin 4 → nonIsolatedSet G := ![f₀ 0, f₀ 2, f₀ 3, f₀ 4]
  have hu : Function.Injective u := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [u] at hab <;> first
      | rfl | exact absurd (f₀.injective hab) (by decide)
  let B : Finset (nonIsolatedSet G) := insert (f₀ 1) N₀₂
  have hdis_uB : ∀ a, u a ∉ B := fun a h ↦ by
    rcases Finset.mem_insert.mp h with h1 | hX
    · fin_cases a <;> exact absurd (f₀.injective h1) (by decide)
    · fin_cases a <;> exact hdis_fX _ hX
  have hdis_uZ1 : ∀ a, u a ∉ Z₁ := fun a h ↦ by fin_cases a <;> exact hdis_fZ1 _ h
  have hdis_BZ1 : Disjoint B Z₁ := Finset.disjoint_insert_left.mpr ⟨hdis_fZ1 1, hdis_XZ1⟩
  have hcovB : ∀ w, (∃ a : Fin 4, u a = w) ∨ w ∈ B ∨ w ∈ Z₁ := fun w ↦ by
    rcases hcov11 w with ⟨i, rfl⟩ | hX | h1 | h0 | h2
    · fin_cases i
      · exact .inl ⟨0, rfl⟩
      · exact .inr (.inl (Finset.mem_insert_self _ _))
      · exact .inl ⟨1, rfl⟩
      · exact .inl ⟨2, rfl⟩
      · exact .inl ⟨3, rfl⟩
    · exact .inr (.inl (Finset.mem_insert_of_mem hX))
    · exact .inr (.inr h1)
    · exact absurd h0 (by rw [hZ0_e]; simp)
    · exact absurd h2 (by rw [hZ2_e]; simp)
  have hB_u : ∀ x ∈ B, ∀ a : Fin 4, H.Adj x (u a) ↔ a = 0 ∨ a = 1 := fun x hx a ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxX
    · fin_cases a <;> dsimp [u] <;> rw [f₀.map_rel_iff] <;> decide
    · fin_cases a <;> dsimp [u] <;> rw [hX_S x hxX] <;> decide
  have hBB : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y := fun x hx y hy hadj ↦
    not_tri hcf ((hB_u x hx 0).mpr (.inl rfl)) ((hB_u y hy 0).mpr (.inl rfl)).symm hadj
  have hBZ1 : ∀ x ∈ B, ∀ z ∈ Z₁, H.Adj x z := fun x hx z hz ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxX
    · exact ((hZ1_S z hz 1).mpr rfl).symm
    · exact hXZ1 x hxX z hz
  have hZ1_u : ∀ z ∈ Z₁, ∀ a : Fin 4, ¬ H.Adj z (u a) := fun z hz a hadj ↦ by
    fin_cases a <;> dsimp [u] at hadj <;> exact absurd ((hZ1_S z hz _).mp hadj) (by decide)
  have hdeg_Z1 : ∀ z ∈ Z₁, H.degree z = B.card := fun z hz ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset z = B := by
      ext w; rw [H.mem_neighborFinset]; constructor
      · intro hw; rcases hcovB w with ⟨a, rfl⟩ | hwB | hw1
        · exact absurd hw (hZ1_u z hz a)
        · exact hwB
        · exact absurd hw (hZ1_ind z hz w hw1)
      · intro hwB; exact (hBZ1 w hwB z hz).symm
    rw [hset]
  have hdeg_u : ∀ a : Fin 4, H.degree (u a) = if a = 0 ∨ a = 1 then B.card + 1 else 2 := by
    have h0 : H.degree (u 0) = B.card + 1 := by
      rw [← H.card_neighborFinset_eq_degree]
      have hset : H.neighborFinset (u 0) = insert (u 3) B := by
        ext w; rw [H.mem_neighborFinset, Finset.mem_insert]; constructor
        · intro hw; rcases hcovB w with ⟨b, rfl⟩ | hwB | hw1
          · fin_cases b <;> dsimp [u] at hw ⊢ <;> first
              | exact absurd (f₀.map_rel_iff.mp hw) (by decide) | exact .inl rfl
          · exact .inr hwB
          · exact absurd hw.symm (hZ1_u w hw1 0)
        · rintro (rfl | hwB)
          · exact f₀.map_rel_iff.mpr (by decide)
          · exact ((hB_u w hwB 0).mpr (.inl rfl)).symm
      rw [hset, Finset.card_insert_of_notMem (hdis_uB 3)]
    have h1 : H.degree (u 1) = B.card + 1 := by
      rw [← H.card_neighborFinset_eq_degree]
      have hset : H.neighborFinset (u 1) = insert (u 2) B := by
        ext w; rw [H.mem_neighborFinset, Finset.mem_insert]; constructor
        · intro hw; rcases hcovB w with ⟨b, rfl⟩ | hwB | hw1
          · fin_cases b <;> dsimp [u] at hw ⊢ <;> first
              | exact absurd (f₀.map_rel_iff.mp hw) (by decide) | exact .inl rfl
          · exact .inr hwB
          · exact absurd hw.symm (hZ1_u w hw1 1)
        · rintro (rfl | hwB)
          · exact f₀.map_rel_iff.mpr (by decide)
          · exact ((hB_u w hwB 1).mpr (.inr rfl)).symm
      rw [hset, Finset.card_insert_of_notMem (hdis_uB 2)]
    have h2 : H.degree (u 2) = 2 := by
      rw [← H.card_neighborFinset_eq_degree]
      have hset : H.neighborFinset (u 2) = {u 1, u 3} := by
        ext w; rw [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; constructor
        · intro hw; rcases hcovB w with ⟨b, rfl⟩ | hwB | hw1
          · fin_cases b <;> dsimp [u] at hw ⊢ <;> first
              | exact absurd (f₀.map_rel_iff.mp hw) (by decide) | exact .inl rfl | exact .inr rfl
          · exact absurd ((hB_u w hwB 2).mp hw.symm) (by decide)
          · exact absurd hw.symm (hZ1_u w hw1 2)
        · rintro (rfl | rfl) <;> exact f₀.map_rel_iff.mpr (by decide)
      rw [hset, Finset.card_pair (hu.ne (by decide))]
    have h3 : H.degree (u 3) = 2 := by
      rw [← H.card_neighborFinset_eq_degree]
      have hset : H.neighborFinset (u 3) = {u 0, u 2} := by
        ext w; rw [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; constructor
        · intro hw; rcases hcovB w with ⟨b, rfl⟩ | hwB | hw1
          · fin_cases b <;> dsimp [u] at hw ⊢ <;> first
              | exact absurd (f₀.map_rel_iff.mp hw) (by decide) | exact .inl rfl | exact .inr rfl
          · exact absurd ((hB_u w hwB 3).mp hw.symm) (by decide)
          · exact absurd hw.symm (hZ1_u w hw1 3)
        · rintro (rfl | rfl) <;> exact f₀.map_rel_iff.mpr (by decide)
      rw [hset, Finset.card_pair (hu.ne (by decide))]
    intro a; fin_cases a
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have hdeg_B : ∀ x ∈ B, H.degree x = 2 + Z₁.card := fun x hx ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset x = insert (u 0) (insert (u 1) Z₁) := by
      ext w; simp only [H.mem_neighborFinset, Finset.mem_insert]; constructor
      · intro hw; rcases hcovB w with ⟨a, rfl⟩ | hwB | hw1
        · rcases (hB_u x hx a).mp hw with rfl | rfl; exacts [.inl rfl, .inr (.inl rfl)]
        · exact absurd hw (hBB x hx w hwB)
        · exact .inr (.inr hw1)
      · rintro (rfl | rfl | hw1)
        · exact (hB_u x hx 0).mpr (.inl rfl)
        · exact (hB_u x hx 1).mpr (.inr rfl)
        · exact hBZ1 x hx w hw1
    rw [hset, Finset.card_insert_of_notMem
        (by simp [hu.ne (by decide : (0 : Fin 4) ≠ 1), hdis_uZ1 0]),
      Finset.card_insert_of_notMem (hdis_uZ1 1)]; omega
  have hB_sum : ∑ x ∈ B, H.degree x = 2 * B.card + ∑ z ∈ Z₁, H.degree z := by
    rw [Finset.sum_congr rfl hdeg_B, Finset.sum_congr rfl hdeg_Z1, Finset.sum_const,
      Finset.sum_const]
    simp only [smul_eq_mul]; ring
  have hm_card :=
    card_edgeFinset_of_blowup_pendant u hu hdis_uB hdis_uZ1 hdis_BZ1 hcovB hdeg_u hB_sum
  rw [hm_eq, Finset.sum_congr rfl hdeg_Z1, Finset.sum_const, smul_eq_mul] at hm_card
  have hZ1_pos : 1 ≤ Z₁.card := Finset.card_pos.mpr hZ1_ne
  have hZ1_odd : Z₁.card % 2 = 1 := by
    have hm2 : m % 2 = 0 := Nat.even_iff.mp hm_even
    have hmul : (Z₁.card * B.card) % 2 = 1 := by omega
    rw [Nat.mul_mod] at hmul
    rcases Nat.mod_two_eq_zero_or_one Z₁.card with h | h <;> simp [h] at hmul ⊢
  have hZ1_13 : Z₁.card = 1 ∨ Z₁.card = 3 := by omega
  rcases hZ1_13 with hZ1_1 | hZ1_3
  · rw [hZ1_1, one_mul] at hm_card
    have hm_mod0 : m % 3 = 0 := by omega
    have hB_card : B.card = (m - 3) / 3 := by omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hZ1_1
    let eP : Z₁ ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨z₀, by rw [hz₀]; exact Finset.mem_singleton_self z₀⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
          rw [hz₀, Finset.mem_singleton] at hz; exact hz.symm)
        right_inv := fun ⟨⟩ ↦ rfl }
    have hiso : H ≃g graphYm m := isoBlowupC5 u hu (B.equivFinOfCardEq hB_card) eP hdis_uB
      hdis_uZ1 hdis_BZ1 hcovB
      (fun a b ↦ by
        fin_cases a <;> fin_cases b <;> dsimp [u] <;>
          rw [f₀.map_rel_iff, graphYm_adj] <;> dsimp only <;> decide)
      (fun a b ↦ by rw [H.adj_comm, hB_u b.1 b.2 a]; simp)
      (fun a p ↦ by rw [H.adj_comm]; simp [hZ1_u p.1 p.2 a])
      (fun b₁ b₂ ↦ by simp [hBB b₁.1 b₁.2 b₂.1 b₂.2])
      (fun b p ↦ by simp [hBZ1 b.1 b.2 p.1 p.2])
      (fun p₁ p₂ ↦ by simp [hZ1_ind p₁.1 p₁.2 p₂.1 p₂.2])
    exact ⟨fun _ ↦ ⟨hiso⟩, fun h1 ↦ by omega, fun h2 ↦ by omega⟩
  · exfalso
    rw [hZ1_3] at hm_card
    have hm_mod5 : m % 5 = 3 := by omega
    have hB_card : B.card = (m - 3) / 5 := by omega
    have hiso : H ≃g graphG6 m := isoBlowupC5 u hu (B.equivFinOfCardEq hB_card)
      (Z₁.equivFinOfCardEq hZ1_3) hdis_uB hdis_uZ1 hdis_BZ1 hcovB
      (fun a b ↦ by
        fin_cases a <;> fin_cases b <;> dsimp [u] <;>
          rw [f₀.map_rel_iff, graphG6_adj] <;> dsimp only <;> decide)
      (fun a b ↦ by rw [H.adj_comm, hB_u b.1 b.2 a]; simp)
      (fun a p ↦ by rw [H.adj_comm]; simp [hZ1_u p.1 p.2 a])
      (fun b₁ b₂ ↦ by simp [hBB b₁.1 b₁.2 b₂.1 b₂.2])
      (fun b p ↦ by simp [hBZ1 b.1 b.2 p.1 p.2])
      (fun p₁ p₂ ↦ by simp [hZ1_ind p₁.1 p₁.2 p₂.1 p₂.2])
    have hlt := adjSpectralRadius_graphG6_lt_graphLm hm_even hm_mod5 (by omega)
    rw [← hiso.adjSpectralRadius_eq] at hlt
    exact hlt.not_ge (hH_ext.adjSpectralRadius_le (graphLm m)
      (graphLm_isTriangleFreeNonBipartiteOfSize hm_even (by omega)))

end Papers.arxiv_2304_00716
