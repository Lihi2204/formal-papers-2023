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
public import Papers.arxiv_2304_00716.LocalStructure
import Mathlib.Tactic.FinCases
import Papers.arxiv_2304_00716.CaseHelpers
import Papers.arxiv_2304_00716.ExtremalBounds
import Papers.arxiv_2304_00716.ExtremalPoly
import Papers.arxiv_2304_00716.ForbiddenDefs

/-!
# Section 4, Subcase 1.1(b): Pendant-Vertex Attachment Analysis

This module handles Subcase 1.1(b) of Section 4 in `arXiv:2304.00716v2`: when $N_{1,3} =
\varnothing$ and no edges join $Z_1$ to $N_{0,2}$, every vertex of $V_1 = Z_0 \cup Z_1 \cup Z_2$ is
a degree-$1$ pendant on $S$. By `not_two_pendant_hosts`, at most one host $Z_c$ is nonempty:
* $Z_0 \ne \varnothing$ or $Z_2 \ne \varnothing$ forces $|Z_c| \in \{1, 3\}$; $|Z_c| = 3$ gives
  $G_4$ ($\rho(G_4) < \rho(L_m)$), while $|Z_c| = 1$ gives $L_m$, forcing $m \equiv 2 \pmod{3}$
  via `lem_Lm_lt_Ym` and `lem_Lm_lt_Tm`.
* $Z_0 = Z_2 = \varnothing$ yields $G_2$ ($|Z_1| = 1$) or $G_5$ ($|Z_1| = 3$), both strictly
  below $\rho(L_m)$.

## Source correspondence

* Section 4, Subcase 1.1 (`2023-11-29-non-bipartite_triangle-free.tex`, lines 1209–1236):
  `case1_subcase1_pendant`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

private lemma handle_pendant_u0 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G)
    (f' : SimpleGraph.cycleGraph 5 ↪g nonIsolatedInduce G)
    (X P : Finset (nonIsolatedSet G))
    (hdisX : ∀ i : Fin 5, f' i ∉ X) (hdisP : ∀ i : Fin 5, f' i ∉ P) (hdisXP : Disjoint X P)
    (hPle3 : P.card ≤ 3)
    (hcovP : ∀ w : nonIsolatedSet G, (∃ i : Fin 5, f' i = w) ∨ w ∈ X ∨ w ∈ P)
    (hXS' : ∀ x ∈ X, ∀ i : Fin 5, (nonIsolatedInduce G).Adj x (f' i) ↔ i = 0 ∨ i = 2)
    (hXX' : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ (nonIsolatedInduce G).Adj x₁ x₂)
    (hPnb : ∀ p ∈ P, ∀ w : nonIsolatedSet G, (nonIsolatedInduce G).Adj p w ↔ w = f' 0) :
    (m % 3 = 0 → Nonempty (nonIsolatedInduce G ≃g graphYm m)) ∧
      (m % 3 = 1 → Nonempty (nonIsolatedInduce G ≃g graphTm m)) ∧
      (m % 3 = 2 → Nonempty (nonIsolatedInduce G ≃g graphLm m)) := by
  classical
  let H := nonIsolatedInduce G
  have hH_ext : IsSpectralExtremal m H := (isSpectralExtremal_nonIsolatedInduce_iff G m).mpr hG
  rcases (isTriangleFreeNonBipartiteOfSize_iff m H).mp
    ((isSpectralExtremal_iff m H).mp hH_ext).1 with ⟨_, _, hm_eq⟩
  have hm_p0 : m = 5 + 2 * X.card + P.card := by
    let U : Finset (nonIsolatedSet G) := Finset.univ.image f'
    have hU_dis : ∀ T, (∀ i, f' i ∉ T) → Disjoint U T := fun T hT ↦
      Finset.disjoint_left.mpr fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩; exact hT i
    have huniv : (Finset.univ : Finset (nonIsolatedSet G)) = U ∪ (X ∪ P) := by
      ext w; simp only [Finset.mem_univ, Finset.mem_union, true_iff, U, Finset.mem_image]
      rcases hcovP w with ⟨i, rfl⟩ | h | h
      · exact .inl ⟨i, trivial, rfl⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have h2m := H.sum_degrees_eq_twice_card_edges
    rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr
        ⟨hU_dis _ hdisX, hU_dis _ hdisP⟩),
      Finset.sum_union hdisXP, Finset.sum_image (fun _ _ _ _ h ↦ f'.injective h)] at h2m
    have hdeg_P : ∀ p ∈ P, H.degree p = 1 := fun p hp ↦ by
      rw [← H.card_neighborFinset_eq_degree]
      have : H.neighborFinset p = {f' 0} := by
        ext w; rw [H.mem_neighborFinset, Finset.mem_singleton]; exact hPnb p hp w
      rw [this, Finset.card_singleton]
    have hdeg_X : ∀ x ∈ X, H.degree x = 2 := fun x hx ↦ by
      rw [← H.card_neighborFinset_eq_degree]
      have hset : H.neighborFinset x = {f' 0, f' 2} := by
        ext w; simp only [H.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]; constructor
        · intro hw; rcases hcovP w with ⟨i, rfl⟩ | hwX | hwP
          · rcases (hXS' x hx i).mp hw with rfl | rfl; exacts [.inl rfl, .inr rfl]
          · exact absurd hw (hXX' x hx w hwX)
          · exact absurd ((hPnb w hwP x).mp hw.symm) (fun h ↦ hdisX 0 (h ▸ hx))
        · rintro (rfl | rfl)
          · exact (hXS' x hx 0).mpr (.inl rfl)
          · exact (hXS' x hx 2).mpr (.inr rfl)
      rw [hset, Finset.card_pair (f'.injective.ne (by decide))]
    have hdeg_f0 : H.degree (f' 0) = 2 + X.card + P.card := by
      rw [← H.card_neighborFinset_eq_degree]
      have hset : H.neighborFinset (f' 0) = ({f' 1, f' 4} ∪ (X ∪ P)) := by
        ext w; simp only [H.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; constructor
        · intro hw; rcases hcovP w with ⟨i, rfl⟩ | hwX | hwP
          · fin_cases i <;> first
              | exact absurd (f'.map_rel_iff.mp hw) (by decide)
              | exact .inl (.inl rfl) | exact .inl (.inr rfl)
          · exact .inr (.inl hwX)
          · exact .inr (.inr hwP)
        · rintro ((rfl | rfl) | (hwX | hwP))
          · exact f'.map_rel_iff.mpr (by decide)
          · exact f'.map_rel_iff.mpr (by decide)
          · exact ((hXS' w hwX 0).mpr (.inl rfl)).symm
          · exact ((hPnb w hwP (f' 0)).mpr rfl).symm
      rw [hset, Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [hdisX, hdisP]),
        Finset.card_union_of_disjoint hdisXP,
        Finset.card_pair (f'.injective.ne (by decide))]; omega
    have hdeg_f2 : H.degree (f' 2) = 2 + X.card := by
      rw [← H.card_neighborFinset_eq_degree]
      have hset : H.neighborFinset (f' 2) = ({f' 1, f' 3} ∪ X) := by
        ext w; simp only [H.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; constructor
        · intro hw; rcases hcovP w with ⟨i, rfl⟩ | hwX | hwP
          · fin_cases i <;> first
              | exact absurd (f'.map_rel_iff.mp hw) (by decide)
              | exact .inl (.inl rfl) | exact .inl (.inr rfl)
          · exact .inr hwX
          · exact absurd (f'.injective ((hPnb w hwP (f' 2)).mp hw.symm)) (by decide)
        · rintro ((rfl | rfl) | hwX)
          · exact f'.map_rel_iff.mpr (by decide)
          · exact f'.map_rel_iff.mpr (by decide)
          · exact ((hXS' w hwX 2).mpr (.inr rfl)).symm
      rw [hset, Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [hdisX]),
        Finset.card_pair (f'.injective.ne (by decide))]
    have hdeg_other : ∀ i : Fin 5, i = 1 ∨ i = 3 ∨ i = 4 → H.degree (f' i) = 2 := fun i hi ↦ by
      rw [← H.card_neighborFinset_eq_degree]
      have hset : H.neighborFinset (f' i) = {f' (i - 1), f' (i + 1)} := by
        ext w; simp only [H.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]; constructor
        · intro hw; rcases hcovP w with ⟨j, rfl⟩ | hwX | hwP
          · have hadj := f'.map_rel_iff.mp hw; rw [SimpleGraph.cycleGraph_adj] at hadj
            rcases hadj with h | h
            · left; exact congrArg f' (by rw [← h]; abel)
            · right; exact congrArg f' (by rw [← h]; abel)
          · rcases hi with rfl | rfl | rfl <;> exact absurd ((hXS' w hwX _).mp hw.symm) (by decide)
          · have heq := f'.injective ((hPnb w hwP (f' i)).mp hw.symm)
            rcases hi with rfl | rfl | rfl <;> exact absurd heq (by decide)
        · rintro (rfl | rfl)
          · exact f'.map_rel_iff.mpr (by rw [SimpleGraph.cycleGraph_adj]; left; abel)
          · exact f'.map_rel_iff.mpr (by rw [SimpleGraph.cycleGraph_adj]; right; abel)
      rw [hset, Finset.card_pair (f'.injective.ne (by rcases hi with rfl | rfl | rfl <;> decide))]
    rw [Fin.sum_univ_five, hdeg_f0, hdeg_other 1 (.inl rfl), hdeg_f2,
      hdeg_other 3 (.inr (.inl rfl)), hdeg_other 4 (.inr (.inr rfl)),
      Finset.sum_congr rfl hdeg_X, Finset.sum_congr rfl hdeg_P,
      Finset.sum_const, Finset.sum_const, hm_eq] at h2m
    simp only [smul_eq_mul] at h2m; omega
  have hP_13 : P.card = 1 ∨ P.card = 3 := by rcases hm_even with ⟨r, hr⟩; omega
  rcases hP_13 with hP1 | hP3
  · obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hP1
    let eP : P ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨p₀, by rw [hp₀]; exact Finset.mem_singleton_self p₀⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
          rw [hp₀, Finset.mem_singleton] at hz; exact hz.symm)
        right_inv := fun ⟨⟩ ↦ rfl }
    have hiso : H ≃g graphLm m := isoSkTwoPendant (by omega) f' (by omega) eP hdisX hdisP
      hdisXP hcovP hXS' hXX' hPnb (graphLm_adj_inl_inl m) (graphLm_adj_inl_inr m)
      (graphLm_adj_inr_inr m)
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun _ ↦ ⟨hiso⟩⟩
    · exfalso
      have hlt := lem_Lm_lt_Ym hm_even (by omega) ⟨m / 3, by omega, by omega⟩
      rw [← hiso.adjSpectralRadius_eq] at hlt
      exact hlt.not_ge (hH_ext.adjSpectralRadius_le (graphYm m)
        (graphYm_isTriangleFreeNonBipartiteOfSize (by omega) (by omega)))
    · exfalso
      have hlt := lem_Lm_lt_Tm hm_even (by omega) ⟨(m - 1) / 3, by omega, by omega⟩
      rw [← hiso.adjSpectralRadius_eq] at hlt
      exact hlt.not_ge (hH_ext.adjSpectralRadius_le (graphTm m)
        (graphTm_isTriangleFreeNonBipartiteOfSize (by omega) h1))
  · exfalso
    have hiso : H ≃g graphG4 m := isoSkTwoPendant (by omega) f' (by omega)
      (P.equivFinOfCardEq hP3) hdisX hdisP hdisXP hcovP hXS' hXX' hPnb
      (graphG4_adj_inl_inl m) (graphG4_adj_inl_inr m) (graphG4_adj_inr_inr m)
    have hlt := adjSpectralRadius_graphG4_lt_graphLm hm_even (by omega)
    rw [← hiso.adjSpectralRadius_eq] at hlt
    exact hlt.not_ge (hH_ext.adjSpectralRadius_le (graphLm m)
      (graphLm_isTriangleFreeNonBipartiteOfSize hm_even (by omega)))

/-- In the one-sided `5`-cycle partition around `f₀` (`N₁₃ = ∅`), if no edges join `N₀₂` to
`Z₁`, then `m % 3 = 2` and `nonIsolatedInduce G` is isomorphic to `graphLm m` (and the other
residue classes are impossible). -/
theorem case1_subcase1_pendant {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G)
    (f₀ : SimpleGraph.cycleGraph 5 ↪g nonIsolatedInduce G)
    {N₀₂ Z₀ Z₁ Z₂ : Finset (nonIsolatedSet G)}
    (hZ0_le3 : Z₀.card ≤ 3) (hZ1_le3 : Z₁.card ≤ 3) (hZ2_le3 : Z₂.card ≤ 3)
    (hdis_fX : ∀ i : Fin 5, f₀ i ∉ N₀₂) (hdis_fZ0 : ∀ i : Fin 5, f₀ i ∉ Z₀)
    (hdis_fZ1 : ∀ i : Fin 5, f₀ i ∉ Z₁) (hdis_fZ2 : ∀ i : Fin 5, f₀ i ∉ Z₂)
    (hdis_XZ1 : Disjoint N₀₂ Z₁) (hdis_XZ0 : Disjoint N₀₂ Z₀) (hdis_XZ2 : Disjoint N₀₂ Z₂)
    (hcov11 : ∀ w : nonIsolatedSet G,
      (∃ i : Fin 5, f₀ i = w) ∨ w ∈ N₀₂ ∨ w ∈ Z₁ ∨ w ∈ Z₀ ∨ w ∈ Z₂)
    (hX_S : ∀ x ∈ N₀₂, ∀ i : Fin 5, (nonIsolatedInduce G).Adj x (f₀ i) ↔ i = 0 ∨ i = 2)
    (hZ0_S : ∀ z ∈ Z₀, ∀ i : Fin 5, (nonIsolatedInduce G).Adj z (f₀ i) ↔ i = 0)
    (hZ1_S : ∀ z ∈ Z₁, ∀ i : Fin 5, (nonIsolatedInduce G).Adj z (f₀ i) ↔ i = 1)
    (hZ2_S : ∀ z ∈ Z₂, ∀ i : Fin 5, (nonIsolatedInduce G).Adj z (f₀ i) ↔ i = 2)
    (hXX : ∀ x₁ ∈ N₀₂, ∀ x₂ ∈ N₀₂, ¬ (nonIsolatedInduce G).Adj x₁ x₂)
    (hXZ0 : ∀ x ∈ N₀₂, ∀ z ∈ Z₀, ¬ (nonIsolatedInduce G).Adj x z)
    (hXZ1_no : ∀ x ∈ N₀₂, ∀ z ∈ Z₁, ¬ (nonIsolatedInduce G).Adj x z)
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
  have hZ_pendant : ∀ (c : Fin 5) (Z : Finset (nonIsolatedSet G)),
      (Z = Z₀ ∧ c = 0) ∨ (Z = Z₁ ∧ c = 1) ∨ (Z = Z₂ ∧ c = 2) →
      ∀ z ∈ Z, ∀ w, H.Adj z w ↔ w = f₀ c := fun c Z hZc z hz w ↦ by
    have hzf : ∀ i, f₀ i ≠ z := by
      rcases hZc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun i h ↦ hdis_fZ0 i (h ▸ hz)
      · exact fun i h ↦ hdis_fZ1 i (h ▸ hz)
      · exact fun i h ↦ hdis_fZ2 i (h ▸ hz)
    have hzS : ∀ i, H.Adj z (f₀ i) ↔ i = c := by
      rcases hZc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hZ0_S z hz
      · exact hZ1_S z hz
      · exact hZ2_S z hz
    refine ⟨fun hzw ↦ ?_, fun h ↦ h ▸ (hzS c).mpr rfl⟩
    rcases hcov11 w with ⟨i, rfl⟩ | hwX | hw1 | hw0 | hw2
    · exact congrArg f₀ ((hzS i).mp hzw)
    · exfalso; rcases hZc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hXZ0 w hwX z hz hzw.symm
      · exact hXZ1_no w hwX z hz hzw.symm
      · exact hXZ2 w hwX z hz hzw.symm
    · exact absurd hzw (hV1_indep hzf (fun i h ↦ hdis_fZ1 i (h ▸ hw1)) hzS (hZ1_S w hw1))
    · exact absurd hzw (hV1_indep hzf (fun i h ↦ hdis_fZ0 i (h ▸ hw0)) hzS (hZ0_S w hw0))
    · exact absurd hzw (hV1_indep hzf (fun i h ↦ hdis_fZ2 i (h ▸ hw2)) hzS (hZ2_S w hw2))
  have hdisj_hosts : ∀ (c₁ c₂ : Fin 5) (A B : Finset (nonIsolatedSet G)),
      ((A = Z₀ ∧ c₁ = 0) ∨ (A = Z₁ ∧ c₁ = 1) ∨ (A = Z₂ ∧ c₁ = 2)) →
      ((B = Z₀ ∧ c₂ = 0) ∨ (B = Z₁ ∧ c₂ = 1) ∨ (B = Z₂ ∧ c₂ = 2)) →
      c₁ ≠ c₂ → A.Nonempty → B.Nonempty → False := fun c₁ c₂ A B hA hB hc ⟨p, hp⟩ ⟨q, hq⟩ ↦ by
    have hp_f : ∀ i, f₀ i ≠ p := by
      rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun i h ↦ hdis_fZ0 i (h ▸ hp)
      · exact fun i h ↦ hdis_fZ1 i (h ▸ hp)
      · exact fun i h ↦ hdis_fZ2 i (h ▸ hp)
    have hq_f : ∀ i, f₀ i ≠ q := by
      rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun i h ↦ hdis_fZ0 i (h ▸ hq)
      · exact fun i h ↦ hdis_fZ1 i (h ▸ hq)
      · exact fun i h ↦ hdis_fZ2 i (h ▸ hq)
    exact not_two_pendant_hosts hH_conn hH_ext f₀ (f₀.injective.ne hc) hp_f hq_f
      (hZ_pendant c₁ A hA p hp) (hZ_pendant c₂ B hB q hq) (hp_f c₂).symm (hq_f c₁).symm
  by_cases hZ0 : Z₀.Nonempty
  · have hZ1_e : Z₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      hdisj_hosts 0 1 Z₀ Z₁ (.inl ⟨rfl, rfl⟩) (.inr (.inl ⟨rfl, rfl⟩)) (by decide) hZ0 ⟨z, hz⟩
    have hZ2_e : Z₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      hdisj_hosts 0 2 Z₀ Z₂ (.inl ⟨rfl, rfl⟩) (.inr (.inr ⟨rfl, rfl⟩)) (by decide) hZ0 ⟨z, hz⟩
    exact handle_pendant_u0 hm_even hm hG f₀ N₀₂ Z₀ hdis_fX hdis_fZ0 hdis_XZ0 hZ0_le3
      (fun w ↦ by
        rcases hcov11 w with h | h | h | h | h
        exacts [.inl h, .inr (.inl h), absurd h (by rw [hZ1_e]; simp), .inr (.inr h),
          absurd h (by rw [hZ2_e]; simp)])
      hX_S hXX (hZ_pendant 0 Z₀ (.inl ⟨rfl, rfl⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hZ0
    by_cases hZ2 : Z₂.Nonempty
    · have hZ1_e : Z₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
        hdisj_hosts 2 1 Z₂ Z₁ (.inr (.inr ⟨rfl, rfl⟩)) (.inr (.inl ⟨rfl, rfl⟩)) (by decide)
          hZ2 ⟨z, hz⟩
      obtain ⟨g, hg⟩ := c5_rev_emb f₀ 2
      exact handle_pendant_u0 hm_even hm hG g N₀₂ Z₂ (fun i ↦ by rw [hg]; exact hdis_fX _)
        (fun i ↦ by rw [hg]; exact hdis_fZ2 _) hdis_XZ2 hZ2_le3
        (fun w ↦ by
          rcases hcov11 w with ⟨i, rfl⟩ | h | h | h | h
          · exact .inl ⟨2 - i, by rw [hg, sub_sub_cancel]⟩
          · exact .inr (.inl h)
          · exact absurd h (by rw [hZ1_e]; simp)
          · exact absurd h (by rw [hZ0]; simp)
          · exact .inr (.inr h))
        (fun x hx i ↦ by rw [hg, hX_S x hx]; fin_cases i <;> decide) hXX
        (fun p hp w ↦ by rw [hg]; exact hZ_pendant 2 Z₂ (.inr (.inr ⟨rfl, rfl⟩)) p hp w)
    · rw [Finset.not_nonempty_iff_eq_empty] at hZ2
      exfalso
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
        · exact absurd h0 (by rw [hZ0]; simp)
        · exact absurd h2 (by rw [hZ2]; simp)
      have hB_u : ∀ x ∈ B, ∀ a : Fin 4, H.Adj x (u a) ↔ a = 0 ∨ a = 1 := fun x hx a ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxX
        · fin_cases a <;> dsimp [u] <;> rw [f₀.map_rel_iff] <;> decide
        · fin_cases a <;> dsimp [u] <;> rw [hX_S x hxX] <;> decide
      have hBB : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y := fun x hx y hy hadj ↦
        not_tri hcf ((hB_u x hx 0).mpr (.inl rfl)) ((hB_u y hy 0).mpr (.inl rfl)).symm hadj
      have hZ1_nb : ∀ z ∈ Z₁, ∀ w, H.Adj z w ↔ w = f₀ 1 :=
        hZ_pendant 1 Z₁ (.inr (.inl ⟨rfl, rfl⟩))
      have hdeg_Z1 : ∀ z ∈ Z₁, H.degree z = 1 := fun z hz ↦ by
        rw [← H.card_neighborFinset_eq_degree]
        have : H.neighborFinset z = {f₀ 1} := by
          ext w; rw [H.mem_neighborFinset, Finset.mem_singleton]; exact hZ1_nb z hz w
        rw [this, Finset.card_singleton]
      have hdeg_u : ∀ a : Fin 4, H.degree (u a) = if a = 0 ∨ a = 1 then B.card + 1 else 2 := by
        have h0 : H.degree (u 0) = B.card + 1 := by
          rw [← H.card_neighborFinset_eq_degree]
          have hset : H.neighborFinset (u 0) = insert (u 3) B := by
            ext w; rw [H.mem_neighborFinset, Finset.mem_insert]; constructor
            · intro hw; rcases hcovB w with ⟨b, rfl⟩ | hwB | hw1
              · fin_cases b <;> dsimp [u] at hw ⊢ <;> first
                  | exact absurd (f₀.map_rel_iff.mp hw) (by decide) | exact .inl rfl
              · exact .inr hwB
              · exact absurd (f₀.injective ((hZ1_nb w hw1 (f₀ 0)).mp hw.symm)) (by decide)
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
              · exact absurd (f₀.injective ((hZ1_nb w hw1 (f₀ 2)).mp hw.symm)) (by decide)
            · rintro (rfl | hwB)
              · exact f₀.map_rel_iff.mpr (by decide)
              · exact ((hB_u w hwB 1).mpr (.inr rfl)).symm
          rw [hset, Finset.card_insert_of_notMem (hdis_uB 2)]
        have h2 : H.degree (u 2) = 2 := by
          rw [← H.card_neighborFinset_eq_degree]
          have hset : H.neighborFinset (u 2) = {u 1, u 3} := by
            ext w; rw [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hw; rcases hcovB w with ⟨b, rfl⟩ | hwB | hw1
              · fin_cases b <;> dsimp [u] at hw ⊢ <;> first
                  | exact absurd (f₀.map_rel_iff.mp hw) (by decide) | exact .inl rfl
                  | exact .inr rfl
              · exact absurd ((hB_u w hwB 2).mp hw.symm) (by decide)
              · exact absurd (f₀.injective ((hZ1_nb w hw1 (f₀ 3)).mp hw.symm)) (by decide)
            · rintro (rfl | rfl) <;> exact f₀.map_rel_iff.mpr (by decide)
          rw [hset, Finset.card_pair (hu.ne (by decide))]
        have h3 : H.degree (u 3) = 2 := by
          rw [← H.card_neighborFinset_eq_degree]
          have hset : H.neighborFinset (u 3) = {u 0, u 2} := by
            ext w; rw [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hw; rcases hcovB w with ⟨b, rfl⟩ | hwB | hw1
              · fin_cases b <;> dsimp [u] at hw ⊢ <;> first
                  | exact absurd (f₀.map_rel_iff.mp hw) (by decide) | exact .inl rfl
                  | exact .inr rfl
              · exact absurd ((hB_u w hwB 3).mp hw.symm) (by decide)
              · exact absurd (f₀.injective ((hZ1_nb w hw1 (f₀ 4)).mp hw.symm)) (by decide)
            · rintro (rfl | rfl) <;> exact f₀.map_rel_iff.mpr (by decide)
          rw [hset, Finset.card_pair (hu.ne (by decide))]
        intro a; fin_cases a
        · simpa using h0
        · simpa using h1
        · simpa using h2
        · simpa using h3
      have hdeg_B : ∀ x ∈ B, H.degree x = if x = f₀ 1 then 2 + Z₁.card else 2 := fun x hx ↦ by
        rw [← H.card_neighborFinset_eq_degree]; split_ifs with hx1
        · subst hx1
          have hset : H.neighborFinset (f₀ 1) = ({u 0, u 1} ∪ Z₁) := by
            ext w; simp only [H.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]; constructor
            · intro hw; rcases hcovB w with ⟨a, rfl⟩ | hwB | hw1
              · rcases (hB_u (f₀ 1) hx a).mp hw with rfl | rfl
                exacts [.inl (.inl rfl), .inl (.inr rfl)]
              · exact absurd hw (hBB (f₀ 1) hx w hwB)
              · exact .inr hw1
            · rintro ((rfl | rfl) | hw1)
              · exact (hB_u (f₀ 1) hx 0).mpr (.inl rfl)
              · exact (hB_u (f₀ 1) hx 1).mpr (.inr rfl)
              · exact ((hZ1_nb w hw1 (f₀ 1)).mpr rfl).symm
          rw [hset, Finset.card_union_of_disjoint (by
              rw [Finset.disjoint_left]; intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> simp [hdis_uZ1]),
            Finset.card_pair (hu.ne (by decide))]
        · have hset : H.neighborFinset x = {u 0, u 1} := by
            ext w; simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hw; rcases hcovB w with ⟨a, rfl⟩ | hwB | hw1
              · rcases (hB_u x hx a).mp hw with rfl | rfl; exacts [.inl rfl, .inr rfl]
              · exact absurd hw (hBB x hx w hwB)
              · exact absurd ((hZ1_nb w hw1 x).mp hw.symm) hx1
            · rintro (rfl | rfl)
              · exact (hB_u x hx 0).mpr (.inl rfl)
              · exact (hB_u x hx 1).mpr (.inr rfl)
          rw [hset, Finset.card_pair (hu.ne (by decide))]
      have hf1B : f₀ 1 ∈ B := Finset.mem_insert_self _ _
      have hB_sum : ∑ x ∈ B, H.degree x = 2 * B.card + ∑ z ∈ Z₁, H.degree z := by
        rw [Finset.sum_congr rfl hdeg_B, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
          Finset.filter_eq' B (f₀ 1), ite_eq_left_iff.mpr (fun h ↦ absurd hf1B h),
          Finset.card_singleton, Finset.filter_ne', Finset.card_erase_of_mem hf1B,
          Finset.sum_congr rfl hdeg_Z1, Finset.sum_const]
        have hBp : 1 ≤ B.card := Finset.card_pos.mpr ⟨f₀ 1, hf1B⟩
        simp only [smul_eq_mul]; omega
      have hm_card := card_edgeFinset_of_blowup_pendant u hu hdis_uB hdis_uZ1 hdis_BZ1 hcovB
        hdeg_u hB_sum
      rw [hm_eq, Finset.sum_congr rfl hdeg_Z1, Finset.sum_const, smul_eq_mul, mul_one] at hm_card
      have hZ1_13 : Z₁.card = 1 ∨ Z₁.card = 3 := by rcases hm_even with ⟨r, hr⟩; omega
      rcases hZ1_13 with hZ1_1 | hZ1_3
      · obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hZ1_1
        have hB_card : B.card = (m - 4) / 2 := by omega
        obtain ⟨eB, heB0⟩ := equivFinZeroOfMem hB_card hf1B
        let eP : Z₁ ≃ Unit :=
          { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨z₀, by rw [hz₀]; simp⟩
            left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
              rw [hz₀, Finset.mem_singleton] at hz; exact hz.symm)
            right_inv := fun ⟨⟩ ↦ rfl }
        have hiso : H ≃g graphG2 m := isoBlowupC5 u hu eB eP hdis_uB hdis_uZ1 hdis_BZ1 hcovB
          (fun a b ↦ by
            fin_cases a <;> fin_cases b <;> dsimp [u] <;>
              rw [f₀.map_rel_iff, graphG2_adj] <;> dsimp only <;> decide)
          (fun a b ↦ by rw [H.adj_comm, hB_u b.1 b.2 a]; simp)
          (fun a p ↦ by
            rw [H.adj_comm, hZ1_nb p.1 p.2]
            fin_cases a <;> dsimp [u] <;> simp [f₀.injective.eq_iff])
          (fun b₁ b₂ ↦ by simp [hBB b₁.1 b₁.2 b₂.1 b₂.2])
          (fun b p ↦ by
            rw [H.adj_comm, hZ1_nb p.1 p.2, graphG2_adj]; dsimp only
            exact ⟨fun hb ↦ by rw [show b = ⟨f₀ 1, hf1B⟩ from Subtype.ext hb, heB0],
              fun h0 ↦ by
                have heq : eB b = eB ⟨f₀ 1, hf1B⟩ := Fin.ext (by rw [heB0]; exact h0)
                exact congrArg Subtype.val (eB.injective heq)⟩)
          (fun p₁ p₂ ↦ by
            rw [hZ1_nb p₁.1 p₁.2]
            simp [show p₂.1 ≠ f₀ 1 from fun h ↦ hdis_fZ1 1 (h ▸ p₂.2)])
        have hlt := adjSpectralRadius_graphG2_lt_graphLm hm_even (by omega)
        rw [← hiso.adjSpectralRadius_eq] at hlt
        exact hlt.not_ge (hH_ext.adjSpectralRadius_le (graphLm m)
          (graphLm_isTriangleFreeNonBipartiteOfSize hm_even (by omega)))
      · have hB_card : B.card = (m - 6) / 2 := by omega
        obtain ⟨eB, heB0⟩ := equivFinZeroOfMem hB_card hf1B
        have hiso : H ≃g graphG5 m := isoBlowupC5 u hu eB (Z₁.equivFinOfCardEq hZ1_3)
          hdis_uB hdis_uZ1 hdis_BZ1 hcovB
          (fun a b ↦ by
            fin_cases a <;> fin_cases b <;> dsimp [u] <;>
              rw [f₀.map_rel_iff, graphG5_adj] <;> dsimp only <;> decide)
          (fun a b ↦ by rw [H.adj_comm, hB_u b.1 b.2 a]; simp)
          (fun a p ↦ by
            rw [H.adj_comm, hZ1_nb p.1 p.2]
            fin_cases a <;> dsimp [u] <;> simp [f₀.injective.eq_iff])
          (fun b₁ b₂ ↦ by simp [hBB b₁.1 b₁.2 b₂.1 b₂.2])
          (fun b p ↦ by
            rw [H.adj_comm, hZ1_nb p.1 p.2, graphG5_adj]; dsimp only
            exact ⟨fun hb ↦ by rw [show b = ⟨f₀ 1, hf1B⟩ from Subtype.ext hb, heB0],
              fun h0 ↦ by
                have heq : eB b = eB ⟨f₀ 1, hf1B⟩ := Fin.ext (by rw [heB0]; exact h0)
                exact congrArg Subtype.val (eB.injective heq)⟩)
          (fun p₁ p₂ ↦ by
            rw [hZ1_nb p₁.1 p₁.2]
            simp [show p₂.1 ≠ f₀ 1 from fun h ↦ hdis_fZ1 1 (h ▸ p₂.2)])
        have hlt := adjSpectralRadius_graphG5_lt_graphLm hm_even (by omega)
        rw [← hiso.adjSpectralRadius_eq] at hlt
        exact hlt.not_ge (hH_ext.adjSpectralRadius_le (graphLm m)
          (graphLm_isTriangleFreeNonBipartiteOfSize hm_even (by omega)))

end Papers.arxiv_2304_00716
