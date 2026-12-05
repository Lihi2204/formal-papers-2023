module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kwaśny and Marcin Stawiski,
   "Breaking small automorphisms by list colourings", arXiv:2306.12178 (v1),
   https://arxiv.org/abs/2306.12178, DOI: https://doi.org/10.1002/jgt.23181.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2306_12178.Defs
public import Papers.arxiv_2306_12178.GraphSymmetries

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Papers.arxiv_2306_12178.ListCompression

/-!
# Sharpness Bounds and the $C_4$ Evaluation (`arXiv:2306.12178v1`)

Sharpness lower bounds for the small distinguishing index $D'_s(G)$, the small list distinguishing
index $D'_{l,s}(G)$, and the total small distinguishing invariants, together with standing
$K_2$-component-exclusion verifications for complete graphs and cycles and the exact evaluation of
$D'_s(C_4) = D'_{l,s}(C_4) = 2$ for Jakub Kwaśny and Marcin Stawiski,
*Breaking small automorphisms by list colourings* (`arXiv:2306.12178v1`).

## Main declarations

- **Standing-assumption verifications** (`Papers.arxiv_2306_12178`):
  `hasNoK2Component_complete_fin`, `hasNoK2Component_cycleGraph`, `cycleGraph_four_standing_hyps`.
- **Sharpness lower bounds for complete graphs, $C_5$, and total colourings**
  (`Papers.arxiv_2306_12178`):
  `isSmallAut_top_iff_ne_refl`, `three_le_smallDistinguishingIndex_complete_three`,
  `three_le_smallListDistinguishingIndex_complete_three`,
  `three_le_smallDistinguishingIndex_complete_four`,
  `three_le_smallListDistinguishingIndex_complete_four`,
  `three_le_smallDistinguishingIndex_complete_five`,
  `three_le_smallListDistinguishingIndex_complete_five`,
  `three_le_smallDistinguishingIndex_cycleGraph_five`,
  `three_le_smallListDistinguishingIndex_cycleGraph_five`,
  `two_le_smallDistinguishingTotalIndex_complete_three`,
  `two_le_smallListDistinguishingTotalIndex_complete_three`.
- **Exact evaluation and statement-discrepancy analysis for $C_4$** (`Papers.arxiv_2306_12178`):
  `admitsSmallListDistinguishingEdgeLabeling_cycleGraph_four_two`,
  `two_le_smallDistinguishingIndex_cycleGraph_four`, `smallDistinguishingIndex_cycleGraph_four`,
  `smallListDistinguishingIndex_cycleGraph_four`,
  `smallListDistinguishingIndex_cycleGraph_four_ne_three`,
  `exists_ne_refl_edgePreserves_cycleGraph_four`.

## Source correspondence

- `main.tex` (`arXiv:2306.12178v1`):
  - Abstract and Section 1 (`main.tex:38, 62`): sharpness of $D'_{l,s}(G) \le 3$ witnessed by
    $G \in \{K_3, K_4, K_5, C_5\}$ (`3 ≤ D'_s(G) ≤ D'_{l,s}(G)`) and sharpness of the $2$-list
    total colouring bound witnessed by $K_3$.

## Formalization notes

At `main.tex:62` (`arXiv:2306.12178v1`), $C_4$ is included alongside $K_3, K_4, K_5, C_5$ in the
list of sharpness witnesses with $D'_{l,s}(G) = 3$. While every $2$-edge-colouring of $C_4$ is
preserved by some non-identity automorphism (`exists_ne_refl_edgePreserves_cycleGraph_four`, so
the ordinary distinguishing index of $C_4$ is $3$), choosing distinct colours on each pair of
opposite edges from arbitrary lists of size $2$ leaves only antipodal and diagonal
reflections—none of which maps any vertex to a neighbour—so $D'_s(C_4) = D'_{l,s}(C_4) = 2 \ne 3$
(`smallDistinguishingIndex_cycleGraph_four`, `smallListDistinguishingIndex_cycleGraph_four`,
`smallListDistinguishingIndex_cycleGraph_four_ne_three`). Replacing $\{K_3, K_4, K_5, C_4, C_5\}$
by $\{K_3, K_4, K_5, C_5\}$ resolves this statement discrepancy; see `## Formalization Notes` in
`Papers/arxiv_2306_12178/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2306_12178

open SimpleGraph

private def IsAsymFive (H : SimpleGraph (Fin 5)) : Prop :=
  ¬ ∃ σ : H ≃g H, σ ≠ Iso.refl

private lemma IsAsymFive.compl {H : SimpleGraph (Fin 5)} (hH : IsAsymFive H) : IsAsymFive Hᶜ :=
  fun hc ↦ hH (exists_aut_of_compl hc)

private lemma deg_compl_fin_five {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj] (v : Fin 5) :
    Hᶜ.degree v = 4 - H.degree v := by simpa using H.degree_compl v

private lemma IsAsymFive.deg_bounds {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj]
    (hH : IsAsymFive H) (v : Fin 5) : 1 ≤ H.degree v ∧ H.degree v ≤ 3 := by
  have hlt : H.degree v < 5 := by simpa using H.degree_lt_card_verts v
  have hne0 : H.degree v ≠ 0 := fun h0 ↦
    hH (exists_aut_of_isolated exists_aut_fin_four (H.degree_eq_zero v |>.mp h0))
  have hne4 : H.degree v ≠ 4 := fun h4 ↦ by
    have hc := deg_compl_fin_five (H := H) v
    exact hH.compl (exists_aut_of_isolated exists_aut_fin_four
      (Hᶜ.degree_eq_zero v |>.mp (by omega)))
  omega

private lemma IsAsymFive.deg_one_unique_parent {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj]
    (hH : IsAsymFive H) {u₁ u₂ v₁ v₂ : Fin 5} (hu : u₁ ≠ u₂)
    (hN₁ : H.neighborFinset u₁ = {v₁}) (hN₂ : H.neighborFinset u₂ = {v₂}) :
    v₁ ≠ u₂ ∧ v₂ ≠ u₁ ∧ v₁ ≠ v₂ := by
  have hadj₁ : H.Adj u₁ v₁ := H.mem_neighborFinset u₁ v₁ |>.mp (by simp [hN₁])
  have hv₁u₂ : v₁ ≠ u₂ := by
    intro heq; rw [heq] at hadj₁ hN₁
    have hm : u₁ ∈ ({v₂} : Finset (Fin 5)) := hN₂ ▸ H.mem_neighborFinset u₂ u₁ |>.mpr hadj₁.symm
    rw [(Finset.mem_singleton.mp hm).symm] at hN₂
    refine hH (exists_aut_of_areTwins (SimpleGraph.areTwins_iff.mpr ⟨hu, fun w hwu₁ hwu₂ ↦ ?_⟩))
    rw [← H.mem_neighborFinset, hN₁, ← H.mem_neighborFinset, hN₂]; simp [hwu₁, hwu₂]
  have hv₂u₁ : v₂ ≠ u₁ := by
    intro heq; rw [heq] at hN₂
    have hadj₂ : H.Adj u₂ u₁ := H.mem_neighborFinset u₂ u₁ |>.mp (by simp [hN₂])
    have hm : u₂ ∈ ({v₁} : Finset (Fin 5)) := hN₁ ▸ H.mem_neighborFinset u₁ u₂ |>.mpr hadj₂.symm
    exact hv₁u₂ (Finset.mem_singleton.mp hm).symm
  have hv₁v₂ : v₁ ≠ v₂ := fun heq ↦ by
    rw [heq] at hN₁
    exact hH (exists_aut_of_areTwins (areTwins_of_neighborFinset_eq hu (hN₁.trans hN₂.symm)))
  exact ⟨hv₁u₂, hv₂u₁, hv₁v₂⟩

private lemma IsAsymFive.deg_one_subsingleton {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj]
    (hH : IsAsymFive H) {u₁ u₂ : Fin 5} (hu₁ : H.degree u₁ = 1) (hu₂ : H.degree u₂ = 1) :
    u₁ = u₂ := by
  by_contra hu; change u₁ ≠ u₂ at hu
  obtain ⟨v₁, hN₁⟩ := Finset.card_eq_one.mp (show (H.neighborFinset u₁).card = 1 from hu₁)
  obtain ⟨v₂, hN₂⟩ := Finset.card_eq_one.mp (show (H.neighborFinset u₂).card = 1 from hu₂)
  have hadj₁ : H.Adj u₁ v₁ := H.mem_neighborFinset u₁ v₁ |>.mp (by simp [hN₁])
  have hadj₂ : H.Adj u₂ v₂ := H.mem_neighborFinset u₂ v₂ |>.mp (by simp [hN₂])
  have hu₁v₁ : u₁ ≠ v₁ := hadj₁.ne
  have hu₂v₂ : u₂ ≠ v₂ := hadj₂.ne
  obtain ⟨hv₁u₂, hv₂u₁, hv₁v₂⟩ := hH.deg_one_unique_parent hu hN₁ hN₂
  let rem : Finset (Fin 5) := Finset.univ \ {u₁, u₂, v₁, v₂}
  have hcard_rem : rem.card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [hu, hu₁v₁, hv₂u₁.symm]),
      Finset.card_insert_of_notMem (by simp [hv₁u₂.symm, hu₂v₂]), Finset.card_pair hv₁v₂]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard_rem
  obtain ⟨hzu₁, hzu₂, hzv₁, hzv₂⟩ : z ≠ u₁ ∧ z ≠ u₂ ∧ z ≠ v₁ ∧ z ≠ v₂ := by
    simpa [rem] using (show z ∈ rem by simp [hz_eq])
  have heq_z : ∀ {w : Fin 5}, w ≠ u₁ → w ≠ u₂ → w ≠ v₁ → w ≠ v₂ → w = z :=
    fun {w} hw1 hw2 hw3 hw4 ↦ Finset.mem_singleton.mp (show w ∈ ({z} : Finset (Fin 5)) from
      hz_eq ▸ by simp [rem, hw1, hw2, hw3, hw4])
  have hnot_u₁z : ¬ H.Adj u₁ z := by
    rw [← H.mem_neighborFinset, hN₁, Finset.mem_singleton]; exact hzv₁
  have hnot_u₂z : ¬ H.Adj u₂ z := by
    rw [← H.mem_neighborFinset, hN₂, Finset.mem_singleton]; exact hzv₂
  have hdeg_z : 2 ≤ H.degree z := by
    have hb := hH.deg_bounds z; by_contra hlt
    have hz1 : H.degree z = 1 := by omega
    obtain ⟨w, hNz⟩ := Finset.card_eq_one.mp (show (H.neighborFinset z).card = 1 from hz1)
    have hadjz : H.Adj z w := H.mem_neighborFinset z w |>.mp (by simp [hNz])
    exact hadjz.ne.symm (heq_z (fun h ↦ hnot_u₁z (h ▸ hadjz.symm))
      (fun h ↦ hnot_u₂z (h ▸ hadjz.symm))
      (hH.deg_one_unique_parent hzu₁ hNz hN₁).2.2 (hH.deg_one_unique_parent hzu₂ hNz hN₂).2.2)
  have hNz_sub : H.neighborFinset z ⊆ {v₁, v₂} := fun w hw ↦ by
    have hadj : H.Adj z w := H.mem_neighborFinset z w |>.mp hw
    by_cases hwv₁ : w = v₁; · simp [hwv₁]
    by_cases hwv₂ : w = v₂; · simp [hwv₂]
    exact (hadj.ne (heq_z (fun h ↦ hnot_u₁z (h ▸ hadj.symm))
      (fun h ↦ hnot_u₂z (h ▸ hadj.symm)) hwv₁ hwv₂).symm).elim
  have hNz_eq : H.neighborFinset z = {v₁, v₂} :=
    Finset.eq_of_subset_of_card_le hNz_sub (le_trans Finset.card_le_two hdeg_z)
  have hadj_zv₁ : H.Adj v₁ z := (H.mem_neighborFinset z v₁ |>.mp (by simp [hNz_eq])).symm
  have hadj_zv₂ : H.Adj v₂ z := (H.mem_neighborFinset z v₂ |>.mp (by simp [hNz_eq])).symm
  have hnot_u₁v₂ : ¬ H.Adj u₁ v₂ := by
    rw [← H.mem_neighborFinset, hN₁, Finset.mem_singleton]; exact hv₁v₂.symm
  have hnot_u₂v₁ : ¬ H.Adj u₂ v₁ := by
    rw [← H.mem_neighborFinset, hN₂, Finset.mem_singleton]; exact hv₁v₂
  refine hH (exists_aut_of_double_swap hu hu₁v₁ hv₂u₁.symm hv₁u₂.symm hu₂v₂ ?_ ?_ ?_)
  · simp [hadj₁, hadj₂]
  · simp [hnot_u₁v₂, hnot_u₂v₁]
  · intro w hw1 hw2 hw3 hw4
    rw [heq_z hw1 hw2 hw3 hw4]; simp [hnot_u₁z, hnot_u₂z, hadj_zv₁, hadj_zv₂]

private lemma IsAsymFive.not_deg_one_three_adj {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj]
    (hH : IsAsymFive H) {p a : Fin 5}
    (hp : H.degree p = 1) (ha : H.degree a = 3) (hap : H.Adj a p) : False := by
  have hdeg_three_unique : ∀ w : Fin 5, H.degree w = 3 → w = a := fun w hw ↦ by
    have hc1 := deg_compl_fin_five (H := H) w; have hc2 := deg_compl_fin_five (H := H) a
    exact hH.compl.deg_one_subsingleton (by omega) (by omega)
  have hNp : H.neighborFinset p = {a} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (H.neighborFinset p).card = 1 from hp)
    have hm : a ∈ ({w} : Finset (Fin 5)) := hw ▸ H.mem_neighborFinset p a |>.mpr hap.symm
    rwa [Finset.mem_singleton.mp hm]
  let S : Finset (Fin 5) := Finset.univ \ {p, a}
  have hcard_S : S.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hap.symm.ne]
  let NaS : Finset (Fin 5) := (H.neighborFinset a).erase p
  have hNaS_sub : NaS ⊆ S := fun w hw ↦ by
    obtain ⟨hwp, hwN⟩ := Finset.mem_erase.mp hw
    simp [S, hwp, (H.mem_neighborFinset a w |>.mp hwN).ne.symm]
  have hcard_NaS : NaS.card = 2 := by
    rw [Finset.card_erase_of_mem (H.mem_neighborFinset a p |>.mpr hap),
      card_neighborFinset_eq_degree, ha]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp
    (show (S \ NaS).card = 1 by rw [Finset.card_sdiff_of_subset hNaS_sub, hcard_S, hcard_NaS])
  obtain ⟨hzS, hz_not_NaS⟩ := Finset.mem_sdiff.mp (by simp [hz_eq] : z ∈ S \ NaS)
  obtain ⟨hzp, hza⟩ : z ≠ p ∧ z ≠ a := by simpa [S] using hzS
  have hnot_az : ¬ H.Adj a z := fun h ↦
    hz_not_NaS (Finset.mem_erase.mpr ⟨hzp, H.mem_neighborFinset a z |>.mpr h⟩)
  have hdeg_z : H.degree z = 2 := by
    have hb := hH.deg_bounds z
    have hne1 : H.degree z ≠ 1 := fun h1 ↦ hzp (hH.deg_one_subsingleton h1 hp)
    have hne3 : H.degree z ≠ 3 := fun h3 ↦ hza (hdeg_three_unique z h3)
    omega
  have hNz_sub : H.neighborFinset z ⊆ NaS := fun w hw ↦ by
    have hadj : H.Adj z w := H.mem_neighborFinset z w |>.mp hw
    have hwp : w ≠ p := fun heq ↦ by
      rw [heq] at hadj
      exact hza (Finset.mem_singleton.mp
        (show z ∈ ({a} : Finset (Fin 5)) from hNp ▸ H.mem_neighborFinset p z |>.mpr hadj.symm))
    have hwS : w ∈ S := by simp [S, hwp, show w ≠ a from fun h ↦ hnot_az (h ▸ hadj).symm]
    by_contra hnot
    exact hadj.ne (Finset.mem_singleton.mp
      (show w ∈ ({z} : Finset (Fin 5)) from hz_eq ▸ Finset.mem_sdiff.mpr ⟨hwS, hnot⟩)).symm
  have hNz_eq : H.neighborFinset z = NaS :=
    Finset.eq_of_subset_of_card_le hNz_sub (by rw [hcard_NaS]; exact hdeg_z.ge)
  obtain ⟨x, y, hxy, hNaS_pair⟩ := Finset.card_eq_two.mp hcard_NaS
  have hx_NaS : x ∈ NaS := by simp [hNaS_pair]
  have hy_NaS : y ∈ NaS := by simp [hNaS_pair]
  have hadj_ax : H.Adj a x := H.mem_neighborFinset a x |>.mp (Finset.mem_erase.mp hx_NaS).2
  have hadj_ay : H.Adj a y := H.mem_neighborFinset a y |>.mp (Finset.mem_erase.mp hy_NaS).2
  refine hH (exists_aut_of_areTwins (SimpleGraph.areTwins_iff.mpr ⟨hxy, fun w hwx hwy ↦ ?_⟩))
  by_cases hwp : w = p
  · rw [hwp, adj_comm H x p, adj_comm H y p, ← H.mem_neighborFinset, ← H.mem_neighborFinset, hNp]
    simp [hadj_ax.ne.symm, hadj_ay.ne.symm]
  by_cases hwa : w = a
  · rw [hwa, adj_comm H x a, adj_comm H y a]; exact iff_of_true hadj_ax hadj_ay
  by_cases hwz : w = z
  · rw [hwz, adj_comm H x z, adj_comm H y z]
    exact iff_of_true (H.mem_neighborFinset z x |>.mp (hNz_eq ▸ hx_NaS))
      (H.mem_neighborFinset z y |>.mp (hNz_eq ▸ hy_NaS))
  exfalso
  have hwS : w ∈ S := by simp [S, hwp, hwa]
  by_cases hwNaS : w ∈ NaS
  · rw [hNaS_pair, Finset.mem_insert, Finset.mem_singleton] at hwNaS; exact hwNaS.elim hwx hwy
  · exact hwz (Finset.mem_singleton.mp
      (show w ∈ ({z} : Finset (Fin 5)) from hz_eq ▸ Finset.mem_sdiff.mpr ⟨hwS, hwNaS⟩))

private lemma IsAsymFive.not_deg_one {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj]
    (hH : IsAsymFive H) {p : Fin 5} (hp : H.degree p = 1) : False := by
  obtain ⟨a, hap_ne, ⟨k, hk⟩⟩ := H.exists_ne_odd_degree_of_exists_odd_degree p (hp ▸ odd_one)
  have hb := hH.deg_bounds a
  have hne1 : H.degree a ≠ 1 := fun h1 ↦ hap_ne (hH.deg_one_subsingleton h1 hp)
  have ha3 : H.degree a = 3 := by omega
  by_cases hap : H.Adj a p
  · exact hH.not_deg_one_three_adj hp ha3 hap
  · have hca := deg_compl_fin_five (H := H) a; have hcp := deg_compl_fin_five (H := H) p
    have hcap : Hᶜ.Adj p a := by rw [compl_adj]; exact ⟨hap_ne.symm, fun h ↦ hap h.symm⟩
    exact hH.compl.not_deg_one_three_adj (by omega) (by omega) hcap

private lemma adj_iff_not_adj_of_deg_two {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj]
    {x y a b : Fin 5} (hx : H.degree x = 2) (hxy : H.Adj x y)
    (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y)
    (hsub : (H.neighborFinset x).erase y ⊆ {a, b}) : H.Adj x b ↔ ¬ H.Adj x a := by
  have hcard1 : ((H.neighborFinset x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (H.mem_neighborFinset x y |>.mpr hxy),
      card_neighborFinset_eq_degree, hx]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
  have hw_sub : w ∈ ({a, b} : Finset (Fin 5)) := hsub (by simp [hw_eq])
  have hmem_iff : ∀ t, t ≠ y → (H.Adj x t ↔ t = w) := fun t ht ↦ by
    have h1 : t ∈ (H.neighborFinset x).erase y ↔ t = w := by rw [hw_eq, Finset.mem_singleton]
    simpa [ht] using h1
  rw [hmem_iff b hby, hmem_iff a hay]
  rcases Finset.mem_insert.mp hw_sub with rfl | hwb
  · simp [hab.symm]
  · rw [Finset.mem_singleton.mp hwb]; simp [hab]

private lemma exists_aut_fin_five (H : SimpleGraph (Fin 5)) : ∃ σ : H ≃g H, σ ≠ Iso.refl := by
  classical
  by_contra hno
  have hH : IsAsymFive H := hno
  have hreg : ∀ v : Fin 5, H.degree v = 2 := fun v ↦ by
    have hb := hH.deg_bounds v
    have hne1 : H.degree v ≠ 1 := fun h1 ↦ (hH.not_deg_one h1).elim
    have hne3 : H.degree v ≠ 3 := fun h3 ↦ by
      have hc := deg_compl_fin_five (H := H) v
      exact hH.compl.not_deg_one (p := v) (by omega)
    omega
  let z : Fin 5 := 0
  obtain ⟨v₁, v₂, hv₁v₂, hNz⟩ :=
    Finset.card_eq_two.mp (show (H.neighborFinset z).card = 2 from hreg z)
  have hadj_zv₁ : H.Adj z v₁ := H.mem_neighborFinset z v₁ |>.mp (by simp [hNz])
  have hadj_zv₂ : H.Adj z v₂ := H.mem_neighborFinset z v₂ |>.mp (by simp [hNz])
  have hv₁z : v₁ ≠ z := hadj_zv₁.ne.symm
  have hv₂z : v₂ ≠ z := hadj_zv₂.ne.symm
  let rem : Finset (Fin 5) := Finset.univ \ {z, v₁, v₂}
  have hcard_rem : rem.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [hv₁z.symm, hv₂z.symm]), Finset.card_pair hv₁v₂]
  obtain ⟨u₁, u₂, hu₁u₂, hrem⟩ := Finset.card_eq_two.mp hcard_rem
  obtain ⟨hu₁z, hu₁v₁, hu₁v₂⟩ : u₁ ≠ z ∧ u₁ ≠ v₁ ∧ u₁ ≠ v₂ := by
    simpa [rem] using (show u₁ ∈ rem by simp [hrem])
  obtain ⟨hu₂z, hu₂v₁, hu₂v₂⟩ : u₂ ≠ z ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ := by
    simpa [rem] using (show u₂ ∈ rem by simp [hrem])
  have hnot_zu₁ : ¬ H.Adj z u₁ := by rw [← H.mem_neighborFinset, hNz]; simp [hu₁v₁, hu₁v₂]
  have hnot_zu₂ : ¬ H.Adj z u₂ := by rw [← H.mem_neighborFinset, hNz]; simp [hu₂v₁, hu₂v₂]
  have huniv : ∀ w : Fin 5, w = z ∨ w = v₁ ∨ w = v₂ ∨ w = u₁ ∨ w = u₂ := fun w ↦ by
    by_cases hwz : w = z; · exact Or.inl hwz
    by_cases hwv₁ : w = v₁; · exact Or.inr (Or.inl hwv₁)
    by_cases hwv₂ : w = v₂; · exact Or.inr (Or.inr (Or.inl hwv₂))
    have hw_rem : w ∈ ({u₁, u₂} : Finset (Fin 5)) := hrem ▸ by simp [rem, hwz, hwv₁, hwv₂]
    exact Or.inr (Or.inr (Or.inr (by simpa using hw_rem)))
  have hadj_u₁u₂ : H.Adj u₁ u₂ := by
    by_contra hnot
    have hsub : H.neighborFinset u₁ ⊆ {v₁, v₂} := fun w hw ↦ by
      have hadj : H.Adj u₁ w := H.mem_neighborFinset u₁ w |>.mp hw
      rcases huniv w with hwz | hwv₁ | hwv₂ | hwu₁ | hwu₂
      · rw [hwz] at hadj; exact (hnot_zu₁ hadj.symm).elim
      · simp [hwv₁]
      · simp [hwv₂]
      · exact (hadj.ne hwu₁.symm).elim
      · rw [hwu₂] at hadj; exact (hnot hadj).elim
    have hNu₁ : H.neighborFinset u₁ = {v₁, v₂} :=
      Finset.eq_of_subset_of_card_le hsub (le_trans Finset.card_le_two (hreg u₁).ge)
    exact hH (exists_aut_of_areTwins (areTwins_of_neighborFinset_eq hu₁z (hNu₁.trans hNz.symm)))
  have hexact_u₁ : H.Adj u₁ v₂ ↔ ¬ H.Adj u₁ v₁ :=
    adj_iff_not_adj_of_deg_two (hreg u₁) hadj_u₁u₂ hv₁v₂ hu₂v₁.symm hu₂v₂.symm fun w hw ↦ by
      obtain ⟨hwu₂, hwN⟩ := Finset.mem_erase.mp hw
      have hadj := H.mem_neighborFinset u₁ w |>.mp hwN
      rcases huniv w with hwz | hw | hw | hwu₁ | hwu₂'
      · rw [hwz] at hadj; exact (hnot_zu₁ hadj.symm).elim
      · simp [hw]
      · simp [hw]
      · exact (hadj.ne hwu₁.symm).elim
      · exact (hwu₂ hwu₂').elim
  have hexact_u₂ : H.Adj u₂ v₂ ↔ ¬ H.Adj u₂ v₁ :=
    adj_iff_not_adj_of_deg_two (hreg u₂) hadj_u₁u₂.symm hv₁v₂ hu₁v₁.symm hu₁v₂.symm fun w hw ↦ by
      obtain ⟨hwu₁, hwN⟩ := Finset.mem_erase.mp hw
      have hadj := H.mem_neighborFinset u₂ w |>.mp hwN
      rcases huniv w with hwz | hw | hw | hwu₁' | hwu₂
      · rw [hwz] at hadj; exact (hnot_zu₂ hadj.symm).elim
      · simp [hw]
      · simp [hw]
      · exact (hwu₁ hwu₁').elim
      · exact (hadj.ne hwu₂.symm).elim
  have hnot_v₁v₂ : ¬ H.Adj v₁ v₂ := fun hadj_v ↦ by
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (show ((H.neighborFinset v₁).erase z).card = 1 by
      rw [Finset.card_erase_of_mem (H.mem_neighborFinset v₁ z |>.mpr hadj_zv₁.symm),
        card_neighborFinset_eq_degree, hreg v₁])
    have hw_v₂ : v₂ = w := Finset.mem_singleton.mp (show v₂ ∈ ({w} : Finset (Fin 5)) from
      hw_eq ▸ Finset.mem_erase.mpr ⟨hv₂z, H.mem_neighborFinset v₁ v₂ |>.mpr hadj_v⟩)
    rw [← hw_v₂] at hw_eq
    have hnot_u₁v₁ : ¬ H.Adj u₁ v₁ := fun h ↦ hu₁v₂ (Finset.mem_singleton.mp
      (show u₁ ∈ ({v₂} : Finset (Fin 5)) from
        hw_eq ▸ Finset.mem_erase.mpr ⟨hu₁z, H.mem_neighborFinset v₁ u₁ |>.mpr h.symm⟩))
    have hnot_u₂v₁ : ¬ H.Adj u₂ v₁ := fun h ↦ hu₂v₂ (Finset.mem_singleton.mp
      (show u₂ ∈ ({v₂} : Finset (Fin 5)) from
        hw_eq ▸ Finset.mem_erase.mpr ⟨hu₂z, H.mem_neighborFinset v₁ u₂ |>.mpr h.symm⟩))
    have hsub3 : ({z, u₁, u₂} : Finset (Fin 5)) ⊆ H.neighborFinset v₂ := fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with htz | ht
      · rw [htz]; exact H.mem_neighborFinset v₂ z |>.mpr hadj_zv₂.symm
      rcases Finset.mem_insert.mp ht with htu₁ | ht
      · rw [htu₁]; exact H.mem_neighborFinset v₂ u₁ |>.mpr (hexact_u₁.mpr hnot_u₁v₁).symm
      rw [Finset.mem_singleton.mp ht]
      exact H.mem_neighborFinset v₂ u₂ |>.mpr (hexact_u₂.mpr hnot_u₂v₁).symm
    have hle := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem (by simp [hu₁z.symm, hu₂z.symm]), Finset.card_pair hu₁u₂,
      card_neighborFinset_eq_degree, hreg v₂] at hle
    omega
  have hexact_v₁ : H.Adj u₂ v₁ ↔ ¬ H.Adj u₁ v₁ := by
    rw [adj_comm H u₂ v₁, adj_comm H u₁ v₁]
    exact adj_iff_not_adj_of_deg_two (hreg v₁) hadj_zv₁.symm hu₁u₂ hu₁z hu₂z fun w hw ↦ by
      obtain ⟨hwz, hwN⟩ := Finset.mem_erase.mp hw
      have hadj := H.mem_neighborFinset v₁ w |>.mp hwN
      rcases huniv w with hwz' | hwv₁ | hwv₂ | hwu₁ | hwu₂
      · exact (hwz hwz').elim
      · exact (hadj.ne hwv₁.symm).elim
      · rw [hwv₂] at hadj; exact (hnot_v₁v₂ hadj).elim
      · simp [hwu₁]
      · simp [hwu₂]
  refine hH (exists_aut_of_double_swap hu₁u₂ hu₁v₁ hu₁v₂ hu₂v₁ hu₂v₂ (by tauto) (by tauto) ?_)
  intro w hw1 hw2 hw3 hw4
  rcases huniv w with hwz | hwv₁ | hwv₂ | hwu₁ | hwu₂
  · rw [hwz, adj_comm H u₁ z, adj_comm H u₂ z, adj_comm H v₁ z, adj_comm H v₂ z]
    exact ⟨iff_of_false hnot_zu₁ hnot_zu₂, iff_of_true hadj_zv₁ hadj_zv₂⟩
  · exact (hw3 hwv₁).elim
  · exact (hw4 hwv₂).elim
  · exact (hw1 hwu₁).elim
  · exact (hw2 hwu₂).elim

/-- Every $2$-edge-colouring of $K_5$ admits a small automorphism preserving all edge colours, so
`3 ≤ smallDistinguishingIndex (⊤ : SimpleGraph (Fin 5))`. -/
theorem three_le_smallDistinguishingIndex_complete_five :
    3 ≤ smallDistinguishingIndex (⊤ : SimpleGraph (Fin 5)) :=
  three_le_smallDistinguishingIndex_of_forall_two
    (exists_smallAut_top_of_forall_graph_aut exists_aut_fin_five)

/-- Sharpness lower bound `3 ≤ smallListDistinguishingIndex (⊤ : SimpleGraph (Fin 5))` for $K_5$. -/
theorem three_le_smallListDistinguishingIndex_complete_five :
    3 ≤ smallListDistinguishingIndex (⊤ : SimpleGraph (Fin 5)) :=
  three_le_smallDistinguishingIndex_complete_five.trans
    (smallDistinguishingIndex_le_smallListDistinguishingIndex _)

/-! ### 4. Total Distinguishing Lower Bounds for $K_3$ -/

/-- Every $1$-total-colouring of $K_3$ is constant and therefore preserves every small automorphism,
yielding `2 ≤ smallDistinguishingTotalIndex (⊤ : SimpleGraph (Fin 3))`. -/
theorem two_le_smallDistinguishingTotalIndex_complete_three :
    2 ≤ smallDistinguishingTotalIndex (⊤ : SimpleGraph (Fin 3)) := by
  refine (le_smallDistinguishingTotalIndex_iff (k := 2)).mpr fun m hm hadm ↦ ?_
  obtain ⟨c, hc⟩ := admitsSmallDistinguishingTotalLabeling_iff.mp (hadm.mono (by omega : m ≤ 1))
  let φ := topIsoOfEquiv (Equiv.swap (0 : Fin 3) 1)
  have hne : φ ≠ Iso.refl := fun hrefl ↦ by
    have h0 := DFunLike.congr_fun hrefl (0 : Fin 3)
    rw [show φ 0 = 1 from Equiv.swap_apply_left (0 : Fin 3) 1,
      show (Iso.refl : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) 0 = 0 from rfl]
      at h0
    exact absurd h0 (by decide)
  exact TotalLabeling.breaks_iff.mp
    (TotalLabeling.breaksSmallAuts_iff.mp hc φ ((isSmallAut_top_iff_ne_refl φ).mpr hne))
    (TotalLabeling.preserves_iff.mpr fun _ ↦ Subsingleton.elim _ _)

/-- Sharpness lower bound `2 ≤ smallListDistinguishingTotalIndex (⊤ : SimpleGraph (Fin 3))` for
total list colourings on $K_3$. -/
theorem two_le_smallListDistinguishingTotalIndex_complete_three :
    2 ≤ smallListDistinguishingTotalIndex (⊤ : SimpleGraph (Fin 3)) :=
  two_le_smallDistinguishingTotalIndex_complete_three.trans
    (smallDistinguishingTotalIndex_le_smallListDistinguishingTotalIndex _)

/-! ### 5. Reflections on Cycles, Sharpness for $C_5$, and Exact Evaluation for $C_4$ -/

private def cycleRefl {n : ℕ} (k : Fin (n + 2)) :
    SimpleGraph.cycleGraph (n + 2) ≃g SimpleGraph.cycleGraph (n + 2) where
  toFun x := k - x
  invFun x := k - x
  left_inv x := sub_sub_cancel k x
  right_inv x := sub_sub_cancel k x
  map_rel_iff' := fun {a b} ↦ by
    change (SimpleGraph.cycleGraph (n + 2)).Adj (k - a) (k - b) ↔
      (SimpleGraph.cycleGraph (n + 2)).Adj a b
    rw [SimpleGraph.cycleGraph_adj, SimpleGraph.cycleGraph_adj,
      sub_sub_sub_cancel_left a b k, sub_sub_sub_cancel_left b a k, or_comm]

private def cycleEdge {n : ℕ} (i : Fin (n + 2)) : (SimpleGraph.cycleGraph (n + 2)).edgeSet :=
  ⟨s(i, i + 1), SimpleGraph.cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left i 1))⟩

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma exists_palindrome_of_card_le_five {n : ℕ} (hn : n + 2 ≤ 5)
    (g : Fin (n + 2) → Fin 2) : ∃ m : Fin (n + 2), ∀ i : Fin (n + 2), g (m - i) = g i := by
  let S₀ : Finset (Fin (n + 2)) := Finset.univ.filter (fun i ↦ g i = 0)
  let S₁ : Finset (Fin (n + 2)) := Finset.univ.filter (fun i ↦ g i = 1)
  have hsum : S₀.card + S₁.card = n + 2 := by
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr (by intro i _ h0 h1; omega)
    have hunion : S₀ ∪ S₁ = Finset.univ := Finset.ext fun i ↦ by
      simpa [S₀, S₁] using fin_two_cases (g i)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm
  have hex : ∃ S : Finset (Fin (n + 2)), S.card ≤ 2 ∧
      ∀ x y : Fin (n + 2), g x = g y ↔ (x ∈ S ↔ y ∈ S) := by
    by_cases h0 : S₀.card ≤ 2
    · refine ⟨S₀, h0, fun x y ↦ ?_⟩
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact fin_two_eq_iff_eq_zero
    · refine ⟨S₁, by omega, fun x y ↦ ?_⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fin_two_cases (g x) with hx | hx <;>
        rcases fin_two_cases (g y) with hy | hy <;> simp [hx, hy]
  obtain ⟨S, hS_le, hiff⟩ := hex
  rcases Nat.lt_or_eq_of_le hS_le with hlt2 | hS2
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | hS1
    · have hS0 : S.card = 0 := by omega
      refine ⟨0, fun i ↦ (hiff _ _).mpr ?_⟩; rw [Finset.card_eq_zero.mp hS0]; simp
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS1
      refine ⟨a + a, fun i ↦ (hiff _ _).mpr ?_⟩
      rw [ha, Finset.mem_singleton, Finset.mem_singleton, sub_eq_iff_eq_add, add_left_cancel_iff,
        eq_comm]
  · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hS2
    refine ⟨a + b, fun i ↦ (hiff _ _).mpr ?_⟩
    rw [hab, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
    have h1 : a + b - i = a ↔ i = b := by rw [sub_eq_iff_eq_add, add_left_cancel_iff, eq_comm]
    have h2 : a + b - i = b ↔ i = a := by
      rw [sub_eq_iff_eq_add, add_comm b i, add_right_cancel_iff, eq_comm]
    rw [h1, h2, or_comm]

private lemma edgePreserves_cycleRefl_of_palindrome {n : ℕ}
    (c : (SimpleGraph.cycleGraph (n + 2)).EdgeLabeling (Fin 2)) (m : Fin (n + 2))
    (hm : ∀ i : Fin (n + 2), c (cycleEdge (m - i)) = c (cycleEdge i)) :
    EdgePreserves c (cycleRefl (m + 1)) := by
  rw [edgePreserves_iff]
  have hmap : ∀ i : Fin (n + 2),
      (cycleRefl (m + 1)).mapEdgeSet (cycleEdge i) = cycleEdge (m - i) := fun i ↦
    Subtype.ext (by change s((m + 1) - i, (m + 1) - (i + 1)) = s(m - i, (m - i) + 1)
                    rw [add_sub_add_right_eq_sub m i 1, (sub_add_eq_add_sub m i 1).symm,
                      Sym2.eq_swap])
  rintro ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rcases SimpleGraph.cycleGraph_adj.mp (show (SimpleGraph.cycleGraph (n + 2)).Adj u v from hs)
      with hvu | huv1
    · rw [show (⟨s(u, v), hs⟩ : (SimpleGraph.cycleGraph (n + 2)).edgeSet) = cycleEdge v from
        Subtype.ext (by change s(u, v) = s(v, v + 1)
                        rw [eq_add_of_sub_eq hvu, add_comm 1 v, Sym2.eq_swap]), hmap v, hm v]
    · rw [show (⟨s(u, v), hs⟩ : (SimpleGraph.cycleGraph (n + 2)).edgeSet) = cycleEdge u from
        Subtype.ext (by change s(u, v) = s(u, u + 1)
                        rw [eq_add_of_sub_eq huv1, add_comm 1 u]), hmap u, hm u]

/-- Every $2$-edge-colouring of $C_5$ (`SimpleGraph.cycleGraph 5`) is preserved by a reflection
across an edge, which is a small automorphism, so
`3 ≤ smallDistinguishingIndex (SimpleGraph.cycleGraph 5)`. -/
theorem three_le_smallDistinguishingIndex_cycleGraph_five :
    3 ≤ smallDistinguishingIndex (SimpleGraph.cycleGraph 5) := by
  refine three_le_smallDistinguishingIndex_of_forall_two fun c ↦ ?_
  obtain ⟨m, hm⟩ := exists_palindrome_of_card_le_five (n := 3) (by omega) (fun i ↦ c (cycleEdge i))
  refine ⟨cycleRefl (m + 1), isSmallAut_iff.mpr ⟨3 * m, SimpleGraph.cycleGraph_adj.mpr (Or.inr ?_)⟩,
    edgePreserves_cycleRefl_of_palindrome c m hm⟩
  change ((m + 1) - 3 * m) - 3 * m = 1; fin_cases m <;> decide

/-- Sharpness lower bound `3 ≤ smallListDistinguishingIndex (SimpleGraph.cycleGraph 5)` for
$C_5$. -/
theorem three_le_smallListDistinguishingIndex_cycleGraph_five :
    3 ≤ smallListDistinguishingIndex (SimpleGraph.cycleGraph 5) :=
  three_le_smallDistinguishingIndex_cycleGraph_five.trans
    (smallDistinguishingIndex_le_smallListDistinguishingIndex _)

/-- Every $2$-edge-colouring of $C_4$ (`SimpleGraph.cycleGraph 4`) is preserved by at least one
non-identity reflection in $D_4$, explaining why the ordinary distinguishing index of $C_4$ is $3$
even though its small distinguishing index is $2$. -/
theorem exists_ne_refl_edgePreserves_cycleGraph_four
    (c : (SimpleGraph.cycleGraph 4).EdgeLabeling (Fin 2)) :
    ∃ φ : SimpleGraph.cycleGraph 4 ≃g SimpleGraph.cycleGraph 4,
      φ ≠ Iso.refl ∧ EdgePreserves c φ := by
  obtain ⟨m, hm⟩ := exists_palindrome_of_card_le_five (n := 2) (by omega) (fun i ↦ c (cycleEdge i))
  refine ⟨cycleRefl (m + 1), fun hrefl ↦ ?_, edgePreserves_cycleRefl_of_palindrome c m hm⟩
  have h0 : (m + 1) - (0 : Fin 4) = 0 := DFunLike.congr_fun hrefl (0 : Fin 4)
  have h1 : (m + 1) - (1 : Fin 4) = 1 := DFunLike.congr_fun hrefl (1 : Fin 4)
  fin_cases m <;> revert h0 h1 <;> decide

private lemma cycleGraph_four_nonadj_iff {a b : Fin 4} :
    a ≠ b ∧ ¬ (SimpleGraph.cycleGraph 4).Adj a b ↔ b = a + 2 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cycleGraph_four_aut_add_two
    (φ : SimpleGraph.cycleGraph 4 ≃g SimpleGraph.cycleGraph 4) (x : Fin 4) :
    φ (x + 2) = φ x + 2 := by
  have hx := (cycleGraph_four_nonadj_iff (a := x) (b := x + 2)).mpr rfl
  exact cycleGraph_four_nonadj_iff.mp ⟨φ.injective.ne hx.1, fun h ↦ hx.2 (φ.map_adj_iff.mp h)⟩

private lemma exists_mem_ne_of_two_le_encard {K : Type*} {S : Set K}
    (hS : (2 : ℕ∞) ≤ S.encard) (x : K) : ∃ y ∈ S, y ≠ x := by
  classical
  obtain ⟨f, hf⟩ := exists_embedding_fin_of_le_encard hS
  by_cases h0 : f 0 = x
  · exact ⟨f 1, hf 1, fun h1 ↦ absurd (f.injective (h0.trans h1.symm)) (by decide)⟩
  · exact ⟨f 0, hf 0, h0⟩

private lemma cycleEdge_four_inj : Function.Injective (cycleEdge (n := 2)) := by
  intro i j h
  have hv : s(i, i + 1) = s(j, j + 1) := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> revert hv <;> decide

/-- Every assignment of lists of size at least $2$ to the four edges of $C_4$
(`SimpleGraph.cycleGraph 4`) admits an edge colouring breaking all small automorphisms of $C_4$:
choosing distinct colours on each of the two opposite-edge pairs leaves only antipodal and vertex
reflections, none of which is small. -/
theorem admitsSmallListDistinguishingEdgeLabeling_cycleGraph_four_two :
    AdmitsSmallListDistinguishingEdgeLabeling (SimpleGraph.cycleGraph 4) 2 := by
  rw [admitsSmallListDistinguishingEdgeLabeling_iff]
  intro K L hL
  classical
  let e₀ : (SimpleGraph.cycleGraph 4).edgeSet := cycleEdge 0
  let e₁ : (SimpleGraph.cycleGraph 4).edgeSet := cycleEdge 1
  let e₂ : (SimpleGraph.cycleGraph 4).edgeSet := cycleEdge 2
  let e₃ : (SimpleGraph.cycleGraph 4).edgeSet := cycleEdge 3
  obtain ⟨f₀, hf₀⟩ := exists_embedding_fin_of_le_encard (hL e₀)
  obtain ⟨c₂, hc₂, hc₂_ne⟩ := exists_mem_ne_of_two_le_encard (hL e₂) (f₀ 0)
  obtain ⟨f₁, hf₁⟩ := exists_embedding_fin_of_le_encard (hL e₁)
  obtain ⟨c₃, hc₃, hc₃_ne⟩ := exists_mem_ne_of_two_le_encard (hL e₃) (f₁ 0)
  choose fb hfb using fun e ↦ exists_embedding_fin_of_le_encard (hL e)
  let c : (SimpleGraph.cycleGraph 4).EdgeLabeling K := fun e ↦
    if e = e₀ then f₀ 0 else if e = e₁ then f₁ 0 else if e = e₂ then c₂ else if e = e₃ then c₃
    else fb e 0
  have hne : ∀ {i j : Fin 4}, i ≠ j → cycleEdge i ≠ cycleEdge j := fun hij h ↦
    hij (cycleEdge_four_inj h)
  have he10 : e₁ ≠ e₀ := hne (by decide); have he20 : e₂ ≠ e₀ := hne (by decide)
  have he21 : e₂ ≠ e₁ := hne (by decide); have he30 : e₃ ≠ e₀ := hne (by decide)
  have he31 : e₃ ≠ e₁ := hne (by decide); have he32 : e₃ ≠ e₂ := hne (by decide)
  have hce₀ : c e₀ = f₀ 0 := by simp [c]
  have hce₁ : c e₁ = f₁ 0 := by simp [c, he10]
  have hce₂ : c e₂ = c₂ := by simp [c, he20, he21]
  have hce₃ : c e₃ = c₃ := by simp [c, he30, he31, he32]
  refine ⟨c, edgeFromLists_iff.mpr fun e ↦ ?_, breaksSmallAuts_iff.mpr fun φ hsmall ↦ ?_⟩
  · by_cases h0 : e = e₀; · subst h0; rw [hce₀]; exact hf₀ 0
    by_cases h1 : e = e₁; · subst h1; rw [hce₁]; exact hf₁ 0
    by_cases h2 : e = e₂; · subst h2; rwa [hce₂]
    by_cases h3 : e = e₃; · subst h3; rwa [hce₃]
    simp only [c, h0, h1, h2, h3, ↓reduceIte]; exact hfb e 0
  · rw [edgeBreaks_iff]; intro hpres
    have hp := edgePreserves_iff.mp hpres
    have hadj01 : (SimpleGraph.cycleGraph 4).Adj (φ 0) (φ 1) := φ.map_adj_iff.mpr (by decide)
    have hφ2 : φ 2 = φ 0 + 2 := cycleGraph_four_aut_add_two φ 0
    have hφ3 : φ 3 = φ 1 + 2 := cycleGraph_four_aut_add_two φ 1
    have hmap_eq : ∀ {a b : Fin 4} (e d : (SimpleGraph.cycleGraph 4).edgeSet),
        e.1 = s(a, b) → d.1 = s(φ a, φ b) → c d = c e := fun e d he hd ↦ by
      rw [← show φ.mapEdgeSet e = d from
        Subtype.ext (by change Sym2.map φ e.1 = d.1; rw [he, hd]; rfl)]
      exact hp e
    have hnot_small : ∀ {v₀ v₁ : Fin 4}, φ 0 = v₀ → φ 1 = v₁ → φ 2 = v₀ + 2 → φ 3 = v₁ + 2 →
        (¬ (SimpleGraph.cycleGraph 4).Adj 0 v₀ ∧ ¬ (SimpleGraph.cycleGraph 4).Adj 1 v₁ ∧
          ¬ (SimpleGraph.cycleGraph 4).Adj 2 (v₀ + 2) ∧
          ¬ (SimpleGraph.cycleGraph 4).Adj 3 (v₁ + 2)) → False := by
      intro v₀ v₁ hv0 hv1 hv2 hv3 hns
      obtain ⟨v, hv⟩ := isSmallAut_iff.mp hsmall
      fin_cases v
      · change (SimpleGraph.cycleGraph 4).Adj 0 (φ 0) at hv; rw [hv0] at hv; exact hns.1 hv
      · change (SimpleGraph.cycleGraph 4).Adj 1 (φ 1) at hv; rw [hv1] at hv; exact hns.2.1 hv
      · change (SimpleGraph.cycleGraph 4).Adj 2 (φ 2) at hv; rw [hv2] at hv; exact hns.2.2.1 hv
      · change (SimpleGraph.cycleGraph 4).Adj 3 (φ 3) at hv; rw [hv3] at hv; exact hns.2.2.2 hv
    obtain ⟨v₀, h0⟩ : ∃ v₀ : Fin 4, φ 0 = v₀ := ⟨φ 0, rfl⟩
    obtain ⟨v₁, h1⟩ : ∃ v₁ : Fin 4, φ 1 = v₁ := ⟨φ 1, rfl⟩
    rw [h0, h1] at hadj01; rw [h0] at hφ2; rw [h1] at hφ3
    fin_cases v₀ <;> fin_cases v₁
    all_goals try exact absurd hadj01 (by decide)
    · exact hnot_small h0 h1 hφ2 hφ3 (by decide)
    · exact hnot_small h0 h1 hφ2 hφ3 (by decide)
    · exact hc₃_ne (hce₃ ▸ hce₁ ▸ hmap_eq e₁ e₃ rfl (by simp [e₃, cycleEdge, h1, hφ2]))
    · have h01' := hce₁ ▸ hce₀ ▸ hmap_eq e₀ e₁ rfl (by simp [e₁, cycleEdge, h0, h1])
      have h12' := hce₂ ▸ hce₁ ▸ hmap_eq e₁ e₂ rfl (by simp [e₂, cycleEdge, h1, hφ2])
      exact hc₂_ne (h12'.trans h01')
    · exact hnot_small h0 h1 hφ2 hφ3 (by decide)
    · exact hnot_small h0 h1 hφ2 hφ3 (by decide)
    · have h10' := hce₀ ▸ hce₁ ▸ hmap_eq e₁ e₀ rfl (by simp [e₀, cycleEdge, h1, hφ2])
      have h21' := hce₁ ▸ hce₂ ▸ hmap_eq e₂ e₁ rfl (by simp [e₁, cycleEdge, hφ2, hφ3])
      exact hc₂_ne (h21'.symm.trans h10'.symm)
    · exact hc₂_ne (hce₂ ▸ hce₀ ▸ hmap_eq e₀ e₂ rfl
        (by simp [e₂, cycleEdge, h0, h1, Sym2.eq_swap]))

/-- Every $1$-edge-colouring of $C_4$ (`SimpleGraph.cycleGraph 4`) is constant and preserves the
small edge reflection `cycleRefl 1`, yielding
`2 ≤ smallDistinguishingIndex (SimpleGraph.cycleGraph 4)`. -/
theorem two_le_smallDistinguishingIndex_cycleGraph_four :
    2 ≤ smallDistinguishingIndex (SimpleGraph.cycleGraph 4) := by
  refine (le_smallDistinguishingIndex_iff (k := 2)).mpr fun m hm hadm ↦ ?_
  obtain ⟨c, hc⟩ := admitsSmallDistinguishingEdgeLabeling_iff.mp (hadm.mono (by omega : m ≤ 1))
  exact edgeBreaks_iff.mp (breaksSmallAuts_iff.mp hc (cycleRefl 1)
    (isSmallAut_iff.mpr ⟨0, by decide⟩)) (edgePreserves_iff.mpr fun _ ↦ Subsingleton.elim _ _)

/-- The small list distinguishing index of $C_4$ (`SimpleGraph.cycleGraph 4`) equals $2$. -/
theorem smallListDistinguishingIndex_cycleGraph_four :
    smallListDistinguishingIndex (SimpleGraph.cycleGraph 4) = 2 :=
  le_antisymm (smallListDistinguishingIndex_le_iff.mpr
    admitsSmallListDistinguishingEdgeLabeling_cycleGraph_four_two)
    (two_le_smallDistinguishingIndex_cycleGraph_four.trans
      (smallDistinguishingIndex_le_smallListDistinguishingIndex _))

/-- The small distinguishing index of $C_4$ (`SimpleGraph.cycleGraph 4`) equals $2$. -/
theorem smallDistinguishingIndex_cycleGraph_four :
    smallDistinguishingIndex (SimpleGraph.cycleGraph 4) = 2 :=
  le_antisymm ((smallDistinguishingIndex_le_smallListDistinguishingIndex _).trans
    smallListDistinguishingIndex_cycleGraph_four.le)
    two_le_smallDistinguishingIndex_cycleGraph_four

/-- The small list distinguishing index of $C_4$ (`SimpleGraph.cycleGraph 4`) is not $3$
(since it equals $2$). -/
theorem smallListDistinguishingIndex_cycleGraph_four_ne_three :
    smallListDistinguishingIndex (SimpleGraph.cycleGraph 4) ≠ 3 := by
  rw [smallListDistinguishingIndex_cycleGraph_four]; decide

/-- Standing-hypothesis non-vacuity witness: $C_4$ (`SimpleGraph.cycleGraph 4`) is locally finite
and has no $K_2$ connected component. -/
theorem cycleGraph_four_standing_hyps :
    Nonempty (SimpleGraph.cycleGraph 4).LocallyFinite ∧
      HasNoK2Component (SimpleGraph.cycleGraph 4) :=
  ⟨⟨inferInstance⟩, hasNoK2Component_cycleGraph (by decide)⟩

end Papers.arxiv_2306_12178
